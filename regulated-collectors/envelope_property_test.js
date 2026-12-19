"use strict";
const assert = require("node:assert/strict");
const Q = (e, x) => e.y - Math.sqrt((e.r - Math.abs(x - e.x)) * (e.r + Math.abs(x - e.x)));
const clip = (x,l,u) => Math.max(l,Math.min(u,x));
const near=(a,b,eps=1e-9)=>assert.ok(Math.abs(a-b)<=eps,a+" vs "+b);
const hypot = Math.hypot;
function secant(e) {
  if (e.affine) return e.m;
  const A=Math.sqrt(e.r*e.r-(e.lo-e.x)*(e.lo-e.x));
  const B=Math.sqrt(e.r*e.r-(e.hi-e.x)*(e.hi-e.x));
  return (e.lo+e.hi-2*e.x)/(A+B);
}
const evalK=(e,x)=>e.affine?e.y+e.m*x:Q(e,x);
function prefixes(children) {
  const sorted=children.filter(e=>e.hi>e.lo).slice().sort((a,b)=>secant(b)-secant(a));
  let w=children.reduce((s,e)=>s+e.lo,0), q=children.reduce((s,e)=>s+evalK(e,e.lo),0);
  const r=[[w,q]];
  for(const e of sorted){
    w+=e.hi-e.lo; q+=evalK(e,e.hi)-evalK(e,e.lo);
    r.push([w,q]);
  }
  return r;
}
// Return explicit lower pieces as x-domain and circle center/radius, or affine.
function lower(parent,C,children){
  const breaks=new Set([-1,1]);
  for(const e of children){
    if(e.lo===e.hi) continue;
    if(e.affine){breaks.add(-e.m/Math.hypot(1,e.m));continue;}
    breaks.add(clip((e.x-e.lo)/e.r,-1,1));breaks.add(clip((e.x-e.hi)/e.r,-1,1));
  }
  const z=[...breaks].sort((a,b)=>a-b), arcs=[];
  for(let j=0;j+1<z.length;j++){
    const a=z[j], b=z[j+1], m=(a+b)/2;
    let x=parent.x,y=parent.y+C,r=parent.r;
    for(const e of children){
      const f=e.affine ? (m < -e.m/Math.hypot(1,e.m) ? e.hi:e.lo) : e.x-e.r*m;
      if (!e.affine && e.lo < f && f < e.hi) { x-=e.x; y+=e.y; r+=e.r; }
      else {let v=clip(f,e.lo,e.hi); x-=v; y+=evalK(e,v);}
    }
    const l=x+r*a,u=x+r*b;
    const prev=arcs[arcs.length-1];
    if (prev && l>prev.hi+1e-10) {
      const ql=Q(prev,prev.hi),qu=Q({x,y,r},l), slope=(qu-ql)/(l-prev.hi);
      arcs.push({lo:prev.hi,hi:l,affine:true, m:slope,y:ql-slope*prev.hi});
    }
    arcs.push({lo:l,hi:u,x,y,r});
  }
  return arcs;
}
function satQ(p,parent,C,children,v) {
  return C+Q(parent,p+v.reduce((s,x)=>s+x,0))+v.reduce((s,x,j)=>s+evalK(children[j],x),0);
}
function exhaustiveQmax(p,parent,C,children) {
  let best=-Infinity;
  for(let k=0;k<2**children.length;k++){
    const v=children.map((e,i)=>k>>i&1?e.hi:e.lo);
    best=Math.max(best,satQ(p,parent,C,children,v));
  }
  return best;
}
// Independent convex minimization by cyclic exact-ish golden section of each coordinate.
function coordinateMin(p,parent,C,children){
  let v=children.map(e=>(e.lo+e.hi)/2);
  for(let j=0;j<24;j++)for(let k=0;k<v.length;k++){
    let a=children[k].lo,b=children[k].hi;
    for(let q=0;q<65;q++){
      const x=a+.3819660112501051*(b-a),y=b-.3819660112501051*(b-a);
      v[k]=x;const u=satQ(p,parent,C,children,v);v[k]=y;
      if(u<satQ(p,parent,C,children,v))b=y;else a=x;
    }
    v[k]=(a+b)/2;
  }
  return satQ(p,parent,C,children,v);
}
function arcMVA(e, pDelta, left, right){
  const lo=Math.max(e.lo,left),hi=Math.min(e.hi,right);
  if(hi<lo)return -Infinity;
  const S = x => hypot(x+pDelta,e.affine?e.m*x+e.y:Q(e,x));
  let M=Math.max(S(lo),S(hi));
  if(e.affine)return M;
  const centerNorm=hypot(e.x+pDelta,e.y);
  if(centerNorm>0 && e.y<0){
    const p=e.x+e.r*(e.x+pDelta)/centerNorm;
    if(lo<=p&&p<=hi) M=Math.max(M,S(p));
  }
  return M;
}
const U={x:4,y:10,r:hypot(4,10)};
const Ch=[{x:-1,y:10,r:hypot(1,10),lo:0,hi:.4},{x:-8,y:10,r:hypot(8,10),lo:0,hi:.4}];
near(exhaustiveQmax(.1,U,0,Ch),.1477888273926613);
near(Math.max(...prefixes(Ch).map(([w,q])=>Q(U,.1+w)+q)),.1477888273926613);
near(arcMVA({x:0,y:-1,r:1,lo:-.5,hi:.5},0,-.5,.5),2);
near(hypot(.5,-1-Math.sqrt(.75)),Math.sqrt(2+Math.sqrt(3)));
let seed=20261219;
const rnd=()=>(seed=(Math.imul(seed,1664525)+1013904223)>>>0)/2**32;
let nChecks=0,jumps=0,interiors=0;
for(let trial=0;trial<128;trial++){
  const p={x:2*rnd()-1,y:2*rnd()-1,r:10+7*rnd()};
  const C=9*(2*rnd()-1), pDelta=2*(2*rnd()-1), d=Math.floor(6*rnd());
  const es=Array.from({length:d},(_,j)=>{
    const lo=-rnd(),hi=rnd();return ((trial+j)%7===0)
      ?{affine:true,m:2*rnd()-1,y:3*rnd()-1,lo,hi}
      :{x:2*rnd()-1,y:2*rnd()-1,r:1.8+5*rnd(),lo,hi};
  });
  const arcs=lower(p,C,es), pref=prefixes(es);
  const left=-.8,right=.8;
  jumps+=arcs.filter(e=>e.affine&&e.hi>=left&&e.lo<=right).length;
  const upper=pref.map(([w,c])=>({...p,x:p.x-w,y:p.y+C+c,lo:left,hi:right}));
  const exact=Math.max(...arcs.concat(upper).map(e=>arcMVA(e,pDelta,left,right)));
  let sample=-Infinity;
  for(let j=0;j<=80;j++){
    const x=left+(right-left)*j/80;
    const e=arcs.find(e=>e.lo-1e-12<=x&&x<=e.hi+1e-12);
    assert.ok(e,"full P-domain coverage");
    const mn=e.affine?e.m*x+e.y:Q(e,x);
    const mx=Math.max(...pref.map(([w,q])=>C+Q(p,x+w)+q));
    if(j%8===0){
      near(mx,exhaustiveQmax(x,p,C,es),1e-9);
      near(mn,coordinateMin(x,p,C,es),2e-8);
      nChecks++;
    }
    sample=Math.max(sample,hypot(x+pDelta,mn),hypot(x+pDelta,mx));
  }
  assert.ok(exact+1e-9>=sample);
  if(exact-sample>1e-7)interiors++;
  assert.ok(exact-sample<=.02,"arc max must track dense sample");
}
console.log({nChecks,jumps,interiors,fixtures:"mixed corners, interior apparent-power max, affine lower-envelope jumps"});
