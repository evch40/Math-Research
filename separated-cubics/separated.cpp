// Whole-domain oriented dominance test for separated cubics.
// Integer interval endpoints scaled by B=2^24. All products are signed 128-bit.
#include <algorithm>
#include <cstdio>
#include <cassert>
using namespace std;
using L=long long;
using W=__int128_t;
constexpr L B=1LL<<24;
struct I{
 L l,r;
 I(L z=0):l(z*B),r(z*B){}
 I(L l,L r):l(l),r(r){}
 I operator+(I v)const{return I(l+v.l,r+v.r);}
 I operator-(I v)const{return I(l-v.r,r-v.l);}
 I operator*(L n)const{assert(n>=0);return I(n*l,n*r);}
 I operator*(I v)const{
  W a=W(l)*v.l,b=W(l)*v.r,c=W(r)*v.l,d=W(r)*v.r;
  return I(min(min(a,b),min(c,d))>>24,(max(max(a,b),max(c,d))+B-1)>>24);
 }
 I sq()const{
  W a=W(l)*l,b=W(r)*r;
  return I((l<=0&&r>=0)?0:min(a,b)>>24,(max(a,b)+B-1)>>24);
 }
};
struct C{
 I x,y;
 C operator+(C t)const{return {x+t.x,y+t.y};}
 C operator-(C t)const{return {x-t.x,y-t.y};}
 C operator*(I t)const{return {x*t,y*t};}
 C operator*(C t)const{return {x*t.x-y*t.y,x*t.y+y*t.x};}
 C cj()const{return {x,I()-y};}
 I sq()const{return x.sq()+y.sq();}
};
long nodes=0;
int depth=0;
struct Box{
 I a[5];
 bool ok(){
  I t=a[0];C U={a[1],a[2]},V={a[3],a[4]},L={1,0};
  I u=U.sq(),v=V.sq(),t2=t.sq(),uv=u*v;
  if(v.l>u.r||(t2*u).l>B)return true;
  I d=(L-U*t).sq(),e=(L-V*t).sq(),f=(U-V).sq();
  if(3*d.r<16*u.l||3*e.r<16*v.l||3*f.r<16*uv.l)return true;
  C A=U+V,Bv=U*V,M=L+A*t,N=A+Bv*t;
  I W=t2-M.sq()+N.sq()*2-Bv.sq()*6;
  if(W.l>0||W.r<0)return true;
  // The exceptional centroid disk is isolated by a positive circle.
  if(d.r<=6*u.l&&e.r<=6*v.l&&f.r<=6*uv.l&&16*N.sq().r<9*uv.l)return true;
  C H0=L*t-M*A.cj()+N*Bv.cj()*I(2),L1=L*t2-M,L2=(N*I(2)-M*t)*Bv.cj();
  C H1=L1*U.cj()+L2,H2=L1*V.cj()+L2;
  return (H0+H1+H2).x.l>0&&H0.sq().l>2*(H1.sq().r+H2.sq().r);
 }
 bool run(int dep=0){
  nodes++;
  depth=max(depth,dep);
  if(ok())return true;
  int k=0;long long wd=0;
  for(int i=0;i<5;i++){
   auto w=(a[i].r-a[i].l)*(i?2:1);
   if(w>wd)wd=w,k=i;
  }
  if(a[k].r-a[k].l<=1)return false;
  Box b=*this;
  a[k].r=b.a[k].l=(a[k].l+a[k].r)/2;
  return run(dep+1)&&b.run(dep+1);
 }
};
int main(){
 Box b{{I(0,2*B),I(-B,B),I(0,B),I(-B,B),I(-B,B)}};
 bool r=b.run();
 printf("certified %d, nodes %ld, depth %d\n",int(r),nodes,depth);
 return !r;
}
