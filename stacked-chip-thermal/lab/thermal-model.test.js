/* Run npm-free: node thermal-model.test.js (CommonJS). */
"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs"), vm = require("node:vm");
const {sineWitness} = require("./thermal-model.js");
const defaults = {horizonMs:1,pitchUm:500,halfSpacingUm:80,qWmm2:.25,kWmK:130,alphaMm2S:80};
const scale = defaults.qWmm2 * defaults.halfSpacingUm / defaults.kWmK;
const near = (x, y, eps, why) => assert.ok(Math.abs(x-y) <= eps, why + ": " + x + " vs " + y);
const input = (a, tau) => ({...defaults,
  pitchUm: 2 * Math.PI * defaults.halfSpacingUm / a,
  horizonMs: tau * defaults.halfSpacingUm ** 2 / (1000 * defaults.alphaMm2S)
});

const v = sineWitness(defaults);
near(v.amplitudeK, .05844468465761232, 3e-16, "literature-scaled analytic DC fixture");
near(v.noTelemetryRadiusK, .07692307692307442, 3e-16, "analytic no-telemetry fixture");
near(v.lateralDiffusionUm, Math.sqrt(80000), 2e-13, "mm²/s × ms to μm²");
assert.equal(v.pointK, v.amplitudeK);
assert.equal(v.footprintK, v.amplitudeK);
assert.equal(sineWitness({...defaults,offset:0}).pointK, 0);
assert.equal(sineWitness({...defaults,offset:.5}).pointK, 0);
assert.equal(sineWitness({...defaults,offset:.75}).pointK, -v.amplitudeK);
assert.equal(sineWitness({...defaults,offset:-.25}).pointK, -v.amplitudeK);
assert.equal(sineWitness({...defaults,offset:123.25}).pointK, v.amplitudeK);
assert.equal(sineWitness({...defaults,footprintUm:500}).footprintK, 0);
near(sineWitness({...defaults,footprintUm:250}).footprintK, 2*v.amplitudeK/Math.PI, 3e-16,
  "half-period centered box probe sinc");
assert.equal(v.guardSourceAtPointWmm2, -v.guardCompensationWmm2);

const cold = sineWitness({...defaults,horizonMs:0});
for (const key of ["amplitudeK","guardCompensationWmm2","noTelemetryRadiusK","normalizedTime"]) {
  assert.equal(cold[key],0,key);
}
assert.equal(cold.steadyAmplitudeK,v.steadyAmplitudeK);
const zeroPower = sineWitness({...defaults,qWmm2:0});
for (const key of ["amplitudeK","steadyAmplitudeK","pointK","guardCompensationWmm2",
                    "maxGuardCompensationWmm2","noTelemetryRadiusK"]) assert.equal(zeroPower[key],0,key);

const a = 2 * Math.PI / 6.25;
for (const [tau, rise, radius] of [[.01,.056229467643147124,.05641895835477567],
  [.1,.17257929340966074,.17841170022622693],[1,.37101547719853695,.46562983923166684]]) {
  const u = sineWitness(input(a,tau));
  near(u.amplitudeK/scale,rise,4e-15,"tabulated transient");
  near(u.noTelemetryRadiusK/scale,radius,4e-15,"tabulated guard-only radius");
}

// Independent numerical forward references, without the model's erf/erfcx
// or stationary-minus-tail formulas. Gaussian images give heat and flux.
function simpson(f, end, n = 10000) {
  let y = f(0) + f(end);
  for (let j = 1; j < n; j++) y += (j % 2 ? 4 : 2) * f(end*j/n);
  return y*end/(3*n);
}
function referenceRise(a,tau) {
  return simpson(u => {
    if (u === 0) return 1/Math.sqrt(Math.PI);
    let img=1;
    for (let j=1;j<=13;j++) img+=2*(j%2?-1:1)*Math.exp(-((j/u)**2));
    return img*Math.exp(-((u*a)**2))/Math.sqrt(Math.PI);
  },Math.sqrt(tau));
}
function referenceGuard(a,tau) {
  return simpson(t => {
    if (t===0) return 0;
    let img=0;
    for (let j=0;j<14;j++) {
      const d=2*j+1;
      img+=(j%2?-1:1)*d*Math.exp(-d*d/(4*t)-a*a*t);
    }
    return .5*img/(Math.sqrt(Math.PI)*t**1.5);
  },tau);
}
for (const aTest of [.015, .6, 1, 3.75, 8, 15, 32]) {
  let lastA = 0, lastG = 0;
  for (const tau of [.00001,.01,.02499,.02501,.12499,.12501,.7,3]) {
    const u=sineWitness(input(aTest,tau));
    near(u.amplitudeK/scale, referenceRise(aTest,tau), 6e-13, "heat-kernel quadrature");
    const g=referenceGuard(aTest,tau);
    near(u.guardCompensationWmm2/defaults.qWmm2, g, 7e-12*Math.max(g,1e-28), "flux quadrature");
    assert.ok(u.amplitudeK + 1e-15>=lastA && u.amplitudeK<=u.steadyAmplitudeK+1e-15);
    assert.ok(u.guardCompensationWmm2 + 1e-17 >= lastG);
    assert.ok(u.guardCompensationWmm2 <= u.maxGuardCompensationWmm2);
    assert.ok(u.amplitudeK <= u.noTelemetryRadiusK+1e-15);
    lastA=u.amplitudeK; lastG=u.guardCompensationWmm2;
  }
}
const tiny = sineWitness({...defaults,horizonMs:1e-16});
near(tiny.amplitudeK/(defaults.qWmm2*Math.sqrt(defaults.alphaMm2S*1000*1e-16)/defaults.kWmK),
  1/Math.sqrt(Math.PI), 3e-15, "cancellation-free early-time limit");

for(const [key, value] of [["horizonMs",-1],["qWmm2",Infinity],["pitchUm",0],["halfSpacingUm",0],
  ["kWmK",0],["alphaMm2S",-1],["offset",NaN],["footprintUm",-1]]) {
  assert.throws(()=>sineWitness({...defaults,[key]:value}),RangeError, key+" validation");
}
const fakeTab={window:{}};
vm.runInNewContext(fs.readFileSync(require.resolve("./thermal-model.js"),"utf8"),fakeTab);
assert.equal(fakeTab.window.ThermalModel.sineWitness(defaults).amplitudeK,v.amplitudeK);
console.log("thermal model: SI conversion, analytic fixtures, 56 dual quadratures, angles, units, physical ranges, and browser/CommonJS API passed.");
