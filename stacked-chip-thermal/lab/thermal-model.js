/* Ideal homogeneous three-tier heat model. No dependencies. */
(function (factory) {
  if (typeof module === "object" && module.exports) module.exports = factory();
  else if (typeof window === "object") window.ThermalModel = factory();
})(function () {
  "use strict";

  const PI = Math.PI, SQRT_PI = Math.sqrt(PI);

  function check(value, name, allowZero) {
    if (typeof value !== "number" || !Number.isFinite(value) ||
        (allowZero ? value < 0 : value <= 0)) {
      throw new RangeError(name + " must be a finite " +
        (allowZero ? "nonnegative" : "positive") + " number.");
    }
    return value;
  }

  // P(1/2, x²), evaluated by the lower incomplete gamma power series.
  function erfSmall(x) {
    const z = x * x;
    let term = 1, sum = 1;
    for (let n = 1; n < 100; n++) {
      term *= z / (n + .5);
      sum += term;
      if (term <= Number.EPSILON * sum / 2) break;
    }
    return (2 / SQRT_PI) * x * Math.exp(-z) * sum;
  }

  // Scaled erfc for x >= 0. Above the power-series range use the
  // upper incomplete gamma continued fraction (modified Lentz).
  function erfcx(x) {
    if (x === Infinity) return 0;
    if (x >= 1e7) return 1 / (SQRT_PI * x);
    const z = x * x;
    if (z < 1.5) return (1 - erfSmall(x)) * Math.exp(z);
    const tiny = 1e-150;
    let b = z + .5, c = 1 / tiny, d = 1 / b, h = d;
    for (let n = 1; n < 240; n++) {
      const an = -n * (n - .5);
      b += 2;
      d = b + an * d;
      c = b + an / c;
      if (Math.abs(d) < tiny) d = tiny;
      if (Math.abs(c) < tiny) c = tiny;
      d = 1 / d;
      const del = d * c;
      h *= del;
      if (Math.abs(del - 1) <= 4 * Number.EPSILON) break;
    }
    return x * h / SQRT_PI;
  }

  function erf(x) {
    if (x * x < 1.5) return erfSmall(x);
    return 1 - Math.exp(-x * x) * erfcx(x);
  }

  function thermalSteady(a) {
    return a < 1e-8 ? .5 : .5 * (Math.tanh(a) / a);
  }

  // Integral of the Dirichlet self kernel in NORMALIZED units κ A / (Q h).
  function thermalRise(a, tau, tauRoot) {
    const steady = thermalSteady(a);
    if (tauRoot === 0) return 0;
    if (tauRoot <= Math.sqrt(.025)) {
      // The factor from vertical Dirichlet images differs from 1 by
      // <= 2 exp(-1/tau), below 8.5e-18 on this branch. Use x=√tau*a
      // to avoid cancellation against the steady result at short times.
      const x = a * tauRoot;
      if (x <= 1e-8) return tauRoot / SQRT_PI;
      return .5 * (erf(x) / a);
    }
    let tail = 0;
    for (let j = 0; j < 64; j++) {
      const b = (j + .5) * PI, z = b * b + a * a;
      const term = Math.exp(-z * tau) / z;
      tail += term;
      if (term <= Number.EPSILON * steady / 8) break;
    }
    return Math.max(0, steady - tail);
  }

  function guardSteady(a) {
    // 1/(2 cosh a), without overflow from cosh for large a.
    const r = Math.exp(-a);
    return r / (1 + r * r);
  }

  function hitIntegral(dist, a, tauRoot) {
    const x = (dist / 2) / tauRoot, y = a * tauRoot;
    if (x === Infinity) return 0;
    const p = x - y;
    const e = Math.exp(-x * x - y * y);
    const first = p >= 0 ? e * erfcx(p) :
      Math.exp(-a * dist) * (2 - Math.exp(-p * p) * erfcx(-p));
    return .5 * (first + e * erfcx(x + y));
  }

  // Nonnegative required modulation as a fraction of the central drive.
  function guardFraction(a, tau, tauRoot, steady) {
    if (tauRoot === 0 || steady === 0) return 0;
    let f = 0;
    if (tau <= .125) {
      // Alternating heat first-passage images: 1/(2 cosh √s)
      // = sum_j (-1)^j exp(-(2j+1)√s) in the Laplace domain.
      for (let j = 0; j < 12; j++) {
        const term = hitIntegral(2 * j + 1, a, tauRoot);
        f += j % 2 === 0 ? term : -term;
        if (j > 0 && term <= Math.abs(f) * Number.EPSILON / 8) break;
      }
    } else {
      let tail = 0;
      for (let j = 0; j < 64; j++) {
        const b = (j + .5) * PI, z = b * b + a * a;
        const term = b * Math.exp(-z * tau) / z;
        tail += j % 2 === 0 ? term : -term;
        if (term <= Number.EPSILON * steady / 8) break;
      }
      f = steady - tail;
    }
    return Math.max(0, Math.min(steady, f));
  }

  function sinPi(x) {
    const y = x % 2;
    if (y === 0 || Math.abs(y) === 1) return 0;
    if (Math.abs(y) === .5) return Math.sign(y);
    if (Math.abs(y) === 1.5) return -Math.sign(y);
    return Math.sin(PI * y);
  }

  function sineWitness(inputs) {
    if (!inputs || typeof inputs !== "object") {
      throw new TypeError("sineWitness takes an input object.");
    }
    const t = check(inputs.horizonMs, "horizonMs", true);
    const pitch = check(inputs.pitchUm, "pitchUm", false);
    const h = check(inputs.halfSpacingUm, "halfSpacingUm", false);
    const q = check(inputs.qWmm2, "qWmm2", true);
    const kappa = check(inputs.kWmK, "kWmK", false);
    const alpha = check(inputs.alphaMm2S, "alphaMm2S", false);
    const footprint = check(inputs.footprintUm == null ? 0 : inputs.footprintUm,
      "footprintUm", true);
    const offset = inputs.offset == null ? .25 : inputs.offset;
    if (typeof offset !== "number" || !Number.isFinite(offset)) {
      throw new RangeError("offset must be finite (units of pitch).");
    }

    // alpha [mm²/s] * t [ms] * 1000 => squared micrometres.
    const diffusion = Math.sqrt(alpha) * Math.sqrt(t) * Math.sqrt(1000);
    const tauRoot = diffusion / h, tau = tauRoot * tauRoot;
    const a = (h / pitch) * (2 * PI), kelvin = (q / kappa) * h;
    const ratio = footprint / pitch;
    if (![diffusion, tau, a, kelvin, ratio].every(Number.isFinite)) {
      throw new RangeError("The requested length/time or power ratio exceeds numeric range.");
    }
    const normalizedAmplitude = thermalRise(a, tau, tauRoot);
    const amplitude = kelvin * normalizedAmplitude;
    const steady = kelvin * thermalSteady(a);
    // A real spatial period is not the same as an observation footprint.
    const wave = sinPi(2 * (offset % 1));
    const blur = ratio < 1e-8 ? 1 : sinPi(ratio) / ratio / PI;
    const guardDC = guardSteady(a), guard = q * guardFraction(a, tau, tauRoot, guardDC);

    return {
      model: "ideal-homogeneous-three-tier-sinusoidal-witness",
      amplitudeK: amplitude,            // peak of + world minus baseline
      steadyAmplitudeK: steady,
      pointK: amplitude * wave,         // signed + world minus baseline
      footprintK: amplitude * wave * blur,
      guardCompensationWmm2: guard,     // per-face positive modulation envelope
      maxGuardCompensationWmm2: q * guardDC,
      guardSourceAtPointWmm2: -guard * wave,
      noTelemetryRadiusK: kelvin * thermalRise(0, tau, tauRoot),
      normalizedTime: tau,
      lateralDiffusionUm: diffusion,
      effectiveDiffusionUm: Math.min(h, diffusion)
    };
  }

  return Object.freeze({sineWitness});
});
