# PDN Qualification Workbench

A local command-line tool for checking whether a passive power-delivery network (PDN) meets an impedance limit across a continuous frequency band and a declared component tolerance box. It reports a proved pass, a verified violating case, or an unresolved result.

## Why check between samples?

On an open PCB **simulation** coupon with a pre-existing 50 mΩ limit, the original sweep reports at most **49.149 mΩ** for one assumed low-ESR and low-capacitance case. The same circuit reaches about **50.365 mΩ near 1.900 MHz**, between grid points. Exact arithmetic verifies a violation above 50.33 mΩ even with the stated geometry intervals. The sweep and the certificate answer different questions.

![Zoomed modeled impedance curves: a sample-free peak crosses the 50 mΩ mask.](coupon_false_pass.svg)

The same coupon gives a useful layout decision. One ideal **9–11 mΩ resistor in the shared path of the three-capacitor bank** certifies at most 44 mΩ with no extra series inductance. The 50 mΩ limit still holds for **every extra inductance from 0 to 50 pH** in the stated model. At **70 pH** an admissible case exceeds 50.47 mΩ. This is a sufficient budget and a separate failing instance, not the exact allowable maximum or a recommendation to install a resistor.

## Try the four cases

Requires Python 3.10 or later; standard library only. Run from `pdn-impedance-qualification/workbench/` in a checkout of this repository. Leave assertions enabled (do not use `-O` or set `PYTHONOPTIMIZE`).

~~~sh
python3 -B pdn_qualify.py examples/coupon_undamped_fail.json
python3 -B pdn_qualify.py examples/coupon_damped_50ph_pass.json
python3 -B pdn_qualify.py examples/coupon_damped_70ph_fail.json
python3 -B pdn_qualify.py examples/coupon_damped_50ph_limited_unknown.json
~~~

- **FAIL** for the undamped design: the included component/frequency point violates the mask. A witness is a counterexample to passing the *whole* box, not a claim that every assembled circuit fails.
- **PASS** for the damping case with 0–50 pH of extra common-path inductance: exact bounds cover the whole frequency band and box.
- **FAIL** for the 70 pH case: the included point violates the mask at 89.543 million rad/s, about 14.25 MHz.
- **UNKNOWN** for the last input: the physical model matches the 50 pH passing example, but the reduced work budget leaves an uncovered interval. An unresolved interval is not evidence of a violation.

The JSON report includes a checked witness or band-coverage summary when available. Exit codes: **0** PASS, **1** FAIL, **3** UNKNOWN, **2** invalid input. Use `-` in place of the filename to read JSON from standard input.

To rerun the exact examples and independent input/physics controls:

~~~sh
python3 -B verify_pdn_workbench_examples.py
python3 -B test_pdn_workbench_blackbox.py
python3 -B pdn_portfolio_physics_controls.py ./pdn_qualify.py
~~~

[Input and report schema](SCHEMA.md)

## Qualify a circuit of your own

Duplicate an example and change the mask, frequency interval, or component values. The schema uses exact decimal strings, or where allowed two strings for the lower and upper bound. Do not put engineering suffixes into values.

- `omega_megarad_s` is **angular** frequency in millions of rad/s, not MHz. For frequency in Hz use ω = 2πf and an outward interval when converting band endpoints. The supplied examples already account for this conversion. When translating a Hz-defined band outward, a PASS covers the original band; a FAIL witness must lie inside the original band, not just the expanded fringe.
- `mask_milliohm` and `r_milliohm` are in mΩ; `l_nh` in nH; `c_nf` and `plane_cap_nf` in nF. The added 50 pH inductance is 0.05 nH and is **in addition to**, not a replacement for, the existing modeled spreading inductance. A site's `series_rl` describes the **total** common path once.
- The model allows a plane capacitor, an optional series-RL feed to the small-signal return, and sites containing parallel series-RLC capacitors behind a common series-RL path. A shared resistor is not replicated on every capacitor. This is not a SPICE netlist parser or a general multiport or active-regulator solver.
- A **PASS** is a proof for the specified independent boxes. A **FAIL** requires a verified admissible point; failure to cover a band returns **UNKNOWN** instead. Increase the bounded work budget or provide a specific diagnostic witness rather than interpreting UNKNOWN as safe.

## Sources and limits

[Research paper (PDF)](https://github.com/evch40/Math-Research/blob/1d0eb8f0f5e53b10a661643b2d1589147b5b4cd0/pdn-impedance-qualification/PDN.pdf) · [Pinned research code and separate ngspice replay](https://github.com/evch40/Math-Research/tree/1d0eb8f0f5e53b10a661643b2d1589147b5b4cd0/pdn-impedance-qualification) · [Upstream open coupon](https://github.com/markomij12/PDN-CoSimulation/tree/497c349ce1c4d89a4fbc4f5329fc9539f5625670)

The examples use modeled capacitance/ESR uncertainty, not measured hardware or manufacturer guarantees. In the coupon's extended scenario each C spans ±10% and each ESR spans 80–100% of its nominal model value. A real shared damping path has pad, component, route and return inductance; the [manufacturer's technical data](https://www.vishay.com/docs/30100/wsl.pdf#page=1) illustrate why a nominal resistance alone does not specify that path. An impedance result is not a time-domain voltage-ripple, regulator-stability, or production signoff. See [AMD's example impedance guidance](https://docs.amd.com/r/en-US/ug863-versal-pcb-design/Target-Impedance) and [Altera's distinct step-response guidance](https://docs.altera.com/r/docs/683393/current/agilex-7-power-distribution-network-design-guidelines/board-power-delivery-network-simulations?section=hge1590969551160__fig_r23_m3l_wlb).
