# An operating-policy decision: would a 12.5 MVA terminal limit work?

The published seven-machine collector has two cable gauges. Here every turbine is online, generating between **5 and 10 MW**. The cables, voltage bands and per-machine generation ranges stay fixed. The question is whether the converters must accommodate arbitrary independent commands or only coordinated ones.

**Independent operation: no.** For the junction at the cable transition, evaluate Theorem 4 of [the paper](../collector.pdf) at its own 10 MW endpoint. Halving the width of each descendant range halves its contribution to the mismatch half-width; the full-box loss remainder remains a valid bound. The required local terminal apparent power is at least

    10 sqrt(1 + (1.66781652070758/2 − 0.03735606617258)²) > 12.7847 MVA.

This is a lower bound on *every* fixed voltage-target plan meeting the other assumptions, not just on the plan used in the case file.

**Coordinated operation: yes, in this model.** Assume one command between 5 and 10 MW, and require every turbine to stay within **±0.25 MW** of it, clipped to the 5–10 MW band. This is an assumed enforceable dispatch policy, not a wind distribution or a curtailment policy that guarantees wind availability. The following one-time voltage settings work over this entire operating set:

    slack   1           2           3           4           5           6           7
    1.0     1.00284041  1.00437445  1.00470056  1.00479098  1.00483391  1.00518993  1.00531087

The directed certificate gives an upper bound of **12.087 MVA at junction 1** and **10.255 MVA at every other converter**. Its conservative upper bound on the most-loaded cable terminal is 620 A, below its 775 A model limit; the six other lines are each below 445 A. These round upward. The certificate addresses terminal apparent power and cable current only. It does not certify the control-loop dynamics, filter voltage, dispatch reachability or plant-level compliance.

### How to verify it

```sh
python3 policy_certificate.py
OPENBLAS_NUM_THREADS=1 python3 dispatch_band.py
```

The first command uses mpmath interval arithmetic. It establishes monotone power flow and cable-current bounds over the entire independent 5–10 MW box for the proposed voltages. It then bounds each terminal power over the narrower coordinated set. Write each turbine's per-unit active power as one common level plus a deviation of at most 0.025 p.u. in either direction, on the 10 MVA base. The rotated branch identity in the paper separates reactive power into a static offset, a linear function of the common level and deviations, and a bounded sum of series losses. For fixed deviations and losses the terminal norm is convex in the common level, so its maximum over that level occurs at an endpoint. Interval bounds on the remaining terms are conservative, including at the clipped endpoints. This is a sufficient upper, not a fitted maximum.

The second command gives tighter **ordinary floating-point** brackets using small subintervals of the common command. The box at any one command center is feasible; the larger box enclosing all centers in a subinterval is an outer approximation. Sixty-four subintervals give roughly **11.43 to 11.50 MVA** at junction 1 for the same policy and targets. This number and the 12.087 directed upper are distinct. Widening the allowed deviation to ±1.25 MW raises the floating lower to over 13.11 MVA *at these targets*. It does not prove that a different static target vector cannot rescue that wider policy.

### What changes at a design review?

Ask whether the operating contract really excludes independent curtailments, outages, and off-command operation. If not, a coordinated-case pass cannot reverse the independent-case rejection. If the contract does exclude them, verify tracking error, transient headroom, the actual bus controlled and equipment capability first. This comparison identifies which assumption changes the mathematical answer; it is not a recommendation to buy a smaller converter.
