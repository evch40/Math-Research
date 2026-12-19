# Seven-turbine synthetic collector, all 630 cables

Modeled limit result: within_supplied_limits.

- Balanced three-phase steady state; radial tree; fixed bus-voltage magnitudes.
- Independent prescribed net active-injection intervals on non-root voltage-regulating buses.
- Strict jointly monotone branch and user-supplied angle limits checked for the entire active-power box.
- Known line series impedance and equally split pi-model shunt capacitance; no tap, droop, or variable-voltage model.
- Optional filter check is maximum internal AC voltage magnitude through fixed series impedance on the collector base.
- Margins describe this floating-point implementation of a fixed-data mathematical model, not a grid, device, thermal, or protection certification.

## Converter envelopes

| Bus | Fixed V (p.u.) | Active range (MW) | Reactive range (Mvar) | Peak MVA | Peak I (A) | Max filter E (p.u.) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| root (root) | 1 | -69.8104 to 0.0335359 | -30.2814 to -4.67838 | n/a | n/a | n/a |
| T1 | 1.0025384 | 0 to 10 | -0.241633 to 3.57715 | 10.002919 (within) | 87.281296 | 1.0453571 (within) |
| T2 | 1.0030634 | 0 to 10 | -0.0205731 to 3.62631 | 10.000021 (within) | 87.210343 | 1.0464478 (within) |
| T3 | 1.0031703 | 0 to 10 | -4.54747e-12 to 3.6365 | 10 (within) | 87.200861 | 1.0466719 (within) |
| T4 | 1.0032016 | 0 to 10 | 4.54747e-12 to 3.63614 | 10 (within) | 87.198137 | 1.0466977 (within) |
| T5 | 1.0032299 | 0 to 10 | -0.0259805 to 3.62298 | 10.000034 (within) | 87.195973 | 1.0465673 (within) |
| T6 | 1.0033472 | 0 to 10 | 4.54747e-12 to 3.63638 | 10 (within) | 87.185488 | 1.0468397 (within) |
| T7 | 1.0033896 | 0 to 10 | -4.54747e-12 to 3.63591 | 10 (within) | 87.181804 | 1.0468747 (within) |

## Both line terminals

| Line | Peak child-end current (A) | Peak parent-end current (A) | Input rating (A) | Angle range (°) |
| --- | ---: | ---: | ---: | ---: |
| root / T1 | 611.32088 (within) | 612.05244 (within) | 775 | -0.052951 to 0.335313 |
| T1 / T2 | 261.76369 (within) | 262.04067 (within) | 775 | -0.0109162 to 0.072118 |
| T2 / T3 | 87.200861 (within) | 87.290315 (within) | 775 | -0.00222224 to 0.0156797 |
| T2 / T4 | 87.198137 (within) | 87.343004 (within) | 775 | -0.00287334 to 0.01991 |
| T1 / T5 | 261.75692 (within) | 262.17366 (within) | 775 | -0.0143799 to 0.0930516 |
| T5 / T6 | 87.185488 (within) | 87.291991 (within) | 775 | -0.00243637 to 0.0170862 |
| T5 / T7 | 87.181804 (within) | 87.371074 (within) | 775 | -0.00331711 to 0.0227116 |

## Baseline comparisons

| Converter | All-full MVA | Exact MVA | Rectangle MVA upper | All-full E | Exact max E | Rectangle E upper |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| T1 | 10 | 10.002919 | 10.620548 | 1.0146109 | 1.0453571 | 1.0569406 |
| T2 | 10 | 10.000021 | 10.637206 | 1.0151222 | 1.0464478 | 1.0580123 |
| T3 | 10 | 10 | 10.640682 | 1.0152264 | 1.0466719 | 1.0582325 |
| T4 | 10 | 10 | 10.640561 | 1.0152569 | 1.0466977 | 1.0582576 |
| T5 | 10 | 10.000034 | 10.636071 | 1.0152845 | 1.0465673 | 1.0581282 |
| T6 | 10 | 10 | 10.640642 | 1.0153987 | 1.0468397 | 1.0583961 |
| T7 | 10 | 10 | 10.640482 | 1.01544 | 1.0468747 | 1.0584301 |

All-full: one upper-end active-power scenario, not a robust certificate. Rectangle: combines projected P and Q endpoints; conservative upper bound, not an attainable corner in general.

## Replayed attaining scenarios

- T7 filter_max: 1.046874683 p.u.; input MW: T1=5, T2=5, T3=5, T4=5, T5=5, T6=5, T7=0.
