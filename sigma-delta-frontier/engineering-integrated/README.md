# Input placement and voltage resolution

For an ideal first-order modulator with matched linear reconstruction, a signal-independent held offset of width w gives worst-case mean-square error of order 1/(λ²(1+λw)) at density λ. A constant signal suffices for the converse. The guarantee averages over the initialization and controls. An individual start can incur much larger error.

A second accumulator can implement the same order with two switched levels. For a suitable reduced rational spacing p/q, the required denominator has order max(1/w, √(1+λw)). This requirement concerns spacing precision. A large denominator by itself does not guarantee the bound.

- [Open-loop converse](../supplement/constant-input-open-loop.md)
- [Held bias](../one-static-bias.md) and [independent draws](../iid-comparison.md)
- [Control and calibration](../finite-rail-control/)
- [Input and threshold tests](../insertion-paper/)
- [Independent numerical checks](../verification/)
