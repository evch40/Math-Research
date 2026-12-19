# Wafer Probe Commitment Workbench

Can a second full wafer test stay within the contact cap after the first probe plan has already been chosen? This offline checker replays a proposed second plan against the remaining per-die headroom. It can also verify certain certificates that rule out **every** second plan under the stated contract. It does not search for a second plan.

![Two synthetic first-pass commitments](continuation.svg)

## Try it locally

Use Python 3 and run these commands from this folder. The examples are small synthetic wafer maps, not the paper's published benchmark.

```sh
python -B wafer_commitment.py examples/compatible.json
python -B wafer_commitment.py examples/locked_infeasible.json
python -B wafer_commitment.py examples/rejected_candidate_unknown.json
```

The same seven dies must be covered in both examples, with a three-site footprint and at most three touchdowns in the second pass. Each first plan uses the minimum three touchdowns and ties at the minimum one-pass score of 9. Nevertheless:

- `compatible.json`: the proposed second pass keeps the peak at 3. The anchors start at columns 1, 4, and 5, and the cumulative contacts are `2, 3, 3, 2, 3, 3, 2`.
- `locked_infeasible.json`: the fixed first plan cannot be completed at cap 3, even with more second-pass touchdowns. The marker certificate requires at least three contacts across two particular dies, but together they have room for only two more.

The third example submits the first chart again as its proposed second pass. This candidate exceeds the cap, but the checker returns `UNKNOWN`: it has not proved that every second chart fails. The separate compatible example shows a valid alternative.

The second result rules out the **fixed first plan**, not every possible first plan. Rejecting a proposed second plan does not rule out a different second plan.

The result is `FEASIBLE` (exit 0) only with a valid completion, `INFEASIBLE` (1) only when the checker verifies an obstruction, or `UNKNOWN` (3) when neither has been established. Malformed or unsupported input is `INVALID` (2).

## Supply a case

The version-1 JSON uses integer `[row, column]` sites. `required` lists dies to be covered on both passes. `optional` lists other contactable sites; all unlisted sites are forbidden. `footprint` lists fixed card-relative offsets. `first` lists the committed touchdown anchors, each once, and must be a legal complete pass. `cap` bounds cumulative contacts at each required die, and `next_budget` bounds second-pass touchdowns. Supply `second` to check candidate anchors, or disjoint required-site sets in `markers.lower` and `markers.upper` to present a counting obstruction. Set `schema_version` to `1`; use `-` in place of a filename to read JSON from standard input.

A touchdown contacts the full fixed footprint. The cap counts modeled mechanical exposures at required dies, not visible marks or electrically enabled sites. There is no prober connection, route planning, throughput estimate, or yield prediction. See [when this chart contract applies](HARDWARE-FIT.md).

For precise schema limits and exact units, see [the schema](SCHEMA.md). To rerun the independent synthetic acceptance suite: `python -B test_wafer_workbench_blackbox.py wafer_commitment.py`.

## Research context

The [pinned research paper](https://github.com/evch40/Math-Research/blob/f0b0ba1c80214301c5f921c7762c3bfb8c6ce4b1/repeated-wafer-probing/Wafer.pdf) proves the stronger result on a separate published 31×31 map: with a fixed 2×8 card, 42 touchdowns per pass and cap 3 over two passes can be compatible, but an equally good standalone first plan can make cap 3 impossible. The [pinned research README](https://github.com/evch40/Math-Research/blob/f0b0ba1c80214301c5f921c7762c3bfb8c6ce4b1/repeated-wafer-probing/README.md) explains how to replay that proof without bundling the upstream map.
