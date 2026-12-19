# Ordered dual-feed receiver sizing

[Read the paper](Receiver.pdf) · [LaTeX source](Receiver.tex) · [Reproduce the capture aggregates](REPLAY.md)

A high-reliability receiver can pass whole-feed failover yet run out of memory when only part of one feed is missing. For a fixed paired recording, a finite-rate in-order service stage, fixed per-record storage, and no recovery or skipping, we prove that a worst case over arbitrary omissions on one feed is witnessed by omitting **at most one physical datagram**. That is a property of the model, not an assumption that outages last one datagram. The paper gives exact peak-memory and minimum-rate algorithms, including when the two feeds group records into different datagrams.

[Run the offline Receiver Sizing Workbench](workbench/) to try the design decision on generated inputs, check memory and service constraints, and replay an attaining witness without a capture file.

## What changes a design decision?

At 1 Gbit/s of modeled logical-message processing and a 64 KiB dedicated payload budget per lane, the ten-minute six-lane historical sample gives:

- **Lane 4 fails:** exact peak **69,127 B**; the largest of the nominal and whole-feed-only replays is **10,920 B**.
- **Lane 6 fits on this input:** exact peak **53,547 B**; a safe uniform maximum-skew envelope is **118,895 B** and therefore cannot certify the same budget.
- **Accounting can reverse the pass.** Charging an illustrative extra 16 storage bytes per resident record raises the lane-6 peak to **66,683 B**, with service work unchanged.

Both omissions are hypothetical offline counterfactuals, not observed production incidents. Dedicated lane peaks are not a shared-pool prediction. The study sizes the logical pool held until record completion, not NIC ring space, receive-page memory or aggregate FPGA BRAM. No live network use, traffic manipulation, or packet data distribution.

## Test the math without downloading any capture

From this directory using Python 3.12:

```sh
python -B -m unittest -v test_paired_grouped_serializer_oracle
```

The standard-library reference implements finite-rate peak sizing, exact rational rate inversion, and replayable witnesses on generic paired inputs. Tests compare with direct exhaustive finite examples, including differing physical group boundaries, ties, and infeasible constraints.

The optional [historical replay](REPLAY.md) uses NumPy and zstandard. It takes two lawfully held **local files** and prints only aggregate engineering values, input hashes and boundary counts. No inputs or per-record outputs are included here. See [UTP aggregates](recorded_utp.json) and the separate [B3 file-clock control](b3_release_scope.md). The B3 clock relation was not verified and is not evidence about any deployed receiver.

Before using the result for a hardware decision, verify common capture timing, complete offered records and loss units, fixed service, and the actual release and memory charge, including all overhead. The model is for qualification against a declared input set, not prediction of future traffic, fault location, or recovery behavior.

ChatGPT 6.2 Astra was used in the development of this research.
