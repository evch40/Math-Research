# Receiver Sizing Workbench

Size a dedicated memory pool for a receiver that accepts the first available copy from two feeds and processes records in order. The workbench answers two design questions: **Does this memory budget hold at the specified service rate? What is the minimum rate that meets the budget and optional completion deadlines?**

[Research paper](https://github.com/evch40/Math-Research/blob/ef6d7b01c00b6f5984d1a0fdae6006e3f286947c/receiver-sizing/Receiver.pdf) · [Published historical aggregates](https://github.com/evch40/Math-Research/blob/ef6d7b01c00b6f5984d1a0fdae6006e3f286947c/receiver-sizing/recorded_utp.json)

[Input and output specification](SCHEMA.md)

## Run the generated examples

From `receiver-sizing/workbench/`, using Python 3.12:

```sh
python -B receiver_sizing_cli.py examples/lagged_batches.json
python -B receiver_sizing_cli.py examples/packetization_control.json
python -B examples/synthetic_examples_replay.py
```

No capture, account, or live network is needed. The last command independently checks the generated cases by replaying the intact trace and every single-datagram omission; it does not import the sizing solver.

### Lagged batches: a memory-sizing decision

The first example generates 132 records, with pairs on one feed and triples on the other. At **1,000 Mbit/s** and a **48,000 B** budget:

- **Whole-feed check (P): 2,400 B.** This is the largest peak among the intact, A-only, and B-only replays. It does not cover partial omissions.
- **Exact peak: 46,400 B.** The modeled budget passes. The maximizing case is independently replayed. Arbitrary subsets of datagrams can be missing from one feed, but one missing physical datagram suffices to witness the worst peak under this model.
- **Uniform-skew upper bound (U): 46,400 B.** U happens to equal the exact value here. An upper bound below or equal to budget qualifies it; one above budget is inconclusive, not a failure.

For the same budget the minimum modeled service rate is **46,080/67 Mbit/s** (about **687.76 Mbit/s**). Set `serializer_mbit_s` to the string `"46080/67"` to verify the binding rate without decimal rounding. Charging **32 extra resident bytes per record** raises the exact peak to **48,256 B**, turning the original pass into a fail at 1,000 Mbit/s without changing service work. To try this, increase each `memory_bytes` entry from 800 to 832 and leave `service_work_bytes` at 800.

### Packetization control: what can actually be missing?

At 1,000 Mbit/s, the three-record control requires **2,000 B** under physical-datagram omissions, equal to its **2,000 B** whole-feed check (P). A model that lets the first record’s copy disappear on one feed while keeping its same-datagram neighbor would require **3,000 B** in this example. That is not an admissible physical omission. The safe uniform-skew bound is also 3,000 B here and therefore cannot certify the 2,000 B budget; the exact grouped calculation can.

To validate input rejection, exact rate boundaries, solver pinning, and witnesses, run `python -B test_receiver_workbench_blackbox.py`.

## Units and limits

Arrivals and deadlines are integer **ns**; rates are decimal **Mbit/s**. Resident bytes are charged until that record completes. Service-work bytes determine processing time. Simultaneous arrivals and completions are treated atomically. Neither charge automatically accounts for NIC rings, whole receive pages, physical memory rounding, or shared pools.

These are offline qualification results for declared inputs, not observed outages or forecasts. The model does not cover loss on both feeds, retransmission, recovery, or skipping missing records. Before using the model for hardware, use the [hardware fit checklist](HARDWARE-FIT.md) to verify the timestamp reference plane, clock, physical loss units, and memory charge and release rules.

ChatGPT 6.2 Astra was used in the development of this work.
