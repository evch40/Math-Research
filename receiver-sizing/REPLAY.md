# Offline receiver sizing bridge (research reproduction)

Use two lawfully obtained local copies of the provider's historical A/B files. The program performs no network activity, writes no files, and prints only aggregate counts, byte capacities and whole-file provenance. All relative per-lane arrays exist only in memory and are discarded on exit. No archives, individual timestamps, sequence identifiers, payloads, market fields, path endpoints, or maximizing witness are exported. The examples use archived inputs, not live connections. Raw inputs are not bundled or authorized for redistribution by this documentation.

## Run

Stage `receiver_sizing_replay.py` and the independent `array_check.py` in the same directory. Requires Python, NumPy, and zstandard; verified in Python 3.12.16, NumPy 2.3.5, and zstandard 0.25.0. `array_check.py` is the independent checker defining `run(x,rate,w=None,work=None,trace_replay=True)`.

```shell
python receiver_sizing_replay.py --self-test --descriptor-bytes 16
python receiver_sizing_replay.py A.pcap.zst B.pcap.zst --rates 100 250 1000 10000 --descriptor-bytes 16
```

The default rate list is 100, 250, 1000, and 10000 in decimal Mbit/s. The optional descriptor argument adds a **second** result at 1000 Mbit/s, with that number of extra **resident storage** bytes per message. It does not increase service work performed. Each normal row uses logical message bytes as both resident and serialized work, with no header, framing, FIFO implementation quantum, or wire overhead. The dedicated-lane sum adds individually sized queues; it is not a shared-memory result and does not assume maxima coincide. A single whole-route substitute is a comparator, not a relaxation that bounds a one-datagram case.

## Input, censoring, and comparisons

Birth and identity of a logical message are from the transport sequence and block count in the file. First epochs and address tuples are used only internally for lane demultiplexing. Candidate lane correspondence must be reciprocally unique by logical-message index, wire length, and SIP timestamp; the SIP timestamp is read only as a sender-side identity check, never used for arrival times or capacity. Each entire pair of files is read for sizing after the small lane-identification pass. Pairs must be sequence-contiguous.

For each lane, the sized sequence begins at the first shared A/B group start and ends at the last shared A/B group end. The same trimmed cohort is used for all comparisons. A capture-edge pair that would leave an A or B group partial is reported unsized, not repaired by shortening the group. Any unpaired IDs outside the common observed support are counted unsized; unmatched interior or contiguity errors stop the run. The reference full trace has 3,781,027 paired messages in six lanes, zero trimmed matched messages, and two unpaired edge-only messages not sized. The checker internally verifies the winning aggregate by a replay; the per-message witness is never emitted.

The maximizing hypothetical single-datagram omission is a certificate for the modeled omission family on this trace, not an estimate of actual outage incidence or exact link throughput. Neither fixed PTP timing nor this recorded sampling window independently establishes calibration uncertainty or robustness for other times. The CLI is not a networking tool and does not transmit packets. Primary protocol reference: https://utpplan.com/DOC/UtpBinaryOutputSpec.pdf.

## Reference historical archive provenance

Source listing: https://sample-pcaps-dl.databento.com/utp/20260921/ .
- A: `ny4-utp-utdf-a-20260921T133000.pcap.zst` (146,006,057 bytes), SHA-256 `b508a810a9358d48e4523766a346f5099239704a3bb4146330b49b853bc50da2`.
- B: `ny4-utp-utdf-b-20260921T133000.pcap.zst` (146,129,187 bytes), SHA-256 `86c5f62f6006224cc65278b04954539abfa1ad3f2c529fce59f54a5701001f80`.

The reader reports both whole-file hashes and sizes; compare them to the above pinned values before treating a run as the reference reproduction. Check provider and original data-issuer terms for your use. Our result only includes non-message-specific aggregate engineering values.
