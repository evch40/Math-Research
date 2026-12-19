# Receiver workbench input and report, schema v1

Run from the workbench directory, using Python 3.10 or newer and no third-party Python packages:

```sh
python -B receiver_sizing_cli.py case.json
python -B receiver_sizing_cli.py - < case.json
```

The second form reads UTF-8 JSON from standard input. The program performs no network activity and does not read PCAPs. It requires the adjacent parent `paired_grouped_serializer_oracle.py` from the research release. The CLI verifies the released source digest, normalizing CRLF line endings, and refuses to calculate if the parent is missing or changed.

## Author a case

```json
{
  "schema_version": 1,
  "memory_bytes": [8, 10],
  "service_work_bytes": [10, 10],
  "feed_a": [
    {"first": 0, "stop": 1, "arrival_ns": 0},
    {"first": 1, "stop": 2, "arrival_ns": 15}
  ],
  "feed_b": [
    {"first": 0, "stop": 2, "arrival_ns": 20}
  ],
  "serializer_mbit_s": "8000",
  "ram_budget_bytes": 18,
  "completion_deadline_ns": [30, null]
}
```

- `schema_version` must be the JSON integer 1. Fields shown are required except the two null-capable limits.
- `memory_bytes` is charged resident storage per logical record. `service_work_bytes` is the service work per record, in bytes at the fixed serializer rate. Both arrays have the same positive length. Their entries are positive integers and may differ; metadata storage need not consume serializer work.
- Each feed's list is a complete partition of logical indices [0, N) into physical datagrams, in index order. A datagram covers its half-open range [`first`, `stop`); both endpoints are integers. Its `arrival_ns` is the complete-record admission time for all its records, a signed integer nanosecond timestamp. Arrival times need not be ordered, and ties are valid. Both feeds must initially contain every record exactly once but may group records differently.
- `serializer_mbit_s` is a positive ASCII string such as `"1000"`, `"0.125"`, or `"46080/67"`. It is interpreted exactly: decimal Mbit/s divided by 8,000 equals bytes/ns. No exponent, sign, spaces, zero denominator, or nonfinite value is accepted. The string is at most 64 characters and must use ordinary canonical integer parts (no leading zero except zero itself).
- `ram_budget_bytes` may be omitted, `null`, or a nonnegative integer. `completion_deadline_ns` may be omitted, `null`, or a length-N array of signed integer deadlines and `null` entries. Each non-null deadline is an **absolute completion time on the same assumed receiver clock as both arrival lists**. Equality satisfies a deadline. All-null is equivalent to omission.
- The input cap is 16 MiB and the record count cap is 100,000. Other input integers fit in signed 64-bit bounds. Unknown fields, duplicate keys, invalid numeric types (including booleans), missing records, and cross-clock offset/jitter fields are rejected. The program **assumes**, rather than validates, a common clock and complete observation of the supplied input set.

Omissions may affect any subset of datagrams on one feed, leaving the other intact; a worst memory peak is witnessed by at most one omitted datagram. Storage charges each admitted first copy until full in-order service completion, with a completion's charge released before same-time admission is accounted. This is a synthetic fixed-model workbench, not live monitoring, retry policy, a shared memory prediction, or qualification of hardware.

## Read the JSON report and exit status

- `peak_resident_bytes` gives the nominal peak, the two single-feed comparators, the exact worst one-feed omission peak, and the uniform-skew **upper bound**. The upper bound delays all nominal completions by the maximum copy skew without delaying nominal admissions. It can be loose. Whole-feed tests by themselves are not worst-case bounds.
- `worst_peak_witness` names the omitted synthetic datagram (or null if nominal suffices) and reports an independently replayed peak. `constraints` checks RAM and the supplied deadlines exactly, including the tightest declared deadline when any are set.
- `minimum_serializer` is null for a calculation without constraints. Otherwise it reports an exact finite minimum, `zero_infimum` (any positive rate suffices), or `no_finite_rate`, and the active constraint/witness when applicable. The numerator/denominator strings can be reused in `serializer_mbit_s`. Times or rates that need exact fractions are strings, not rounded JSON numbers.
- Exit 0 means `calculated` (no limits supplied) or `pass`. Exit 1 means `fail` under the modeled constraints at the requested rate; the JSON distinguishes rate shortfall from no finite rate. Exit 2 means the case or parent solver did not validate; there is no normal JSON report.

The example above has an 18-byte worst peak, an exact minimum of 8,000 Mbit/s, and passes at equality.
