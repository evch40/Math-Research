# Case and result schema

Run `python -B wafer_commitment.py CASE.json` on a local regular UTF-8 JSON file, or `python -B wafer_commitment.py - < CASE.json` to read stdin. Python standard library only; no solver, network access or optional dependencies. The complete input must be at most 4 MiB.

## Input v1

The root object has exactly these required fields:

- `schema_version`: the integer `1`.
- `required`: nonempty array of required die coordinates. Every required die must be touched by a rigid footprint in the locked first pass and by the proposed second pass.
- `optional`: array of other physically contactable coordinates, or `[]`. These sites are **not** in the cap or full-cover obligation. Their exposure is reported separately.
- `footprint`: nonempty array of fixed relative contact offsets; at most 256. Either sign is allowed; `[0,0]` need not be one of the contacts. No rotation, varying face, disabled/lifted pin, per-site cap, or trajectory enters the model.
- `first`: anchors of the locked first pass. The plan must be geometrically legal and cover all required sites. It is never modified by this checker.
- `cap`: maximum **cumulative** integer number of mechanical contacts to each required die across both passes.
- `next_budget`: maximum number of distinct anchors in a second pass. The first plan has no budget constraint beyond validity.

Two root fields are optional:

- `second`: anchors of a submitted candidate second plan (may be `[]`). Omitting it does not ask the checker to search. A syntactically valid but unsuccessful candidate is not in itself evidence of infeasibility.
- `markers`: object with nonempty disjoint `lower` and `upper` coordinate arrays, both subsets of `required`. The checker independently verifies that **every legal translated footprint**, including footprints not used in either plan, touches at most as many lower markers as upper markers. A false inequality makes the **input INVALID**, even if the separate candidate passes. A valid inequality is not an obstruction unless the number of lower markers is strictly greater than the total remaining upper-marker capacity.

Coordinates are literal two-element signed integer arrays `[row,col]`. Die and footprint coordinates must be within ±1,000,000 per coordinate, and anchors within ±2,000,000. Integers for cap and budget are 0 through 1,000,000 inclusive. The chart has at most 20,000 required plus optional sites total; each plan has at most 20,000 unique anchors. Booleans, floating values (even `1.0`), duplicate JSON keys, repeated coordinates in a set or plan, nonfinite numbers, unrecognized fields and implicit defaults are rejected. Required and optional coordinates must be disjoint. These bounds keep the direct enumeration bounded; they are not equipment limits.

For an anchor `[r,c]`, every offset `[dr,dc]` makes one contact at `[r+dr,c+dc]`; **all** contacts must be listed in the chart. No contactable sites are inferred between coordinates. Any ordinary card offset can serve as the enumeration pivot, so legal anchors need not themselves be marked contact sites.

## Output and exit status

- **0 FEASIBLE**: the supplied second plan is legal, covers every required die, and passes the cumulative required cap and second budget. `verified_cumulative_required_peak` and `verified_cumulative_optional_peak` are populated; the latter is zero if no optional sites exist.
- **1 INFEASIBLE**: the locked first exposure already exceeds the cap, some required site has no cap-safe next anchor, an exact necessary budget bound fails, or a valid marker has a strict obstruction. Applicable reasons are named in `infeasibility`.
- **2 INVALID**: malformed/out-of-scope input, invalid first plan, invalid supplied marker geometry or an unreadable file. A diagnostic goes to stderr, with no regular JSON.
- **3 UNKNOWN**: no accepted candidate and no checked obstruction. UNKNOWN is neither a feasibility claim nor a failed full search.

On any valid case the result includes chart and anchor counts, first touchdown count, `first_required_peak`, `first_optional_peak`, `budget_screen`, `infeasibility`, `candidate_second` and `marker_check`. A cap-safe useful anchor contacts at least one required die and no already-saturated required die. In the budget screen, the sum of the largest `next_budget` required-contact counts of these distinct anchors upper-bounds the number of required contacts any candidate can make. If that upper bound is smaller than the number of required sites, no full cover is possible. Even a large upper bound is not sufficient to prove feasibility: useful anchors can repeat the same required die. The displayed simple lower bound on touches is null if no cap-safe useful anchors exist.

Optional diagnostics do not constitute extra claims:
- `candidate_second` is null if no plan was supplied. An illegal candidate reports the first deterministic `illegal_contact` without partial contact/count results. Legal full candidates report `diagnostic_cumulative_required_peak` and `diagnostic_cumulative_optional_peak`, even if the candidate fails the budget or cap. Verified top-level peaks remain null unless the complete candidate passes. For example, if a rejected proposal would peak at 4, the top-level answer can remain UNKNOWN under cap 3.
- `marker_check` is null if no marker was supplied. Otherwise `geometry_verified` is true, and `strict_obstruction` reports the checked comparison between `required_lower_contacts_next` and `available_upper_contacts_next`. A nonbinding marker does not rule out a plan. If the locked first pass is already over cap, reported remaining capacity clamps negative residuals to zero; the existing violation is independently conclusive.

The output is about two declared plans on the same coordinate frame and fixed mechanical geometry. It is not elapsed tester time, real damage, wafer yield, an optimal second plan, or qualification of a different chart, card or landing process.
