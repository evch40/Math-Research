# Input offsets and comparator thresholds

A held input offset accumulates with the signal. A threshold displacement acts at the decision stage. The available input swing, the total threshold span and the maximum change per step therefore lead to different limits. A bound on step size alone does not impose a bound on total span.

The simulations include adverse cases and use synthetic inputs. Extract [verification.zip](verification.zip) and run the core checks with Python after installing requirements.txt. The full suite also runs independent-draw, static-code and impairment tests.

~~~sh
python3 -m pip install -r requirements.txt
python3 code/replay.py --suite core --out ../core-results
python3 code/replay.py --suite full --out ../full-results
~~~

The data directory contains the reference outputs. The proofs directory contains the bounds used for comparison.
