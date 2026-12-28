# SR-AI Pro v2: Special-Relativity Physical AI Package (`c = 1`)

A physics-constrained computation kernel built on the Lean 4 formalization
(`SpecialRelativity.lean`, `namespace SR`, 23 theorems) as its mathematical
kernel: **a Python AI implementation, an interactive browser app, automated
tests, and the Lean 4 source**.

## Files

- `SpecialRelativity.lean` — Lean 4 + Mathlib formalization (23 theorems, no `sorry`)
- `sr_ai.py` — dependency-free Python 3 physical AI
  - `RelativisticCausalAttention`: past-light-cone mask with proper-time weighting (Lorentz-invariant)
  - `causal_chain_plan`: value-bearing causal chain search (spacelike events are never chosen)
  - Thomas-Wigner rotation, invariant mass, Doppler shift, 3D Lorentz matrices
  - `rapidity_chain`: long velocity composition keeping rapidity phi (v rounds to 1.0 in double precision)
  - `hmc_sample`: relativistic HMC with Metropolis correction, compared against Newtonian HMC
  - `verify_theorems()`: randomized numerical audit of the theorems
- `test_sr_ai.py` — automated `unittest` verification tests
- `sr_ai.html` — interactive physical-AI web app (opens directly in a browser; loads Tailwind/Lucide from CDN)

## Running

```bash
python3 sr_ai.py
python3 -m unittest test_sr_ai.py -v
```

## Notes

- The longest-proper-time route is always the straight line (twin paradox);
  the value-bearing causal chain is the useful planner.
- `RelativisticHMC` (optimizer) is damped dynamics, not sampling;
  `hmc_sample` is the Metropolis-corrected sampler. On the 1D example
  exp(-x^4/4), acceptance at step 1.2 was about 57% (relativistic) vs 41%
  (Newtonian); this single example does not establish general superiority.
- Causal attention weights older (larger proper time) events more heavily,
  by design.

## Scope

A physics-constrained computation kernel: causal structure and speed limits
cannot break. It is not a trained model; learning and real-data validation
are outside its scope. The Python/HTML implementation is not extracted from
Lean; correspondence is checked numerically.

## License

Apache-2.0.
