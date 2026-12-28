# SR-AI Pro: Special-Relativity Physical AI Package (`c = 1`)

A complete package built on the Lean 4 formalization (`SpecialRelativity.lean`, `namespace SR`) as its mathematical kernel: **a Python AI implementation, an interactive browser app, automated tests, and the Lean 4 source**.

## Files

- `SpecialRelativity.lean` — Lean 4 + Mathlib formalization of special relativity (source)
- `sr_ai.py` — dependency-free Python 3 physical AI
  - `RelativisticCausalAttention`: past-light-cone mask with proper-time weighting (Lorentz-invariant attention)
  - `TwinParadoxPlanner`: longest-proper-time route search based on the reverse triangle inequality (`SR.twin_paradox`)
  - `vadd_chain()`: high-precision multi-step velocity addition in rapidity space (subluminal by construction)
  - 1+3D Lorentz boost, invariant interval, and proper time
  - `RelativisticHMC`: physics optimizer on the mass shell `E² - p² = m²`, with a classical momentum-SGD comparison
  - `verify_theorems()`: randomized numerical audit of all 14 theorems
- `test_sr_ai.py` — automated `unittest` verification tests
- `sr_ai.html` — interactive physical-AI web app that opens directly in a browser
  - Tab 1: causal spacetime AI (Minkowski diagram, AI inference console, boost playback)
  - Tab 2: velocity-addition layer (`SR.vadd` vs linear addition, `SR.boost_comp` check)
  - Tab 3: physics optimizer AI (Relativistic HMC vs classical momentum SGD, live comparison)
  - Tab 4: E-p mass shell and live Lean 4 theorem audit

## Running

```bash
# Python physical-AI demo (observer boost velocity v is configurable)
python3 sr_ai.py --v 0.75

# Automated tests
python3 -m unittest test_sr_ai.py -v
```

`sr_ai.html` works by opening it in any modern browser (with an internet connection it loads Tailwind CSS / Lucide Icons from a CDN).

## Scope

This is a physics-constrained computation kernel: causal structure and speed limits cannot break. It is not a trained model; learning and real-data validation are outside its scope.

## License

Apache-2.0.
