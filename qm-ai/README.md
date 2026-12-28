# QM-AI Pro: Minimal Quantum Physical AI Package (`ℏ = 1`)

A complete quantum physical-AI package based on the Lean 4 formalization (`QuantumMechanics.lean`, `namespace QM`), focused on **unitary state transitions, Born-rule outputs, and Robertson uncertainty checks**.

## Files

- `QuantumMechanics.lean` — Lean 4 + Mathlib formalization of quantum mechanics (source)
- `qm_ai.py` — dependency-free Python 3 quantum physical AI
  - `evolve_qubit()`: exact unitary time evolution under `H = hx σx + hy σy + hz σz` (norm-preserving)
  - `born_probs()`: Born-rule measurement probabilities in an orthonormal basis (`Σp = 1`)
  - `robertson_check()`: verification of the Robertson uncertainty relation `½|⟨[A,B]⟩| ≤ ΔA·ΔB`
  - `train_born_parameter_shift()`: parameter-shift Born-machine learning toward a target probability
  - `evolve_unitary_general()`: unitary evolution for general Hermitian systems (e.g. 3-state)
- `test_qm_ai.py` — automated `unittest` verification tests
- `qm_ai.html` — interactive quantum-AI web app that opens directly in a browser (Bloch sphere, 100-shot sampling, automatic learning, uncertainty bars)

## Running

```bash
# Python quantum-AI demo (target probability p(0) is configurable)
python3 qm_ai.py --p0 0.85

# Automated tests
python3 -m unittest test_qm_ai.py -v
```

`qm_ai.html` works by opening it in any modern browser (with an internet connection it loads Tailwind CSS from a CDN).

## Scope

A minimal one-qubit kernel whose probabilities cannot break: norm preservation, Born-rule outputs, and uncertainty checks. It is not a claim of large-scale quantum advantage.

## License

Apache-2.0.
