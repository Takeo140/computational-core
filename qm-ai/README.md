# QM-AI Pro v2: Minimal Quantum Physical AI Package (`hbar = 1`)

A quantum physical-AI package based on the Lean 4 formalization
(`QuantumMechanics.lean`, `namespace QM`, 20 theorems), focused on
**unitary state transitions, Born-rule outputs, and uncertainty checks**.

## Files

- `QuantumMechanics.lean` — Lean 4 + Mathlib formalization (20 theorems, no `sorry`)
- `qm_ai.py` — dependency-free Python 3 quantum physical AI
  - Exact unitary evolution by diagonalization (no renormalization; norm drift measured honestly)
  - `born_probs()`: Born-rule measurement probabilities (`sum p = 1`)
  - Parameter-shift Born machine (1-qubit and multi-qubit)
  - VQE for the transverse-field Ising model, CHSH / entanglement, decoherence
  - `verify_theorems()`: randomized numerical audit of the theorems
- `test_qm_ai.py` — automated `unittest` verification tests
- `qm_ai.html` — interactive quantum-AI web app (CHSH, decoherence, VQE panels; loads Tailwind from CDN)

## Running

```bash
python3 qm_ai.py
python3 -m unittest test_qm_ai.py -v
```

## Notes

- The previous `evolve_unitary_general` renormalized every step, which made
  the norm-error benchmark trivially near zero. v2 uses exact diagonalization
  and measures drift without renormalization (3.77e-14 over 1,000 steps).
- The numerical audit is randomized checking, not proof. Open-system, VQE,
  and learning parts are outside the Lean formalization.

## Scope

A probability kernel whose outputs cannot break: norm preservation, Born-rule
outputs, and uncertainty checks, on classical hardware. It is not a claim of
large-scale quantum advantage or robot-control physical AI.

## License

Apache-2.0.
