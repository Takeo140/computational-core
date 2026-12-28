# Computational Core

[![License](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE)

[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.18979507-blue)](https://doi.org/10.5281/zenodo.18979507)

A foundational computational core formalized in **Lean 4** — **255 files, 1,084 theorems** — covering computation, algorithms, and number theory built from first principles, with companion execution kernels in C++, Rust, and Python.

The corpus includes the author's **Meta-Axioms (F-Theory)** framework and a treatment of **Collatz convergence within an independent axiom system** (the "convergence system", 収束系): convergence is taken as a founding principle of that system and proved within it. This is a formalization inside an independent axiom system, distinct from a proof of the Collatz conjecture in the standard sense.

---

## Overview

The files formalize computational, physical, and socio-economic systems as small, self-contained Lean 4 developments, each stating its definitions and proving its theorems explicitly. Companion kernels (C++ / Rust / Python) implement selected constructions for execution.

### The Four Meta-Axioms

Part of the corpus formalizes the author's four Meta-Axioms:

1. **Extremum Principle**

   $$F[x] = \text{Extremum}_{x \in X} L(x)$$

2. **Topological Space**

   $$x \in X \quad \text{(Definition of boundary conditions)}$$

3. **Logical Consistency**

   $$C[F] = 0 \quad \text{(Elimination of self-contradiction)}$$

4. **Hierarchical Structure**

   $$F_{\text{macro}} = \sum w_i F_{\text{micro}}(i)$$

---

## Contents

Selected entry points; the repository root holds the full set of 255 files.

- **Mathematical foundations**
  - `Collatz.lean` / `Collatz.py` — Collatz convergence within the independent axiom system.
  - `MetaAxiom.lean`, `F-MetaAxioms64.lean` — formalizations of the four Meta-Axioms.
  - `Core.lean`, `ComputeKernel.lean`, `StateMachineKernel.lean` — computational kernels and state machines.
- **High-performance computing (Complex Bit Theory)**
  - `CB64.cpp` / `CB64.lean` — 64-bit Complex Bit core.
  - `ComplexBitGPU.lean`, `FastComplexBitGPU.lean` — GPU-oriented computing architectures.
- **Autonomous systems & AI guardrails (F-BSCM)**
  - `F-BSCM.lean` / `F-BSCM.rs` — Bounded Smooth Stabilization & Computation Model.
  - `AGI-Core.lean`, `AGI-Defense.lean` — AI frameworks with containment and defense constructions.
- **Socio-economic & physical modeling**
  - `Economics.lean`, `BitEconomics.lean` — macro/microeconomic models.
  - `Nuclear.lean`, `Plutonium2.lean`, `Iron.lean` — stabilization models for physical and chemical processes.

---

## Getting Started

### Prerequisites

- **Lean 4** via `elan` (see `lean-toolchain` for the pinned version)
- **Rust** (stable toolchain, for the `.rs` modules)
- **Python 3** (for the verification scripts)

### Clone and verify

```bash
git clone https://github.com/Takeo140/computational-core.git
cd computational-core
python verify_42.py
```

Individual Lean files can be checked directly with the Lean toolchain, for example:

```bash
lean Collatz.lean
```

---

## Quick Demo (author's reported result)

`UHA_demo.cpp` simulates an evolutionary population game of 1,024 players over 1,000,000 steps, comparing a traditional floating-point simulation against the UHA discrete algebra. Reported on a mobile ARM64 platform:

```text
=========================================================

  Evolutionary Population Game Engine (1,024 Players)

=========================================================

[1] Running Traditional Quantum Population (1,024 Players)...

  -> Quantum Elapsed Time: 7.16771 [s]

  -> Final Quantum Norm  : 1 (Rounding error accumulated / Information loss)

[2] Running UHA Population (1,024 Players)...

  -> UHA Elapsed Time    : 0.114384 [s]

  -> Final UHA Active Norm: 512 (100% stable / Exact Evolutionary Stable Strategy)

=========================================================

  UHA Population Speedup Factor: 62.6634x Faster!

=========================================================
```

---

## Citation

Takeo Yamamoto, *Computational Core*, Zenodo. DOI: [10.5281/zenodo.18979507](https://doi.org/10.5281/zenodo.18979507)

## License

Apache License 2.0. See [LICENSE](LICENSE).


## Maintenance Status & Disclaimer

This repository is published **as-is for archival and reference purposes only**. It is not actively maintained and will not receive future updates.

- **Issues & Pull Requests:** Not accepted. Bug reports, feature requests, and PRs will not be reviewed or merged.
- **Provenance & Verification:** Code and documentation in this repository include AI-generated content. Real-world physical behavior and safety constraints have not been verified.
- **Liability:** Provided "AS IS" without warranty of any kind. Use, modify, and redistribute at your own risk. You are free to fork this repository and continue development independently.
- **License:** Apache License 2.0
