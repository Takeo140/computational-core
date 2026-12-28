#!/usr/bin/env python3
"""Unit tests for QM-AI (Minimal Quantum Physics AI)."""

import math
import random
import unittest

import qm_ai


def random_qubit(rng: random.Random):
    return qm_ai.normalize([
        complex(rng.gauss(0, 1), rng.gauss(0, 1)),
        complex(rng.gauss(0, 1), rng.gauss(0, 1)),
    ])


class TestQuantumPhysicsAI(unittest.TestCase):
    def test_unitary_norm_conservation(self):
        rng = random.Random(42)
        psi = random_qubit(rng)
        for _ in range(200):
            hx, hy, hz = rng.uniform(-2, 2), rng.uniform(-2, 2), rng.uniform(-2, 2)
            psi = qm_ai.evolve_qubit(psi, hx, hy, hz, 0.15)
            self.assertAlmostEqual(qm_ai.norm(psi), 1.0, places=10)

    def test_born_rule_probabilities_sum_to_one(self):
        rng = random.Random(7)
        inv_sqrt2 = 1.0 / math.sqrt(2.0)
        bases = [
            [[1, 0], [0, 1]],
            [[inv_sqrt2, inv_sqrt2], [inv_sqrt2, -inv_sqrt2]],
            [[inv_sqrt2, 1j * inv_sqrt2], [inv_sqrt2, -1j * inv_sqrt2]],
        ]
        for _ in range(200):
            psi = random_qubit(rng)
            for basis in bases:
                probs = qm_ai.born_probs(basis, psi)
                self.assertTrue(all(p >= 0.0 for p in probs))
                self.assertAlmostEqual(sum(probs), 1.0, places=10)

    def test_expect_real_and_robertson_uncertainty(self):
        rng = random.Random(99)
        pairs = [
            (qm_ai.SIGMA_X, qm_ai.SIGMA_Y),
            (qm_ai.SIGMA_Y, qm_ai.SIGMA_Z),
            (qm_ai.SIGMA_Z, qm_ai.SIGMA_X),
        ]
        for _ in range(500):
            psi = random_qubit(rng)
            for op in (qm_ai.SIGMA_X, qm_ai.SIGMA_Y, qm_ai.SIGMA_Z):
                self.assertAlmostEqual(qm_ai.expect(op, psi).imag, 0.0, places=10)
            for A, B in pairs:
                lhs, rhs, ok = qm_ai.robertson_check(A, B, psi)
                self.assertTrue(ok, f"Robertson failed: {lhs} > {rhs}")

    def test_pauli_algebra(self):
        xx = qm_ai.mat_mul(qm_ai.SIGMA_X, qm_ai.SIGMA_X)
        for i in range(2):
            for j in range(2):
                self.assertAlmostEqual(abs(xx[i][j] - qm_ai.EYE_2[i][j]), 0.0, places=12)
        comm = qm_ai.commutator(qm_ai.SIGMA_X, qm_ai.SIGMA_Y)
        for i in range(2):
            for j in range(2):
                self.assertAlmostEqual(abs(comm[i][j] - 2j * qm_ai.SIGMA_Z[i][j]), 0.0, places=12)

    def test_born_classifier_training_converges(self):
        psi, _, losses = qm_ai.train_born_classifier((0.75, 0.25), steps=80, lr=0.25)
        probs = qm_ai.born_probs([[1, 0], [0, 1]], psi)
        self.assertAlmostEqual(probs[0], 0.75, places=4)
        self.assertAlmostEqual(probs[1], 0.25, places=4)
        self.assertLess(losses[-1], losses[0])


if __name__ == "__main__":
    unittest.main()
