#!/usr/bin/env python3
"""Unit tests for SR-AI (Special Relativity Physics AI)."""

import math
import unittest

import sr_ai


class TestSpecialRelativityAI(unittest.TestCase):
    def test_lorentz_invariance_of_causal_attention(self):
        query = (3.2, 0.2)
        events = [
            sr_ai.SpacetimeEvent("E0", "初期公理", -2.5, 0.0),
            sr_ai.SpacetimeEvent("E1", "観測データA", -1.1, -0.9),
            sr_ai.SpacetimeEvent("E5", "空間的ノイズ", 2.5, 3.1),
        ]
        attn_engine = sr_ai.RelativisticCausalAttention()
        base = {r.event.event_id: r.weight for r in attn_engine.attend(query, events, observer_v=0.0)}
        boosted = {r.event.event_id: r.weight for r in attn_engine.attend(query, events, observer_v=0.82)}
        for eid in base:
            self.assertAlmostEqual(base[eid], boosted[eid], places=10)
        self.assertEqual(base["E5"], 0.0)

    def test_twin_paradox_planner(self):
        query = (3.5, 0.0)
        events = [
            sr_ai.SpacetimeEvent("A", "出発", -2.5, 0.0),
            sr_ai.SpacetimeEvent("B", "遠回り", 0.5, 2.4),
            sr_ai.SpacetimeEvent("C", "直進寄り", 0.5, 0.1),
        ]
        path, opt_tau, direct_tau = sr_ai.TwinParadoxPlanner().plan_optimal_path(query, events)
        self.assertGreaterEqual(len(path), 2)
        self.assertLessEqual(opt_tau, direct_tau + 1e-9)

    def test_velocity_addition_layer_subluminal(self):
        layer = sr_ai.VelocityAdditionLayer()
        states = layer.forward(0.3, [0.5] * 30)
        self.assertTrue(all(abs(v) < 1.0 for v in states))

    def test_relativistic_hmc_speed_limit_and_stability(self):
        steep_u = lambda x: 0.08 * x**4 - 0.5 * x**2 + 0.15 * x
        steep_du = lambda x: 0.32 * x**3 - x + 0.15
        hist = sr_ai.RelativisticHMC(mass=1.0, dt=0.22, damping=0.18).optimize(steep_u, steep_du, x0=-3.4, steps=60)
        self.assertTrue(all(abs(s.v) < 1.0 for s in hist))
        self.assertLess(hist[-1].loss, hist[0].loss)

    def test_all_lean_theorems_numerically(self):
        results = sr_ai.verify_theorems(trials=1000, seed=123)
        for name, err, passed in results:
            self.assertTrue(passed, f"SR.{name} failed with max_err={err}")


if __name__ == "__main__":
    unittest.main()
