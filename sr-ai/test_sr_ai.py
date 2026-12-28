import unittest

import sr_ai


class TestSRAIPro(unittest.TestCase):
    def test_interval_invariant_3d(self):
        e = (3.4, 0.2, 0.1, 0.0)
        self.assertAlmostEqual(
            sr_ai.interval_3d(sr_ai.boost_3d(0.75, e)),
            sr_ai.interval_3d(e),
            places=12,
        )

    def test_causal_attention_lorentz_invariant(self):
        query = (3.4, 0.2, 0.1, 0.0)
        events = [
            sr_ai.SpacetimeEvent("E0", "a", (-2.2, 0.0, 0.0, 0.0)),
            sr_ai.SpacetimeEvent("E1", "b", (-0.8, -0.7, 0.2, 0.1)),
            sr_ai.SpacetimeEvent("E2", "c", (0.5, 0.4, -0.3, 0.2)),
            sr_ai.SpacetimeEvent("E3", "noise", (2.6, 3.2, 0.5, 0.0)),
        ]
        att = sr_ai.RelativisticCausalAttention()
        a0 = {r[0].event_id: r[2] for r in att.attend(query, events, 0.0)}
        ab = {r[0].event_id: r[2] for r in att.attend(query, events, 0.75)}
        for k in a0:
            self.assertAlmostEqual(a0[k], ab[k], places=12)
        self.assertEqual(a0["E3"], 0.0)

    def test_twin_plan_not_above_direct(self):
        query = (3.4, 0.2, 0.1, 0.0)
        events = [
            sr_ai.SpacetimeEvent("E0", "a", (-2.2, 0.0, 0.0, 0.0)),
            sr_ai.SpacetimeEvent("E1", "b", (-0.8, -0.7, 0.2, 0.1)),
        ]
        path, opt_t, dir_t = sr_ai.twin_paradox_plan_3d(query, events)
        self.assertEqual(path[-1], "Q")
        self.assertLessEqual(opt_t, dir_t + 1e-9)

    def test_vadd_chain_subluminal(self):
        v = sr_ai.vadd_chain(0.2, [0.1] * 100)
        self.assertLess(v, 1.0)
        self.assertGreater(v, 0.999999)

    def test_hmc_subluminal(self):
        x, u, max_v = sr_ai.RelativisticHMC().optimize(
            lambda x: 0.08 * x**4 - 0.5 * x**2 + 0.15 * x,
            lambda x: 0.32 * x**3 - x + 0.15,
            x0=-3.4,
            steps=80,
        )
        self.assertLess(max_v, 1.0)

    def test_verify_theorems(self):
        res = sr_ai.verify_theorems(trials=2000)
        self.assertEqual(len(res), 14)
        self.assertTrue(all(p for _, _, p in res))


if __name__ == "__main__":
    unittest.main()
