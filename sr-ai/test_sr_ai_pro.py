import math
import random
import unittest

import sr_ai_pro as s


class Tests(unittest.TestCase):
    def test_momentum_moments(self):
        # 数値積分した E[|p|] と比較する
        for m in (0.0, 1.0, 5.0, 25.0, 200.0):
            h = (60 + 12 * math.sqrt(m)) / 100000
            grid = [(i + 0.5) * h for i in range(100000)]
            w = [math.exp(-(math.hypot(p, m) - m)) for p in grid]
            exact = sum(p * x for p, x in zip(grid, w)) / sum(w)
            rng = random.Random(1)
            got = sum(abs(s.sample_relativistic_momentum(m, rng)) for _ in range(40000)) / 40000
            self.assertAlmostEqual(got / exact, 1.0, delta=0.03, msg=str(m))

    def test_hmc_nd_gaussian(self):
        for dim in (1, 3, 8):
            r = s.hmc_sample_nd(lambda x: sum((v - 1) ** 2 for v in x) / 2,
                                lambda x: [v - 1 for v in x], [0.0] * dim)
            for d in range(dim):
                self.assertAlmostEqual(r.mean[d], 1.0, delta=0.1)
                self.assertAlmostEqual(r.var[d], 1.0, delta=0.15)
                self.assertLess(r.rhat[d], 1.02)
                self.assertGreater(r.ess[d], 200)

    def test_wigner_small_and_large(self):
        _, a, _ = s.thomas_wigner((1e-5, 0, 0), (0, 1e-5, 0))
        self.assertAlmostEqual(a / 5e-11, 1.0, delta=1e-3)
        _, a, _ = s.thomas_wigner((0.6, 0, 0), (0, 0.6, 0))
        self.assertAlmostEqual(math.degrees(a), 12.680, places=3)

    def test_plan(self):
        r = s.run_plan({"query": [3, 0, 0, 0], "events": [
            {"id": "A", "coord": [0, 0, 0, 0], "value": 1},
            {"id": "far", "coord": [2, 9, 0, 0], "value": 100}]})
        self.assertEqual(r["value_chain"], {"path": ["A", "Q"], "score": 1.0})

    def test_invalid_inputs_raise(self):
        q = s.SpacetimeEvent("Q", "x", (0, 0, 0, 0))
        for f in [
            lambda: s.gamma(float("nan")),
            lambda: s.gamma(1.0),
            lambda: s.vadd(1.0, -1.0),
            lambda: s.lorentz_matrix(float("nan"), 0, 0),
            lambda: s.twin_paradox_plan_3d((1, 0, 0, 0), [q]),
            lambda: s.verify_theorems(0),
            lambda: s.verify_extensions(0),
            lambda: s.RelativisticHMC(mass=0),
        ]:
            with self.assertRaises(ValueError):
                f()

    def test_cli_errors(self):
        self.assertEqual(s.main(["vadd", "1.5"]), 2)
        self.assertEqual(s.main(["verify", "--trials", "0"]), 2)


if __name__ == "__main__":
    unittest.main()
