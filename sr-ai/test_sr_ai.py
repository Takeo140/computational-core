"""python3 -m unittest test_physics_ai  （qm_ai.py と sr_ai.py を同じ場所に置く）"""
import math, random, unittest

try:
    import qm_ai as q
except ImportError:
    q = None
try:
    import sr_ai as s
except ImportError:
    s = None


@unittest.skipIf(q is None, "qm_ai.py なし")
class QMTest(unittest.TestCase):
    def test_eigh_reconstructs(self):
        rng = random.Random(3)
        for n in (2, 3, 6, 8):
            H = q._rand_herm(rng, n)
            vals, V = q.jacobi_eigh(H)
            R = q.mat_mul(q.mat_mul(V, [[vals[i] if i == j else 0 for j in range(n)] for i in range(n)]), q.dagger(V))
            self.assertLess(max(abs(R[i][j] - H[i][j]) for i in range(n) for j in range(n)), 1e-10)

    def test_exact_matches_qubit_closed_form(self):
        H = [[0.2, 0.8 - 0.4j], [0.8 + 0.4j, -0.2]]
        psi = q.normalize([1, 1j])
        a, b = q.evolve_exact(psi, H, 1.7), q.evolve_qubit(psi, 0.8, 0.4, 0.2, 1.7)
        self.assertLess(q.norm([x - y for x, y in zip(a, b)]), 1e-12)

    def test_vqe_above_ground(self):
        e, exact = q.vqe(2, 1, 150, 2)
        self.assertGreaterEqual(e, exact - 1e-10)
        self.assertLess(e - exact, 1e-3)

    def test_product_state_obeys_classical_chsh(self):
        self.assertLessEqual(abs(q.chsh_value(q.zero_state(2))), 2 + 1e-12)
        self.assertAlmostEqual(q.entanglement_entropy_2q(q.zero_state(2)), 0.0)

    def test_channels_preserve_trace(self):
        rho = q.apply_channel(q.apply_channel(q.density(q.normalize([1, 2j])), q.amplitude_damping(0.3)), q.dephasing(0.2))
        self.assertAlmostEqual((rho[0][0] + rho[1][1]).real, 1.0)

    def test_audit(self):
        self.assertTrue(all(ok for _, _, ok in q.verify_theorems(100)))


@unittest.skipIf(s is None, "sr_ai.py なし")
class SRTest(unittest.TestCase):
    def test_collinear_boosts_have_no_rotation(self):
        _, angle, _ = s.thomas_wigner((0.5, 0, 0), (0.3, 0, 0))
        self.assertLess(angle, 1e-6)

    def test_momentum_sampler_moment(self):
        rng = random.Random(0)
        xs = [s.sample_relativistic_momentum(1.0, rng) for _ in range(40000)]
        # m=1 のとき E[p²] = K2(1)/K1(1) ≈ 2.699
        self.assertAlmostEqual(sum(x * x for x in xs) / len(xs), 2.699, delta=0.15)

    def test_hmc_gaussian(self):
        xs, rate = s.hmc_sample(lambda x: x * x / 2, lambda x: x, 0.0, n=20000)
        self.assertAlmostEqual(sum(x * x for x in xs) / len(xs), 1.0, delta=0.08)
        self.assertGreater(rate, 0.9)

    def test_spacelike_never_in_chain(self):
        ev = [s.SpacetimeEvent("far", "", (0.0, 9.0, 0.0, 0.0))]
        path, _ = s.causal_chain_plan((1.0, 0, 0, 0), ev, {"far": 100.0})
        self.assertEqual(path, ["Q"])

    def test_audit(self):
        self.assertTrue(all(ok for _, _, ok in s.verify_theorems(2000)))
        self.assertTrue(all(ok for _, _, ok in s.verify_extensions(500)))


if __name__ == "__main__":
    unittest.main()
