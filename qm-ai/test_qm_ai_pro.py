import math
import random
import unittest

import qm_ai_pro as q


class Tests(unittest.TestCase):
    def test_adjoint_matches_parameter_shift(self):
        rng = random.Random(3)
        n, layers = 3, 2
        p = [rng.uniform(-3, 3) for _ in range(n * (layers + 1))]
        psi = q.ansatz(p, n, layers)
        g = q.adjoint_gradient(p, n, layers, psi, q.ising_apply(psi, 0.7, 1.3))
        def energy(x):
            s = q.ansatz(x, n, layers)
            return q.inner(s, q.ising_apply(s, 0.7, 1.3)).real
        for i in range(len(p)):
            ps = (energy(q.shifted(p, i, math.pi / 2)) - energy(q.shifted(p, i, -math.pi / 2))) / 2
            self.assertAlmostEqual(g[i], ps, places=10)

    def test_ising_matches_pauli_construction(self):
        def op(gates, n):
            m = [[1]]
            for k in range(n):
                m = q.kron(m, gates.get(k, q.EYE_2))
            return m
        for n in (2, 3, 4):
            terms = [(-0.7, op({i: q.SIGMA_Z, i + 1: q.SIGMA_Z}, n)) for i in range(n - 1)]
            terms += [(-1.3, op({i: q.SIGMA_X}, n)) for i in range(n)]
            H = q.ising_hamiltonian(n, 0.7, 1.3)
            for i in range(2 ** n):
                for j in range(2 ** n):
                    self.assertAlmostEqual(H[i][j], sum(c * m[i][j] for c, m in terms))

    def test_lanczos_matches_jacobi(self):
        for n, J, h in [(2, 1, 1), (4, 1, 0.5), (5, -0.8, 1.2), (3, 1, 0)]:
            exact = min(q.jacobi_eigh(q.ising_hamiltonian(n, J, h))[0])
            got = q.lanczos_ground_energy(lambda v: q.ising_apply(v, J, h), 2 ** n)
            self.assertAlmostEqual(got, exact, places=8)

    def test_evolution_methods_agree(self):
        H = [[1, 2 - 1j], [2 + 1j, -3]]
        psi = q.normalize([1, 1j])
        for a, b in zip(q.evolve_exact(psi, H, 7.0), q.evolve_unitary_general(psi, H, 7.0)):
            self.assertLess(abs(a - b), 1e-9)

    def test_jacobi_large_scale(self):
        H = [[1e12, 3e11j], [-3e11j, -2e11]]
        vals, _ = q.jacobi_eigh(H)
        self.assertAlmostEqual(sum(vals) / 8e11, 1.0)

    def test_invalid_inputs_raise(self):
        for f in [
            lambda: q.apply_cnot([1, 0, 0, 0], 0, 0, 2),
            lambda: q.apply_gate([1, 0], q.SIGMA_X, 1, 1),
            lambda: q.born_machine([0.2, 0.3, 0.5]),
            lambda: q.born_machine([0.9, 0.9]),
            lambda: q.inner([1], [1, 0]),
            lambda: q.mat_vec(q.SIGMA_X, [1, 0, 0]),
            lambda: q.jacobi_eigh([[0, 1], [0, 0]]),
            lambda: q.verify_theorems(0),
            lambda: q.normalize([float("nan"), 0]),
            lambda: q.sample_counts([1.0], 0),
        ]:
            with self.assertRaises(ValueError):
                f()

    def test_learning_and_vqe(self):
        _, tv = q.born_machine([0.5, 0, 0, 0.5], restarts=3)
        self.assertLess(tv, 1e-3)
        e, e0 = q.vqe(3)
        self.assertLess(abs(e - e0), 1e-5)
        self.assertGreaterEqual(e, e0 - 1e-9)

    def test_cli(self):
        r = q.run_evolve({"H": [[0, 1], [1, 0]], "psi": [1, 0], "t": math.pi / 2})
        self.assertAlmostEqual(r["probabilities"][1], 1.0)
        self.assertEqual(q.main(["born", "0.2", "0.3", "0.5"]), 2)


if __name__ == "__main__":
    unittest.main()
