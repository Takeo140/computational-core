"""
peak_physics_ai.py
Non-Transformer Structure-Preserving Physics AI (CPU / pure Python, zero dependencies)
- Explicit Euler (baseline)
- Velocity Verlet (2nd-order symplectic, time-reversible)
- Yoshida 4th-order symplectic (high-precision, time-reversible)
License: Apache 2.0
"""

from dataclasses import dataclass

# Yoshida 4th-order weights: w1 + w0 + w1 = 1
YOSHIDA_W1: float = 1.3512071919596578
YOSHIDA_W0: float = 1.0 - 2.0 * YOSHIDA_W1


@dataclass(frozen=True)
class PhaseState:
    q: float  # position
    p: float  # momentum


@dataclass(frozen=True)
class SystemParams:
    m: float      # mass (m > 0)
    k: float      # linear stiffness
    alpha: float  # nonlinear Duffing coefficient


def potential(sys: SystemParams, q: float) -> float:
    q2 = q * q
    return 0.5 * sys.k * q2 + 0.25 * sys.alpha * q2 * q2


def kinetic(sys: SystemParams, p: float) -> float:
    return (p * p) / (2.0 * sys.m)


def hamiltonian(sys: SystemParams, s: PhaseState) -> float:
    return kinetic(sys, s.p) + potential(sys, s.q)


def force(sys: SystemParams, q: float) -> float:
    return -sys.k * q - sys.alpha * q * q * q


def explicit_euler_step(sys: SystemParams, dt: float, s: PhaseState) -> PhaseState:
    return PhaseState(
        q=s.q + dt * (s.p / sys.m),
        p=s.p + dt * force(sys, s.q),
    )


def verlet_step(sys: SystemParams, dt: float, s: PhaseState) -> PhaseState:
    half_dt = 0.5 * dt
    p_half = s.p + half_dt * force(sys, s.q)
    q_next = s.q + dt * (p_half / sys.m)
    p_next = p_half + half_dt * force(sys, q_next)
    return PhaseState(q=q_next, p=p_next)


def yoshida4_step(sys: SystemParams, dt: float, s: PhaseState) -> PhaseState:
    s1 = verlet_step(sys, YOSHIDA_W1 * dt, s)
    s2 = verlet_step(sys, YOSHIDA_W0 * dt, s1)
    return verlet_step(sys, YOSHIDA_W1 * dt, s2)


def rollout(step_fn, sys: SystemParams, dt: float, s0: PhaseState, steps: int) -> PhaseState:
    s = s0
    for _ in range(steps):
        s = step_fn(sys, dt, s)
    return s


def main() -> None:
    sys = SystemParams(m=1.0, k=1.0, alpha=0.5)
    s0 = PhaseState(q=1.0, p=0.0)
    dt = 0.1
    steps = 1000

    h0 = hamiltonian(sys, s0)
    s_euler = rollout(explicit_euler_step, sys, dt, s0, steps)
    s_verlet = rollout(verlet_step, sys, dt, s0, steps)
    s_yoshida = rollout(yoshida4_step, sys, dt, s0, steps)

    print(f"Initial Hamiltonian H0 = {h0:.12f} (steps={steps}, dt={dt:.3f})")
    print(f"Explicit Euler : q={s_euler.q:.6f}, p={s_euler.p:.6f}, |dH|={abs(hamiltonian(sys, s_euler) - h0):.6e}")
    print(f"Velocity Verlet: q={s_verlet.q:.6f}, p={s_verlet.p:.6f}, |dH|={abs(hamiltonian(sys, s_verlet) - h0):.6e}")
    print(f"Yoshida 4th    : q={s_yoshida.q:.6f}, p={s_yoshida.p:.6f}, |dH|={abs(hamiltonian(sys, s_yoshida) - h0):.6e}")


if __name__ == "__main__":
    main()
