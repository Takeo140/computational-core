/*
 * peak_physics_ai.c
 * Non-Transformer Structure-Preserving Physics AI (CPU / Embedded MCU ready)
 * - Explicit Euler (baseline)
 * - Velocity Verlet (2nd-order symplectic, time-reversible)
 * - Yoshida 4th-order symplectic (high-precision, time-reversible)
 * License: Apache 2.0
 */

#include <math.h>
#include <stdio.h>

typedef struct {
    double q; /* position */
    double p; /* momentum */
} PhaseState;

typedef struct {
    double m;     /* mass (m > 0) */
    double k;     /* linear stiffness */
    double alpha; /* nonlinear Duffing coefficient */
} SystemParams;

/* Yoshida 4th-order weights: w1 + w0 + w1 = 1 */
static const double YOSHIDA_W1 = 1.3512071919596578;
static const double YOSHIDA_W0 = -1.7024143839193155;

static inline double potential(const SystemParams *sys, double q) {
    double q2 = q * q;
    return 0.5 * sys->k * q2 + 0.25 * sys->alpha * q2 * q2;
}

static inline double kinetic(const SystemParams *sys, double p) {
    return (p * p) / (2.0 * sys->m);
}

static inline double hamiltonian(const SystemParams *sys, PhaseState s) {
    return kinetic(sys, s.p) + potential(sys, s.q);
}

static inline double force(const SystemParams *sys, double q) {
    return -sys->k * q - sys->alpha * q * q * q;
}

static inline PhaseState explicit_euler_step(const SystemParams *sys, double dt, PhaseState s) {
    PhaseState next;
    next.q = s.q + dt * (s.p / sys->m);
    next.p = s.p + dt * force(sys, s.q);
    return next;
}

static inline PhaseState verlet_step(const SystemParams *sys, double dt, PhaseState s) {
    double half_dt = 0.5 * dt;
    double p_half = s.p + half_dt * force(sys, s.q);
    double q_next = s.q + dt * (p_half / sys->m);
    double p_next = p_half + half_dt * force(sys, q_next);
    PhaseState next = { q_next, p_next };
    return next;
}

static inline PhaseState yoshida4_step(const SystemParams *sys, double dt, PhaseState s) {
    PhaseState s1 = verlet_step(sys, YOSHIDA_W1 * dt, s);
    PhaseState s2 = verlet_step(sys, YOSHIDA_W0 * dt, s1);
    return verlet_step(sys, YOSHIDA_W1 * dt, s2);
}

int main(void) {
    const SystemParams sys = { 1.0, 1.0, 0.5 };
    const PhaseState s0 = { 1.0, 0.0 };
    const double dt = 0.1;
    const int steps = 1000;

    const double h0 = hamiltonian(&sys, s0);

    PhaseState s_euler = s0;
    PhaseState s_verlet = s0;
    PhaseState s_yoshida = s0;

    for (int i = 0; i < steps; ++i) {
        s_euler = explicit_euler_step(&sys, dt, s_euler);
        s_verlet = verlet_step(&sys, dt, s_verlet);
        s_yoshida = yoshida4_step(&sys, dt, s_yoshida);
    }

    printf("Initial Hamiltonian H0 = %.12f (steps=%d, dt=%.3f)\n", h0, steps, dt);
    printf("Explicit Euler : q=%.6f, p=%.6f, |dH|=%.6e\n",
           s_euler.q, s_euler.p, fabs(hamiltonian(&sys, s_euler) - h0));
    printf("Velocity Verlet: q=%.6f, p=%.6f, |dH|=%.6e\n",
           s_verlet.q, s_verlet.p, fabs(hamiltonian(&sys, s_verlet) - h0));
    printf("Yoshida 4th    : q=%.6f, p=%.6f, |dH|=%.6e\n",
           s_yoshida.q, s_yoshida.p, fabs(hamiltonian(&sys, s_yoshida) - h0));

    return 0;
}
