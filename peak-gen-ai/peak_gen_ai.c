/*
 * peak_gen_ai.c
 * Non-Transformer Hybrid Generative AI (CPU / Embedded MCU ready, zero deps)
 * - Selective State Space Model (Mamba-style, O(L) time, O(1) state memory)
 * - Fixed-size Local Sliding-Window Recall (ring buffer)
 * - RMSNorm + SiLU gating + Temperature / Top-k sampling
 * License: Apache 2.0
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <time.h>

#define D_MODEL 8
#define WIN_SIZE 4
#define VOCAB_SIZE 16

typedef struct {
    double h[D_MODEL];
    double ring[WIN_SIZE][D_MODEL];
    int ring_head;
    int ring_count;
} HybridGenState;

typedef struct {
    double embed[VOCAB_SIZE][D_MODEL];
    double lam[D_MODEL];
    double w_dt[D_MODEL];
    double w_b[D_MODEL];
    double w_c[D_MODEL];
    double w_gate[D_MODEL];
    double lm_head[VOCAB_SIZE][D_MODEL];
    double alpha;
    double beta;
} HybridSelectiveSSM;

/* Deterministic lightweight PRNG (xorshift64) */
static uint64_t rng_next(uint64_t *s) {
    uint64_t x = *s;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *s = x;
    return x;
}

static double rng_uniform(uint64_t *s, double lo, double hi) {
    double u = (double)(rng_next(s) & 0xFFFFFFFFULL) / (double)0x100000000ULL;
    return lo + u * (hi - lo);
}

static inline double silu(double x) {
    if (x < -40.0) return 0.0;
    if (x > 40.0) return x;
    return x / (1.0 + exp(-x));
}

static inline double softplus(double x) {
    if (x > 30.0) return x;
    if (x < -30.0) return 0.0;
    return log1p(exp(x));
}

static void rms_norm(const double in[D_MODEL], double out[D_MODEL]) {
    double sum_sq = 0.0;
    for (int i = 0; i < D_MODEL; ++i) sum_sq += in[i] * in[i];
    double inv = 1.0 / sqrt(sum_sq / (double)D_MODEL + 1e-6);
    for (int i = 0; i < D_MODEL; ++i) out[i] = in[i] * inv;
}

static void init_model(HybridSelectiveSSM *m, uint64_t seed) {
    uint64_t rng = seed ? seed : 42ULL;
    for (int v = 0; v < VOCAB_SIZE; ++v) {
        for (int i = 0; i < D_MODEL; ++i) {
            m->embed[v][i] = rng_uniform(&rng, -0.5, 0.5);
            m->lm_head[v][i] = rng_uniform(&rng, -0.6, 0.6);
        }
    }
    for (int i = 0; i < D_MODEL; ++i) {
        m->lam[i] = rng_uniform(&rng, 0.15, 0.90);
        m->w_dt[i] = rng_uniform(&rng, -0.6, 0.6);
        m->w_b[i] = rng_uniform(&rng, 0.2, 0.7);
        m->w_c[i] = rng_uniform(&rng, -0.6, 0.6);
        m->w_gate[i] = rng_uniform(&rng, -0.5, 0.5);
    }
    m->alpha = 0.7;
    m->beta = 0.3;
}

static void init_state(HybridGenState *st) {
    for (int i = 0; i < D_MODEL; ++i) st->h[i] = 0.0;
    for (int r = 0; r < WIN_SIZE; ++r) {
        for (int i = 0; i < D_MODEL; ++i) st->ring[r][i] = 0.0;
    }
    st->ring_head = 0;
    st->ring_count = 0;
}

static void step_model(
    const HybridSelectiveSSM *m,
    HybridGenState *st,
    int token_id,
    double logits[VOCAB_SIZE]
) {
    double xn[D_MODEL];
    rms_norm(m->embed[token_id % VOCAB_SIZE], xn);

    /* 1. Selective SSM step: O(D_MODEL) */
    double dt_raw = 0.0;
    for (int i = 0; i < D_MODEL; ++i) dt_raw += m->w_dt[i] * xn[i];
    double dt = softplus(dt_raw);
    if (dt < 1e-3) dt = 1e-3;
    if (dt > 2.0) dt = 2.0;

    double ssm_out[D_MODEL];
    for (int i = 0; i < D_MODEL; ++i) {
        double a_bar = exp(-dt * m->lam[i]);
        double b_bar = dt * m->w_b[i];
        st->h[i] = a_bar * st->h[i] + b_bar * xn[i];
        ssm_out[i] = m->w_c[i] * st->h[i] * silu(m->w_gate[i] * xn[i]);
    }

    /* 2. Fixed-window Local Recall: O(WIN_SIZE * D_MODEL) */
    double recall[D_MODEL] = {0.0};
    if (st->ring_count > 0) {
        double scale = 1.0 / sqrt((double)D_MODEL);
        double scores[WIN_SIZE];
        double max_s = -1e30;
        for (int r = 0; r < st->ring_count; ++r) {
            double dot = 0.0;
            for (int i = 0; i < D_MODEL; ++i) dot += xn[i] * st->ring[r][i];
            scores[r] = dot * scale;
            if (scores[r] > max_s) max_s = scores[r];
        }
        double sum_e = 0.0;
        double weights[WIN_SIZE];
        for (int r = 0; r < st->ring_count; ++r) {
            weights[r] = exp(scores[r] - max_s);
            sum_e += weights[r];
        }
        for (int r = 0; r < st->ring_count; ++r) {
            double w = weights[r] / sum_e;
            for (int i = 0; i < D_MODEL; ++i) recall[i] += w * st->ring[r][i];
        }
    }

    /* 3. Residual fusion + RMSNorm */
    double fused[D_MODEL];
    double out[D_MODEL];
    for (int i = 0; i < D_MODEL; ++i) {
        fused[i] = xn[i] + m->alpha * ssm_out[i] + m->beta * recall[i];
    }
    rms_norm(fused, out);

    /* Push into ring buffer */
    for (int i = 0; i < D_MODEL; ++i) st->ring[st->ring_head][i] = out[i];
    st->ring_head = (st->ring_head + 1) % WIN_SIZE;
    if (st->ring_count < WIN_SIZE) st->ring_count++;

    /* Output logits */
    for (int v = 0; v < VOCAB_SIZE; ++v) {
        double acc = 0.0;
        for (int i = 0; i < D_MODEL; ++i) acc += m->lm_head[v][i] * out[i];
        logits[v] = acc;
    }
}

static int sample_argmax_temp(const double logits[VOCAB_SIZE], uint64_t *rng, double temp) {
    double inv_t = 1.0 / (temp > 1e-4 ? temp : 1e-4);
    double max_s = -1e30;
    double probs[VOCAB_SIZE];
    for (int v = 0; v < VOCAB_SIZE; ++v) {
        double s = logits[v] * inv_t;
        if (s > max_s) max_s = s;
    }
    double sum_e = 0.0;
    for (int v = 0; v < VOCAB_SIZE; ++v) {
        probs[v] = exp(logits[v] * inv_t - max_s);
        sum_e += probs[v];
    }
    double r = rng_uniform(rng, 0.0, 1.0);
    double acc = 0.0;
    for (int v = 0; v < VOCAB_SIZE; ++v) {
        acc += probs[v] / sum_e;
        if (r <= acc) return v;
    }
    return VOCAB_SIZE - 1;
}

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}

int main(void) {
    HybridSelectiveSSM model;
    init_model(&model, 42ULL);

    HybridGenState st;
    init_state(&st);
    double logits[VOCAB_SIZE];
    uint64_t rng = 7ULL;

    int prompt[4] = { 1, 4, 2, 7 };
    for (int i = 0; i < 4; ++i) step_model(&model, &st, prompt[i], logits);

    printf("Sample generation (16 tokens): [");
    for (int i = 0; i < 16; ++i) {
        int tok = sample_argmax_temp(logits, &rng, 0.8);
        printf("%d%s", tok, i == 15 ? "" : ", ");
        step_model(&model, &st, tok, logits);
    }
    printf("]\n");

    const int bench_len = 10000;
    init_state(&st);
    step_model(&model, &st, 1, logits);
    double t0 = now_ms();
    for (int i = 0; i < bench_len; ++i) {
        int tok = sample_argmax_temp(logits, &rng, 0.8);
        step_model(&model, &st, tok, logits);
    }
    double elapsed_ms = now_ms() - t0;
    printf("Streaming benchmark: %d tokens in %.2f ms (%.0f tok/s), state_bytes=%zu (O(1))\n",
           bench_len, elapsed_ms, (double)bench_len / (elapsed_ms / 1000.0), sizeof(HybridGenState));

    return 0;
}
