#!/usr/bin/env python3
"""Optimal experiment width and cycle count for each layer of the biology ladder.

Applies the cycle-budget law of ../THEORY_OF_EXPERIMENTAL_SCIENCE.md section 4B to
order-of-magnitude cost estimates for real assay classes.

Law under test (closed form, from the theory document):

    J(R)  = alpha * R + beta * R * (N**(1/R) - 1)        total cost of R balanced cycles
    w*    solves  (w+1)*ln(w+1) - w = alpha/beta         optimal width, independent of N
    R*    = ln(N) / ln(w*+1)                             optimal number of cycles

This script does three things:

  1. Solves for w* by bisection on the closed form.
  2. Independently minimises J(R) by brute force over a fine grid of R, with no use
     of the closed form, and checks that the two agree. The closed form is a
     derivation, not an assumption, so it is treated here as a claim to falsify.
  3. Monte Carlo check that balanced width beats unequal ("wedge") schedules at the
     same (R, B), which is the numerical counterpart of the Lean theorem
     `wedge_never_optimal_any_concave_I`. Fixed seed; reproducibility asserted.

Pure standard library. No arguments. Run:  python3 bio_medicine/cycle_budget.py
"""

import math
import random

# ---------------------------------------------------------------------------
# Cost model parameters.
#
# alpha = cost of one experimental cycle in currency units = programme burn rate
#         multiplied by the wall-clock turnaround of one cycle.
# beta  = marginal cost of one additional parallel unit within a cycle
#         (one variant, one well, one animal, one trial arm, one patient).
#
# These are ORDER-OF-MAGNITUDE ESTIMATES, not quotes. They are stated so they can
# be replaced and the conclusions rechecked. Sensitivity to a factor of 10 in beta
# is reported below, because the qualitative conclusion must survive that.
# ---------------------------------------------------------------------------

BURN_PER_MONTH = 1_000_000.0  # currency units per month of programme time

# name, cycle turnaround (months), beta (currency per parallel unit), N (hypotheses)
LAYERS = [
    ("L1 structure determination",      3.0,      3_000.0,  1e4),
    ("L2 binding / DMS (pooled)",        1.5,          0.002, 1e9),
    ("L3 regulatory MPRA",               2.0,          0.01,  1e12),
    ("L4 Perturb-seq cell phenotype",    2.0,          0.50,  1e10),
    ("L5 organoid / tissue screen",      4.0,         30.0,   1e7),
    ("L6 whole-animal in vivo",         12.0,        800.0,   1e5),
    ("L7 human randomised arm",         36.0,     40_000.0,   1e4),
]


def w_star_closed_form(ratio, hi=1e18, tol=1e-12):
    """Solve (w+1)ln(w+1) - w = ratio for w > 0 by bisection.

    g(w) = (w+1)ln(w+1) - w is 0 at w=0 and strictly increasing for w > 0
    (g'(w) = ln(w+1) > 0), so the root is unique.
    """
    if ratio <= 0:
        return 0.0

    def g(w):
        return (w + 1.0) * math.log(w + 1.0) - w

    lo = 0.0
    while g(hi) < ratio:  # grow the bracket if the guess was too small
        hi *= 10.0
    for _ in range(400):
        mid = 0.5 * (lo + hi)
        if g(mid) < ratio:
            lo = mid
        else:
            hi = mid
        if hi - lo < tol * max(1.0, hi):
            break
    return 0.5 * (lo + hi)


def total_cost(R, N, alpha, beta):
    """Total cost of R balanced full-width cycles resolving a space of size N.

    Very small R makes N**(1/R) overflow a float. That region is never optimal
    (cost is already astronomically large there), so it is reported as infinite
    rather than special-cased away.
    """
    if R <= 0:
        return float("inf")
    try:
        width = math.expm1(math.log(N) / R)
    except OverflowError:
        return float("inf")
    if math.isinf(width):
        return float("inf")
    return alpha * R + beta * R * width


def brute_force_optimum(N, alpha, beta, r_max=400.0, steps=400_000):
    """Minimise J(R) on a fine grid over R, without using the closed form."""
    best_R, best_J = None, float("inf")
    for i in range(1, steps + 1):
        R = r_max * i / steps
        J = total_cost(R, N, alpha, beta)
        if J < best_J:
            best_R, best_J = R, J
    return best_R, best_J


def wedge_monte_carlo(R, B, seed, trials=20_000):
    """Compare balanced widths against random unequal splits at the same (R, B).

    Capacity of a schedule is prod(w_t + 1), the resolution it can distinguish.
    Returns (balanced capacity, best random capacity, number of random wins).
    """
    rng = random.Random(seed)
    balanced = (B / R + 1.0) ** R
    best_random, wins = 0.0, 0
    for _ in range(trials):
        # uniform point on the simplex sum(w) = B, via exponential normalisation
        draw = [rng.expovariate(1.0) for _ in range(R)]
        s = sum(draw)
        widths = [B * d / s for d in draw]
        cap = 1.0
        for w in widths:
            cap *= (w + 1.0)
        if cap > best_random:
            best_random = cap
        if cap > balanced * (1.0 + 1e-12):
            wins += 1
    return balanced, best_random, wins


def main():
    print("=" * 94)
    print("Part 1/2: optimal width w* and cycles R* per layer")
    print(f"(burn rate {BURN_PER_MONTH:,.0f} per month; alpha = burn x cycle months)")
    print("=" * 94)
    header = (f"{'layer':<32}{'alpha/beta':>14}{'w*':>14}{'R*':>8}"
              f"{'B* total':>16}{'closed=brute':>12}")
    print(header)
    print("-" * 94)

    all_agree = True
    rows = []
    for name, months, beta, N in LAYERS:
        alpha = BURN_PER_MONTH * months
        ratio = alpha / beta
        w = w_star_closed_form(ratio)
        R = math.log(N) / math.log(w + 1.0)
        B = R * w  # total parallel units purchased across all cycles

        # Independent check: brute-force minimum of J(R) should land on the same R.
        R_bf, _ = brute_force_optimum(N, alpha, beta)
        rel = abs(R_bf - R) / max(R, 1e-12)
        agree = rel < 0.02
        all_agree = all_agree and agree

        rows.append((name, ratio, w, R, B, agree, rel))
        print(f"{name:<32}{ratio:>14.3g}{w:>14.4g}{R:>8.2f}"
              f"{B:>16.4g}{('yes' if agree else 'NO'):>12}")

    print("-" * 94)
    print(f"closed form agrees with brute-force minimisation on every layer: "
          f"{'yes' if all_agree else 'NO'}")
    print(f"worst relative disagreement in R*: {max(r[6] for r in rows):.2e}")

    print()
    print("Sensitivity: w* when beta is divided or multiplied by 10")
    print(f"{'layer':<32}{'beta/10':>16}{'beta':>16}{'beta*10':>16}")
    print("-" * 94)
    for name, months, beta, _N in LAYERS:
        alpha = BURN_PER_MONTH * months
        lo = w_star_closed_form(alpha / (beta / 10.0))
        mid = w_star_closed_form(alpha / beta)
        hi = w_star_closed_form(alpha / (beta * 10.0))
        print(f"{name:<32}{lo:>16.4g}{mid:>16.4g}{hi:>16.4g}")

    print()
    print("=" * 94)
    print("Part 2/2: balanced width versus random unequal schedules at matched (R, B)")
    print("=" * 94)
    print(f"{'R':>4}{'B':>10}{'balanced capacity':>22}{'best random':>18}"
          f"{'random wins':>14}")
    print("-" * 94)
    seed = 20261226
    total_wins = 0
    for R, B in [(2, 20), (4, 20), (4, 100), (10, 100), (10, 1000)]:
        bal, rnd, wins = wedge_monte_carlo(R, B, seed)
        total_wins += wins
        print(f"{R:>4}{B:>10}{bal:>22.6g}{rnd:>18.6g}{wins:>14}")
    print("-" * 94)
    print(f"schedules beating balanced, out of 100,000 draws: {total_wins}")

    # Reproducibility: same seed must give the identical result.
    a = wedge_monte_carlo(4, 100, seed)
    b = wedge_monte_carlo(4, 100, seed)
    c = wedge_monte_carlo(4, 100, seed + 1)
    print(f"same seed reproduces: {a == b}; different seed differs: {a != c}")


if __name__ == "__main__":
    main()
