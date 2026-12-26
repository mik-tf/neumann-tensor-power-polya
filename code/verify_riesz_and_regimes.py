"""Verify algebraic lemmas, exact cube-power Riesz bounds, and Regimes A1, A2, B."""
from fractions import Fraction
import math
import sys
from pathlib import Path

import mpmath as mp
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import L_float, L_mp, gamma_half_int_ratio, riesz_mean, unit_cube_neumann_eigs

mp.mp.dps = 50


def check_telescoping():
    """Exact rational verification of L_{gamma, a} * L_{gamma+a/2, b} = L_{gamma, a+b}."""
    cases = 0
    for g2 in range(0, 11):  # gamma = g2 / 2
        for a in range(0, 12):
            for b in range(0, 12):
                # L_{gamma,a} * L_{gamma+a/2,b} / L_{gamma,a+b} cancels (4*pi)^(-(a+b)/2)
                # Leaving [Gamma(g+1)/Gamma(g+1+a/2)] * [Gamma(g+1+a/2)/Gamma(g+1+(a+b)/2)]
                # compared to Gamma(g+1)/Gamma(g+1+(a+b)/2).
                # Verify via integer-shifted factor when a and b are even, and via mpmath otherwise.
                if a % 2 == 0 and b % 2 == 0:
                    lhs = (
                        gamma_half_int_ratio(g2 + 2, g2 + 2 + a)
                        * gamma_half_int_ratio(g2 + 2 + a, g2 + 2 + a + b)
                    )
                    rhs = gamma_half_int_ratio(g2 + 2, g2 + 2 + a + b)
                    assert lhs == rhs
                else:
                    g = mp.mpf(g2) / 2
                    lhs = L_mp(g, a) * L_mp(g + mp.mpf(a) / 2, b)
                    rhs = L_mp(g, a + b)
                    assert abs(lhs - rhs) / rhs < mp.mpf("1e-45")
                cases += 1
    print(f"[PASS] check_telescoping: {cases} exact/50-digit cases verified")


def check_gamma_ratio_bounds():
    """Verify Lemma 5: (2*pi*(D-k+2*gamma))^(k/2) <= L_{gamma,D-k}/L_{gamma,D} <= (2*pi*(D+2*gamma+2))^(k/2)."""
    worst_low = mp.mpf("inf")
    worst_high = mp.mpf("0")
    cases = 0
    for gamma in (1, mp.mpf("1.5"), 2, mp.mpf("2.5"), 5, 10):
        for D in (2, 3, 4, 6, 10, 25, 100, 1000, 10000):
            ks = sorted(set([0, 1, 2, D // 4, D // 2, D - 1, D]))
            for k in ks:
                if k < 0 or k > D:
                    continue
                ratio = L_mp(gamma, D - k) / L_mp(gamma, D)
                lo = (2 * mp.pi * (D - k + 2 * gamma)) ** (mp.mpf(k) / 2)
                hi = (2 * mp.pi * (D + 2 * gamma + 2)) ** (mp.mpf(k) / 2)
                assert lo <= ratio * (1 + mp.mpf("1e-45"))
                assert ratio <= hi * (1 + mp.mpf("1e-45"))
                if k > 0:
                    worst_low = min(worst_low, ratio / lo)
                    worst_high = max(worst_high, ratio / hi)
                cases += 1
    print(
        f"[PASS] check_gamma_ratio_bounds: {cases} cases; "
        f"min(ratio/lo)={float(worst_low):.6f}, max(ratio/hi)={float(worst_high):.6f} "
        f"(extrema over k > 0; k = 0 gives exact ratio 1)"
    )


def check_truncated_binomials():
    """Verify Lemma 6(a) (half-binomial) and Lemma 6(b) (Markov tail bound)."""
    min_ratio_a = float("inf")
    min_diff_b = float("inf")
    cases_a = 0
    cases_b = 0
    for n in (1, 2, 3, 4, 5, 10, 25, 60, 120):
        for y in (0.0, 0.01, 0.1, 0.5, 0.99, 1.0, 1.5, 5.0):
            lhs = sum(math.comb(n, j) * (y ** j) for j in range(n // 2 + 1))
            rhs = 0.5 * ((1.0 + min(y, 1.0)) ** n)
            assert lhs >= rhs * (1.0 - 1e-13)
            if rhs > 0:
                min_ratio_a = min(min_ratio_a, lhs / rhs)
            cases_a += 1
        for J in sorted(set([1, max(1, n // 10), max(1, n // 2), n])):
            for z in (0.0, 0.005, 0.02, 0.1, 0.5):
                lhs = sum(math.comb(n, j) * (z ** j) for j in range(min(J, n) + 1))
                rhs = ((1.0 + z) ** n) * (1.0 - n * z / J)
                assert lhs >= rhs - 1e-12 * max(1.0, (1.0 + z) ** n)
                min_diff_b = min(min_diff_b, (lhs - rhs) / ((1.0 + z) ** n))
                cases_b += 1
    print(
        f"[PASS] check_truncated_binomials: {cases_a} half-binom cases "
        f"(min ratio={min_ratio_a:.6f}), {cases_b} Markov cases (min rel margin={min_diff_b:.6e})"
    )


def check_exact_cube_powers():
    """Verify Kroger, Lemma 4 binomial/shifted lower bounds, and Master Upper Bound on [0,1]^2 and [0,1]^3 powers."""
    for d in (2, 3):
        # Single-factor parameters for [0,1]^d: vol = 1, |partial Omega| = 2*d, kappa = d/2.
        vol = 1.0
        kappa = 0.5 * d
        eps = kappa / 40.0
        max_lam = 400.0 if d == 2 else 180.0
        e1 = unit_cube_neumann_eigs(d, max_lam)

        # Estimate empirical single-factor c_N on [0.5, max_lam] and verify global surplus on fine grid.
        grid = np.linspace(0.5, max_lam, 800)
        ratios = []
        min_kroger = float("inf")
        for u in grid:
            r1 = riesz_mean(e1, float(u), 1.0)
            r1_cl = L_float(1.0, d) * vol * (float(u) ** (1.0 + 0.5 * d))
            assert r1 > r1_cl
            min_kroger = min(min_kroger, r1 / r1_cl)
            surp = (r1 - r1_cl) / (L_float(1.0, d - 1) * (float(u) ** (1.0 + 0.5 * (d - 1))))
            ratios.append(surp)
        c_N_grid = min(min(ratios), kappa)
        assert c_N_grid > 0.0

        # Also test a nonzero shift U_eps = 25.0 and compute valid M_eps on [0, max_lam].
        U_eps = 25.0
        M_eps = max(1.0, riesz_mean(e1, U_eps, 0.0))
        # Verify single-factor bounds at U_eps = 25 on grid:
        for u in grid:
            r1 = riesz_mean(e1, float(u), 1.0)
            r1_cl = L_float(1.0, d) * vol * (float(u) ** (1.0 + 0.5 * d))
            lo_shift = r1_cl + (kappa - eps) * L_float(1.0, d - 1) * (max(0.0, float(u) - U_eps) ** (1.0 + 0.5 * (d - 1)))
            hi_eps = r1_cl + (kappa + eps) * L_float(1.0, d - 1) * (float(u) ** (1.0 + 0.5 * (d - 1))) + M_eps * float(u)
            assert r1 >= lo_shift - 1e-9 * max(1.0, r1)
            assert r1 <= hi_eps + 1e-9 * max(1.0, r1)

        # Test Cartesian powers m = 1, 2, 3 across 4 Riesz orders gamma in (1, 1.5, 2, 3).
        min_lo_ratio = float("inf")
        min_shift_ratio = float("inf")
        max_hi_ratio = 0.0
        n_tests = 0
        for m in (1, 2, 3):
            lam_cap = max_lam if m == 1 else (200.0 if (d == 2 and m == 2) else (100.0 if d == 2 else (90.0 if m == 2 else 60.0)))
            em = unit_cube_neumann_eigs(m * d, lam_cap)
            test_lams = np.linspace(15.0, lam_cap, 12)
            for gamma in (1.0, 1.5, 2.0, 3.0):
                for lam in test_lams:
                    lam_f = float(lam)
                    rg = riesz_mean(em, lam_f, gamma)
                    rg_cl = L_float(gamma, m * d) * (vol ** m) * (lam_f ** (gamma + 0.5 * m * d))
                    # Lemma 4(1) global binomial lower bound
                    lo_binom = sum(
                        math.comb(m, j) * (vol ** (m - j)) * (c_N_grid ** j)
                        * L_float(gamma, m * d - j) * (lam_f ** (gamma + 0.5 * (m * d - j)))
                        for j in range(m + 1)
                    )
                    # Lemma 4(2) shifted lower bound (with nonzero U_eps = 25)
                    lo_shifted = sum(
                        math.comb(m, j) * (vol ** (m - j)) * ((kappa - eps) ** j)
                        * L_float(gamma, m * d - j)
                        * (max(0.0, lam_f - j * U_eps) ** (gamma + 0.5 * (m * d - j)))
                        for j in range(m + 1)
                    )
                    # Lemma 5 Master Upper Bound
                    eta = (kappa + eps) * math.sqrt(2.0 * math.pi * (m * d + 2.0 * gamma + 2.0)) / (vol * math.sqrt(lam_f))
                    zeta = (M_eps / vol) * ((2.0 * math.pi * (m * d + 2.0 * gamma + 2.0) / lam_f) ** (0.5 * d))
                    hi_master = rg_cl * ((1.0 + eta + zeta) ** m)

                    assert rg >= lo_binom * (1.0 - 1e-11)
                    assert rg >= lo_shifted * (1.0 - 1e-11)
                    assert rg <= hi_master * (1.0 + 1e-11)
                    min_lo_ratio = min(min_lo_ratio, rg / lo_binom)
                    if lo_shifted > 0:
                        min_shift_ratio = min(min_shift_ratio, rg / lo_shifted)
                    max_hi_ratio = max(max_hi_ratio, rg / hi_master)
                    n_tests += 1
        caps_str = "(400, 200, 100)" if d == 2 else "(180, 90, 60)"
        print(
            f"[PASS] check_exact_cube_powers (d={d}, caps={caps_str}): {n_tests} power/order/energy tests; "
            f"min Kroger={min_kroger:.6f}, empirical c_N_grid={c_N_grid:.6f}, "
            f"min(R/lo_binom)={min_lo_ratio:.6f}, min(R/lo_shift)={min_shift_ratio:.6f}, "
            f"max(R/hi_master)={max_hi_ratio:.6f}"
        )


def check_regime_A1():
    """Verify Regime A1 bound for sampled d in {2,3,4,5,7,10,15,20} and n up to 10^6."""
    min_ratio = float("inf")
    cases = 0
    for d in (2, 3, 4, 5, 7, 10, 15, 20):
        n_start = max(9, d + 2)
        ns = sorted(set(list(range(n_start, n_start + 30)) + [50, 100, 200, 1000, 10000, 100000, 1000000]))
        for n in ns:
            if n < n_start:
                continue
            # Worst case y = 4 * ln(n) / n; exact bound (1 + min(y,1))^n / (n*d + 2)
            y = 4.0 * math.log(n) / n
            u = min(y, 1.0)
            log_lhs = n * math.log1p(u) - math.log(n * d + 2.0)
            # Also check analytic lower bound exp(min(2*ln(n), n/2)) / (n*d + 2)
            log_analytic = min(2.0 * math.log(n), 0.5 * n) - math.log(n * d + 2.0)
            assert log_lhs > 0.0
            assert log_analytic > 0.0
            min_ratio = min(min_ratio, math.exp(log_analytic))
            cases += 1
    print(
        f"[PASS] check_regime_A1: {cases} (d, n) pairs "
        f"(sampled d in {{2,3,4,5,7,10,15,20}}, n up to 1e6); "
        f"min analytic N/W ratio={min_ratio:.6f} (> 1)"
    )


def check_regime_A2():
    """Envelope test of Regime A2 margins with conditions (A2-1)-(A2-4) pushed to their limits.

    Tests sampled dimensions d in {2,3,4,5,10,15,20} at n in {10^5, 10^6} (where X >= 40 and
    (A2-4) 200*X/n <= 0.5 hold simultaneously, requiring n >= 16000) across X in {40, 50, 100, n/400}.
    These are independent envelope tests of the separate losses, not joint realizations of all constants.
    """
    min_log_NW = float("inf")
    max_up_lo_ratio = 0.0
    cases = 0
    for d in (2, 3, 4, 5, 10, 15, 20):
        for n in (100000, 1000000):
            J = n // 100
            X_max = n / 400.0
            xs = sorted(set([40.0, 50.0, 100.0, X_max]))
            for X in xs:
                if X < 40.0 or X > X_max + 1e-12:
                    continue
                alpha = X / (2.0 * n * d)
                assert alpha <= 1.0 / 200.0 + 1e-15

                # Exact upper exponent with (nd+4)/(1-alpha) and worst-case M_eps contribution = 0.1
                upper_exp = (
                    (1.0 + 0.5 * n * d) * math.log1p(-alpha)
                    + 1.025 * X * math.sqrt((1.0 + 4.0 / (n * d)) / (1.0 - alpha))
                    + 0.1
                )
                assert upper_exp <= 0.1 + 0.80 * X

                # Exact lower term: shift loss at exact boundary = 0.5, Gamma lower bound at j = J
                gamma_fac = math.sqrt(1.0 - (J - 2.0) / (n * d))
                z = 0.975 * gamma_fac * (X / n)
                tail_fac = 1.0 - (n * z) / J
                assert tail_fac > 0.5  # Strict because (A2-4) uses factor 1 rather than 0.9725
                log_lower = math.log(0.5 * tail_fac) + n * math.log1p(z)
                # Compare with proved bound log(1/4) + 0.96*X
                assert log_lower >= math.log(0.25) + 0.96 * X

                up_lo = math.exp(upper_exp - log_lower)
                assert up_lo < 0.01
                max_up_lo_ratio = max(max_up_lo_ratio, up_lo)

                # Final N/W lower bound
                prefac = (4.0 * n * d / (n * d + 2.0)) / X
                log_NW = log_lower + math.log(1.0 - up_lo) + math.log(prefac)
                assert log_NW > 0.96 * X - math.log(4.0 * X)
                min_log_NW = min(min_log_NW, log_NW)
                cases += 1
    print(
        f"[PASS] check_regime_A2: {cases} envelope cases "
        f"(sampled d in {{2,3,4,5,10,15,20}}, n in {{1e5, 1e6}}); "
        f"max(upper/lower)={max_up_lo_ratio:.6f} (< 0.01), min ln(N/W)={min_log_NW:.4f}"
    )


def check_regime_B_d2_half_order():
    """Verify elementary AM-GM R_{1/2} bound and q(D) <= 3/2 < 2 for D=2..10^7."""
    max_q = 0.0
    min_q = float("inf")
    Ds = [2, 4, 6, 8, 10, 20, 50, 100, 1000, 10000, 100000, 1000000, 10000000]
    for D in Ds:
        q = (
            mp.sqrt(mp.mpf(D) / mp.pi)
            * mp.gamma(mp.mpf(D) / 2 + mp.mpf("1.5"))
            / mp.gamma(mp.mpf(D) / 2 + 2)
            * ((1 + mp.mpf(1) / D) ** (1 + mp.mpf(D) / 2))
        )
        qf = float(q)
        assert qf < 1.5
        max_q = max(max_q, qf)
        min_q = min(min_q, qf)

    # Also test the exact AM-GM inequality R_{1/2}^N(U; lam) <= (sqrt(D)/(2*sqrt(lam))) R_1^N(U; (1+1/D)*lam)
    # directly on [0,1]^2 (D=2) and [0,1]^4 (D=4).
    worst_amgm = 0.0
    for m in (1, 2):
        D = 2 * m
        lam_cap = 200.0 if m == 1 else 100.0
        em = unit_cube_neumann_eigs(D, (1.0 + 1.0 / D) * lam_cap + 1.0)
        for lam in np.linspace(1.0, lam_cap, 40):
            lhs = riesz_mean(em, float(lam), 0.5)
            rhs = (math.sqrt(D) / (2.0 * math.sqrt(float(lam)))) * riesz_mean(em, (1.0 + 1.0 / D) * float(lam), 1.0)
            assert lhs <= rhs * (1.0 + 1e-12)
            worst_amgm = max(worst_amgm, lhs / rhs)

    print(
        f"[PASS] check_regime_B_d2_half_order: D up to 1e7, q(D) in [{min_q:.6f}, {max_q:.6f}] (< 1.5); "
        f"max exact AM-GM ratio on [0,1]^2 and [0,1]^4 = {worst_amgm:.6f}"
    )


def main():
    check_telescoping()
    check_gamma_ratio_bounds()
    check_truncated_binomials()
    check_exact_cube_powers()
    check_regime_A1()
    check_regime_A2()
    check_regime_B_d2_half_order()
    print("ALL CHECKS PASSED: verify_riesz_and_regimes.py (7/7)")


if __name__ == "__main__":
    main()
