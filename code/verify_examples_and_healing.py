"""Verify exact cube Neumann Polya examples and the scoped synthetic healing illustration."""
import math
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import L_float, riesz_mean, synthetic_neumann_1d, unit_cube_neumann_eigs


def check_exact_cubes():
    """Verify strict Neumann Polya and Frank-Larson boundary coefficient on [0,1]^2 and [0,1]^3."""
    for d in (2, 3):
        lam_max = 500.0 if d == 2 else 1000.0
        eigs = unit_cube_neumann_eigs(d, lam_max)
        # Check infimum of N_N([0,1]^d; lam) / W([0,1]^d; lam) on (0, lam_max] at left limits
        # of every positive jump and at the final interval endpoint lam_max.
        pos_jumps = np.unique(eigs[eigs > 0.0])
        check_pts = np.unique(np.concatenate((pos_jumps, [lam_max])))
        inf_ratio = float("inf")
        inf_pt = 0.0
        for lam in check_pts:
            # Left limit N(lam^-) = count of eigenvalues strictly < lam (at most N(lam))
            n_left = int(np.searchsorted(eigs, lam, side="left"))
            w = L_float(0.0, d) * (float(lam) ** (0.5 * d))
            ratio = n_left / w
            assert ratio > 1.0
            if ratio < inf_ratio:
                inf_ratio = ratio
                inf_pt = float(lam)

        # Check Frank-Larson two-term normalized surplus at high energy: target kappa = |partial Omega|/4 = d/2
        target_kappa = 0.5 * d
        r1 = riesz_mean(eigs, lam_max, 1.0)
        r1_cl = L_float(1.0, d) * (lam_max ** (1.0 + 0.5 * d))
        emp_kappa = (r1 - r1_cl) / (L_float(1.0, d - 1) * (lam_max ** (1.0 + 0.5 * (d - 1))))
        assert abs(emp_kappa - target_kappa) / target_kappa < 0.12
        print(
            f"[PASS] check_exact_cubes (d={d}): tested {len(pos_jumps)} positive jumps plus endpoint Lambda={lam_max:.0f}; "
            f"inf N_N/W={inf_ratio:.6f} at Lambda={inf_pt:.4f}^-; "
            f"R_1 boundary coeff at {lam_max:.0f} is {emp_kappa:.4f} (asymptote {target_kappa:.4f})"
        )


def check_synthetic_healing():
    """Verify the synthetic planar Neumann-type spectrum on explicitly scoped finite ranges.

    Spectrum: mu_0 = 0, mu_1 = 1.35, mu_k = max(1.35, (sqrt(k + 0.09) - 0.3)^2) for k >= 2
    (Weyl term W_1(Lambda) = Lambda).
    Scope of this check:
      - Kroger inequality R_1(Lambda) > Lambda^2 / 2 tested on Lambda in (0, 500] at all 512
        distinct positive knots through 500 plus endpoint 500 (between knots R_1(Lambda) = a*Lambda - b
        with a > 0 and b >= 0, whose ratio derivative has sign 2*b - a*Lambda and thus no interior
        minimum; knot + endpoint check is exact on (0, 500]), supplemented by a 2000-point grid on [0.05, 500].
      - n = 1 violates Neumann Polya on (0, 20] (checked at every positive jump left-limit and
        endpoint 20) with infimum 1 / 1.35 = 0.740741 at Lambda = 1.35^-.
      - n = 2 heals across the tested finite range Lambda in (0, 20] (checked at every positive
        jump left-limit and endpoint 20).
      - n = 3 heals across the tested finite range Lambda in (0, 20] (checked at every positive
        jump left-limit and endpoint 20).
    """
    e1 = synthetic_neumann_1d(k_max=700, mu1=1.35, beta=0.6)
    # Verify Kroger on (0, 500] at all 512 distinct positive knots through 500 plus endpoint 500 (and a 2000-pt grid)
    pos_knots = np.unique(e1[(e1 > 0.0) & (e1 <= 500.0)])
    assert len(pos_knots) == 512
    knots = np.unique(np.concatenate((pos_knots, [500.0])))
    grid = np.linspace(0.05, 500.0, 2000)
    all_pts = np.unique(np.concatenate((knots, grid)))
    min_kroger = float("inf")
    min_kroger_lam = 0.0
    for lam in all_pts:
        r1 = riesz_mean(e1, float(lam), 1.0)
        r1_cl = 0.5 * float(lam) * float(lam)
        assert r1 > r1_cl
        ratio = r1 / r1_cl
        if ratio < min_kroger:
            min_kroger = ratio
            min_kroger_lam = float(lam)

    # n = 1, 2, 3 full jump-and-20 sweep on explicit tested range Lambda in (0, 20]
    lam_limit = 20.0
    s = e1[e1 <= lam_limit + 1e-12]
    e2 = np.sort((s[:, None] + s[None, :]).ravel())
    e2 = e2[e2 <= lam_limit + 1e-12]

    e3_list = (s[:, None, None] + s[None, :, None] + s[None, None, :]).ravel()
    e3 = np.sort(e3_list[e3_list <= lam_limit + 1e-12])

    inf_ratios = {}
    for n, en in ((1, s), (2, e2), (3, e3)):
        # Infimum of N_n(Lambda) / (Lambda^n / n!) on (0, lam_limit] occurs at positive jump left-limits or lam_limit.
        jumps = np.unique(np.concatenate((en[en > 0.0], [lam_limit])))
        worst = float("inf")
        worst_lam = 0.0
        for lam in jumps:
            cnt = int(np.searchsorted(en, lam, side="left"))
            w = (float(lam) ** n) / math.factorial(n)
            ratio = cnt / w
            if ratio < worst:
                worst = ratio
                worst_lam = float(lam)
        if n == 1:
            assert worst < 1.0 and abs(worst - 1.0 / 1.35) < 1e-12
        else:
            assert worst > 1.0
        inf_ratios[n] = (worst, worst_lam)

    print(
        f"[PASS] check_synthetic_healing (scoped to Lambda in (0, 20] for n=1,2,3; all {len(pos_knots)} distinct positive knots plus endpoint 500 on (0, 500] for R_1): "
        f"min R_1/R_1^cl={min_kroger:.6f} at Lambda={min_kroger_lam:.4f}; "
        f"n=1 inf ratio={inf_ratios[1][0]:.6f} at Lambda={inf_ratios[1][1]:.4f}^-; "
        f"n=2 inf ratio={inf_ratios[2][0]:.6f} at Lambda={inf_ratios[2][1]:.4f}^-; "
        f"n=3 inf ratio={inf_ratios[3][0]:.6f} at Lambda={inf_ratios[3][1]:.4f}^-"
    )


def main():
    check_exact_cubes()
    check_synthetic_healing()
    print("ALL CHECKS PASSED: verify_examples_and_healing.py (3/3)")


if __name__ == "__main__":
    main()
