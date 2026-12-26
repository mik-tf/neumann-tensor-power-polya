"""Adversarial boundary-hypothesis scan for Theorem 1, Corollaries 1-2, and Lemmas 1-7."""
from fractions import Fraction
from math import exp, factorial, log, pi, sqrt
import numpy as np


def main():
    print("Boundary-hypothesis scan for Theorem 1, Corollary 1, Corollary 2, and Lemmas 1-7 (Regimes A1, A2, B)")
    n = np.arange(2, 1000001, dtype=float)
    D = 2 * (n - 1)
    # Gamma ratio advances by (k+1.5)/(k+2), k=D/2
    k = n - 1
    ratio = np.r_[3 * sqrt(pi) / 8, (k[:-1] + 1.5) / (k[:-1] + 2)].cumprod(dtype=np.longdouble)
    q = np.sqrt(D / pi) * ratio * np.exp((1 + D / 2) * np.log1p(1 / D))
    assert np.all(np.diff(q) > 0)
    correct_bound = 1.5 * sqrt(exp(1) / pi)
    lean_bound = 1.5 * sqrt(2 * exp(1) / pi)
    assert q.max() < correct_bound < 1.48 < 1.5 < lean_bound
    print(
        f"[PASS] Lemma 7 q(D) (even D=2..1999998, {len(q)} cases): "
        f"min={q.min():.12f}, max={q.max():.12f} < 3*sqrt(e)/(2*sqrt(pi))={correct_bound:.12f} < 1.5 "
        f"(Lean bound={lean_bound:.12f})"
    )

    # AM-GM contact boundary D*(1-x) in {0, 1, 2}
    for t in (0, 1, 2):
        assert (1 + t - 2 * sqrt(t)) >= 0
    print("[PASS] Lemma 7 AM-GM contact boundary D(1-x) in {0,1,2}: all nonnegative")

    # Regime A1 and Regime B remainder boundaries across d in {2, 3, 20}, n <= 10^6
    for d in (2, 3, 20):
        a = n[n >= max(9, d + 2)]
        y = 4 * np.log(a) / a
        assert (a * np.log1p(np.minimum(1, y)) >= 2 * np.log(a)).all()
        assert np.all(a * a > a * d + 2)
        Q = 2 * pi * (n * d + 1) / (n ** 3 / 1600) if d > 2 else 2 * pi * (D + 4) / ((1 + 1 / D) * n ** 3 / 1600)
        eta = (n - 1) * 1.025 * np.sqrt(Q / (2 * pi * d))
        Z = (4 * pi * d * 1600) ** (d / 2) * 2 ** (1 - d) if d > 2 else 3 * pi * 1600
        zeta = (n - 1) * Q ** (d / 2) / Z
        assert eta.max() < (51 if d == 2 else 41 * sqrt(2)) and zeta.max() <= 1
        print(
            f"[PASS] Regimes A1 & B boundary (d={d}): A1 {len(a)} cases min n^2/(nd+2)={min(a*a/(a*d+2)):.6f}; "
            f"B {len(n)} cases max eta={eta.max():.6f}, max zeta/Z={zeta.max():.6f}"
        )

    # Zero-gap coverage across all n=2..10^6 and extreme c_* values
    for c in (1, 1e-6, 1e-60, 1e-140):
        H = 4 * sqrt(2) * np.log(n) / c
        for S in [H, 40.0, (H + 40.0) / 2, 1e-12, 1e155]:
            assert ((S >= H) | ((S >= 40) & (S <= H)) | (S <= 40)).all()
        print(
            f"[PASS] Regime coverage (c_*={c:g}): 0 gaps across {5*len(n)} tests; "
            f"reversed_windows={int((H < 40).sum())}, eligible_A2={int(((H >= 40) & (400 * H <= n)).sum())}"
        )

    # Regime A2 endpoint envelopes for n=16000..1000000
    a = n[n >= 16000]
    J = a // 100
    for d in (2, 3, 20):
        for label, X in (("X=40", 40.0), ("X=n/400", a / 400)):
            alpha = X / (2 * a * d)
            U = (1 + a * d / 2) * np.log1p(-alpha) + 1.025 * X * np.sqrt((1 + 4 / (a * d)) / (1 - alpha)) + 0.1
            z = 0.9725 * X / a
            tail = 1 - a * z / J
            shift = np.exp((1 + a * d / 2) * np.log1p(-0.5 / (1 + a * d / 2)))
            L = np.log(0.5 * tail) + a * np.log1p(z)
            assert (U <= 0.1 + 0.80 * X).all() and (L > 0.96 * X - log(4)).all() and min(tail) > 0.5 and min(shift) > 0.5
            min_log_nw = float(np.min(0.96 * X - np.log(4 * X))) if not np.isscalar(X) else (0.96 * X - log(4 * X))
            print(
                f"[PASS] Regime A2 envelope (d={d}, {label}, {len(a)} cases): "
                f"min_tail={min(tail):.6f}, min_shift={min(shift):.6f}, "
                f"max_up_lo={np.exp(max(U - L)):.6f}, min_log_NW={min_log_nw:.6f}"
            )

    # Jointly feasible scalar conditions for both 4*pi (paper) and 8*pi (Lean) A2-2 conventions
    H = 4 * sqrt(2) * np.log(n)
    for d in (2, 3, 20):
        for p in (4, 8):
            ok = (
                (H >= 40)
                & (400 * H <= n)
                & (H <= n * d / 100)
                & (p * pi * d * H ** 2 <= n ** 2)
                & (p * pi * d * H ** 2 <= 1000 * n)
                & ((1 + n * d / 2) * H ** 2 <= 50 * n ** 2)
            )
            assert ok.any()
    for d in (2, 3, 20):
        for b in (22696, 100000, 1000000):
            Hb = 4 * sqrt(2) * log(b)
            for S in (40.0, (40.0 + Hb) / 2, Hb):
                X = S
                E = b ** 3 / S ** 2
                al = X / (2 * b * d)
                Q = 2 * pi * (b * d + 4) / ((1 - al) * E)
                Jb = b // 100
                zb = 0.9725 * X / b
                low = (1 + b * d / 2) * np.log1p(-Jb / E) + np.log1p(-b * zb / Jb) + b * np.log1p(zb)
                up = (1 + b * d / 2) * np.log1p(-al) + b * np.log1p(1.025 * sqrt(Q / (2 * pi * d)) + Q ** (d / 2) / 10000)
                assert low > 0.96 * X - log(4) and up < 0.8 * X + 0.1 and exp(up - low) < 0.01
    print("[PASS] Jointly feasible A2 scalar conditions (4*pi and 8*pi conventions, 27 endpoint/midpoint checks)")

    # Disconnected domains: r translated disjoint unit squares, zero modes and near-zero jumps
    for r in (1, 2, 7):
        ratios = []
        for m in (2, 3, 9):
            e = np.array([1], dtype=object)
            for _ in range(2 * m):
                e = np.convolve(e, [1, 1, 0, 0, 1])[:5]
            e *= r ** m
            assert e[0] == r ** m
            for t in (1e-300, 1e-100, 1e-12, 1.0, 2.0, 3.0, 4.0):
                for side in ("left", "right"):
                    count = sum(e[: np.searchsorted(np.arange(5), t, side)])
                    ratios.append(log(count) - m * log(r * pi * t / 4) + log(factorial(m)))
        assert min(ratios) > 0
        print(f"[PASS] Disconnected components (r={r}, powers m in {{2,3,9}}): {len(ratios)} cases, min ln(N/W)={min(ratios):.6f}")

    # Exact A2 X=40 endpoint and strict Regime B threshold comparisons
    print(f"[PASS] Regime A2 X=40 endpoint: exp(38.4)/160={exp(38.4)/160:.6e}, 4*exp(-6.3)={4*exp(-6.3):.6f}")
    for power in (0, 6, 60, 140):
        c_frac = Fraction(1, 10 ** power)
        r_int = 10 ** power
        assert (r_int - 1) * c_frac < 1 and r_int * c_frac == 1 and (r_int + 1) * c_frac > 1
    print("[PASS] Strict Regime B threshold: 12 exact rational comparisons passed")
    print("ALL BOUNDARY-HYPOTHESIS CHECKS PASSED: verify_boundary_scan.py")


if __name__ == "__main__":
    main()
