"""Shared spectral and special-function helpers for Neumann tensor-power Polya checks."""
from fractions import Fraction
import math

import mpmath as mp
import numpy as np


def L_float(gamma: float, m: int) -> float:
    """Semiclassical Riesz constant L_{gamma, m} = Gamma(gamma+1) / ((4*pi)^(m/2) Gamma(gamma+1+m/2))."""
    return math.exp(
        math.lgamma(gamma + 1.0)
        - 0.5 * m * math.log(4.0 * math.pi)
        - math.lgamma(gamma + 1.0 + 0.5 * m)
    )


def L_mp(gamma, m: int):
    """High-precision semiclassical Riesz constant L_{gamma, m} using mpmath."""
    g = mp.mpf(gamma)
    return mp.gamma(g + 1) / ((4 * mp.pi) ** (mp.mpf(m) / 2) * mp.gamma(g + 1 + mp.mpf(m) / 2))


def gamma_half_int_ratio(num_twice: int, den_twice: int) -> Fraction:
    """Exact rational value of Gamma(num_twice/2) / Gamma(den_twice/2) when parity matches."""
    if (num_twice - den_twice) % 2 != 0:
        raise ValueError("Gamma arguments must differ by an integer")
    if num_twice == den_twice:
        return Fraction(1, 1)
    if num_twice > den_twice:
        prod = Fraction(1, 1)
        k = den_twice
        while k < num_twice:
            prod *= Fraction(k, 2)
            k += 2
        return prod
    return Fraction(1, 1) / gamma_half_int_ratio(den_twice, num_twice)


def unit_cube_neumann_eigs(dim: int, max_lambda: float) -> np.ndarray:
    """Exact Neumann eigenvalues of [0, 1]^dim up to max_lambda, sorted with multiplicity.

    Eigenvalues are pi^2 * (k_1^2 + ... + k_dim^2) with integers k_i >= 0.
    """
    pi2 = math.pi * math.pi
    kmax = int(math.floor(math.sqrt(max_lambda / pi2))) + 1
    sq = np.arange(0, kmax + 1, dtype=np.int64) ** 2
    sums = np.array([0], dtype=np.int64)
    limit_int = int(math.floor(max_lambda / pi2 + 1e-12))
    for _ in range(dim):
        cand = (sums[:, None] + sq[None, :]).ravel()
        sums = cand[cand <= limit_int]
    eigs = np.sort(sums.astype(np.float64) * pi2)
    return eigs[eigs <= max_lambda + 1e-12]


def riesz_mean(eigs: np.ndarray, lam: float, gamma: float) -> float:
    """Exact Riesz mean R_gamma(eigs; lam) = sum (lam - mu)_+^gamma."""
    if gamma == 0.0:
        return float(np.searchsorted(eigs, lam, side="right"))
    diff = lam - eigs[eigs < lam]
    if diff.size == 0:
        return 0.0
    if gamma == 1.0:
        return float(np.sum(diff))
    return float(np.sum(diff ** gamma))


def synthetic_neumann_1d(k_max: int = 800, mu1: float = 1.35, beta: float = 0.6) -> np.ndarray:
    """Synthetic planar Neumann-type spectrum with Weyl term Lambda and positive boundary drift.

    mu_0 = 0, mu_1 = mu1, and for k >= 2: mu_k = max(mu1, (sqrt(k + (beta/2)^2) - beta/2)^2)
    so that mu_k + beta * sqrt(mu_k) = k for all k >= 3 and there is a gap (0, mu1) with N_1 = 1.
    """
    ks = np.arange(2, k_max + 1, dtype=np.float64)
    half_b = 0.5 * beta
    tail = np.maximum(mu1, (np.sqrt(ks + half_b * half_b) - half_b) ** 2)
    eigs = np.concatenate(([0.0, mu1], tail))
    eigs.sort()
    return eigs
