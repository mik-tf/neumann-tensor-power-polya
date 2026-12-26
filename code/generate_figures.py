"""Draw the three figures of the paper into ../figures as PDF and PNG."""
import math
from pathlib import Path
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import L_float, riesz_mean, synthetic_neumann_1d, unit_cube_neumann_eigs

OUT = Path(__file__).resolve().parent.parent / "figures"
OUT.mkdir(parents=True, exist_ok=True)

BLUE, ORANGE, GREEN, GREY = "#0072B2", "#D55E00", "#009E73", "#555555"
plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "cm",
    "font.size": 9.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "legend.frameon": False,
    "pdf.fonttype": 42,
})


def save(fig, name: str):
    for ext in ("pdf", "png"):
        meta = {"CreationDate": None} if ext == "pdf" else None
        fig.savefig(OUT / f"{name}.{ext}", dpi=220, bbox_inches="tight", metadata=meta)
    plt.close(fig)


def fig1_regimes():
    """Left: three regimes in the (n, Lambda) plane. Right: Regime A2 log-margin and ratio vs X."""
    fig, (ax, bx) = plt.subplots(1, 2, figsize=(7.0, 3.05))

    # Left: schematic three regimes with S_0 = 1, C_L = 1 (A = 1; plotted for n <= 10^4 for
    # visual clarity, below the n >= 16000 range where X >= 40 and (A2-4) hold simultaneously)
    n = np.logspace(1.0, 4.0, 300)
    lam_B = n ** 3
    lam_A1 = (n ** 3) / (np.log(n) ** 2)

    ax.fill_between(n, 1e0, lam_A1, color=BLUE, alpha=0.16, lw=0)
    ax.fill_between(n, lam_A1, lam_B, color=GREEN, alpha=0.22, lw=0)
    ax.fill_between(n, lam_B, 1e14, color=ORANGE, alpha=0.16, lw=0)
    ax.plot(n, lam_B, color="black", lw=1.35)
    ax.plot(n, lam_A1, color="black", lw=1.15, ls="--")

    ax.set(
        xscale="log",
        yscale="log",
        xlim=(1e1, 1e4),
        ylim=(1e0, 1e14),
        xlabel=r"number of factors $n$",
        ylabel=r"energy $\Lambda$",
    )
    ax.text(16, 4e11, "Regime B\none-factor slicing", va="center", fontsize=8.8)
    ax.text(260, 4e1, "Regime A1\nglobal Markov", va="center", fontsize=8.8)
    ax.annotate(
        "Regime A2\ntwo-point Markov",
        xy=(1.4e3, 4.5e8),
        xytext=(1.6e1, 3.5e8),
        fontsize=8.4,
        ha="left",
        va="center",
        arrowprops={"arrowstyle": "->", "color": GREY, "lw": 0.9},
    )
    ax.annotate(
        r"$\Lambda = A n^3$",
        xy=(1.5e2, 1.5e2 ** 3),
        xytext=(1.8e1, 4.0e5),
        fontsize=8.3,
        ha="left",
        va="center",
        arrowprops={"arrowstyle": "-", "color": GREY, "lw": 0.75},
    )
    ax.annotate(
        r"$\Lambda = n^3 / (C_L \ln n)^2$",
        xy=(1.2e3, (1.2e3 ** 3) / (math.log(1.2e3) ** 2)),
        xytext=(1.4e2, 4.0e4),
        fontsize=8.3,
        ha="left",
        va="center",
        arrowprops={"arrowstyle": "-", "color": GREY, "lw": 0.75},
    )

    # Right: Regime A2 certified margin ln(N_N/W) >= 0.96*X - ln(4*X) and upper/lower ratio 4*exp(0.1 - 0.16*X)
    X = np.linspace(40.0, 120.0, 300)
    log_margin = 0.96 * X - np.log(4.0 * X)
    up_lo = 4.0 * np.exp(0.1 - 0.16 * X)

    bx.plot(X, log_margin, color=BLUE, lw=1.6)
    bx.axvline(40.0, color=GREY, lw=0.9, ls=":")
    bx.set(
        xlim=(36.0, 120.0),
        ylim=(0.0, 120.0),
        xlabel=r"dimensionless parameter $X = \kappa_* S$",
        ylabel=r"certified $\ln(N_N / W)$ lower bound",
    )
    bx.annotate(
        r"$X = 40:\ \ln(N_N/W) > 33.3$",
        xy=(40.0, 0.96 * 40.0 - math.log(160.0)),
        xytext=(50.0, 16.0),
        fontsize=8.4,
        arrowprops={"arrowstyle": "->", "color": GREY, "lw": 0.9},
    )
    bx2 = bx.twinx()
    bx2.spines["top"].set_visible(False)
    bx2.spines["right"].set_color(ORANGE)
    bx2.tick_params(axis="y", colors=ORANGE)
    bx2.plot(X, np.log10(up_lo), color=ORANGE, lw=1.3, ls="--")
    bx2.set_ylabel(r"$\log_{10}(\mathrm{upper}/\mathrm{lower})$ bound", color=ORANGE, fontsize=9)
    bx2.set_ylim(-10.0, 0.0)
    bx2.axhline(-2.0, color=ORANGE, lw=0.8, ls=":")
    bx2.text(44.0, -1.45, r"$10^{-2}$ threshold", color=ORANGE, fontsize=8.3, ha="left")

    fig.tight_layout(w_pad=2.4)
    save(fig, "fig1_regimes")


def fig2_square_riesz():
    """Left: single-factor normalized boundary surplus on [0,1]^2. Right: R_1/R_1^cl for [0,1]^{2m}."""
    fig, (ax, bx) = plt.subplots(1, 2, figsize=(7.0, 3.05))

    # Left panel: unit square [0,1]^2 boundary surplus approaching kappa = 1
    e2 = unit_cube_neumann_eigs(2, 400.0)
    u_grid = np.linspace(1.0, 400.0, 600)
    surp = np.array([
        (riesz_mean(e2, float(u), 1.0) - L_float(1.0, 2) * (float(u) ** 2))
        / (L_float(1.0, 1) * (float(u) ** 1.5))
        for u in u_grid
    ])
    ax.plot(u_grid, surp, color=BLUE, lw=1.35)
    ax.axhline(1.0, color=ORANGE, lw=1.15, ls="--")
    ax.text(235.0, 0.80, r"asymptote $\kappa = |\partial\Omega|/4 = 1$", color=ORANGE, fontsize=8.4, ha="center")
    ax.annotate(
        r"$\mu_0 = 0$ divergence" "\n" r"($\propto u^{-1/2}$)",
        xy=(u_grid[6], surp[6]),
        xytext=(90.0, 3.25),
        fontsize=8.3,
        arrowprops={"arrowstyle": "->", "color": GREY, "lw": 0.85},
    )
    ax.set(
        xlim=(0.0, 400.0),
        ylim=(0.65, 4.5),
        xlabel=r"energy $u$",
        ylabel=r"$(R_1^N - R_1^{\mathrm{cl}}) / (L_{1,1} u^{3/2})$",
    )

    # Right panel: R_1^N([0,1]^{2m}; Lambda) / R_1^cl for m=1, 2, 3 on log y-scale
    lams = np.linspace(20.0, 120.0, 90)
    for m, col, ls in ((1, ORANGE, "-"), (2, BLUE, "-"), (3, GREEN, "--")):
        em = unit_cube_neumann_eigs(2 * m, 125.0)
        vals = np.array([
            riesz_mean(em, float(L), 1.0) / (L_float(1.0, 2 * m) * (float(L) ** (1.0 + m)))
            for L in lams
        ])
        bx.plot(lams, vals, color=col, ls=ls, lw=1.4, label=rf"$m={m}$ ($[0,1]^{{{2*m}}}$)")
    bx.axhline(1.0, color=GREY, lw=0.9, ls=":")
    bx.set(
        yscale="log",
        xlim=(20.0, 120.0),
        ylim=(0.85, 60.0),
        xlabel=r"energy $\Lambda$",
        ylabel=r"$R_1^N([0,1]^{2m}; \Lambda) / R_1^{\mathrm{cl}}([0,1]^{2m}; \Lambda)$",
    )
    bx.legend(loc="upper right", fontsize=8.5)

    fig.tight_layout(w_pad=2.4)
    save(fig, "fig2_square_riesz")


def fig3_healing():
    """Synthetic planar Neumann-type spectrum: violates for n=1, heals on (0, 20] for n=2, 3."""
    e1 = synthetic_neumann_1d(k_max=100, mu1=1.35, beta=0.6)
    s = e1[e1 <= 22.0]
    ev = {
        1: s,
        2: np.sort((s[:, None] + s[None, :]).ravel()),
        3: np.sort((s[:, None, None] + s[None, :, None] + s[None, None, :]).ravel()),
    }
    x = np.linspace(0.25, 20.0, 6000)

    fig, ax = plt.subplots(figsize=(5.8, 3.15))
    for n, col, ls in ((1, ORANGE, "-"), (2, BLUE, "-"), (3, GREEN, "--")):
        counts = np.searchsorted(ev[n], x, side="right")
        ratios = counts * math.factorial(n) / (x ** n)
        ratios_plot = np.minimum(ratios, 2.75)
        ax.plot(x, ratios_plot, color=col, ls=ls, lw=1.3, label=f"$n={n}$")

    ax.axhline(1.0, color=GREY, lw=0.95, ls=":")
    ax.annotate(
        r"$n=1$ dip $0.741$ at $1.35^-$",
        xy=(1.35, 1.0 / 1.35),
        xytext=(2.9, 0.83),
        fontsize=8.6,
        va="center",
        arrowprops={"arrowstyle": "->", "color": GREY, "lw": 0.9},
    )
    ax.set(
        xlim=(0.0, 20.0),
        ylim=(0.55, 2.65),
        xlabel=r"energy $\Lambda$",
        ylabel=r"count divided by $\Lambda^n / n!$",
    )
    ax.legend(loc="lower right", ncol=3, fontsize=8.6, handlelength=1.8, columnspacing=1.2)
    save(fig, "fig3_healing")


def main():
    fig1_regimes()
    fig2_square_riesz()
    fig3_healing()
    print("wrote", ", ".join(sorted(p.name for p in OUT.glob("fig*"))))


if __name__ == "__main__":
    main()
