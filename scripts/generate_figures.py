#!/usr/bin/env python3
"""
generate_figures.py — Publication-grade vector figures for Cycle 29
(ARR-2026-2D3BHGCZF59WRBFZ).
Run with OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python scripts/generate_figures.py
"""

import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.linalg import eigh

OUT_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "paper")


def hermitian_traceless_basis(N):
    basis = []
    for k in range(1, N):
        M = np.zeros((N, N), dtype=complex)
        for j in range(k):
            M[j, j] = 1.0
        M[k, k] = -k
        M /= np.sqrt(k * (k + 1))
        basis.append(M)
    for i in range(N):
        for j in range(i + 1, N):
            X = np.zeros((N, N), dtype=complex)
            X[i, j] = X[j, i] = 1.0 / np.sqrt(2)
            Y = np.zeros((N, N), dtype=complex)
            Y[i, j] = -1j / np.sqrt(2)
            Y[j, i] = 1j / np.sqrt(2)
            basis.append(X)
            basis.append(Y)
    return basis


def petz_mean_inv(p, q, kind):
    if abs(p - q) < 1e-13:
        return 1.0 / p
    if kind == "BKM":
        return (np.log(p) - np.log(q)) / (p - q)
    if kind == "SLD":
        return 2.0 / (p + q)
    if kind == "WY":
        return 4.0 / (np.sqrt(p) + np.sqrt(q)) ** 2
    if kind == "KMS":
        return 1.0 / np.sqrt(p * q)
    if kind == "HARM":
        return (p + q) / (2.0 * p * q)
    raise ValueError(kind)


def eval_reset(H_diag, tau0, Om, kind="BKM"):
    N = len(H_diag)
    H = np.diag(np.array(H_diag, dtype=float))
    E = np.array(H_diag, dtype=float)
    sigma = tau0 / (1.0 + 1j * Om * (E[:, None] - E[None, :]))
    basis = hermitian_traceless_basis(N)
    d = len(basis)
    negL = np.zeros((d, d))
    for a, Xa in enumerate(basis):
        LX = 1j * Om * (H @ Xa - Xa @ H) + Xa
        for b, Xb in enumerate(basis):
            negL[b, a] = np.real(np.trace(Xb @ LX))
    evals, U = eigh(sigma)
    Linv = np.zeros((N, N))
    for i in range(N):
        for j in range(N):
            Linv[i, j] = petz_mean_inv(evals[i], evals[j], kind)
    M = np.zeros((d, d))
    B_eig = [U.conj().T @ X @ U for X in basis]
    for a in range(d):
        Ja = Linv * B_eig[a]
        for b in range(a, d):
            M[a, b] = M[b, a] = np.real(np.sum(B_eig[b].conj() * Ja))
    evM, UM = eigh(M)
    Mh = UM @ np.diag(np.sqrt(evM)) @ UM.T
    Mmh = UM @ np.diag(1.0 / np.sqrt(evM)) @ UM.T
    A = Mh @ negL @ Mmh
    H_A = 0.5 * (A + A.T)
    K_A = 0.5 * (A - A.T)
    evH, UH = eigh(H_A)
    Hmh = UH @ np.diag(1.0 / np.sqrt(evH)) @ UH.T
    Curv = H_A + 0.5 * Hmh @ (H_A @ K_A - K_A @ H_A) @ Hmh
    Curv = 0.5 * (Curv + Curv.T)
    return evH[0], np.linalg.eigvalsh(Curv)[0]


def make_fig1():
    plt.rcParams.update({
        "font.size": 10,
        "axes.titlesize": 11.5,
        "axes.labelsize": 10.5,
        "legend.fontsize": 8.8,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.2, 4.6), dpi=220)

    # Panel (a): N=2 vs N=3,4 Jordan-Anomaly Dichotomy
    Oms = np.linspace(0.15, 16.0, 90)
    k2, k3, k4 = [], [], []
    a2, a3 = [], []
    tau2 = np.ones((2, 2), dtype=complex) / 2.0
    tau3 = np.ones((3, 3), dtype=complex) / 3.0
    tau4 = np.ones((4, 4), dtype=complex) / 4.0
    for Om in Oms:
        al, kb = eval_reset([0, 1], tau2, Om, "BKM")
        a2.append(al); k2.append(kb)
        al, kb = eval_reset([0, 1, 2], tau3, Om, "BKM")
        a3.append(al); k3.append(kb)
        _, kb = eval_reset([0, 1, 2, 3], tau4, Om, "BKM")
        k4.append(kb)

    ax1.axhline(0.0, color="#222222", lw=0.9)
    ax1.plot(Oms, a2, color="#1B4965", ls="--", lw=1.6, label=r"$N=2$: $\alpha_{\mathrm{loc}}\to 1$ (Clifford)")
    ax1.plot(Oms, k2, color="#1B998B", lw=2.5, label=r"$N=2$: $\kappa_{\mathrm{BKM}}\to \frac{2}{3} > 0$ (no collapse)")
    ax1.plot(Oms, a3, color="#7B2CBF", ls=":", lw=2.0, label=r"$N=3,4$: $\alpha_{\mathrm{loc}}\to \frac{1}{2}$ (Jordan deficit)")
    ax1.plot(Oms, k3, color="#D1495B", lw=2.4, label=r"$N=3$: $\kappa_{\mathrm{BKM}}\sim -\frac{1}{\sqrt{6}}\Omega$")
    ax1.plot(Oms, k4, color="#E07A5F", lw=2.4, label=r"$N=4$: $\kappa_{\mathrm{BKM}}\sim -\sqrt{\frac{5}{8}}\Omega$")
    # Asymptotic slope guides
    ax1.plot(Oms, -np.sqrt(1.0 / 6.0) * Oms + 0.72, color="#D1495B", ls="--", lw=1.1, alpha=0.6)
    ax1.plot(Oms, -np.sqrt(5.0 / 8.0) * Oms + 0.75, color="#E07A5F", ls="--", lw=1.1, alpha=0.6)
    ax1.annotate(r"Exact universal law ($N\geq 3$):" + "\n" + r"$\kappa_f(\Omega)\sim -\frac{\sqrt{N-2}}{2}\sqrt{\mathrm{Var}(H)}\,\Omega$",
                 xy=(11.5, -4.2), xytext=(7.2, -2.5),
                 bbox=dict(boxstyle="round,pad=0.35", fc="#FFF5F5", ec="#D1495B", alpha=0.94),
                 arrowprops=dict(arrowstyle="->", color="#D1495B", lw=1.2), fontsize=8.6, color="#8A1C2A")
    ax1.set_xlim(0, 16.0)
    ax1.set_ylim(-12.5, 1.5)
    ax1.set_xlabel(r"Rabi / coherent drive amplitude $\Omega$ ($\gamma = 1$, pure $\tau_0 = |+\rangle\langle +|$)")
    ax1.set_ylabel(r"Local curvature $\kappa_{\mathrm{BKM}}$ / MLSI $\alpha_{\mathrm{loc}}$")
    ax1.set_title(r"(a) Sharp $N=2$ Clifford vs. $N \geq 3$ Jordan Dichotomy")
    ax1.legend(loc="lower left", frameon=True, framealpha=0.94, fontsize=8.2)
    ax1.grid(alpha=0.22)

    # Panel (b): N=2 Petz Five-Metric Classification (T=0, T1=T2)
    Om_log = np.logspace(-2.2, 1.8, 300)
    r2 = 1.0 / (1.0 + 4.0 * Om_log ** 2)
    r = np.sqrt(r2)
    p = 0.5 * (1.0 + r)
    q = 0.5 * (1.0 - r)
    means = {
        "HARM": (2 * p * q / (p + q), "#1B4965", r"Harmonic ($f''(1)=-\frac{1}{2}$): $\kappa \equiv 1$"),
        "KMS": (np.sqrt(p * q), "#2A9D8F", r"KMS ($f''(1)=-\frac{1}{4}$): $\kappa \to \frac{3}{4}$"),
        "BKM": ((p - q) / (np.log(p) - np.log(q)), "#7B2CBF", r"BKM ($f''(1)=-\frac{1}{6}$): $\kappa \to \frac{2}{3}$"),
        "WY": (0.25 * (np.sqrt(p) + np.sqrt(q)) ** 2, "#E07A5F", r"Wigner-Yanase ($f''(1)=-\frac{1}{8}$): $\kappa \to \frac{5}{8}$"),
        "SLD": (0.5 * (p + q), "#C1121F", r"SLD ($f''(1)=0$): $1 - \sqrt{\frac{1+4\Omega^2}{3+16\Omega^2}} \to \frac{1}{2}$"),
    }
    for name, (m, col, lbl) in means.items():
        if name == "HARM":
            k = np.ones_like(Om_log)
        elif name == "SLD":
            k = 1.0 - np.sqrt((1.0 + 4.0 * Om_log ** 2) / (3.0 + 16.0 * Om_log ** 2))
        else:
            rh = np.sqrt((2.0 / (1.0 - r2)) * m)
            d = Om_log * (rh - 1.0 / rh)
            w = Om_log * (rh + 1.0 / rh)
            k = 1.0 - d * np.sqrt(1.0 + w ** 2 / (1.0 - d ** 2))
        ax2.plot(Om_log, k, color=col, lw=2.3, label=lbl)

    sharp_lb = 1.0 - 1.0 / np.sqrt(3.0)
    ax2.axhline(sharp_lb, color="#444444", ls=":", lw=1.4)
    ax2.text(0.012, sharp_lb - 0.042, r"Sharp Petz lower bound $1 - \frac{1}{\sqrt{3}} \approx 0.42265$",
             fontsize=8.5, color="#333333")
    ax2.set_xscale("log")
    ax2.set_xlim(10 ** (-2.2), 10 ** 1.8)
    ax2.set_ylim(0.35, 1.06)
    ax2.set_xlabel(r"Rabi drive $\Omega$ ($N=2$, $T=0$, $T_1=T_2$, $\gamma=1$)")
    ax2.set_ylabel(r"Petz-metric curvature $\kappa_f(\Omega)$")
    ax2.set_title(r"(b) $N=2$ Petz Classification: $\lim\kappa_f = 1 - (\frac{1}{2}+f''(1))\eta^2$")
    ax2.legend(loc="upper right", bbox_to_anchor=(0.99, 0.89), frameon=True, framealpha=0.95, fontsize=7.6)
    ax2.grid(alpha=0.22, which="both")

    plt.tight_layout(w_pad=2.2)
    for ext in ("pdf", "png"):
        fig.savefig(os.path.join(OUT_DIR, f"fig1_jordan_dichotomy_and_petz_n2.{ext}"), bbox_inches="tight")
    plt.close(fig)
    print("Saved fig1_jordan_dichotomy_and_petz_n2.{pdf,png}")


def make_fig2():
    plt.rcParams.update({
        "font.size": 10,
        "axes.titlesize": 11.5,
        "axes.labelsize": 10.5,
        "legend.fontsize": 8.6,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.2, 4.6), dpi=220)

    # Panel (a): Exact N-Dimensional Global MLSI Phase Transition (N=2 vs N>=3)
    # Plot I_inf(rho)/(2 D_inf(rho)) along the commuting family:
    #   N=2: p = (p0, 1-p0) as function of p0 in (0.05, 0.999)
    #   N=3: (1) symmetric family p = (p0, (1-p0)/2, (1-p0)/2) vs (2) skewed family p = (p0, 3(1-p0)/4, (1-p0)/4)
    #        which hits EXACT 1/2 at p0 = 1/3 (exact rational witness (1/3, 1/2, 1/6)!)
    p0 = np.linspace(0.06, 0.999, 600)

    # N=2
    m2 = np.abs(p0 - 0.5) > 2e-3
    p2 = p0[m2]
    I2 = (1.0 - p2) * np.log((1.0 - p2) / p2) + 2.0 * p2 - 1.0
    D2 = p2 * np.log(2.0 * p2) + (1.0 - p2) * np.log(2.0 * (1.0 - p2))
    r2_mlsi = I2 / (2.0 * D2)

    # N=3 symmetric
    m3 = np.abs(p0 - 1.0 / 3.0) > 2e-3
    p3s = p0[m3]
    q3s = 0.5 * (1.0 - p3s)
    I3s = (1.0 - p3s) * np.log(q3s / p3s) + 3.0 * p3s - 1.0
    D3s = p3s * np.log(3.0 * p3s) + (1.0 - p3s) * np.log(3.0 * q3s)
    r3_sym = I3s / (2.0 * D3s)

    # N=3 skewed (p1 = 3/4*(1-p0), p2 = 1/4*(1-p0)) -> passes through (1/3, 1/2, 1/6) at p0=1/3!
    p1 = 0.75 * (1.0 - p0)
    p2_sk = 0.25 * (1.0 - p0)
    I3sk = p0 * np.log(p0) + p1 * np.log(p1) + p2_sk * np.log(p2_sk) - np.log(p0) + 3.0 * p0 - 1.0
    D3sk = p0 * np.log(3.0 * p0) + p1 * np.log(3.0 * p1) + p2_sk * np.log(3.0 * p2_sk)
    r3_skew = I3sk / (2.0 * D3sk)

    # N=4 skewed (p1 = 1/2*(1-p0), p2 = 1/6*(1-p0), p3 = 1/3*(1-p0)) -> passes through (1/4, 3/8, 1/8, 1/4) at p0=1/4!
    q4a = 0.5 * (1.0 - p0)
    q4b = (1.0 / 6.0) * (1.0 - p0)
    q4c = (1.0 / 3.0) * (1.0 - p0)
    I4sk = p0 * np.log(p0) + q4a * np.log(q4a) + q4b * np.log(q4b) + q4c * np.log(q4c) - np.log(p0) + 4.0 * p0 - 1.0
    D4sk = p0 * np.log(4.0 * p0) + q4a * np.log(4.0 * q4a) + q4b * np.log(4.0 * q4b) + q4c * np.log(4.0 * q4c)
    r4_skew = I4sk / (2.0 * D4sk)

    ax1.axhline(0.5, color="#333333", ls="--", lw=1.2)
    ax1.axhline(1.0 / (2.0 * np.log(2.0)), color="#1B4965", ls=":", lw=1.4)
    ax1.plot(p2, r2_mlsi, color="#1B4965", lw=2.4, label=r"$N=2$: $\inf = \frac{1}{2\ln 2} \approx 0.7213$ ($p_0\to 1^-$)")
    ax1.plot(p3s, r3_sym, color="#7B2CBF", ls="--", lw=1.7, label=r"$N=3$ symmetric $(p_0, \frac{1-p_0}{2}, \frac{1-p_0}{2})$")
    ax1.plot(p0, r3_skew, color="#D1495B", lw=2.4, label=r"$N=3$ skewed: hits exact $\frac{1}{2}$ at $p_0 = \frac{1}{3}$")
    ax1.plot(p0, r4_skew, color="#2A9D8F", lw=2.1, label=r"$N=4$ skewed: hits exact $\frac{1}{2}$ at $p_0 = \frac{1}{4}$")
    ax1.scatter([1.0 / 3.0], [0.5], color="#D1495B", s=65, zorder=6)
    ax1.scatter([1.0 / 4.0], [0.5], color="#2A9D8F", s=60, zorder=6)
    ax1.annotate(r"Exact $\mathbb{Q}$ witness $\rho_* = \mathrm{diag}(\frac{1}{3},\frac{1}{2},\frac{1}{6})$" + "\n" + r"$I_\infty(\rho_*)/(2D_\infty(\rho_*)) = \frac{1}{2}$",
                 xy=(1.0 / 3.0, 0.5), xytext=(0.45, 0.42),
                 bbox=dict(boxstyle="round,pad=0.3", fc="#FFF5F5", ec="#D1495B", alpha=0.93),
                 arrowprops=dict(arrowstyle="->", color="#D1495B", lw=1.2), fontsize=8.4, color="#8A1C2A")
    ax1.set_xlim(0.05, 1.0)
    ax1.set_ylim(0.36, 1.55)
    ax1.set_xlabel(r"Overlap $p_0 = \langle\psi|\rho|\psi\rangle$ with pure target $\tau_0 = |\psi\rangle\langle\psi|$")
    ax1.set_ylabel(r"Asymptotic MLSI ratio $I_\infty(\rho) / (2 D_\infty(\rho))$")
    ax1.set_title(r"(a) Global MLSI Phase Transition: $\frac{1}{2\ln 2}$ ($N=2$) vs. $\frac{1}{2}$ ($N\geq 3$)")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.93, fontsize=8.0)
    ax1.grid(alpha=0.22)

    # Panel (b): Petz Universality in N=3 (all 5 metrics converge to identical Jordan slope -sqrt(13/18)!)
    Om_u = np.logspace(0.3, 2.7, 35)
    tau3 = np.ones((3, 3), dtype=complex) / 3.0
    H3g = [0, 1, 4]
    exact_sl = -np.sqrt(13.0 / 18.0)
    styles = [
        ("SLD", "#C1121F", "-", 2.4, r"SLD ($f''(1)=0$)"),
        ("WY", "#E07A5F", "--", 2.0, r"Wigner--Yanase ($f''(1)=-\frac{1}{8}$)"),
        ("BKM", "#7B2CBF", "-.", 2.1, r"BKM ($f''(1)=-\frac{1}{6}$)"),
        ("KMS", "#2A9D8F", ":", 2.3, r"KMS ($f''(1)=-\frac{1}{4}$)"),
        ("HARM", "#1B4965", "-", 1.7, r"Harmonic ($f''(1)=-\frac{1}{2}$)"),
    ]
    for kind, col, ls, lw, lbl in styles:
        slopes = [eval_reset(H3g, tau3, Om, kind)[1] / Om for Om in Om_u]
        ax2.plot(Om_u, slopes, color=col, ls=ls, lw=lw, label=lbl)

    ax2.axhline(exact_sl, color="#111111", ls="--", lw=1.3)
    ax2.text(3.0, exact_sl - 0.045, r"Universal Petz-invariant Jordan limit $-\sqrt{\frac{13}{18}} \approx -0.84984$",
             fontsize=8.6, color="#111111")
    ax2.set_xscale("log")
    ax2.set_xlim(2.0, 500.0)
    ax2.set_ylim(-0.92, -0.30)
    ax2.set_xlabel(r"Drive amplitude $\Omega$ ($N=3$, $H=\mathrm{diag}(0,1,4)$, $\tau_0 = |+\rangle\langle +|$)")
    ax2.set_ylabel(r"Normalized curvature $\kappa_f(\Omega) / \Omega$")
    ax2.set_title(r"(b) Petz-Metric Universality of $N=3$ Jordan Collapse")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.94, fontsize=8.2)
    ax2.grid(alpha=0.22, which="both")

    plt.tight_layout(w_pad=2.2)
    for ext in ("pdf", "png"):
        fig.savefig(os.path.join(OUT_DIR, f"fig2_global_mlsi_and_frechet_nontracial.{ext}"), bbox_inches="tight")
    plt.close(fig)
    print("Saved fig2_global_mlsi_and_frechet_nontracial.{pdf,png}")


if __name__ == "__main__":
    make_fig1()
    make_fig2()
