#!/usr/bin/env python3
"""
reproduce_numerics.py — Reproducible numerical benchmarks for Cycle 29
(ARR-2026-2D3BHGCZF59WRBFZ): Tables 1-3 in paper/paper.tex.
Run with OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python scripts/reproduce_numerics.py
"""

import numpy as np
from scipy.linalg import eigh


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


def petz_metric_matrix(sigma, basis, kind):
    evals, U = eigh(sigma)
    N = len(evals)
    Linv = np.zeros((N, N))
    for i in range(N):
        for j in range(N):
            Linv[i, j] = petz_mean_inv(evals[i], evals[j], kind)
    d = len(basis)
    M = np.zeros((d, d))
    B_eig = [U.conj().T @ X @ U for X in basis]
    for a in range(d):
        Ja = Linv * B_eig[a]
        for b in range(a, d):
            M[a, b] = M[b, a] = np.real(np.sum(B_eig[b].conj() * Ja))
    return M


def eval_driven_reset(H_diag, tau0, Om, kind="BKM", gamma=1.0):
    N = len(H_diag)
    H = np.diag(np.array(H_diag, dtype=float))
    # Exact NESS in H-eigenbasis: (gamma + i*Om*(E_j - E_k)) * sigma_{jk} = gamma * (tau0)_{jk}
    E = np.array(H_diag, dtype=float)
    sigma = gamma * tau0 / (gamma + 1j * Om * (E[:, None] - E[None, :]))
    basis = hermitian_traceless_basis(N)
    d = len(basis)
    negL = np.zeros((d, d))
    for a, Xa in enumerate(basis):
        LX = 1j * Om * (H @ Xa - Xa @ H) + gamma * Xa
        for b, Xb in enumerate(basis):
            negL[b, a] = np.real(np.trace(Xb @ LX))
    M = petz_metric_matrix(sigma, basis, kind)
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


def main():
    print("=== TABLE 1: SHARP N=2 vs. N=3,4 JORDAN-ANOMALY DICHOTOMY (BKM, PURE tau0=|+><+|) ===")
    models = [
        ("N=2, H=diag(0,1)", [0, 1]),
        ("N=3, H=diag(0,1,2)", [0, 1, 2]),
        ("N=3, H=diag(0,1,4)", [0, 1, 4]),
        ("N=4, H=diag(0,1,2,3)", [0, 1, 2, 3]),
    ]
    for label, Hd in models:
        N = len(Hd)
        tau0 = np.ones((N, N), dtype=complex) / N
        varH = np.mean(np.array(Hd, float) ** 2) - np.mean(np.array(Hd, float)) ** 2
        slope = -0.5 * np.sqrt(N - 2) * np.sqrt(varH)
        print(f"\n[{label}] Var(H)={varH:.6f}, exact slope = {slope:.6f}")
        for Om in [1.0, 5.0, 20.0, 100.0, 500.0]:
            al, kb = eval_driven_reset(Hd, tau0, Om, "BKM")
            print(f"  Om={Om:5.1f}: alpha_loc={al:9.6f}, kappa_BKM={kb:12.6f}, kappa/Om={kb/Om:10.6f}")

    print("\n=== TABLE 2: N=2 PETZ FIVE-METRIC CLASSIFICATION (T=0, T1=T2, H=Om*sigma_x, gamma=1) ===")
    tau2 = np.ones((2, 2), dtype=complex) / 2.0
    print(f"{'Om':>6s} | {'SLD':>9s} | {'WY':>9s} | {'BKM':>9s} | {'KMS':>9s} | {'HARM':>9s}")
    for Om in [0.01, 0.1, 0.25, 0.5, 1.0, 5.0, 50.0, 500.0]:
        vals = [eval_driven_reset([-1, 1], tau2, Om, k)[1] for k in ("SLD", "WY", "BKM", "KMS", "HARM")]
        print(f"{Om:6.2f} | " + " | ".join(f"{v:9.6f}" for v in vals))

    print("\n=== TABLE 3: N=3 PETZ UNIVERSALITY AT Om=500 (H=diag(0,1,4), tau0=|+><+|) ===")
    tau3 = np.ones((3, 3), dtype=complex) / 3.0
    exact_slope = -np.sqrt(13.0 / 18.0)
    print(f"Exact universal Jordan slope = -sqrt(13/18) = {exact_slope:.8f}")
    for k in ("SLD", "WY", "BKM", "KMS", "HARM"):
        al, kb = eval_driven_reset([0, 1, 4], tau3, 500.0, k)
        print(f"  {k:4s}: alpha_loc(500)={al:.6f}, kappa(500)/500={kb/500.0:.6f}")


if __name__ == "__main__":
    main()
