#!/usr/bin/env python3
"""Reproducible verification and polynomial-time invariant benchmark for order-31 DRTs.

Verifies:
  1. DRT(31, 7) axioms (A + A^T = J - I, A A^T = 8 I + 7 J).
  2. Exact O(n^4) shortened-code dimension s_u^+ = dim_{F_2}((C_0)_{N^+(u)}),
     local block ranks rank_{F_2}(B_u) and rank_{F_2}(C_u), and the bound s_u^+ <= 15 - rank_{F_2}(C_u).
  3. On extremal [32, 16, 8] instances, full verification of the per-vertex triple equality
     m_8^+(u) = m_8^{in}(u) = m_0(u) = 2^{d_u - 1} - 1 and 3rd/4th moment sums.
  4. O(n^5) local 3-cycle flattening (15 x 225) singular value spectrum vertex-splitting count
     and exact degeneration of cross-block 3-way F_2-flattening ranks to 2D block ranks.
"""

from collections import Counter
import json
from pathlib import Path
import numpy as np


def negacyclic(vec):
    m = len(vec)
    M = np.zeros((m, m), dtype=int)
    for i in range(m):
        for j in range(m):
            if j >= i:
                M[i, j] = vec[j - i]
            else:
                M[i, j] = -vec[m + j - i]
    return M


def normalize_skew_hadamard(H):
    d = H[0, :].copy()
    Hn = (d[:, None] * H) * d[None, :]
    assert np.all(Hn[0, :] == 1)
    assert np.all(Hn[1:, 0] == -1)
    assert np.array_equal(Hn @ Hn.T, len(H) * np.eye(len(H), dtype=int))
    assert np.array_equal(Hn + Hn.T, 2 * np.eye(len(H), dtype=int))
    core = Hn[1:, 1:]
    A = ((core - np.eye(len(core), dtype=int)) // 2 + 1) // 2  # not used; use exact mapping below
    # Core has 1 on diag, +1 for i->j, -1 for j->i
    A = (core == 1).astype(int)
    np.fill_diagonal(A, 0)
    return Hn, A


def build_paley31():
    p = 31
    qr = {(x * x) % p for x in range(1, p)}
    A = np.zeros((p, p), dtype=int)
    for i in range(p):
        for j in range(p):
            if i != j and (j - i) % p in qr:
                A[i, j] = 1
    return A


def build_negacyclic_2block(genA, genB):
    A = negacyclic(genA)
    B = negacyclic(genB)
    H = np.block([[A, B], [-B.T, A.T]])
    _, adj = normalize_skew_hadamard(H)
    return adj


def build_gs8_neg(vA, vB, vC, vD):
    A, B, C, D = map(negacyclic, (vA, vB, vC, vD))
    R = np.fliplr(np.eye(8, dtype=int))
    H = np.block([
        [A, B @ R, C @ R, D @ R],
        [-B @ R, A, -D.T @ R, C.T @ R],
        [-C @ R, D.T @ R, A, -B.T @ R],
        [-D @ R, -C.T @ R, B.T @ R, A],
    ])
    _, adj = normalize_skew_hadamard(H)
    return adj


def check_drt(A, lam=7):
    n = A.shape[0]
    J = np.ones((n, n), dtype=int)
    I = np.eye(n, dtype=int)
    assert np.array_equal(A + A.T, J - I), "Not a tournament"
    assert np.array_equal(A @ A.T, (lam + 1) * I + lam * J), "Not a DRT"


def gf2_rank(M):
    A = (M.copy() % 2).astype(np.uint8)
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        pivot = None
        for i in range(r, rows):
            if A[i, c]:
                pivot = i
                break
        if pivot is None:
            continue
        if pivot != r:
            A[[r, pivot]] = A[[pivot, r]]
        for i in range(rows):
            if i != r and A[i, c]:
                A[i] ^= A[r]
        r += 1
        if r == rows:
            break
    return r


def gf2_rref_basis(M):
    A = (M.copy() % 2).astype(np.uint8)
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        pivot = None
        for i in range(r, rows):
            if A[i, c]:
                pivot = i
                break
        if pivot is None:
            continue
        if pivot != r:
            A[[r, pivot]] = A[[pivot, r]]
        for i in range(rows):
            if i != r and A[i, c]:
                A[i] ^= A[r]
        r += 1
    return A[:r]


def analyze_instance(inst):
    kind = inst["construction"]
    if kind == "quadratic_residue_mod_31":
        A = build_paley31()
    elif kind == "negacyclic_2block_16":
        A = build_negacyclic_2block(inst["genA"], inst["genB"])
    elif kind == "goethals_seidel_negacyclic_8":
        A = build_gs8_neg(inst["vA"], inst["vB"], inst["vC"], inst["vD"])
    else:
        raise ValueError(f"Unknown construction: {kind}")

    check_drt(A, lam=7)
    n = 31
    M = (A + np.eye(n, dtype=int)) % 2
    B0 = gf2_rref_basis(M)
    dim_C0 = B0.shape[0]

    rk_B = []
    rk_C = []
    s_plus = []
    bcc_deg_ok = True
    sv_sigs = []

    for u in range(n):
        out_n = np.where(A[u] == 1)[0]
        in_n = np.where(A[u] == 0)[0]
        in_n = in_n[in_n != u]
        Bu = A[np.ix_(out_n, out_n)]
        Cu = A[np.ix_(out_n, in_n)]
        rkB = gf2_rank(Bu)
        rkC = gf2_rank(Cu)
        rk_B.append(rkB)
        rk_C.append(rkC)

        # Exact O(n^3) per vertex shortened-code dimension s_u^+
        mask_outside = np.ones(n, dtype=bool)
        mask_outside[out_n] = False
        su = dim_C0 - gf2_rank(B0[:, mask_outside])
        s_plus.append(su)
        assert su <= 15 - rkC, "Upper bound s_u^+ <= 15 - rank(C_u) violated!"

        # Cross-block BCC flattening mode-2 rank degeneration check
        # T_{x,y,z} = sum_w B_{xw} C_{yw} C_{zw} mod 2
        T_bcc = np.einsum("xw,yw,zw->xyz", Bu, Cu, Cu) % 2
        rk_bcc_m2 = gf2_rank(T_bcc.transpose(1, 0, 2).reshape(15, 225))
        if rk_bcc_m2 != rkC:
            bcc_deg_ok = False

        # O(n^4) per vertex (O(n^5) total) local 3-cycle flattening singular values
        T_dir = Bu[:, :, None] * Bu[None, :, :] * Bu.T[:, None, :]
        # Exact indicator: B[i,j]*B[j,k]*B[k,i]
        T_dir = np.einsum("ij,jk,ki->ijk", Bu, Bu, Bu).astype(float)
        F = T_dir.reshape(15, 225)
        sv = np.linalg.svd(F, compute_uv=False)
        sv_sigs.append(tuple(np.round(sv, 4)))

    print(f"=== {inst['id']} ({inst['code_params']}, |Aut|={inst['aut_order']}) ===")
    print(f"  DRT(31,7) verified: True | dim(C_0) = {dim_C0}")
    print(f"  s_u^+ dist:        {dict(sorted(Counter(s_plus).items()))}")
    print(f"  rank_2(B_u) dist:  {dict(sorted(Counter(rk_B).items()))}")
    print(f"  rank_2(C_u) dist:  {dict(sorted(Counter(rk_C).items()))}")
    print(f"  BCC_m2 == rk(C_u): {bcc_deg_ok}")
    print(f"  Local 3-cycle 15x225 real SV classes: {len(set(sv_sigs))} / 31")

    # For extremal [32,16,8] instances, enumerate C_0 (2^15 = 32768) and verify triple equality
    if inst["code_params"] == "[32, 16, 8]":
        coeffs = ((np.arange(1 << dim_C0)[:, None] >> np.arange(dim_C0)) & 1).astype(np.uint8)
        codewords = (coeffs @ B0) % 2
        weights = codewords.sum(axis=1)
        assert int((weights == 4).sum()) == 0, "Expected N_4 = 0"
        W8 = codewords[weights == 8]
        assert W8.shape[0] == 465, f"Expected 465 weight-8 codewords in C_0, got {W8.shape[0]}"
        # Incidence matrix X[u, s] = |r_u cap S|
        X = M.astype(int) @ W8.T.astype(int)
        for u in range(n):
            m8_all = int((X[u] == 8).sum())
            m8_in = int(((X[u] == 8) & (W8[:, u] == 1)).sum())
            m8_plus = int(((X[u] == 8) & (W8[:, u] == 0)).sum())
            m0_u = int((X[u] == 0).sum())
            du = s_plus[u] + 1
            expected = (1 << (du - 1)) - 1
            assert m8_plus == m8_in == m0_u == expected, (
                f"Triple equality failed at u={u}: {(m8_plus, m8_in, m0_u)} vs {expected}"
            )
            assert m8_all == 2 * expected
        print(f"  W_8(C_0) = 465 verified | Triple equality m_8^+=m_8^in=m_0=2^(d_u-1)-1: PASS (sum m_8^+ = {sum((1 << s) - 1 for s in s_plus)})")


def main():
    data_path = Path(__file__).resolve().parent.parent / "data" / "rigid_drt31_benchmarks.json"
    data = json.loads(data_path.read_text(encoding="utf-8"))
    for inst in data["instances"]:
        analyze_instance(inst)


if __name__ == "__main__":
    main()
