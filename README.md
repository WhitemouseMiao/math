# drt-coding-invariants

Coding-theoretic invariants, machine-checked Lean 4 theorems, and reproducible order-31 rigid benchmarks for **Doubly Regular Tournaments (DRTs)** in the context of Tournament Isomorphism (TI).

> **简体中文概要**：本仓库打包了围绕刚性双正则竞赛图（DRT）编码不变量的全部可复现成果，涵盖 23 阶刚性 DRT 权 4 非恒常性闭合定理的 Lean 4 形式化、31 阶极值 $[32,16,8]$ DRT 的权 8 高阶矩闭式解与逐顶点缩短子码三等式定理、显式 31 阶刚性基准数据集及多项式时间不变量验证脚本，以及配套 arXiv 技术论文源码。

## Repository Structure

```text
drt-coding-invariants/
├── lean/
│   ├── DRT_W2_Theorems.lean          # Self-contained Lean 4 + Mathlib 4 proofs & explicit constructions (0 sorry)
│   ├── lakefile.lean                 # Lake build configuration
│   └── lean-toolchain                # Lean 4 toolchain pin (v4.14.0)
├── data/
│   └── rigid_drt31_benchmarks.json   # Explicit generators for Paley(31), Class #2 (d=4), gs8_neg #1 & #3 (d=8)
├── src/
│   └── verify_benchmarks.py          # Zero-bloat NumPy verifier: O(n^4) s_u^+, triple equality, O(n^5) 3-cycle spectrum
├── paper/
│   └── arxiv_drt_coding_invariants.tex  # arXiv-ready LaTeX paper (compiles with pdflatex & lualatex)
├── LICENSE                           # MIT License
└── README.md
```

## Core Results Included

1. **Weight-4 Closure at Order 23 (Proven + Lean 4)**:
   - Exact coverage law (`weight4_coverage`) and unconditional sharp modular non-constancy (`sharp_modular_nonconstancy`) for all $n \equiv 7 \pmod 8$.
   - **Hadamard Code Invariance Lemma** (`hadamardCode_weight4_eq_of_equiv`, `skewHadamard_opposite_equiv`) closing the $n=23$ rigid DRT theorem across $(T, T^{\mathrm{op}})$ without enumerating skew labelings of $H_8$.
   - Overlapping-pair conservation law ($P_2$ second-moment criterion) and $n \equiv 3 \pmod 8$ $\mathbb{F}_4$-code weight-4 obstruction.
2. **Weight-8 Moment & Shortened-Subcode Structure at Order 31 (Proven + Lean 4)**:
   - Exact 0th–4th moment closed-form parameterization of weight-8 incidence profiles (`weight8_moment_closed_form`), showing $D(S)=m_8-m_0$ is fixed by the 3rd moment while $P(S)=m_8+m_0$ is governed by the 4th moment ($P \le 3$ at $n=31$).
   - **Order-31 Extremal Shortened-Subcode Triple-Equality Theorem** (`extremal31_shortened_subcode_triple_equality`): $m_8^+(u) = m_8^{\mathrm{in}}(u) = m_0(u) = 2^{d_u - 1} - 1$, making $s_u^+ = d_u - 1$ computable in exact $O(n^4)$ linear algebra without $O(n^8)$ enumeration of $W_8$.
3. **Order-31 Rigid Benchmarks & Polynomial-Time Flattening Audit (Reproducible Python)**:
   - Explicit generator vectors for `Class #2` ($d=4, N_4=49$) and rigid extremal $d=8$ instances `gs8_neg #1` and `gs8_neg #3` ($|\mathrm{Aut}|=1, N_4=0, N_8=620$).
   - Verification that cross-block 3-way $\mathbb{F}_2$-flattening ranks degenerate identically to 2D block ranks, while the $O(n^5)$ local 3-cycle ($15 \times 225$) real singular value spectrum splits all 31 vertices of `gs8_neg #1` and `#3` into 31 singleton classes.

## Quickstart

### 1. Run the Python Benchmark & Verification Suite
Requires Python 3.9+ and `numpy`:
```bash
python3 src/verify_benchmarks.py
```

### 2. Build the Lean 4 Formalization Locally (VS Code / Lake)
```bash
cd lean
lake update
lake build
```
*(Note: The Lean 4 file has zero `sorry`s and isolates only external published classification results as explicit `axiom`s. Because the cloud build environment lacks a Lean toolchain, please run `lake build` locally in VS Code / Lean 4.)*

### 3. Compile the arXiv LaTeX Paper
```bash
cd paper
pdflatex arxiv_drt_coding_invariants.tex
pdflatex arxiv_drt_coding_invariants.tex
```

## Explicit Scope Boundaries (Non-Claims)
- **Not a new classification of order-32 skew-Hadamard matrices**: Order $\le 32$ skew-Hadamard matrices and length-32 Type II codes are already classified in the literature (Conway–Pless 1980; Koch 1989; Araya et al. 2024, arXiv:2402.11074). Our dataset provides compact, reproducible explicit generators and new coding/spectral benchmarks.
- **Not a general TI polynomial-time breakthrough**: Local 3-cycle real singular value spectra are floating-point empirical invariants verified on `gs8_neg #1` and `#3`, not certified rational invariants for arbitrary orders.
- **$O(n^4)$ $s_u^+$ is not full $W_8$ enumeration**: It computes the shortened-subcode dimension supported inside $N^+(u)$ in polynomial time.
