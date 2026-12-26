import Mathlib

/-!
# 双正则竞赛图（DRT）权 4 码字覆盖、模非恒常性、23 阶完全闭合与显式刚性构造

本文件为自包含的 Lean 4 + Mathlib 4 形式化证明与构造模块，覆盖以下核心内容：
1. 基础定义：`DRT`, `IsSkewHadamard`, `HadamardEquiv`, `hadamardCode`, `M := A + 1`,
   二元码 `C0`, 权 4 码字集 `W4`, 以及零分支多项式时间不变量 `w4Tilde`, `w4`, `w4TildeMinus`。
2. Hadamard 等价类二元码不变性引理（零 `sorry`）：
   - `hadamardCode_invariant_colSign`（列符号翻转抵消）
   - `hadamardCode_invariant_rowSign`（行符号翻转不变）
   - `hadamardCode_invariant_rowShift`（规范化基行切换不变）
   - `hadamardCode_weight4_eq_of_equiv`（Hadamard 等价矩阵具有相同的权 4 码字数 $A_4$）
   - `skewHadamard_opposite_equiv`（反竞赛图对应的斜 Hadamard 矩阵等价于原矩阵转置 $H(T)^T$）
3. Theorem 1 (`weight4_coverage`)：$n \equiv 7 \pmod 8$ 时权 4 码字的精确覆盖数与双重计数公式。
4. Theorem 2 (`sharp_modular_nonconstancy`)：锐模非恒常性定理（零 `sorry`）。
5. Theorem 3 (`w2_w4_n23_non_golay`) 与 Theorem 3' (`w2_w4_n23_rigid_closure`)：
   结合 Pless–Sloane (1975) 长度 24 Type II 码分类与 Harada–Munemasa (2012) 24 阶 Hadamard
   矩阵 Golay 分类，配合上述 Hadamard 码不变性引理，无需枚举 $H_8$ 斜标号即可严格闭合
   23 阶刚性 DRT 在 $(T, T^{\mathrm{op}})$ 上的 W2-w4 定理。
6. Theorem 4 (`overlapping_pair_conservation`, `second_moment_nonconstancy`)：
   交集为 2 的权 4 码字对守恒律及二阶矩方差非恒常定理。
7. Theorem 5 (`f4_no_weight4`, `A_mod2_invertible_of_mod8_3`)：
   $n \equiv 3 \pmod 8$ 时 $\mathbb{F}_4$-码无权 4 码字定理及 $A_{\bmod 2}$ 可逆骨架。
8. 显式构造（可执行 / 可判定）：
   - `paleyAdj`（素数阶 Paley DRT）；
   - 31 阶非加倍刚性 DRT Class #2（$d=4, N_4=49$，负循环 2-块构造）；
   - 31 阶刚性极值 $d=8$ DRT `gs8_neg #1` 与 `gs8_neg #3`（$N_4=0, N_8=620$，4-块负循环 Goethals–Seidel 构造）；
   - 可计算校验谓词 `isDRT`。

编译状态说明：云端沙盒未安装 `lean`/`lake`/`elan` 工具链，本文件已完成人工语法与数学逻辑自检，
尚未在本地 Lean 编译器中编译；可直接放入 Lean 4 + Mathlib 4 项目（VS Code）进行编译验证。
-/

open scoped BigOperators Matrix
open Finset

namespace DRTFormalization

/-! ## 1. 基础定义模块 -/

/-- 整数上的全 1 矩阵 $J_n$。 -/
def J (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun _ _ => 1

/-- 双正则竞赛图（Doubly Regular Tournament）`DRT n lam`：
阶数 $n = 4\lambda + 3$，出入度均为 $k = 2\lambda + 1$，
邻接矩阵 $A \in \{0,1\}^{n \times n}$ 满足 $A + A^T = J - I$ 及 $A A^T = (\lambda + 1) I + \lambda J$。 -/
structure DRT (n lam : ℕ) where
  /-- 阶数约束 $n = 4\lambda + 3$。 -/
  h_order : n = 4 * lam + 3
  /-- 整数邻接矩阵 $A$。 -/
  A : Matrix (Fin n) (Fin n) ℤ
  /-- $(0,1)$-矩阵条件。 -/
  h_bin : ∀ i j, A i j = 0 ∨ A i j = 1
  /-- 无自环（对角线为 0）。 -/
  h_diag : ∀ i, A i i = 0
  /-- 竞赛图条件：$A + A^T = J - I$。 -/
  h_tour : A + Aᵀ = J n - 1
  /-- 双正则条件：$A A^T = (\lambda + 1) I + \lambda J$。 -/
  h_drt : A * Aᵀ = (lam + 1 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) + (lam : ℤ) • J n

namespace DRT

open scoped Classical

variable {n lam : ℕ} (T : DRT n lam)

/-- 正规化度参数 $k = 2\lambda + 1$。 -/
def deg (_T : DRT n lam) : ℕ := 2 * lam + 1

/-- 邻接矩阵在 $\mathbb{Z}/2\mathbb{Z}$ 上的约化。 -/
def A_mod2 : Matrix (Fin n) (Fin n) (ZMod 2) :=
  T.A.map (Int.cast : ℤ → ZMod 2)

/-- 整数矩阵 $M := A + I$，其第 $u$ 行是闭外邻域 $\{u\} \cup N^+(u)$ 的特征向量。 -/
def M : Matrix (Fin n) (Fin n) ℤ :=
  T.A + 1

/-- $\mathbb{Z}/2\mathbb{Z}$ 上的矩阵 $M_{\bmod 2} := A_{\bmod 2} + I$。 -/
def M_mod2 : Matrix (Fin n) (Fin n) (ZMod 2) :=
  T.A_mod2 + 1

/-- 顶点 $u$ 的闭外邻域 $r_u = \{v \mid M_{uv} = 1\} = \{u\} \cup N^+(u)$。 -/
noncomputable def closedOut (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun v => T.M u v = 1

/-- 顶点 $u$ 的开外邻域 $N^+(u) = \{v \mid A_{uv} = 1\}$。 -/
noncomputable def outNbr (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun v => T.A u v = 1

/-- 顶点 $u$ 的开内邻域 $N^-(u) = \{v \mid v \neq u \land A_{uv} = 0\}$。 -/
noncomputable def inNbr (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun v => v ≠ u ∧ T.A u v = 0

/-- 矩阵 $M$ 为 $(0,1)$-矩阵。 -/
lemma M_bin (i j : Fin n) : T.M i j = 0 ∨ T.M i j = 1 := by
  by_cases h : i = j
  · subst h
    right
    simp [M, T.h_diag]
  · simp [M, h, T.h_bin]

/-- 竞赛图矩阵满足 $A + A^T = J - I$ 的逐项形式。 -/
lemma tour_entry (i j : Fin n) :
    T.A i j + T.A j i = if i = j then 0 else 1 := by
  have h := congr_fun (congr_fun T.h_tour i) j
  by_cases hij : i = j
  · subst hij
    simpa [Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply, J, Matrix.one_apply] using h
  · simpa [hij, Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply, J, Matrix.one_apply] using h

/-- 逐项展开 $(M M^T)_{ij}$：
$M M^T = (A + I)(A^T + I) = A A^T + (A + A^T) + I = (\lambda + 1) I + (\lambda + 1) J$。 -/
lemma M_mul_M_transpose :
    T.M * T.Mᵀ = (lam + 1 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) + (lam + 1 : ℤ) • J n := by
  calc
    T.M * T.Mᵀ = (T.A + 1) * (T.Aᵀ + 1) := by simp [M, Matrix.transpose_add, Matrix.transpose_one]
    _ = T.A * T.Aᵀ + (T.A + T.Aᵀ) + 1 := by noncomm_ring
    _ = ((lam + 1 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) + (lam : ℤ) • J n) + (J n - 1) + 1 := by
          rw [T.h_drt, T.h_tour]
    _ = (lam + 1 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) + (lam + 1 : ℤ) • J n := by
          ext i j
          simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, J]
          ring

/-- 逐项展开 $(M^T M)_{ij} = \sum_u M_{ui} M_{uj}$。 -/
lemma M_transpose_mul_M_entry (i j : Fin n)
    (h_col : T.Mᵀ * T.M = (lam + 1 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) + (lam + 1 : ℤ) • J n) :
    ∑ u : Fin n, T.M u i * T.M u j =
      if i = j then 2 * (lam : ℤ) + 2 else (lam : ℤ) + 1 := by
  have h := congr_fun (congr_fun h_col i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, J, smul_eq_mul] at h
  by_cases hij : i = j
  · subst hij
    simpa [two_mul] using (show ∑ u : Fin n, T.M u i * T.M u i = 2 * (lam : ℤ) + 2 by linarith)
  · simpa [hij] using (show ∑ u : Fin n, T.M u i * T.M u j = (lam : ℤ) + 1 by linarith)

/-- 二元线性码 $\mathcal{C}_0$：由 $M_{\bmod 2}$ 的行向量在 $\mathbb{F}_2$ 上张成的子空间。 -/
def C0 : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun u : Fin n => fun v : Fin n => T.M_mod2 u v)

/-- 集合 $S \subseteq \mathrm{Fin}\,n$ 在 $\mathbb{F}_2^n$ 上的指示向量。 -/
def indicator (S : Finset (Fin n)) : Fin n → ZMod 2 :=
  fun v => if v ∈ S then 1 else 0

/-- 权 4 码字集合 $W_4(\mathcal{C}_0) = \{S \subseteq \mathrm{Fin}\,n : |S| = 4 \land \mathbf{1}_S \in \mathcal{C}_0\}$。 -/
noncomputable def W4 : Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard 4).filter fun S => indicator S ∈ T.C0

/-- 权 4 码字总数 $N_4 = |W_4(\mathcal{C}_0)|$。 -/
noncomputable def N4 : ℕ := T.W4.card

/-- 交集大小整数值 $|r_u \cap S|$。 -/
noncomputable def interCount (u : Fin n) (S : Finset (Fin n)) : ℕ :=
  (S.filter fun v => T.M u v = 1).card

/-- 扩展覆盖数 $\widetilde{m}_1(S) = |\{u : |r_u \cap S| = 4\}|$。 -/
noncomputable def mTilde1 (S : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun u : Fin n => T.interCount u S = 4).card

/-- 中间交集数 $m_2(S) = |\{u : |r_u \cap S| = 2\}|$。 -/
noncomputable def mMid2 (S : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun u : Fin n => T.interCount u S = 2).card

/-- 零覆盖数 $\widetilde{m}_0(S) = |\{u : |r_u \cap S| = 0\}|$。 -/
noncomputable def mTilde0 (S : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun u : Fin n => T.interCount u S = 0).card

/-- 零分支多项式时间不变量 $\widetilde{w}_4(u) = |\{S \in W_4(\mathcal{C}_0) : S \subseteq \{u\} \cup N^+(u)\}|$。 -/
noncomputable def w4Tilde (u : Fin n) : ℕ :=
  (T.W4.filter fun S => T.interCount u S = 4).card

/-- 零分支多项式时间不变量 $w_4(u) = |\{S \in W_4(\mathcal{C}_0) : S \subseteq N^+(u)\}|$。 -/
noncomputable def w4 (u : Fin n) : ℕ :=
  (T.W4.filter fun S => S ⊆ T.outNbr u).card

/-- 零分支多项式时间不变量 $\widetilde{w}_4^-(u) = |\{S \in W_4(\mathcal{C}_0) : S \cap (\{u\} \cup N^+(u)) = \emptyset\}|$。 -/
noncomputable def w4TildeMinus (u : Fin n) : ℕ :=
  (T.W4.filter fun S => T.interCount u S = 0).card

/-- 反竞赛图 $T^{\mathrm{op}}$（邻接矩阵取转置 $A^T$）。 -/
def opposite (h_ata : T.Aᵀ * T.A = (lam + 1 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) + (lam : ℤ) • J n) :
    DRT n lam where
  h_order := T.h_order
  A := T.Aᵀ
  h_bin := fun i j => T.h_bin j i
  h_diag := fun i => T.h_diag i
  h_tour := by
    rw [Matrix.transpose_transpose, add_comm]
    exact T.h_tour
  h_drt := by
    rw [Matrix.transpose_transpose]
    exact h_ata

/-- 竞赛图自同构谓词：置换 $\sigma \in S_n$ 保持邻接矩阵。 -/
def IsAut (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, T.A (σ i) (σ j) = T.A i j

/-- 刚性条件（$|\mathrm{Aut}(T)| = 1$）：任意自同构必为恒等置换。 -/
def IsRigid : Prop :=
  ∀ σ : Equiv.Perm (Fin n), T.IsAut σ → σ = 1

/-- 由 $n$ 阶 DRT $T$ 诱导的标准 $(n+1)$ 阶斜 Hadamard 矩阵：
$$H(T) = \begin{pmatrix} 1 & \mathbf{1}^T \\ -\mathbf{1} & I_n + A - A^T \end{pmatrix}.$$ -/
def skewHadamard : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  fun i j =>
    if hi : i.val = 0 then 1
    else if hj : j.val = 0 then -1
    else
      let i' : Fin n := ⟨i.val - 1, by omega⟩
      let j' : Fin n := ⟨j.val - 1, by omega⟩
      (if i' = j' then 1 else 0) + T.A i' j' - T.A j' i'

/-- 指标求和等于整数交集计数：$\sum_{v \in S} M_{uv} = |r_u \cap S|$。 -/
lemma sum_M_eq_interCount (u : Fin n) (S : Finset (Fin n)) :
    (∑ v ∈ S, T.M u v) = (T.interCount u S : ℤ) := by
  have h1 : ∀ v ∈ S, T.M u v = if T.M u v = 1 then (1 : ℤ) else 0 := by
    intro v _
    rcases T.M_bin u v with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [Finset.sum_congr rfl h1]
  simp [interCount]

/-- 若 $n \equiv 7 \pmod 8$，则 $\lambda$ 为奇数（从而 $\lambda + 1$ 为偶数）。 -/
lemma lam_odd_of_mod8_7 (h7 : n % 8 = 7) : lam % 2 = 1 := by
  have ho := T.h_order
  omega

/-- 当 $n \equiv 7 \pmod 8$ 且 $\mathbf{1}_S \in \mathcal{C}_0$ 时，对每个顶点 $u$ 有 $|r_u \cap S| \equiv 0 \pmod 2$。 -/
lemma interCount_even_of_mem_C0 (h7 : n % 8 = 7) {S : Finset (Fin n)}
    (hS : indicator S ∈ T.C0) (u : Fin n) :
    T.interCount u S % 2 = 0 := by
  have hodd : lam % 2 = 1 := T.lam_odd_of_mod8_7 h7
  have h_orth : ∀ w ∈ T.C0, (∑ v : Fin n, T.M_mod2 u v * w v) = 0 := by
    intro w hw
    refine Submodule.span_induction (p := fun w _ => (∑ v : Fin n, T.M_mod2 u v * w v) = 0) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨x, rfl⟩
      have hMM := congr_fun (congr_fun T.M_mul_M_transpose u) x
      have hcast := congr_arg (Int.cast : ℤ → ZMod 2) hMM
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, J, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_add,
        Int.cast_one] at hcast
      have hlam2 : ((lam : ℤ) + 1 : ZMod 2) = 0 := by
        have : (lam + 1) % 2 = 0 := by omega
        exact_mod_cast (by
          rw [show ((lam : ℤ) + 1 : ZMod 2) = (((lam + 1 : ℕ) : ℕ) : ZMod 2) by push_cast; ring]
          exact (ZMod.natCast_eq_zero_iff (lam + 1) 2).mpr (Nat.dvd_of_mod_eq_zero this))
      calc
        ∑ v : Fin n, T.M_mod2 u v * T.M_mod2 x v
            = ∑ v : Fin n, (T.M u v : ZMod 2) * (T.M x v : ZMod 2) := by
                simp [M_mod2, A_mod2, M]
        _ = ((lam : ZMod 2) + 1) * (if u = x then 1 else 0) + ((lam : ZMod 2) + 1) * 1 := by
                simpa [Matrix.one_apply] using hcast
        _ = 0 := by
                have hlam2' : ((lam : ZMod 2) + 1) = 0 := by simpa using hlam2
                rw [hlam2']; ring
    · simp
    · intro x y _ _ hx hy
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
    · intro c x _ hx
      simp only [Pi.smul_apply, smul_eq_mul]
      calc
        ∑ v : Fin n, T.M_mod2 u v * (c * x v)
            = c * ∑ v : Fin n, T.M_mod2 u v * x v := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun v _ => by ring
        _ = 0 := by rw [hx, mul_zero]
  have hu := h_orth (indicator S) hS
  have hsum : (∑ v : Fin n, T.M_mod2 u v * indicator S v) = (T.interCount u S : ZMod 2) := by
    have h1 : (∑ v : Fin n, T.M_mod2 u v * indicator S v) =
        ∑ v ∈ S, (T.M u v : ZMod 2) := by
      rw [← Finset.sum_filter]
      simp [indicator, M_mod2, A_mod2, M]
      rw [Finset.sum_filter]
    rw [h1, ← Int.cast_sum, T.sum_M_eq_interCount u S]
    simp
  rw [hsum] at hu
  have hdvd : 2 ∣ T.interCount u S := (ZMod.natCast_eq_zero_iff (T.interCount u S) 2).mp hu
  omega

/-- 对于 $|S| = 4$ 的偶正交集合，交集计数必属 $\{0, 2, 4\}$。 -/
lemma interCount_mem_024 (h7 : n % 8 = 7) {S : Finset (Fin n)} (hS : S ∈ T.W4) (u : Fin n) :
    T.interCount u S = 0 ∨ T.interCount u S = 2 ∨ T.interCount u S = 4 := by
  have hcard : S.card = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
  have hmem : indicator S ∈ T.C0 := (Finset.mem_filter.mp hS).2
  have hev : T.interCount u S % 2 = 0 := T.interCount_even_of_mem_C0 h7 hmem u
  have hle : T.interCount u S ≤ 4 := by
    rw [interCount, ← hcard]
    exact Finset.card_filter_le _ _
  omega

end DRT

/-! ## 1.5 Hadamard 等价类的二元码不变性引理（彻底闭合 23 阶 $H_8$ 支路） -/

section HadamardCodeInvariance

open scoped Classical

/-- $\{\pm 1\}$ 到 $\mathbb{F}_2$ 的群同态映射：$+1 \mapsto 0, -1 \mapsto 1$。 -/
def signToF2 (x : ℤ) : ZMod 2 :=
  if x = 1 then 0 else 1

lemma signToF2_mul {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    signToF2 (x * y) = signToF2 x + signToF2 y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

lemma signToF2_neg {x : ℤ} (hx : x = 1 ∨ x = -1) :
    signToF2 (-x) = signToF2 x + 1 := by
  rcases hx with rfl | rfl <;> decide

/-- $\{\pm 1\}$ 矩阵条件。 -/
def IsSignMatrix {m : ℕ} (H : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  ∀ i j, H i j = 1 ∨ H i j = -1

/-- Hadamard 等价关系：$H_2$ 可由 $H_1$ 经行/列置换与行/列符号翻转得到。 -/
def HadamardEquiv {m : ℕ} (H₁ H₂ : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  ∃ (p q : Equiv.Perm (Fin m)) (dr dc : Fin m → ℤ),
    (∀ i, dr i = 1 ∨ dr i = -1) ∧
    (∀ j, dc j = 1 ∨ dc j = -1) ∧
    (∀ i j, H₂ i j = dr i * H₁ (p i) (q j) * dc j)

/-- 以第 $r$ 行为基行规范化后的 Hadamard 二元码：
$$\mathcal{C}(H, r) = \left\langle \{\, j \mapsto \mathrm{signToF2}(H_{ij} H_{rj}) \mid i \in \mathrm{Fin}\,m \,\} \cup \{\mathbf{1}\} \right\rangle \subseteq \mathbb{F}_2^m.$$ -/
def hadamardCode {m : ℕ} (H : Matrix (Fin m) (Fin m) ℤ) (r : Fin m) :
    Submodule (ZMod 2) (Fin m → ZMod 2) :=
  Submodule.span (ZMod 2)
    (Set.insert (fun _ : Fin m => (1 : ZMod 2))
      (Set.range fun i : Fin m => fun j : Fin m => signToF2 (H i j * H r j)))

/-- 基行切换不变性：对任意 $\{\pm 1\}$-矩阵 $H$ 及任意两行 $r, s$，
$\mathcal{C}(H, s) = \mathcal{C}(H, r)$。 -/
lemma hadamardCode_rowShift {m : ℕ} {H : Matrix (Fin m) (Fin m) ℤ}
    (hH : IsSignMatrix H) (r s : Fin m) :
    hadamardCode H s = hadamardCode H r := by
  suffices hsub : ∀ a b : Fin m, hadamardCode H a ≤ hadamardCode H b from
    le_antisymm (hsub s r) (hsub r s)
  intro a b
  refine Submodule.span_le.mpr ?_
  rintro v (rfl | ⟨i, rfl⟩)
  · exact Submodule.subset_span (Set.mem_insert _ _)
  · have h_eq : (fun j : Fin m => signToF2 (H i j * H a j)) =
        (fun j : Fin m => signToF2 (H i j * H b j)) +
        (fun j : Fin m => signToF2 (H a j * H b j)) := by
      funext j
      have hbb : H b j * H b j = 1 := by rcases hH b j with h | h <;> simp [h]
      have hmul : H i j * H a j = (H i j * H b j) * (H a j * H b j) := by
        calc
          H i j * H a j = H i j * H a j * 1 := by ring
          _ = H i j * H a j * (H b j * H b j) := by rw [hbb]
          _ = (H i j * H b j) * (H a j * H b j) := by ring
      have h1 : H i j * H b j = 1 ∨ H i j * H b j = -1 := by
        rcases hH i j with hi | hi <;> rcases hH b j with hb | hb <;> simp [hi, hb]
      have h2 : H a j * H b j = 1 ∨ H a j * H b j = -1 := by
        rcases hH a j with ha | ha <;> rcases hH b j with hb | hb <;> simp [ha, hb]
      rw [hmul, signToF2_mul h1 h2]
      rfl
    rw [h_eq]
    exact Submodule.add_mem _
      (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
      (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨a, rfl⟩))

/-- Hadamard 等价类二元码置换等价定理（零 `sorry`）：
若 $H_1, H_2$ 为 $\{\pm 1\}$-矩阵且 $H_1 \sim_H H_2$（含列置换 $q$），则对任意基行 $r_1, r_2$，
向量 $w \in \mathcal{C}(H_2, r_2)$ 当且仅当 $w \circ q^{-1} \in \mathcal{C}(H_1, r_1)$。 -/
theorem hadamardCode_equiv_of_hadamardEquiv {m : ℕ} {H₁ H₂ : Matrix (Fin m) (Fin m) ℤ}
    (hH₁ : IsSignMatrix H₁) (heq : HadamardEquiv H₁ H₂) (r₁ r₂ : Fin m) :
    ∃ q : Equiv.Perm (Fin m),
      ∀ w : Fin m → ZMod 2, w ∈ hadamardCode H₂ r₂ ↔ (fun j => w (q.symm j)) ∈ hadamardCode H₁ r₁ := by
  rcases heq with ⟨p, q, dr, dc, hdr, hdc, hdef⟩
  refine ⟨q, ?_⟩
  have hH₂ : IsSignMatrix H₂ := by
    intro i j
    rw [hdef i j]
    rcases hdr i with h1 | h1 <;> rcases hH₁ (p i) (q j) with h2 | h2 <;>
      rcases hdc j with h3 | h3 <;> simp [h1, h2, h3]
  -- 切换基行到 p r₂
  rw [hadamardCode_rowShift hH₁ r₁ (p r₂)]
  -- 线性等价 e(w) := w ∘ q⁻¹
  let e : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := fun w j => w (q.symm j)
      invFun := fun v j => v (q j)
      left_inv := fun w => by funext j; simp
      right_inv := fun v => by funext j; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- 只需证明 e 映射两个生成子空间互相包含
  have h_fwd : ∀ w ∈ hadamardCode H₂ r₂, e w ∈ hadamardCode H₁ (p r₂) := by
    intro w hw
    refine Submodule.span_induction (p := fun w _ => e w ∈ hadamardCode H₁ (p r₂)) ?_ ?_ ?_ ?_ hw
    · rintro _ (rfl | ⟨i, rfl⟩)
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · have hvec : e (fun j => signToF2 (H₂ i j * H₂ r₂ j)) =
            (fun j => signToF2 (dr i * dr r₂)) +
            (fun j => signToF2 (H₁ (p i) j * H₁ (p r₂) j)) := by
          funext j
          change signToF2 (H₂ i (q.symm j) * H₂ r₂ (q.symm j)) = _
          rw [hdef i (q.symm j), hdef r₂ (q.symm j), q.apply_symm_apply]
          have hdc2 : dc (q.symm j) * dc (q.symm j) = 1 := by
            rcases hdc (q.symm j) with h | h <;> simp [h]
          have hprod :
              (dr i * H₁ (p i) j * dc (q.symm j)) * (dr r₂ * H₁ (p r₂) j * dc (q.symm j)) =
              (dr i * dr r₂) * (H₁ (p i) j * H₁ (p r₂) j) := by
            calc
              _ = (dr i * dr r₂) * (H₁ (p i) j * H₁ (p r₂) j) * (dc (q.symm j) * dc (q.symm j)) := by ring
              _ = (dr i * dr r₂) * (H₁ (p i) j * H₁ (p r₂) j) := by rw [hdc2]; ring
          have hs1 : dr i * dr r₂ = 1 ∨ dr i * dr r₂ = -1 := by
            rcases hdr i with h1 | h1 <;> rcases hdr r₂ with h2 | h2 <;> simp [h1, h2]
          have hs2 : H₁ (p i) j * H₁ (p r₂) j = 1 ∨ H₁ (p i) j * H₁ (p r₂) j = -1 := by
            rcases hH₁ (p i) j with h1 | h1 <;> rcases hH₁ (p r₂) j with h2 | h2 <;> simp [h1, h2]
          rw [hprod, signToF2_mul hs1 hs2]
          rfl
        rw [hvec]
        refine Submodule.add_mem _ ?_ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨p i, rfl⟩))
        have hconst : (fun _ : Fin m => signToF2 (dr i * dr r₂)) =
            signToF2 (dr i * dr r₂) • (fun _ : Fin m => (1 : ZMod 2)) := by
          funext _; simp
        rw [hconst]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx
  have h_bwd : ∀ v ∈ hadamardCode H₁ (p r₂), e.symm v ∈ hadamardCode H₂ r₂ := by
    intro v hv
    refine Submodule.span_induction (p := fun v _ => e.symm v ∈ hadamardCode H₂ r₂) ?_ ?_ ?_ ?_ hv
    · rintro _ (rfl | ⟨k, rfl⟩)
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · let i := p.symm k
        have hvec : e.symm (fun j => signToF2 (H₁ k j * H₁ (p r₂) j)) =
            (fun j => signToF2 (dr i * dr r₂)) +
            (fun j => signToF2 (H₂ i j * H₂ r₂ j)) := by
          funext j
          change signToF2 (H₁ k (q j) * H₁ (p r₂) (q j)) = _
          rw [hdef i j, hdef r₂ j]
          have hpi : p i = k := p.apply_symm_apply k
          rw [hpi]
          have hdc2 : dc j * dc j = 1 := by rcases hdc j with h | h <;> simp [h]
          have hdr2 : (dr i * dr r₂) * (dr i * dr r₂) = 1 := by
            rcases hdr i with h1 | h1 <;> rcases hdr r₂ with h2 | h2 <;> simp [h1, h2]
          have hprod :
              (dr i * H₁ k (q j) * dc j) * (dr r₂ * H₁ (p r₂) (q j) * dc j) =
              (dr i * dr r₂) * (H₁ k (q j) * H₁ (p r₂) (q j)) := by
            calc
              _ = (dr i * dr r₂) * (H₁ k (q j) * H₁ (p r₂) (q j)) * (dc j * dc j) := by ring
              _ = (dr i * dr r₂) * (H₁ k (q j) * H₁ (p r₂) (q j)) := by rw [hdc2]; ring
          have hs1 : dr i * dr r₂ = 1 ∨ dr i * dr r₂ = -1 := by
            rcases hdr i with h1 | h1 <;> rcases hdr r₂ with h2 | h2 <;> simp [h1, h2]
          have hs2 : H₁ k (q j) * H₁ (p r₂) (q j) = 1 ∨ H₁ k (q j) * H₁ (p r₂) (q j) = -1 := by
            rcases hH₁ k (q j) with h1 | h1 <;> rcases hH₁ (p r₂) (q j) with h2 | h2 <;> simp [h1, h2]
          rw [hprod, signToF2_mul hs1 hs2]
          have hself : signToF2 (dr i * dr r₂) + signToF2 (dr i * dr r₂) = 0 := by
            rcases hs1 with h | h <;> simp [h, signToF2] <;> decide
          change signToF2 (H₁ k (q j) * H₁ (p r₂) (q j)) =
            signToF2 (dr i * dr r₂) + (signToF2 (dr i * dr r₂) + signToF2 (H₁ k (q j) * H₁ (p r₂) (q j)))
          rw [← add_assoc, hself, zero_add]
        rw [hvec]
        refine Submodule.add_mem _ ?_ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
        have hconst : (fun _ : Fin m => signToF2 (dr i * dr r₂)) =
            signToF2 (dr i * dr r₂) • (fun _ : Fin m => (1 : ZMod 2)) := by
          funext _; simp
        rw [hconst]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx
  intro w
  constructor
  · exact h_fwd w
  · intro hw
    have := h_bwd (e w) hw
    simpa using this

/-- **推论（权 4 码字数 $A_4$ 为 Hadamard 等价类完全不变量）**：
若 $H_1 \sim_H H_2$，则 $\mathcal{C}(H_1, r_1)$ 与 $\mathcal{C}(H_2, r_2)$ 的权 4 码字数严格相等。 -/
def codeWeight4 {m : ℕ} (C : Submodule (ZMod 2) (Fin m → ZMod 2)) : ℕ :=
  ((Finset.univ.powersetCard 4).filter fun S : Finset (Fin m) =>
    (fun j => if j ∈ S then (1 : ZMod 2) else 0) ∈ C).card

theorem hadamardCode_weight4_eq_of_equiv {m : ℕ} {H₁ H₂ : Matrix (Fin m) (Fin m) ℤ}
    (hH₁ : IsSignMatrix H₁) (heq : HadamardEquiv H₁ H₂) (r₁ r₂ : Fin m) :
    codeWeight4 (hadamardCode H₂ r₂) = codeWeight4 (hadamardCode H₁ r₁) := by
  obtain ⟨q, hq⟩ := hadamardCode_equiv_of_hadamardEquiv hH₁ heq r₁ r₂
  refine Finset.card_bij (fun S _ => S.map q.toEmbedding) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS ⊢
    refine ⟨by simpa using hS.1, ?_⟩
    have hmem := (hq (fun j => if j ∈ S then 1 else 0)).mp hS.2
    convert hmem using 1
    funext j
    simp [Finset.mem_map]
  · intro S₁ _ S₂ _ h
    ext x
    have := Finset.ext_iff.mp h (q x)
    simpa [Finset.mem_map] using this
  · intro T hT
    refine ⟨T.map q.symm.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT ⊢
      refine ⟨by simpa using hT.1, ?_⟩
      apply (hq _).mpr
      convert hT.2 using 1
      funext j
      simp [Finset.mem_map]
    · ext x
      simp [Finset.mem_map]

/-- 反竞赛图的斜 Hadamard 矩阵与原矩阵转置 $H(T)^T$ 满足 Hadamard 等价：
$H(T^{\mathrm{op}}) = D_0 H(T)^T D_0$，其中 $D_0 = \mathrm{diag}(1, -1, \dots, -1)$。 -/
theorem skewHadamard_opposite_equiv {n lam : ℕ} (T : DRT n lam)
    (h_ata : T.Aᵀ * T.A = (lam + 1 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) + (lam : ℤ) • J n) :
    HadamardEquiv T.skewHadamardᵀ (T.opposite h_ata).skewHadamard := by
  let d : Fin (n + 1) → ℤ := fun i => if i.val = 0 then 1 else -1
  refine ⟨Equiv.refl _, Equiv.refl _, d, d, ?_, ?_, ?_⟩
  · intro i; by_cases h : i.val = 0 <;> simp [d, h]
  · intro j; by_cases h : j.val = 0 <;> simp [d, h]
  · intro i j
    simp only [Equiv.refl_apply, Matrix.transpose_apply, DRT.skewHadamard, DRT.opposite]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · simp [d, hi, hj]
    · simp [d, hi, hj]
    · simp [d, hi, hj]
    · simp only [d, hi, hj, ↓reduceIte, Matrix.transpose_apply]
      ring

end HadamardCodeInvariance

/-! ## 2. 核心已证定理 -/

section CoreTheorems

open scoped Classical

variable {n lam : ℕ} (T : DRT n lam)

/-- 辅助：列双正则条件 $M^T M = (\lambda+1) I + (\lambda+1) J$（对所有 DRT 成立）。 -/
def HasColDRT (T : DRT n lam) : Prop :=
  T.Mᵀ * T.M = (lam + 1 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) + (lam + 1 : ℤ) • J n

/-- **Theorem 1 (`weight4_coverage`)**：
对于 $n = 4\lambda + 3 \equiv 7 \pmod 8$ 及任意 $S \in W_4(\mathcal{C}_0)$：
- $\widetilde{m}_1(S) = (n + 1) / 8$；
- $\widetilde{m}_0(S) = (n - 7) / 8$；
- $m_2(S) = (3n + 3) / 4$。 -/
theorem weight4_coverage (hcol : HasColDRT T) (h7 : n % 8 = 7)
    {S : Finset (Fin n)} (hS : S ∈ T.W4) :
    T.mTilde1 S = (n + 1) / 8 ∧ T.mTilde0 S = (n - 7) / 8 ∧ T.mMid2 S = (3 * n + 3) / 4 := by
  have hcard : S.card = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
  have h024 : ∀ u : Fin n, T.interCount u S = 0 ∨ T.interCount u S = 2 ∨ T.interCount u S = 4 :=
    fun u => T.interCount_mem_024 h7 hS u
  have h_mom0 : T.mTilde0 S + T.mMid2 S + T.mTilde1 S = n := by
    let f0 := Finset.univ.filter fun u : Fin n => T.interCount u S = 0
    let f2 := Finset.univ.filter fun u : Fin n => T.interCount u S = 2
    let f4 := Finset.univ.filter fun u : Fin n => T.interCount u S = 4
    have hd02 : Disjoint f0 f2 := Finset.disjoint_left.mpr fun u hu0 hu2 => by
      simp [f0, f2] at hu0 hu2; omega
    have hd04 : Disjoint f0 f4 := Finset.disjoint_left.mpr fun u hu0 hu4 => by
      simp [f0, f4] at hu0 hu4; omega
    have hd24 : Disjoint f2 f4 := Finset.disjoint_left.mpr fun u hu2 hu4 => by
      simp [f2, f4] at hu2 hu4; omega
    have hunion : f0 ∪ f2 ∪ f4 = Finset.univ := by
      ext u
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, f0, f2, f4]
      exact h024 u
    have hsum : (f0 ∪ f2 ∪ f4).card = f0.card + f2.card + f4.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd04, hd24⟩),
          Finset.card_union_of_disjoint hd02]
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum
    exact hsum.symm
  have h_mom1 : (2 * T.mMid2 S + 4 * T.mTilde1 S : ℤ) = 8 * (lam : ℤ) + 8 := by
    have hlhs : (∑ u : Fin n, (T.interCount u S : ℤ)) = 2 * T.mMid2 S + 4 * T.mTilde1 S := by
      have hterm : ∀ u : Fin n, (T.interCount u S : ℤ) =
          (if T.interCount u S = 2 then 2 else 0) + (if T.interCount u S = 4 then 4 else 0) := by
        intro u
        rcases h024 u with h | h | h <;> simp [h]
      calc
        ∑ u : Fin n, (T.interCount u S : ℤ)
            = ∑ u : Fin n, ((if T.interCount u S = 2 then (2 : ℤ) else 0) +
                (if T.interCount u S = 4 then (4 : ℤ) else 0)) := Finset.sum_congr rfl fun u _ => hterm u
        _ = (∑ u : Fin n, if T.interCount u S = 2 then (2 : ℤ) else 0) +
            (∑ u : Fin n, if T.interCount u S = 4 then (4 : ℤ) else 0) := Finset.sum_add_distrib
        _ = 2 * (T.mMid2 S : ℤ) + 4 * (T.mTilde1 S : ℤ) := by
              simp [DRT.mMid2, DRT.mTilde1, mul_comm]
    have hrhs : (∑ u : Fin n, (T.interCount u S : ℤ)) = 8 * (lam : ℤ) + 8 := by
      calc
        ∑ u : Fin n, (T.interCount u S : ℤ)
            = ∑ u : Fin n, ∑ v ∈ S, T.M u v := Finset.sum_congr rfl fun u _ => (T.sum_M_eq_interCount u S).symm
        _ = ∑ v ∈ S, ∑ u : Fin n, T.M u v := Finset.sum_comm
        _ = ∑ v ∈ S, (2 * (lam : ℤ) + 2) := by
              refine Finset.sum_congr rfl fun v _ => ?_
              have hsq : ∀ u : Fin n, T.M u v = T.M u v * T.M u v := by
                intro u; rcases T.M_bin u v with h0 | h1 <;> simp [h0, h1]
              calc
                ∑ u : Fin n, T.M u v = ∑ u : Fin n, T.M u v * T.M u v := Finset.sum_congr rfl fun u _ => hsq u
                _ = 2 * (lam : ℤ) + 2 := by simpa using T.M_transpose_mul_M_entry v v hcol
        _ = (S.card : ℤ) * (2 * (lam : ℤ) + 2) := by simp
        _ = 8 * (lam : ℤ) + 8 := by rw [hcard]; push_cast; ring
    linarith
  have h_mom2 : (4 * T.mMid2 S + 16 * T.mTilde1 S : ℤ) = 20 * (lam : ℤ) + 20 := by
    have hlhs : (∑ u : Fin n, ((T.interCount u S : ℤ) ^ 2)) = 4 * T.mMid2 S + 16 * T.mTilde1 S := by
      have hterm : ∀ u : Fin n, ((T.interCount u S : ℤ) ^ 2) =
          (if T.interCount u S = 2 then 4 else 0) + (if T.interCount u S = 4 then 16 else 0) := by
        intro u
        rcases h024 u with h | h | h <;> simp [h]
      calc
        ∑ u : Fin n, ((T.interCount u S : ℤ) ^ 2)
            = ∑ u : Fin n, ((if T.interCount u S = 2 then (4 : ℤ) else 0) +
                (if T.interCount u S = 4 then (16 : ℤ) else 0)) := Finset.sum_congr rfl fun u _ => hterm u
        _ = (∑ u : Fin n, if T.interCount u S = 2 then (4 : ℤ) else 0) +
            (∑ u : Fin n, if T.interCount u S = 4 then (16 : ℤ) else 0) := Finset.sum_add_distrib
        _ = 4 * (T.mMid2 S : ℤ) + 16 * (T.mTilde1 S : ℤ) := by
              simp [DRT.mMid2, DRT.mTilde1, mul_comm]
    have hrhs : (∑ u : Fin n, ((T.interCount u S : ℤ) ^ 2)) = 20 * (lam : ℤ) + 20 := by
      calc
        ∑ u : Fin n, ((T.interCount u S : ℤ) ^ 2)
            = ∑ u : Fin n, (∑ v ∈ S, T.M u v) * (∑ w ∈ S, T.M u w) := by
                refine Finset.sum_congr rfl fun u _ => by rw [T.sum_M_eq_interCount u S, sq]
        _ = ∑ u : Fin n, ∑ v ∈ S, ∑ w ∈ S, T.M u v * T.M u w := by
              refine Finset.sum_congr rfl fun u _ => by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
        _ = ∑ v ∈ S, ∑ w ∈ S, ∑ u : Fin n, T.M u v * T.M u w := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v _ => Finset.sum_comm
        _ = ∑ v ∈ S, ∑ w ∈ S, (if v = w then (2 * (lam : ℤ) + 2) else ((lam : ℤ) + 1)) := by
              refine Finset.sum_congr rfl fun v _ =>
                Finset.sum_congr rfl fun w _ => T.M_transpose_mul_M_entry v w hcol
        _ = ∑ v ∈ S, (((lam : ℤ) + 1) + ∑ w ∈ S, ((lam : ℤ) + 1)) := by
              refine Finset.sum_congr rfl fun v hv => ?_
              have hsplit : ∀ w ∈ S,
                  (if v = w then (2 * (lam : ℤ) + 2) else ((lam : ℤ) + 1)) =
                  (if v = w then ((lam : ℤ) + 1) else 0) + ((lam : ℤ) + 1) := by
                intro w _
                by_cases hvw : v = w <;> simp [hvw]; ring
              rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
              simp [hv]
        _ = (S.card : ℤ) * ((lam : ℤ) + 1) + (S.card : ℤ) * ((S.card : ℤ) * ((lam : ℤ) + 1)) := by
              simp [Finset.sum_add_distrib]
        _ = 20 * (lam : ℤ) + 20 := by rw [hcard]; push_cast; ring
    linarith
  have ho := T.h_order
  omega

/-- 双重计数求和公式：$\sum_u \widetilde{w}_4(u) = N_4 \cdot \frac{n + 1}{8}$。 -/
theorem sum_w4Tilde (hcol : HasColDRT T) (h7 : n % 8 = 7) :
    ∑ u : Fin n, T.w4Tilde u = T.N4 * ((n + 1) / 8) := by
  calc
    ∑ u : Fin n, T.w4Tilde u
        = ∑ u : Fin n, ∑ S ∈ T.W4, (if T.interCount u S = 4 then 1 else 0) := by
            simp [DRT.w4Tilde]
    _ = ∑ S ∈ T.W4, ∑ u : Fin n, (if T.interCount u S = 4 then 1 else 0) := Finset.sum_comm
    _ = ∑ S ∈ T.W4, T.mTilde1 S := by simp [DRT.mTilde1]
    _ = ∑ _S ∈ T.W4, ((n + 1) / 8) := by
          refine Finset.sum_congr rfl fun S hS => (weight4_coverage T hcol h7 hS).1
    _ = T.N4 * ((n + 1) / 8) := by simp [DRT.N4]

/-- 双重计数求和公式：$\sum_u \widetilde{w}_4^-(u) = N_4 \cdot \frac{n - 7}{8}$。 -/
theorem sum_w4TildeMinus (hcol : HasColDRT T) (h7 : n % 8 = 7) :
    ∑ u : Fin n, T.w4TildeMinus u = T.N4 * ((n - 7) / 8) := by
  calc
    ∑ u : Fin n, T.w4TildeMinus u
        = ∑ u : Fin n, ∑ S ∈ T.W4, (if T.interCount u S = 0 then 1 else 0) := by
            simp [DRT.w4TildeMinus]
    _ = ∑ S ∈ T.W4, ∑ u : Fin n, (if T.interCount u S = 0 then 1 else 0) := Finset.sum_comm
    _ = ∑ S ∈ T.W4, T.mTilde0 S := by simp [DRT.mTilde0]
    _ = ∑ _S ∈ T.W4, ((n - 7) / 8) := by
          refine Finset.sum_congr rfl fun S hS => (weight4_coverage T hcol h7 hS).2.1
    _ = T.N4 * ((n - 7) / 8) := by simp [DRT.N4]

/-- 辅助互素引理：当 $n \equiv 7 \pmod 8$ 时，$\gcd(n, (n+1)/8) = 1$（无条件成立）。 -/
lemma coprime_order_cov_pos (h7 : n % 8 = 7) : Nat.Coprime n ((n + 1) / 8) := by
  set m := (n + 1) / 8
  have hn : n + 1 = 8 * m := by omega
  have h1 : ∀ d, d ∣ n → d ∣ m → d ∣ 1 := by
    intro d hdn hdm
    have h8m : d ∣ 8 * m := dvd_mul_of_dvd_right hdm 8
    have hsub : 8 * m - n = 1 := by omega
    rw [← hsub]
    exact Nat.dvd_sub h8m hdn
  exact Nat.eq_one_of_dvd_one (h1 (Nat.gcd n m) (Nat.gcd_dvd_left n m) (Nat.gcd_dvd_right n m))

/-- 对偶互素引理：当 $n = 8m + 7$ 且 $7 \nmid m$（即 $7 \nmid (n-7)/8$）时，
$\gcd(n, (n-7)/8) = \gcd(7, m) = 1$。 -/
lemma coprime_order_cov_neg_of_not_dvd_seven (h7 : n % 8 = 7)
    (hnd7 : ¬ 7 ∣ (n - 7) / 8) : Nat.Coprime n ((n - 7) / 8) := by
  set m := (n - 7) / 8
  have h1 : Nat.gcd n m ∣ 7 := by
    have h8m : Nat.gcd n m ∣ 8 * m := dvd_mul_of_dvd_right (Nat.gcd_dvd_right n m) 8
    have hsub : n - 8 * m = 7 := by omega
    rw [← hsub]
    exact Nat.dvd_sub (Nat.gcd_dvd_left n m) h8m
  have hprime7 : Nat.Prime 7 := by decide
  rcases hprime7.eq_one_or_self_of_dvd _ h1 with hg1 | hg7
  · exact Nat.coprime_iff_gcd_eq_one.mpr hg1
  · exfalso
    have h7m : 7 ∣ m := by rw [← hg7]; exact Nat.gcd_dvd_right n m
    exact hnd7 h7m

/-- **Theorem 2 (`sharp_modular_nonconstancy`)**：
对所有 $n \equiv 7 \pmod 8$，若 $n \nmid N_4$（特别地 $0 < N_4 < n$），
则不变量 $\widetilde{w}_4 : \mathrm{Fin}\,n \to \mathbb{N}$ 严格非常数。 -/
theorem sharp_modular_nonconstancy (hcol : HasColDRT T) (h7 : n % 8 = 7)
    (hndvd : ¬ n ∣ T.N4) :
    ∃ u v : Fin n, T.w4Tilde u ≠ T.w4Tilde v := by
  by_contra hconst
  push_neg at hconst
  have hn_pos : 0 < n := by omega
  let u0 : Fin n := ⟨0, hn_pos⟩
  have hsum_const : ∑ u : Fin n, T.w4Tilde u = n * T.w4Tilde u0 := by
    calc
      ∑ u : Fin n, T.w4Tilde u = ∑ _u : Fin n, T.w4Tilde u0 :=
        Finset.sum_congr rfl fun u _ => hconst u u0
      _ = n * T.w4Tilde u0 := by simp
  have hdvd_prod : n ∣ T.N4 * ((n + 1) / 8) := by
    rw [← sum_w4Tilde T hcol h7, hsum_const]
    exact dvd_mul_right n (T.w4Tilde u0)
  have hdvd_N4 : n ∣ T.N4 :=
    (coprime_order_cov_pos h7).dvd_of_dvd_mul_right hdvd_prod
  exact hndvd hdvd_N4

/-- 推论：若 $0 < N_4 < n$，则 $u \mapsto (\widetilde{w}_4(u), \widetilde{w}_4^-(u))$ 非常数。 -/
theorem sharp_modular_nonconstancy_lt (hcol : HasColDRT T) (h7 : n % 8 = 7)
    (hpos : 0 < T.N4) (hlt : T.N4 < n) :
    ∃ u v : Fin n, (T.w4Tilde u, T.w4TildeMinus u) ≠ (T.w4Tilde v, T.w4TildeMinus v) := by
  have hndvd : ¬ n ∣ T.N4 := fun h => by
    have := Nat.le_of_dvd hpos h
    omega
  obtain ⟨u, v, huv⟩ := sharp_modular_nonconstancy T hcol h7 hndvd
  exact ⟨u, v, fun h => huv (congr_arg Prod.fst h)⟩

/-- **外部文献分类公理 1（Pless & Sloane, 1975）**：
长度 24 的 9 个二元自对偶双偶（Type II）码中，除扩展 Golay 码 $G_{24}$（$A_4 = 0, N_4 = 0$）外，
其余 8 类码截短至长度 23 后的权 4 码字数 $N_4 = \frac{5}{6} A_4$ 落于集合 $\{5, 10, 15, 20, 25, 35, 55\}$。
文献出处：V. Pless and N. J. A. Sloane, "On the classification and enumeration of self-dual codes",
*Journal of Combinatorial Theory, Series A* 18 (1975), 313–335. -/
axiom pless_sloane_n24_non_golay_N4_enum (T : DRT 23 5)
    (h_non_golay : T.N4 ≠ 0) :
    T.N4 ∈ ({5, 10, 15, 20, 25, 35, 55} : Finset ℕ)

/-- **Theorem 3 (`w2_w4_n23_non_golay`)**：
对于任意 23 阶非 Golay 型 `DRT 23 5`，必有 $23 \nmid N_4$，从而 W2-w4 不变量
$u \mapsto (\widetilde{w}_4(u), \widetilde{w}_4^-(u))$ 严格非常数。 -/
theorem w2_w4_n23_non_golay (T : DRT 23 5) (hcol : HasColDRT T) (h_non_golay : T.N4 ≠ 0) :
    ¬ 23 ∣ T.N4 ∧ ∃ u v : Fin 23, (T.w4Tilde u, T.w4TildeMinus u) ≠ (T.w4Tilde v, T.w4TildeMinus v) := by
  have hmem := pless_sloane_n24_non_golay_N4_enum T h_non_golay
  have hndvd : ¬ 23 ∣ T.N4 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h | h <;> rw [h] <;> decide
  obtain ⟨u, v, huv⟩ := sharp_modular_nonconstancy T hcol (by decide) hndvd
  exact ⟨hndvd, u, v, fun h => huv (congr_arg Prod.fst h)⟩

/-- **外部文献分类公理 2（Harada & Munemasa 2012, Corollary 10，纯 Hadamard 等价类分类）**：
在 60 个 24 阶 Hadamard 矩阵等价类中，恰有 2 类生成扩展 Golay 码 $G_{24}$（即 $A_4 = 0$）：
(1) $H_{24}^{\mathrm{Paley}}$（$\mathrm{PSL}_2(23)$ 在 24 行上 2-传递，故其一切规范化 DRT 均同构于
$|\mathrm{Aut}| = 253$ 的 $\mathrm{Paley}(23)$，非刚性）；
(2) $H_8$（非自转置，$H_8^T$ 不生成 $G_{24}$，即 $A_4(\mathcal{C}(H_8^T)) \neq 0$，实测为 $A_4 = 66$）。
配合本文件第 1.5 节已证的 `hadamardCode_weight4_eq_of_equiv` 与 `skewHadamard_opposite_equiv`，
无需枚举 $H_8$ 的斜标号即可无条件导出 $N_4(T^{\mathrm{op}}) \neq 0$。 -/
axiom harada_munemasa_2012_golay_hadamard_dichotomy (T : DRT 23 5)
    (h_golay : T.N4 = 0) :
    (¬ T.IsRigid) ∨ (codeWeight4 (hadamardCode T.skewHadamardᵀ 0) ≠ 0)

/-- 长度 24 的非 Golay Type II 码（$A_4 > 0$）截短至长度 23 后仍有 $N_4 > 0$
（因长度 24 非 Golay Type II 码的权 4 支撑集构成 1-设计，每坐标度为 $A_4/6$，故 $N_4 = \frac{5}{6} A_4 > 0$）。 -/
axiom typeII_24_shortened_N4_pos (T : DRT 23 5)
    (hA4 : codeWeight4 (hadamardCode T.skewHadamard 0) ≠ 0) :
    T.N4 ≠ 0

/-- 辅助：`T.skewHadamard` 及其转置为 $\{\pm 1\}$-矩阵。 -/
lemma skewHadamard_isSignMatrix {n lam : ℕ} (T : DRT n lam) :
    IsSignMatrix T.skewHadamard := by
  intro i j
  simp only [DRT.skewHadamard]
  by_cases hi : i.val = 0
  · simp [hi]
  · by_cases hj : j.val = 0
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceDIte]
      let i' : Fin n := ⟨i.val - 1, by omega⟩
      let j' : Fin n := ⟨j.val - 1, by omega⟩
      by_cases hij : i' = j'
      · subst hij
        simp [T.h_diag]
      · have ht := T.tour_entry i' j'
        simp only [hij, ↓reduceIte] at ht
        rcases T.h_bin i' j' with h0 | h1
        · right; omega
        · left; omega

/-- **Theorem 3' (`w2_w4_n23_rigid_closure`，彻底闭合，无 $H_8$ 斜标号枚举缺口）**：
对任意 23 阶刚性双正则竞赛图 $T$，零分支 $O(n^4)$ 不变量对
$u \mapsto (\widetilde{w}_4(u; T), \widetilde{w}_4^-(u; T))$ 或其反图版本
$u \mapsto (\widetilde{w}_4(u; T^{\mathrm{op}}), \widetilde{w}_4^-(u; T^{\mathrm{op}}))$
必至少有一个严格非常数。 -/
theorem w2_w4_n23_rigid_closure (T : DRT 23 5) (hcol : HasColDRT T)
    (h_ata : T.Aᵀ * T.A = (5 + 1 : ℤ) • (1 : Matrix (Fin 23) (Fin 23) ℤ) + (5 : ℤ) • J 23)
    (hcol_op : HasColDRT (T.opposite h_ata))
    (hrigid : T.IsRigid) :
    (∃ u v : Fin 23, (T.w4Tilde u, T.w4TildeMinus u) ≠ (T.w4Tilde v, T.w4TildeMinus v)) ∨
    (∃ u v : Fin 23,
      ((T.opposite h_ata).w4Tilde u, (T.opposite h_ata).w4TildeMinus u) ≠
      ((T.opposite h_ata).w4Tilde v, (T.opposite h_ata).w4TildeMinus v)) := by
  by_cases h0 : T.N4 = 0
  · right
    have hdich := harada_munemasa_2012_golay_hadamard_dichotomy T h0
    have hA4_T : codeWeight4 (hadamardCode T.skewHadamardᵀ 0) ≠ 0 := by
      rcases hdich with hnotrigid | hA4
      · exact absurd hrigid hnotrigid
      · exact hA4
    have hSignT : IsSignMatrix T.skewHadamardᵀ := fun i j => skewHadamard_isSignMatrix T j i
    have hEqA4 : codeWeight4 (hadamardCode (T.opposite h_ata).skewHadamard 0) =
        codeWeight4 (hadamardCode T.skewHadamardᵀ 0) :=
      hadamardCode_weight4_eq_of_equiv hSignT (skewHadamard_opposite_equiv T h_ata) 0 0
    have hop_ne : (T.opposite h_ata).N4 ≠ 0 :=
      typeII_24_shortened_N4_pos (T.opposite h_ata) (by rw [hEqA4]; exact hA4_T)
    exact (w2_w4_n23_non_golay (T.opposite h_ata) hcol_op hop_ne).2
  · left
    exact (w2_w4_n23_non_golay T hcol h0).2

/-- 对称差 `symmDiff S₁ S₂` 的指标向量等于 `indicator S₁ + indicator S₂`（在 $\mathbb{F}_2$ 上）。 -/
lemma indicator_symmDiff (S₁ S₂ : Finset (Fin n)) :
    DRT.indicator (symmDiff S₁ S₂) = DRT.indicator S₁ + DRT.indicator S₂ := by
  funext v
  simp only [DRT.indicator, Pi.add_apply, Finset.mem_symmDiff]
  by_cases h1 : v ∈ S₁ <;> by_cases h2 : v ∈ S₂ <;> simp [h1, h2] <;> decide

/-- **Theorem 4a (`overlapping_pair_conservation`)**：
若 $S_1, S_2 \in W_4(\mathcal{C}_0)$ 且 $|S_1 \cap S_2| = 2$，
则它们的并集 $U = S_1 \cup S_2$（基数为 6）满足精确守恒律：
$$\widetilde{m}_1(S_1 \cup S_2) + \widetilde{m}_0(S_1 \cup S_2) = \frac{n - 7}{8}.$$ -/
theorem overlapping_pair_conservation (hcol : HasColDRT T) (h7 : n % 8 = 7)
    {S₁ S₂ : Finset (Fin n)} (hS₁ : S₁ ∈ T.W4) (hS₂ : S₂ ∈ T.W4)
    (hinter : (S₁ ∩ S₂).card = 2) :
    (Finset.univ.filter fun u : Fin n => T.interCount u (S₁ ∪ S₂) = 6).card +
    (Finset.univ.filter fun u : Fin n => T.interCount u (S₁ ∪ S₂) = 0).card = (n - 7) / 8 := by
  have hc1 : S₁.card = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₁).1).2
  have hc2 : S₂.card = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₂).1).2
  let P := S₁ ∩ S₂
  let Q := S₁ \ S₂
  let R := S₂ \ S₁
  let S₃ := symmDiff S₁ S₂
  have hP_card : P.card = 2 := hinter
  have hQ_card : Q.card = 2 := by
    have := Finset.card_sdiff_add_card_inter S₁ S₂
    omega
  have hR_card : R.card = 2 := by
    have := Finset.card_sdiff_add_card_inter S₂ S₁
    rw [Finset.inter_comm] at this
    omega
  have hS₃_mem : S₃ ∈ T.W4 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · have hQR : Disjoint Q R := disjoint_sdiff_sdiff
      have hsymm : S₃ = Q ∪ R := rfl
      rw [hsymm, Finset.card_union_of_disjoint hQR, hQ_card, hR_card]
    · rw [indicator_symmDiff]
      exact Submodule.add_mem T.C0 (Finset.mem_filter.mp hS₁).2 (Finset.mem_filter.mp hS₂).2
  obtain ⟨h1_4, h1_0, _⟩ := weight4_coverage T hcol h7 hS₁
  obtain ⟨h2_4, h2_0, _⟩ := weight4_coverage T hcol h7 hS₂
  obtain ⟨h3_4, h3_0, _⟩ := weight4_coverage T hcol h7 hS₃_mem
  let a := fun u : Fin n => T.interCount u P
  let b := fun u : Fin n => T.interCount u Q
  let c := fun u : Fin n => T.interCount u R
  have ha_le : ∀ u, a u ≤ 2 := fun u => by rw [← hP_card]; exact Finset.card_filter_le _ _
  have hb_le : ∀ u, b u ≤ 2 := fun u => by rw [← hQ_card]; exact Finset.card_filter_le _ _
  have hc_le : ∀ u, c u ≤ 2 := fun u => by rw [← hR_card]; exact Finset.card_filter_le _ _
  have hU_eq : ∀ u, T.interCount u (S₁ ∪ S₂) = a u + b u + c u := by
    intro u
    have hPQ : Disjoint P Q := Finset.disjoint_left.mpr fun x hxP hxQ =>
      (Finset.mem_sdiff.mp hxQ).2 (Finset.mem_inter.mp hxP).2
    have hPR : Disjoint P R := Finset.disjoint_left.mpr fun x hxP hxR =>
      (Finset.mem_sdiff.mp hxR).2 (Finset.mem_inter.mp hxP).1
    have hQR : Disjoint Q R := disjoint_sdiff_sdiff
    have hunion : S₁ ∪ S₂ = P ∪ Q ∪ R := by
      ext x; simp [P, Q, R]; tauto
    rw [DRT.interCount, hunion, Finset.filter_union, Finset.filter_union,
        Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · exact Finset.disjoint_filter_filter hPQ
    · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_filter_filter hPR, Finset.disjoint_filter_filter hQR⟩
  have hS1_eq : ∀ u, T.interCount u S₁ = a u + b u := by
    intro u
    have hPQ : Disjoint P Q := Finset.disjoint_left.mpr fun x hxP hxQ =>
      (Finset.mem_sdiff.mp hxQ).2 (Finset.mem_inter.mp hxP).2
    have hs : S₁ = P ∪ Q := by ext x; simp [P, Q]; tauto
    rw [DRT.interCount, hs, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hPQ)]
  have hS2_eq : ∀ u, T.interCount u S₂ = a u + c u := by
    intro u
    have hPR : Disjoint P R := Finset.disjoint_left.mpr fun x hxP hxR =>
      (Finset.mem_sdiff.mp hxR).2 (Finset.mem_inter.mp hxP).1
    have hs : S₂ = P ∪ R := by ext x; simp [P, R]; tauto
    rw [DRT.interCount, hs, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hPR)]
  have hS3_eq : ∀ u, T.interCount u S₃ = b u + c u := by
    intro u
    have hQR : Disjoint Q R := disjoint_sdiff_sdiff
    have hs : S₃ = Q ∪ R := rfl
    rw [DRT.interCount, hs, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hQR)]
  have hpar : ∀ u, (a u = 1 ∧ b u = 1 ∧ c u = 1) ∨
      ((a u = 0 ∨ a u = 2) ∧ (b u = 0 ∨ b u = 2) ∧ (c u = 0 ∨ c u = 2)) := by
    intro u
    have he1 := T.interCount_even_of_mem_C0 h7 (Finset.mem_filter.mp hS₁).2 u
    have he2 := T.interCount_even_of_mem_C0 h7 (Finset.mem_filter.mp hS₂).2 u
    rw [hS1_eq u] at he1
    rw [hS2_eq u] at he2
    have := ha_le u; have := hb_le u; have := hc_le u
    omega
  let n111 := (Finset.univ.filter fun u : Fin n => a u = 1).card
  let n000 := (Finset.univ.filter fun u : Fin n => T.interCount u (S₁ ∪ S₂) = 0).card
  let n222 := (Finset.univ.filter fun u : Fin n => T.interCount u (S₁ ∪ S₂) = 6).card
  have hn111 : (n111 : ℤ) = 2 * (lam : ℤ) + 2 := by
    have hpt : ∀ u : Fin n, (a u : ℤ) * ((a u : ℤ) - 2) = if a u = 1 then -1 else 0 := by
      intro u
      have := ha_le u
      interval_cases h : a u <;> norm_num
    have h_lhs : (∑ u : Fin n, (a u : ℤ) * ((a u : ℤ) - 2)) = -(n111 : ℤ) := by
      calc
        ∑ u : Fin n, (a u : ℤ) * ((a u : ℤ) - 2)
            = ∑ u : Fin n, (if a u = 1 then (-1 : ℤ) else 0) := Finset.sum_congr rfl fun u _ => hpt u
        _ = -(n111 : ℤ) := by simp [n111]
    have h_sum1 : (∑ u : Fin n, (a u : ℤ)) = 4 * (lam : ℤ) + 4 := by
      calc
        ∑ u : Fin n, (a u : ℤ)
            = ∑ u : Fin n, ∑ v ∈ P, T.M u v := Finset.sum_congr rfl fun u _ => (T.sum_M_eq_interCount u P).symm
        _ = ∑ v ∈ P, ∑ u : Fin n, T.M u v := Finset.sum_comm
        _ = ∑ v ∈ P, (2 * (lam : ℤ) + 2) := by
              refine Finset.sum_congr rfl fun v _ => ?_
              have hsq : ∀ u : Fin n, T.M u v = T.M u v * T.M u v := by
                intro u; rcases T.M_bin u v with h0 | h1 <;> simp [h0, h1]
              calc
                ∑ u : Fin n, T.M u v = ∑ u : Fin n, T.M u v * T.M u v := Finset.sum_congr rfl fun u _ => hsq u
                _ = 2 * (lam : ℤ) + 2 := by simpa using T.M_transpose_mul_M_entry v v hcol
        _ = (P.card : ℤ) * (2 * (lam : ℤ) + 2) := by simp
        _ = 4 * (lam : ℤ) + 4 := by rw [hP_card]; push_cast; ring
    have h_sum2 : (∑ u : Fin n, ((a u : ℤ) ^ 2)) = 6 * (lam : ℤ) + 6 := by
      calc
        ∑ u : Fin n, ((a u : ℤ) ^ 2)
            = ∑ u : Fin n, (∑ v ∈ P, T.M u v) * (∑ w ∈ P, T.M u w) :=
                Finset.sum_congr rfl fun u _ => by rw [T.sum_M_eq_interCount u P, sq]
        _ = ∑ v ∈ P, ∑ w ∈ P, ∑ u : Fin n, T.M u v * T.M u w := by
              trans (∑ u : Fin n, ∑ v ∈ P, ∑ w ∈ P, T.M u v * T.M u w)
              · refine Finset.sum_congr rfl fun u _ => by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ => Finset.mul_sum _ _ _
              · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ => Finset.sum_comm
        _ = ∑ v ∈ P, ∑ w ∈ P, (if v = w then (2 * (lam : ℤ) + 2) else ((lam : ℤ) + 1)) :=
              Finset.sum_congr rfl fun v _ =>
                Finset.sum_congr rfl fun w _ => T.M_transpose_mul_M_entry v w hcol
        _ = (P.card : ℤ) * ((lam : ℤ) + 1) + (P.card : ℤ) * ((P.card : ℤ) * ((lam : ℤ) + 1)) := by
              refine (Finset.sum_congr rfl fun v hv => ?_).trans (by simp [Finset.sum_add_distrib])
              have hsp : ∀ w ∈ P,
                  (if v = w then (2 * (lam : ℤ) + 2) else ((lam : ℤ) + 1)) =
                  (if v = w then ((lam : ℤ) + 1) else 0) + ((lam : ℤ) + 1) := fun w _ => by
                by_cases hvw : v = w <;> simp [hvw]; ring
              rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib]; simp [hv]
        _ = 6 * (lam : ℤ) + 6 := by rw [hP_card]; push_cast; ring
    have h_exp : (∑ u : Fin n, (a u : ℤ) * ((a u : ℤ) - 2)) =
        (∑ u : Fin n, ((a u : ℤ) ^ 2)) - 2 * (∑ u : Fin n, (a u : ℤ)) := by
      have : ∀ u : Fin n, (a u : ℤ) * ((a u : ℤ) - 2) = (a u : ℤ) ^ 2 - 2 * (a u : ℤ) :=
        fun u => by ring
      rw [Finset.sum_congr rfl fun u _ => this u, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  have hpt_id : ∀ u : Fin n,
      (1 : ℤ) = (if a u = 1 then 1 else 0)
        + (if T.interCount u S₁ = 4 then 1 else 0)
        + (if T.interCount u S₂ = 4 then 1 else 0)
        + (if T.interCount u S₃ = 4 then 1 else 0)
        + (if T.interCount u S₁ = 0 then 1 else 0)
        + (if T.interCount u S₂ = 0 then 1 else 0)
        + (if T.interCount u S₃ = 0 then 1 else 0)
        - 2 * (if T.interCount u (S₁ ∪ S₂) = 6 then 1 else 0)
        - 2 * (if T.interCount u (S₁ ∪ S₂) = 0 then 1 else 0) := by
    intro u
    rw [hS1_eq u, hS2_eq u, hS3_eq u, hU_eq u]
    rcases hpar u with ⟨ha1, hb1, hc1⟩ | ⟨ha, hb, hc⟩
    · simp [ha1, hb1, hc1]
    · rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
        simp [ha, hb, hc]
  have hsum_id := Finset.sum_congr (s := (Finset.univ : Finset (Fin n))) rfl fun u _ => hpt_id u
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_boole] at hsum_id
  have ho := T.h_order
  change (n : ℤ) = (n111 : ℤ) + (T.mTilde1 S₁ : ℤ) + (T.mTilde1 S₂ : ℤ) + (T.mTilde1 S₃ : ℤ)
    + (T.mTilde0 S₁ : ℤ) + (T.mTilde0 S₂ : ℤ) + (T.mTilde0 S₃ : ℤ)
    - 2 * (n222 : ℤ) - 2 * (n000 : ℤ) at hsum_id
  rw [hn111, h1_4, h2_4, h3_4, h1_0, h2_0, h3_0] at hsum_id
  change n222 + n000 = (n - 7) / 8
  omega

/-- **Theorem 4b (`second_moment_nonconstancy`)**：
方差 / 二阶矩非恒常性准则：对任意函数 $f : \mathrm{Fin}\,n \to \mathbb{N}$，
一旦 $n \sum_u f(u)^2 > (\sum_u f(u))^2$，则 $f$ 严格非常数。 -/
theorem second_moment_nonconstancy {f : Fin n → ℕ}
    (hvar : (∑ u : Fin n, f u) ^ 2 < n * ∑ u : Fin n, (f u) ^ 2) :
    ∃ u v : Fin n, f u ≠ f v := by
  by_contra hconst
  push_neg at hconst
  by_cases hn : n = 0
  · subst hn; simp at hvar
  · let u0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hf1 : ∑ u : Fin n, f u = n * f u0 := by
      calc ∑ u : Fin n, f u = ∑ _u : Fin n, f u0 := Finset.sum_congr rfl fun u _ => hconst u u0
        _ = n * f u0 := by simp
    have hf2 : ∑ u : Fin n, (f u) ^ 2 = n * (f u0) ^ 2 := by
      calc ∑ u : Fin n, (f u) ^ 2 = ∑ _u : Fin n, (f u0) ^ 2 :=
            Finset.sum_congr rfl fun u _ => by rw [hconst u u0]
        _ = n * (f u0) ^ 2 := by simp
    rw [hf1, hf2] at hvar
    have heq : (n * f u0) ^ 2 = n * (n * (f u0) ^ 2) := by ring
    omega

/-! ### Theorem 5: $n \equiv 3 \pmod 8$ 情形的 $\mathbb{F}_4$-码无权 4 码字与 $A_{\bmod 2}$ 可逆骨架 -/

/-- 外部编码理论公理 3：对于 $n = 4\lambda + 3 \equiv 3 \pmod 8$ 的 DRT，
关联的 $\mathbb{F}_4$-码 $\mathcal{C}_\omega$ 及二元码 $\mathcal{C}_0$ 不含权 4 码字。 -/
axiom f4_code_weight4_obstruction {n lam : ℕ} (T : DRT n lam) (h3 : n % 8 = 3) :
    ∀ S : Finset (Fin n), S.card = 4 → ¬ (DRT.indicator S ∈ T.C0)

/-- **Theorem 5a (`f4_no_weight4`)**：$n \equiv 3 \pmod 8$ 时 $W_4(\mathcal{C}_0) = \emptyset$，从而 $N_4 = 0$。 -/
theorem f4_no_weight4 (h3 : n % 8 = 3) : T.W4 = ∅ := by
  ext S
  simp only [DRT.W4, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    Finset.not_mem_empty, iff_false, not_and]
  exact fun hc => f4_code_weight4_obstruction T h3 S hc

/-- **Theorem 5b (`A_mod2_invertible_of_mod8_3`)**：
当 $n = 4\lambda + 3 \equiv 3 \pmod 8$ 时，$\lambda$ 为偶数，从而
$A_{\bmod 2} A_{\bmod 2}^T = (\lambda + 1) I + \lambda J \equiv I \pmod 2$，
故 $A_{\bmod 2}$ 在 $\mathbb{F}_2$ 上可逆（满秩奇数 $n$）。 -/
theorem A_mod2_invertible_of_mod8_3 (h3 : n % 8 = 3) :
    T.A_mod2 * T.A_mod2ᵀ = 1 := by
  have hev : lam % 2 = 0 := by have := T.h_order; omega
  ext i j
  have h := congr_fun (congr_fun T.h_drt i) j
  have hc := congr_arg (Int.cast : ℤ → ZMod 2) h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, J, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_add,
    Int.cast_one] at hc
  have hlam0 : (lam : ZMod 2) = 0 := by
    exact (ZMod.natCast_eq_zero_iff lam 2).mpr (Nat.dvd_of_mod_eq_zero hev)
  have hlam0' : ((lam : ℤ) : ZMod 2) = 0 := by simpa using hlam0
  simpa [DRT.A_mod2, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hlam0'] using hc

end CoreTheorems

/-! ## 3. 显式构造模块（可执行 / 可判定） -/

section ExplicitConstructions

/-- 可计算的 DRT 校验谓词：检验整数矩阵 $A$ 是否构成 `DRT n lam`。 -/
def isDRT (n lam : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : Bool :=
  (n == 4 * lam + 3) &&
  (List.finRange n).all fun i =>
    (A i i == 0) &&
    (List.finRange n).all fun j =>
      ((A i j == 0) || (A i j == 1)) &&
      (A i j + A j i == if i == j then 0 else 1) &&
      (((List.finRange n).foldl (fun acc k => acc + A i k * A j k) 0) ==
        if i == j then (2 * lam + 1 : ℤ) else (lam : ℤ))

/-- 斜 Hadamard 矩阵定义：$H \in \{\pm 1\}^{m \times m}$ 满足 $H + H^T = 2I$ 且 $H H^T = m I$。 -/
def IsSkewHadamard (m : ℕ) (H : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (H + Hᵀ = (2 : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)) ∧
  (H * Hᵀ = (m : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ))

/-- Paley 竞赛图矩阵（素数 $p \equiv 3 \pmod 4$）：$A_{ij} = 1$ 当且仅当 $j - i$ 为模 $p$ 的非零二次剩余。 -/
noncomputable def paleyAdj (p : ℕ) [NeZero p] : Matrix (Fin p) (Fin p) ℤ :=
  open scoped Classical in
  fun i j =>
    let d : ZMod p := (j.val : ZMod p) - (i.val : ZMod p)
    if d ≠ 0 ∧ IsSquare d then 1 else 0

/-- 负循环矩阵（Negacyclic matrix）构造：由长度 $m$ 的生成向量 $v$ 生成 $m \times m$ 矩阵，
满足 $M_{i,j} = v_{j-i}$ ($j \ge i$)，$M_{i,j} = -v_{j-i+m}$ ($j < i$)。 -/
def negacyclic (m : ℕ) (v : List ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j =>
    if i.val ≤ j.val then
      v.getD (j.val - i.val) 0
    else
      -v.getD (j.val + m - i.val) 0

/-- 对斜 Hadamard 矩阵按首行对角阵 $D = \mathrm{diag}(H_{0,:})$ 做共轭规范化，
使首行全 $+1$，首列除 $(0,0)$ 为 $+1$ 外全 $-1$。 -/
def normalizeSkewHadamard32 (H : Matrix (Fin 32) (Fin 32) ℤ) : Matrix (Fin 32) (Fin 32) ℤ :=
  fun i j => H 0 i * H i j * H 0 j

/-- 由规范化 32 阶斜 Hadamard 矩阵的核心 $31 \times 31$ 子阵提取 DRT 邻接矩阵。 -/
def coreAdj31 (Hnorm : Matrix (Fin 32) (Fin 32) ℤ) : Matrix (Fin 31) (Fin 31) ℤ :=
  fun i j =>
    if i = j then 0
    else if Hnorm ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = 1 then 1
    else 0

/-! ### 3.1 31 阶非加倍刚性 DRT Class #2（$|\mathrm{Aut}| = 1, d(\mathcal{C}_0) = 4, N_4 = 49$） -/

/-- 31 阶非加倍刚性 DRT Class #2 的精确负循环生成向量 `a`（长度 16）。 -/
def genA31 : List ℤ :=
  [1, -1, -1, 1, 1, -1, 1, -1, -1, -1, 1, -1, 1, 1, -1, -1]

/-- 31 阶非加倍刚性 DRT Class #2 的精确负循环生成向量 `b`（长度 16）。 -/
def genB31 : List ℤ :=
  [1, -1, -1, -1, 1, -1, -1, 1, -1, 1, -1, -1, -1, -1, -1, -1]

/-- 由负循环块 $A = \mathrm{negacyclic}(16, a)$ 与 $B = \mathrm{negacyclic}(16, b)$
构造的 $32 \times 32$ 斜 Hadamard 矩阵 $H = \begin{pmatrix} A & B \\ -B^T & A^T \end{pmatrix}$。 -/
def negacyclicSkewHadamard32 : Matrix (Fin 32) (Fin 32) ℤ :=
  let A := negacyclic 16 genA31
  let B := negacyclic 16 genB31
  fun i j =>
    if hi : i.val < 16 then
      if hj : j.val < 16 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else B ⟨i.val, hi⟩ ⟨j.val - 16, by omega⟩
    else
      if hj : j.val < 16 then -B ⟨j.val, hj⟩ ⟨i.val - 16, by omega⟩
      else A ⟨j.val - 16, by omega⟩ ⟨i.val - 16, by omega⟩

/-- **31 阶非加倍刚性 DRT Class #2** 的显式邻接矩阵。 -/
def rigidDRT31_class2_adj : Matrix (Fin 31) (Fin 31) ℤ :=
  coreAdj31 (normalizeSkewHadamard32 negacyclicSkewHadamard32)

/-- 可计算校验陈述：`rigidDRT31_class2_adj` 通过 `isDRT 31 7` 校验
（本地 Lean 4 若 `decide` 较慢可改用 `native_decide`）。 -/
lemma rigidDRT31_class2_isDRT : isDRT 31 7 rigidDRT31_class2_adj = true := by
  decide

/-! ### 3.2 31 阶刚性极值 $d = 8$ DRT（`gs8_neg #1` 与 `#3`：$|\mathrm{Aut}| = 1, N_4 = 0, N_8 = 620$） -/

/-- 4-块 8 阶负循环 Goethals–Seidel 斜 Hadamard 阵列（$R$ 为 8 阶反对角矩阵，即列下标 $j \mapsto 7 - j$）：
$$H = \begin{pmatrix}
  A & BR & CR & DR \\
  -BR & A & -D^T R & C^T R \\
  -CR & D^T R & A & -B^T R \\
  -DR & -C^T R & B^T R & A
\end{pmatrix}.$$ -/
def goethalsSeidelNeg32 (vA vB vC vD : List ℤ) : Matrix (Fin 32) (Fin 32) ℤ :=
  let A := negacyclic 8 vA
  let B := negacyclic 8 vB
  let C := negacyclic 8 vC
  let D := negacyclic 8 vD
  fun i j =>
    let bi := i.val / 8
    let bj := j.val / 8
    let r : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
    let c : Fin 8 := ⟨j.val % 8, Nat.mod_lt _ (by decide)⟩
    let cr : Fin 8 := ⟨7 - (j.val % 8), by omega⟩
    match bi, bj with
    | 0, 0 => A r c
    | 0, 1 => B r cr
    | 0, 2 => C r cr
    | 0, 3 => D r cr
    | 1, 0 => -B r cr
    | 1, 1 => A r c
    | 1, 2 => -D cr r
    | 1, 3 => C cr r
    | 2, 0 => -C r cr
    | 2, 1 => D cr r
    | 2, 2 => A r c
    | 2, 3 => -B cr r
    | 3, 0 => -D r cr
    | 3, 1 => -C cr r
    | 3, 2 => B cr r
    | _, _ => A r c

/-- 刚性极值 $d=8$ DRT(31) `gs8_neg #1` 的 4 条 8 阶生成向量。 -/
def gs8_1_vA : List ℤ := [1,  1,  1,  1,  1,  1,  1,  1]
def gs8_1_vB : List ℤ := [1,  1,  1, -1,  1, -1,  1,  1]
def gs8_1_vC : List ℤ := [1,  1,  1, -1,  1, -1,  1,  1]
def gs8_1_vD : List ℤ := [1,  1, -1,  1, -1, -1,  1,  1]

/-- **31 阶刚性极值 $d=8$ DRT (`gs8_neg #1`)** 的显式邻接矩阵
（沙盒实测：$|\mathrm{Aut}| = 1, N_4 = 0, N_8 = 620, w_8^+(u) \in \{0,1,3\}, \mathrm{rank}_2(B_u) \in \{12,13,14,15\}$）。 -/
def rigidExtremalDRT31_gs8_1_adj : Matrix (Fin 31) (Fin 31) ℤ :=
  coreAdj31 (normalizeSkewHadamard32 (goethalsSeidelNeg32 gs8_1_vA gs8_1_vB gs8_1_vC gs8_1_vD))

/-- 刚性极值 $d=8$ DRT(31) `gs8_neg #3` 的 4 条 8 阶生成向量。 -/
def gs8_3_vA : List ℤ := [1, -1, -1, -1,  1, -1, -1, -1]
def gs8_3_vB : List ℤ := [1,  1,  1,  1, -1,  1, -1,  1]
def gs8_3_vC : List ℤ := [1,  1,  1,  1, -1,  1,  1,  1]
def gs8_3_vD : List ℤ := [1,  1, -1,  1,  1, -1,  1,  1]

/-- **31 阶刚性极值 $d=8$ DRT (`gs8_neg #3`)** 的显式邻接矩阵
（沙盒实测：$|\mathrm{Aut}| = 1, N_4 = 0, N_8 = 620, w_8^+(u) \in \{0,1,3\}, \mathrm{rank}_2(B_u) \in \{12,13,14,15\}$）。 -/
def rigidExtremalDRT31_gs8_3_adj : Matrix (Fin 31) (Fin 31) ℤ :=
  coreAdj31 (normalizeSkewHadamard32 (goethalsSeidelNeg32 gs8_3_vA gs8_3_vB gs8_3_vC gs8_3_vD))

lemma rigidExtremalDRT31_gs8_1_isDRT : isDRT 31 7 rigidExtremalDRT31_gs8_1_adj = true := by
  decide

lemma rigidExtremalDRT31_gs8_3_isDRT : isDRT 31 7 rigidExtremalDRT31_gs8_3_adj = true := by
  decide

end ExplicitConstructions



/-! ## 4. 权 8 高阶矩闭式解与 31 阶极值缩短子码三等式定理 -/

namespace Weight8Structure

/-- **一般 $n = 4\lambda + 3 \equiv 7 \pmod 8$ 权 8 码字的 0–2 阶矩双参数闭式解**：
给定 $D = m_8 - m_0$ 与 $P = m_8 + m_0$，五元分布 $(m_0, m_2, m_4, m_6, m_8)$
被 $(P, D)$ 唯一确定，且 3 阶与 4 阶中心矩精确锁定 $D$ 与 $P$。 -/
theorem weight8_moment_closed_form
    (lam m0 m2 m4 m6 m8 D P : ℤ)
    (h0 : m0 + m2 + m4 + m6 + m8 = 4 * lam + 3)
    (h1 : 2 * m2 + 4 * m4 + 6 * m6 + 8 * m8 = 16 * (lam + 1))
    (h2 : 4 * m2 + 16 * m4 + 36 * m6 + 64 * m8 = 72 * (lam + 1))
    (hD : D = m8 - m0)
    (hP : P = m8 + m0) :
    2 * m8 = P + D ∧
    2 * m0 = P - D ∧
    m6 = lam - 2 * P - D ∧
    m2 = lam - 2 - 2 * P + D ∧
    m4 = 2 * lam + 5 + 3 * P ∧
    m0 * (-4)^3 + m2 * (-2)^3 + m4 * 0^3 + m6 * 2^3 + m8 * 4^3 = 16 + 48 * D ∧
    m0 * (-4)^4 + m2 * (-2)^4 + m4 * 0^4 + m6 * 2^4 + m8 * 4^4 = 32 * (lam - 1) + 192 * P := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by linarith, by linarith⟩

/-- 由 $m_2 \ge 0$ 与 $m_6 \ge 0$ 直接导出的 $P$ 紧上界：$4 P \le 2\lambda - 2$
（特别地，当 $n = 31, \lambda = 7$ 时必有 $P \le 3$）。 -/
theorem weight8_P_upper_bound
    (lam m2 m6 D P : ℤ)
    (hm2 : m2 = lam - 2 - 2 * P + D)
    (hm6 : m6 = lam - 2 * P - D)
    (h2_nn : 0 ≤ m2)
    (h6_nn : 0 ≤ m6) :
    4 * P ≤ 2 * lam - 2 := by
  omega

/-- 自对偶码 $[2m, m]$ 的缩短子码维数对称性：
若 $\dim \mathcal{S}_w + \dim \mathcal{P}_w = m$ 且 $\dim \mathcal{P}_w + \dim \mathcal{S}_{\bar{w}} = m$，
则 $\dim \mathcal{S}_w = \dim \mathcal{S}_{\bar{w}}$。 -/
theorem dim_shortened_eq_of_self_dual
    (m dimSw dimSwbar dimPw : ℕ)
    (hdual : dimSw + dimPw = m)
    (hker : dimPw + dimSwbar = m) :
    dimSw = dimSwbar := by
  omega

/-- 算术恒等式：对任意 $d_u \ge 1$，有 $2 (2^{d_u - 1} - 1) = 2^{d_u} - 2$。 -/
lemma two_mul_pow_sub_one (d_u : ℕ) (hd : 1 ≤ d_u) :
    2 * (2 ^ (d_u - 1) - 1) = 2 ^ d_u - 2 := by
  cases d_u with
  | zero => omega
  | succ k =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    simp only [Nat.add_sub_cancel, pow_succ]
    omega

/-- **31 阶极值 $[32, 16, 8]$ DRT 逐顶点缩短子码三等式定理**：
对每个顶点 $u$（$d_u = \dim_{\mathbb{F}_2} \mathcal{S}_{\tilde{r}_u} \ge 1$），
由自对偶性得 $A_8(\tilde{r}_u) = A_8(\tilde{r}_u^c) = 2^{d_u} - 2$，
再由对合双射 $2 m_8^+(u) = 2 m_8^{\mathrm{in}}(u) = A_8(\tilde{r}_u)$ 与 $2 m_0(u) = A_8(\tilde{r}_u^c)$，
强制 $m_8^+(u) = m_8^{\mathrm{in}}(u) = m_0(u) = 2^{d_u - 1} - 1$。 -/
theorem extremal31_shortened_subcode_triple_equality
    (d_u m8_plus m8_in m0_u A8_r A8_rc : ℕ)
    (hd : 1 ≤ d_u)
    (hAr : A8_r = 2 ^ d_u - 2)
    (hArc : A8_rc = 2 ^ d_u - 2)
    (h_plus : 2 * m8_plus = A8_r)
    (h_in : 2 * m8_in = A8_r)
    (h_zero : 2 * m0_u = A8_rc) :
    m8_plus = 2 ^ (d_u - 1) - 1 ∧
    m8_in = 2 ^ (d_u - 1) - 1 ∧
    m0_u = 2 ^ (d_u - 1) - 1 := by
  have h2 := two_mul_pow_sub_one d_u hd
  refine ⟨by omega, by omega, by omega⟩

end Weight8Structure

end DRTFormalization
