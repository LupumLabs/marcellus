import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic

/-! Finite-dimensional lower bounds for a family of moving jumps. -/

namespace Max.FutureWorkWidth

open scoped BigOperators RealInnerProductSpace
open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m r : ℕ}

/-- Complete the square in the coefficients of an arbitrary reconstruction. -/
theorem residual_identity (x : E) (q : Fin r → E) (hq : Orthonormal ℝ q)
    (b : Fin r → ℝ) :
    ‖x - ∑ k, b k • q k‖ ^ 2 =
      ‖x‖ ^ 2 - ∑ k, ⟪x, q k⟫ ^ 2 + ∑ k, (b k - ⟪x, q k⟫) ^ 2 := by
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (∑ k, b k • q k), hq.inner_sum b b]
  simp only [inner_sum, real_inner_smul_right, RCLike.conj_to_real]
  have hs : ∑ k, (b k - ⟪x, q k⟫) ^ 2 =
      (∑ k, b k * b k) - 2 * (∑ k, b k * ⟪x, q k⟫) + ∑ k, ⟪x, q k⟫ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hs]
  ring

/-- Bessel's inequality, summed over decoder columns, charges one dimension per column. -/
theorem orthonormal_width (e : Fin m → E) (he : Orthonormal ℝ e)
    (q : Fin r → E) (hq : Orthonormal ℝ q) (b : Fin m → Fin r → ℝ)
    (δ : ℝ) (h : ∀ i, ‖e i - ∑ k, b i k • q k‖ ≤ δ) :
    (m : ℝ) * (1 - δ ^ 2) ≤ r := by
  have row (i : Fin m) : 1 - δ ^ 2 ≤ ∑ k, ⟪e i, q k⟫ ^ 2 := by
    have hb := residual_identity (e i) q hq (b i)
    rw [he.1 i, one_pow] at hb
    have hn : 0 ≤ ∑ k, (b i k - ⟪e i, q k⟫) ^ 2 :=
      Finset.sum_nonneg fun k _ => sq_nonneg _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (h i) 2
    linarith
  have col (k : Fin r) : ∑ i, ⟪e i, q k⟫ ^ 2 ≤ 1 := by
    simpa [hq.1 k] using he.sum_inner_products_le (s := Finset.univ) (q k)
  calc
    (m : ℝ) * (1 - δ ^ 2) = ∑ _ : Fin m, (1 - δ ^ 2) := by simp [mul_sub]
    _ ≤ ∑ i, ∑ k, ⟪e i, q k⟫ ^ 2 := Finset.sum_le_sum fun i _ => row i
    _ = ∑ k, ∑ i, ⟪e i, q k⟫ ^ 2 := Finset.sum_comm
    _ ≤ ∑ _ : Fin r, (1 : ℝ) := Finset.sum_le_sum fun k _ => col k
    _ = r := by simp

/-- Any common decoded subspace with the stated error has this minimum dimension.
    The path can start at any offset; its increments are orthogonal equal jumps. -/
theorem jump_width (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (e : Fin m → E) (he : Orthonormal ℝ e) (s : Fin (m + 1) → E)
    {a ε : ℝ} (ha : 0 < a) (hs : ∀ i : Fin m, s i.succ - s i.castSucc = a • e i)
    (w : Fin (m + 1) → V) (hw : ∀ j, ‖s j - (w j : E)‖ ≤ ε) :
    (m : ℝ) * (1 - 4 * ε ^ 2 / a ^ 2) ≤ Module.finrank ℝ V := by
  let Q := stdOrthonormalBasis ℝ V
  let q := V.subtypeₗᵢ ∘ Q
  have hq : Orthonormal ℝ q := V.subtypeₗᵢ.orthonormal_comp_iff.mpr Q.orthonormal
  let v (i : Fin m) : V := a⁻¹ • (w i.succ - w i.castSucc)
  let b (i : Fin m) := Q.repr (v i)
  have hrepr (i : Fin m) : ∑ k, b i k • q k = (v i : E) := by
    simpa [q, b] using congrArg V.subtype (Q.sum_repr (v i))
  have happrox (i : Fin m) : ‖e i - ∑ k, b i k • q k‖ ≤ a⁻¹ * (2 * ε) := by
    rw [hrepr]
    have heq : e i - (v i : E) =
        a⁻¹ • ((s i.succ - (w i.succ : E)) - (s i.castSucc - (w i.castSucc : E))) := by
      have hh := congrArg (a⁻¹ • ·) (hs i)
      rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] at hh
      rw [← hh]
      change _ - a⁻¹ • ((w i.succ : E) - (w i.castSucc : E)) = _
      rw [← smul_sub]
      congr 1
      abel
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ha.le)
    exact (norm_sub_le _ _).trans (by linarith [hw i.succ, hw i.castSucc])
  have hb := orthonormal_width e he q hq (fun i k => b i k) _ happrox
  convert hb using 1
  ring

/-- The prefix at position j has coefficient a on exactly the coordinates below j. -/
def prefixStep (e : Fin m → E) (a : ℝ) (j : Fin (m + 1)) : E :=
  ∑ i : Fin m, if i.val < j.val then a • e i else 0

theorem prefix_increment (e : Fin m → E) (a : ℝ) (j : Fin m) :
    prefixStep e a j.succ - prefixStep e a j.castSucc = a • e j := by
  rw [prefixStep, prefixStep, ← Finset.sum_sub_distrib]
  have hi (i : Fin m) :
      (if i.val < j.succ.val then a • e i else 0) -
      (if i.val < j.castSucc.val then a • e i else 0) =
      (if i = j then a • e j else 0) := by
    simp only [Fin.val_succ, Fin.val_castSucc]
    by_cases hij : i = j
    · subst i
      simp
    · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hlt : i.val < j.val + 1 ↔ i.val < j.val := by omega
      simp [hlt, hij]
  simp_rw [hi]
  simp

theorem prefix_width (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (e : Fin m → E) (he : Orthonormal ℝ e) {a ε : ℝ} (ha : 0 < a)
    (w : Fin (m + 1) → V) (hw : ∀ j, ‖prefixStep e a j - (w j : E)‖ ≤ ε) :
    (m : ℝ) * (1 - 4 * ε ^ 2 / a ^ 2) ≤ Module.finrank ℝ V :=
  jump_width V e he (prefixStep e a) ha (prefix_increment e a) w hw

/-- Column form of the prefix estimate. The decoder columns may even be dependent. -/
theorem decoded_prefix_width (e : Fin m → E) (he : Orthonormal ℝ e)
    {a ε : ℝ} (ha : 0 < a) (q : Fin r → E) (z : Fin (m + 1) → Fin r → ℝ)
    (h : ∀ j, ‖prefixStep e a j - ∑ k, z j k • q k‖ ≤ ε) :
    (m : ℝ) * (1 - 4 * ε ^ 2 / a ^ 2) ≤ r := by
  let V := Submodule.span ℝ (Set.range q)
  letI : FiniteDimensional ℝ V := Module.Finite.span_of_finite ℝ (Set.finite_range q)
  let w (j : Fin (m + 1)) : V :=
    ⟨∑ k, z j k • q k, V.sum_mem fun k _ =>
      V.smul_mem _ (Submodule.subset_span (Set.mem_range_self k))⟩
  have hw := prefix_width V e he ha w h
  have hdim : Module.finrank ℝ V ≤ r := by
    simpa [V, Set.finrank] using finrank_range_le_card (R := ℝ) q
  exact hw.trans (by exact_mod_cast hdim)

/-- Subtracting a variable multiple of a fixed vector from every prefix costs
    at most one dimension, also when the ambient space is infinite-dimensional. -/
theorem offset_subspace_width (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (e : Fin m → E) (he : Orthonormal ℝ e) {a ε : ℝ} (ha : 0 < a)
    (c : E) (β : Fin (m + 1) → ℝ) (w : Fin (m + 1) → V)
    (h : ∀ j, ‖prefixStep e a j - β j • c - (w j : E)‖ ≤ ε) :
    (m : ℝ) * (1 - 4 * ε ^ 2 / a ^ 2) ≤ Module.finrank ℝ V + 1 := by
  classical
  let S := Submodule.span ℝ {c}
  let W := V ⊔ S
  let w' (j : Fin (m + 1)) : W :=
    ⟨(w j : E) + β j • c, Submodule.mem_sup.mpr
      ⟨(w j : E), (w j).2, β j • c, S.smul_mem _ (Submodule.mem_span_singleton_self c), rfl⟩⟩
  have hj (j) : ‖prefixStep e a j - (w' j : E)‖ ≤ ε := by
    change ‖_ - ((w j : E) + β j • c)‖ ≤ ε
    rw [add_comm, ← sub_sub]
    exact h j
  have hw := prefix_width W e he ha w' hj
  have hS : Module.finrank ℝ S ≤ 1 := by
    simpa [S] using (finrank_span_le_card (R := ℝ) ({c} : Set E))
  have hW := Submodule.finrank_add_le_finrank_add_finrank V S
  have : Module.finrank ℝ W ≤ Module.finrank ℝ V + 1 :=
    hW.trans (Nat.add_le_add_left hS _)
  exact hw.trans (by exact_mod_cast this)

/-- Opposite unit sources with the same zero state force a work decoder's error
    to dominate the kernel component of each test. The decoder can be nonlinear. -/
theorem kernel_projection_le {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] F) (t : E) (d : F → ℝ) {ε : ℝ}
    (h : ∀ x : E, ‖x‖ ≤ 1 → |⟪t, x⟫ - d (A x)| ≤ ε) :
    ‖A.ker.starProjection t‖ ≤ ε := by
  let p := A.ker.starProjection t
  have hp : A p = 0 := A.ker.starProjection_apply_mem t
  change ‖p‖ ≤ ε
  by_cases hzero : p = 0
  · rw [hzero, norm_zero]
    exact (abs_nonneg _).trans (h 0 (by simp))
  let u := NormedSpace.normalize p
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize hzero
  have hau : A u = 0 := by simp [u, NormedSpace.normalize, hp]
  have hin : ⟪t, p⟫ = ‖p‖ ^ 2 := by
    have hperp := Submodule.starProjection_inner_eq_zero t p
      (K := A.ker) (A.ker.starProjection_apply_mem t)
    change ⟪t - p, p⟫ = 0 at hperp
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at hperp
    linarith
  have hunit : ⟪t, u⟫ = ‖p‖ := by
    rw [show u = ‖p‖⁻¹ • p from rfl, real_inner_smul_right, hin]
    field_simp [norm_ne_zero_iff.mpr hzero]
  have hx := h u hu.le
  have hneg := h (-u) (by simp [hu])
  rw [hau, hunit] at hx
  rw [map_neg, hau, neg_zero, inner_neg_right, hunit] at hneg
  linarith [(abs_le.mp hx).2, (abs_le.mp hneg).1]

/-- Lower bound on the rank of any fixed linear state on a finite-dimensional
    source space with an arbitrary work decoder for each future test. Restricting
    a larger source space to finitely many slab probes gives this interface. -/
theorem linear_state_jump_width {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] F) (e : Fin m → E) (he : Orthonormal ℝ e)
    (s : Fin (m + 1) → E) {a ε : ℝ} (ha : 0 < a)
    (hs : ∀ i : Fin m, s i.succ - s i.castSucc = a • e i)
    (d : Fin (m + 1) → F → ℝ)
    (h : ∀ j x, ‖x‖ ≤ 1 → |⟪s j, x⟫ - d j (A x)| ≤ ε) :
    (m : ℝ) * (1 - 4 * ε ^ 2 / a ^ 2) ≤ Module.finrank ℝ (LinearMap.range A) := by
  have herr (j : Fin (m + 1)) :
      ‖s j - (A.kerᗮ.orthogonalProjectionOnto (s j) : E)‖ ≤ ε := by
    simpa only [Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_orthogonal_val, sub_sub_cancel] using
        (show ‖s j - (s j - A.ker.starProjection (s j))‖ ≤ ε from
          by simpa using kernel_projection_le A (s j) (d j) (h j))
  have hb := jump_width A.kerᗮ e he s ha hs _ herr
  have hdim : Module.finrank ℝ A.kerᗮ = Module.finrank ℝ (LinearMap.range A) := by
    have h₁ := A.ker.finrank_add_finrank_orthogonal
    have h₂ := A.finrank_range_add_finrank_ker
    omega
  rwa [hdim] at hb

/-- Even a freely varying multiple of one fixed vector in the tests costs at most
    one extra real measurement to remove. This models the moving constant offset. -/
theorem offset_linear_state_width {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (A : E →ₗ[ℝ] F) (e : Fin m → E) (he : Orthonormal ℝ e) {a ε : ℝ} (ha : 0 < a)
    (c : E) (β : Fin (m + 1) → ℝ) (d : Fin (m + 1) → F → ℝ)
    (h : ∀ j x, ‖x‖ ≤ 1 → |⟪prefixStep e a j - β j • c, x⟫ - d j (A x)| ≤ ε) :
    (m : ℝ) * (1 - 4 * ε ^ 2 / a ^ 2) ≤ Module.finrank ℝ F + 1 := by
  let B := A.prod (innerSL ℝ c).toLinearMap
  let D (j : Fin (m + 1)) (y : F × ℝ) := d j y.1 + β j * y.2
  have herr (j : Fin (m + 1)) (x : E) (hx : ‖x‖ ≤ 1) :
      |⟪prefixStep e a j, x⟫ - D j (B x)| ≤ ε := by
    change |⟪prefixStep e a j, x⟫ - (d j (A x) + β j * ⟪c, x⟫)| ≤ ε
    have hj := h j x hx
    rw [inner_sub_left, real_inner_smul_left] at hj
    convert hj using 2
    ring
  have hb := linear_state_jump_width B e he _ ha (prefix_increment e a) D herr
  have hdim := (LinearMap.range B).finrank_le
  have hbound : Module.finrank ℝ (LinearMap.range B) ≤ Module.finrank ℝ F + 1 := by
    simpa using hdim
  exact hb.trans (by exact_mod_cast hbound)

/-- Exact recovery of one finite family needs all m independent coordinates. -/
theorem exact_prefix_width (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (e : Fin m → E) (he : Orthonormal ℝ e) {a : ℝ} (ha : 0 < a)
    (h : ∀ j, prefixStep e a j ∈ V) : m ≤ Module.finrank ℝ V := by
  let w (j : Fin (m + 1)) : V := ⟨prefixStep e a j, h j⟩
  have hb := prefix_width V e he (ε := 0) ha w (fun j => by simp [w])
  simpa using hb

/-- A concrete rational threshold. Twelve dimensions are necessary at this tolerance. -/
theorem rational_prefix_cap (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (e : Fin 16 → E) (he : Orthonormal ℝ e)
    (w : Fin 17 → V) (h : ∀ j, ‖prefixStep e (1 / 4) j - (w j : E)‖ ≤ 1 / 16) :
    12 ≤ Module.finrank ℝ V := by
  have hb := prefix_width V e he (a := 1 / 4) (ε := 1 / 16) (by norm_num) w h
  norm_num at hb
  exact_mod_cast hb

/-- Choosing twice the available number of dimensions as the slab count eliminates
    integer rounding. Here L is the squared amplitude times the number of slabs. -/
theorem reciprocal_rate {m D : ℕ} {a ε L : ℝ} (hD : 0 < D) (hm : m = 2 * D)
    (ha : 0 < a) (hL : L = (m : ℝ) * a ^ 2)
    (h : (m : ℝ) * (1 - 4 * ε ^ 2 / a ^ 2) ≤ D) : L ≤ 16 * D * ε ^ 2 := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hm' : (m : ℝ) = 2 * (D : ℝ) := by exact_mod_cast hm
  rw [hm', mul_assoc] at h
  have hx : 2 * (1 - 4 * ε ^ 2 / a ^ 2) ≤ 1 := by
    apply (mul_le_mul_iff_of_pos_left hd).mp
    linarith only [h]
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have he : a ^ 2 ≤ 8 * ε ^ 2 := by
    have hx' : 1 / 2 ≤ 4 * ε ^ 2 / a ^ 2 := by linarith
    have hh := (le_div_iff₀ ha2).mp hx'
    linarith
  rw [hL, hm']
  nlinarith [mul_le_mul_of_nonneg_left he hd.le]

/-- Storage/error tradeoff for fixed linear states with arbitrary scalar decoders
    on the unit ball. The test amplitude and count determine the squared mass L. -/
theorem offset_linear_state_rate {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (A : E →ₗ[ℝ] F) (e : Fin m → E) (he : Orthonormal ℝ e) {a ε L : ℝ} (ha : 0 < a)
    (hm : m = 2 * (Module.finrank ℝ F + 1)) (hL : L = (m : ℝ) * a ^ 2)
    (c : E) (β : Fin (m + 1) → ℝ) (d : Fin (m + 1) → F → ℝ)
    (h : ∀ j x, ‖x‖ ≤ 1 → |⟪prefixStep e a j - β j • c, x⟫ - d j (A x)| ≤ ε) :
    L ≤ 16 * (Module.finrank ℝ F + 1) * ε ^ 2 := by
  have hb := offset_linear_state_width A e he ha c β d h
  have hr := reciprocal_rate (Nat.succ_pos (Module.finrank ℝ F)) hm ha hL (by simpa using hb)
  simpa using hr


end Max.FutureWorkWidth
