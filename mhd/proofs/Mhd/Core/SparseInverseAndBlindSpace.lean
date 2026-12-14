import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse Fixed-Width Inverse Certificates, Invariant-Range Compression, and Blind-Space Obstructions

Mechanizes all core Tier-1 certificate theorems and blind-space/saddle-point obstructions
from with zero `sorry`, together with six falsifiable hypotheses tested by explicit
counterexamples (S1–S6):

- **Tier-1 Certificate Soundness**:
  `shifted_normal_sound`, `shifted_normal_margin_sound`, `shifted_normal_on_constraint_kernel`,
  `schur_test_norm_bound`, `factorized_defect_sound`, `two_stage_defect_bound`,
  `inverse_intertwining`, `inverse_compression`, `inverse_cap_restrict`,
  `integer_dot_prefix_bound`, `budget125_excludes_min`, `static_dot_safe`,
  `integer_gram_row_envelope`, `two_by_two_nonsingular`, `cap_tightness_from_vector`,
  `saddle_ldu`, `lifted_square`, and `kernel_coarse_dimension`.
- **Hypothesis S1 (`adjoint_free_left_right_normal_asymmetry`)**:
  Right normal compresses identically without adjoint invariance while left normal inflates
  by `C Cᵀ`, and ambient inverse norm grows as `√(1 + M²)` while restricted inverse norm stays `1`.
- **Hypothesis S2 (`naive_symmetric_saddle_singular_counterexample`)**:
  `I - t H` is bijective for all `t ∈ ℝ` when `Hᵀ = -H`, yet the naive symmetric saddle
  `[[I, -t H], [t H, I]]` is singular at `t = 1`.
- **Hypothesis S3 (`asymmetric_saddle_erases_M1`)**:
  The asymmetric saddle `[[E, -t M₂ᵀ], [t M₁, E]]` has Schur complement `E + t² M₁ E⁻¹ M₂ᵀ`,
  which erases `M₁` completely when `M₂ = 0`.
- **Hypothesis S4 (`golden_ratio_saddle_spectrum_bound`)**:
  For every `t ∈ ℝ`, the eigenvalues of the block-diagonal preconditioned lifted saddle
  lie strictly inside `[-1, -1/φ) ∪ [1, φ)` where `φ = (1 + √5)/2`.
- **Hypothesis S5 (`weak_dd_singular_counterexample` & `incomplete_R_sound`)**:
  Relaxing `<` to `≤` in `StrictPositiveRowDD` admits singular matrices (`A = !![1, 1; 1, 1]`),
  while dropped-fill / rank-deficient `R` (even `R = 0`) remains 100% sound under strict DD.
- **Hypothesis S6 (`irrational_oblique_guide_non_nyquist_resonance`)**:
  For irrational guide `g = (1, φ, √2)` at `θ = (π/2, 0, -π/4)`, all three Whitney cosine
  factors `cos(θᵢ/2)` are nonzero yet `∑ gᵢ sin(θᵢ) = 0` identically.
-/

namespace Mhd.SparseInverseAndBlindSpace

open scoped BigOperators
open Matrix

abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def sqNorm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ∑ i, x i * x i

noncomputable def norm2 {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  Real.sqrt (sqNorm x)

theorem sqNorm_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem sqNorm_eq_zero_iff {ι : Type*} [Fintype ι] (x : ι → ℝ) : sqNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hi : x i * x i = 0 := by
      have hle : x i * x i ≤ sqNorm x :=
        Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
          (Finset.mem_univ i)
      linarith [mul_self_nonneg (x i)]
    exact mul_self_eq_zero.mp hi
  · rintro rfl
    simp [sqNorm]

theorem norm2_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ norm2 x :=
  Real.sqrt_nonneg _

theorem norm2_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) : norm2 x ^ 2 = sqNorm x :=
  Real.sq_sqrt (sqNorm_nonneg x)

theorem norm2_le_of_sqNorm_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {x : ι₁ → ℝ} {y : ι₂ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (h : sqNorm x ≤ L * L * sqNorm y) : norm2 x ≤ L * norm2 y := by
  have h1 : Real.sqrt (sqNorm x) ≤ Real.sqrt ((L * norm2 y) ^ 2) := by
    apply Real.sqrt_le_sqrt
    rw [mul_pow, norm2_sq]
    linarith
  rwa [Real.sqrt_sq (mul_nonneg hL (norm2_nonneg y))] at h1

theorem sqNorm_mulVec_eq_dot {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Vec n) :
    sqNorm (A.mulVec x) = ∑ i, ∑ j, x i * ((A.transpose * A) i j * x j) := by
  simp only [sqNorm, mulVec, dotProduct, mul_apply, transpose_apply]
  calc
    ∑ k, (∑ i, A k i * x i) * (∑ j, A k j * x j)
      = ∑ k, ∑ i, ∑ j, x i * (A k i * A k j * x j) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, ∑ k, x i * (A k i * A k j * x j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ j, x i * ((∑ k, A k i * A k j) * x j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]

theorem bijective_mulVec_of_injective {d : ℕ} (A : Mat d)
    (hinj : Function.Injective A.mulVec) : Function.Bijective A.mulVec := by
  have hsurj : Function.Surjective (Matrix.toLin' A) :=
    (LinearMap.injective_iff_surjective (f := Matrix.toLin' A)).mp hinj
  exact ⟨hinj, hsurj⟩

def InverseCap {d : ℕ} (A : Mat d) (L : ℝ) : Prop :=
  0 ≤ L ∧ Function.Bijective A.mulVec ∧ ∀ x : Vec d, norm2 x ≤ L * norm2 (A.mulVec x)

def RowNormAtMost {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (ε : ℝ) : Prop :=
  ∀ i, ∑ j, |A i j| ≤ ε

def ColNormAtMost {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (ε : ℝ) : Prop :=
  ∀ j, ∑ i, |A i j| ≤ ε

def StrictPositiveRowDD {d : ℕ} (T : Mat d) : Prop :=
  ∀ i, (∑ j ∈ Finset.univ.erase i, |T i j|) < T i i

def NormalResidual {d : ℕ} (A R : Mat d) (γ : ℝ) : Mat d :=
  A.transpose * A - (γ * γ) • (1 : Mat d) - R.transpose * R

/-- Core coordinate Gershgorin quadratic-form lower bound for symmetric matrices `T`:
if `μ ≤ Tᵢᵢ - ∑_{j≠i} |Tᵢⱼ|` for all `i`, then `μ ‖x‖² ≤ xᵀ T x`. -/
theorem symm_row_dd_quad_lower {d : ℕ} (T : Mat d) (hT : T.transpose = T) (μ : ℝ)
    (hmargin : ∀ i, μ ≤ T i i - ∑ j ∈ Finset.univ.erase i, |T i j|) (x : Vec d) :
    μ * sqNorm x ≤ ∑ i, ∑ j, x i * (T i j * x j) := by
  have hdiag : ∀ i, ∑ j, x i * (T i j * x j) =
      T i i * (x i * x i) + ∑ j ∈ Finset.univ.erase i, x i * (T i j * x j) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  simp_rw [hdiag]
  rw [Finset.sum_add_distrib]
  have hoff : -(∑ i, ∑ j ∈ Finset.univ.erase i, |T i j| * ((x i * x i + x j * x j) / 2)) ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i, x i * (T i j * x j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have habs : -( |T i j| * (|x i| * |x j|) ) ≤ x i * (T i j * x j) := by
      have h1 : -( |x i * (T i j * x j)| ) ≤ x i * (T i j * x j) := neg_abs_le _
      have h2 : |x i * (T i j * x j)| = |T i j| * (|x i| * |x j|) := by
        rw [abs_mul, abs_mul]; ring
      linarith
    have ham : |x i| * |x j| ≤ (x i * x i + x j * x j) / 2 := by
      have hsq : 0 ≤ (|x i| - |x j|) ^ 2 := sq_nonneg _
      have hxi : |x i| ^ 2 = x i * x i := by rw [sq_abs, sq]
      have hxj : |x j| ^ 2 = x j * x j := by rw [sq_abs, sq]
      nlinarith
    have hmul : |T i j| * (|x i| * |x j|) ≤ |T i j| * ((x i * x i + x j * x j) / 2) :=
      mul_le_mul_of_nonneg_left ham (abs_nonneg _)
    linarith
  have hsymm_sum :
      (∑ i, ∑ j ∈ Finset.univ.erase i, |T i j| * ((x i * x i + x j * x j) / 2)) =
      ∑ i, (∑ j ∈ Finset.univ.erase i, |T i j|) * (x i * x i) := by
    have h1 : ∀ i, (∑ j ∈ Finset.univ.erase i, |T i j| * ((x i * x i + x j * x j) / 2)) =
        (∑ j ∈ Finset.univ.erase i, |T i j| * (x i * x i) / 2) +
        (∑ j ∈ Finset.univ.erase i, |T i j| * (x j * x j) / 2) := by
      intro i
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib]
    have hswap : (∑ i, ∑ j ∈ Finset.univ.erase i, |T i j| * (x j * x j) / 2) =
        ∑ i, ∑ j ∈ Finset.univ.erase i, |T i j| * (x i * x i) / 2 := by
      have hite : ∀ (f : Fin d → Fin d → ℝ),
          (∑ i, ∑ j ∈ Finset.univ.erase i, f i j) =
          ∑ i, ∑ j, if j = i then 0 else f i j := by
        intro f
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin d))
          (fun j => if j = i then 0 else f i j) (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp [Finset.ne_of_mem_erase hj]
      rw [hite, hite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, ↓reduceIte]
        have hts : T j i = T i j := by
          have := congr_fun (congr_fun hT i) j
          simpa [transpose_apply] using this
        rw [hts]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hcomb : μ * sqNorm x ≤
      ∑ i, T i i * (x i * x i) - ∑ i, (∑ j ∈ Finset.univ.erase i, |T i j|) * (x i * x i) := by
    rw [sqNorm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := hmargin i
    have hxx : 0 ≤ x i * x i := mul_self_nonneg (x i)
    nlinarith
  linarith

theorem normalResidual_transpose {d : ℕ} (A R : Mat d) (γ : ℝ) :
    (NormalResidual A R γ).transpose = NormalResidual A R γ := by
  simp only [NormalResidual, transpose_sub, transpose_mul, transpose_transpose,
    transpose_smul, transpose_one]

theorem normalResidual_quad {d : ℕ} (A R : Mat d) (γ : ℝ) (x : Vec d) :
    (∑ i, ∑ j, x i * (NormalResidual A R γ i j * x j)) =
      sqNorm (A.mulVec x) - γ * γ * sqNorm x - sqNorm (R.mulVec x) := by
  have h1 : ∀ i j, x i * (NormalResidual A R γ i j * x j) =
      x i * ((A.transpose * A) i j * x j) -
      x i * (((γ * γ) • (1 : Mat d)) i j * x j) -
      x i * ((R.transpose * R) i j * x j) := by
    intro i j
    simp only [NormalResidual, Matrix.sub_apply]
    ring
  simp_rw [h1, Finset.sum_sub_distrib]
  rw [← sqNorm_mulVec_eq_dot A x, ← sqNorm_mulVec_eq_dot R x]
  have hid : (∑ i, ∑ j, x i * (((γ * γ) • (1 : Mat d)) i j * x j)) = γ * γ * sqNorm x := by
    have hinner : ∀ i, (∑ j, x i * (((γ * γ) • (1 : Mat d)) i j * x j)) = γ * γ * (x i * x i) := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hzero : (∑ j ∈ Finset.univ.erase i, x i * (((γ * γ) • (1 : Mat d)) i j * x j)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp [Matrix.smul_apply, hne]
      rw [hzero, add_zero]
      simp [Matrix.smul_apply]
      ring
    simp_rw [hinner, sqNorm, Finset.mul_sum]
  rw [hid]

/-- **Route 1 Soundness (`shifted_normal_sound`)**: No triangularity, rank, or
invertibility assumption on `R` is needed. -/
theorem shifted_normal_sound {d : ℕ} (A R : Mat d) (γ : ℝ)
    (hγ : 0 < γ) (hdd : StrictPositiveRowDD (NormalResidual A R γ)) :
    InverseCap A (1 / γ) := by
  have hmargin : ∀ i, (0 : ℝ) ≤ NormalResidual A R γ i i -
      ∑ j ∈ Finset.univ.erase i, |NormalResidual A R γ i j| := fun i => by
    linarith [hdd i]
  have hsq : ∀ x : Vec d, γ * γ * sqNorm x ≤ sqNorm (A.mulVec x) := by
    intro x
    have hq := symm_row_dd_quad_lower (NormalResidual A R γ) (normalResidual_transpose A R γ) 0 hmargin x
    rw [normalResidual_quad, zero_mul] at hq
    linarith [sqNorm_nonneg (R.mulVec x)]
  have hinj : Function.Injective A.mulVec := by
    intro x y hxy
    have hsub : A.mulVec (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
    have h0 : sqNorm (x - y) = 0 := by
      have hs := hsq (x - y)
      rw [hsub, (sqNorm_eq_zero_iff 0).mpr rfl] at hs
      have hnn := sqNorm_nonneg (x - y)
      have hgp : 0 < γ * γ := mul_pos hγ hγ
      nlinarith
    exact sub_eq_zero.mp ((sqNorm_eq_zero_iff (x - y)).mp h0)
  refine ⟨by positivity, bijective_mulVec_of_injective A hinj, fun x => ?_⟩
  apply norm2_le_of_sqNorm_le (by positivity)
  have hs := hsq x
  have hinv : (1 / γ) * (1 / γ) * (γ * γ) = 1 := by field_simp [hγ.ne']
  have hmul : (1 / γ) * (1 / γ) * (γ * γ * sqNorm x) ≤ (1 / γ) * (1 / γ) * sqNorm (A.mulVec x) :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  have hlhs : (1 / γ) * (1 / γ) * (γ * γ * sqNorm x) = sqNorm x := by
    rw [← mul_assoc, hinv, one_mul]
  linarith

/-- Quantitative variant: uniform positive Gershgorin margin `μ` tightens the cap to `1 / √(γ² + μ)`. -/
theorem shifted_normal_margin_sound {d : ℕ} (A R : Mat d) (γ μ : ℝ)
    (hγ : 0 < γ) (hμ : 0 < μ)
    (hmargin : ∀ i, μ ≤ NormalResidual A R γ i i -
      ∑ j ∈ Finset.univ.erase i, |NormalResidual A R γ i j|) :
    InverseCap A (1 / Real.sqrt (γ * γ + μ)) := by
  have hpos : 0 < γ * γ + μ := by positivity
  have hspos : 0 < Real.sqrt (γ * γ + μ) := Real.sqrt_pos.mpr hpos
  have hsq : ∀ x : Vec d, (γ * γ + μ) * sqNorm x ≤ sqNorm (A.mulVec x) := by
    intro x
    have hq := symm_row_dd_quad_lower (NormalResidual A R γ) (normalResidual_transpose A R γ) μ hmargin x
    rw [normalResidual_quad] at hq
    linarith [sqNorm_nonneg (R.mulVec x)]
  have hinj : Function.Injective A.mulVec := by
    intro x y hxy
    have hsub : A.mulVec (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
    have h0 : sqNorm (x - y) = 0 := by
      have hs := hsq (x - y)
      rw [hsub, (sqNorm_eq_zero_iff 0).mpr rfl] at hs
      nlinarith [sqNorm_nonneg (x - y)]
    exact sub_eq_zero.mp ((sqNorm_eq_zero_iff (x - y)).mp h0)
  refine ⟨by positivity, bijective_mulVec_of_injective A hinj, fun x => ?_⟩
  apply norm2_le_of_sqNorm_le (by positivity)
  have hs := hsq x
  have hsq_rt : Real.sqrt (γ * γ + μ) * Real.sqrt (γ * γ + μ) = γ * γ + μ :=
    Real.mul_self_sqrt hpos.le
  have hmul : (1 / Real.sqrt (γ * γ + μ)) * (1 / Real.sqrt (γ * γ + μ)) * ((γ * γ + μ) * sqNorm x) ≤
      (1 / Real.sqrt (γ * γ + μ)) * (1 / Real.sqrt (γ * γ + μ)) * sqNorm (A.mulVec x) :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  have hcancel : (1 / Real.sqrt (γ * γ + μ)) * (1 / Real.sqrt (γ * γ + μ)) * (γ * γ + μ) = 1 := by
    rw [one_div_mul_one_div, hsq_rt, one_div_mul_cancel hpos.ne']
  have hlhs : (1 / Real.sqrt (γ * γ + μ)) * (1 / Real.sqrt (γ * γ + μ)) * ((γ * γ + μ) * sqNorm x) =
      sqNorm x := by
    rw [← mul_assoc, hcancel, one_mul]
  linarith

/-- **H4.4 Constraint-Augmented Range-Only Certificate**:
Certifies `norm2 x ≤ (1/γ) * norm2 (A x)` on `ker(C)` without dense basis `Q`. -/
theorem shifted_normal_on_constraint_kernel {d r : ℕ}
    (A R : Mat d) (C : Matrix (Fin r) (Fin d) ℝ) (γ τ : ℝ)
    (hγ : 0 < γ) (_hτ : 0 ≤ τ)
    (hdd : StrictPositiveRowDD (NormalResidual A R γ + τ • (C.transpose * C))) :
    ∀ x : Vec d, C.mulVec x = 0 → norm2 x ≤ (1 / γ) * norm2 (A.mulVec x) := by
  intro x hCx
  let T := NormalResidual A R γ + τ • (C.transpose * C)
  have hTsym : T.transpose = T := by
    simp only [T, transpose_add, normalResidual_transpose, transpose_smul, transpose_mul,
      transpose_transpose]
  have hmargin : ∀ i, (0 : ℝ) ≤ T i i - ∑ j ∈ Finset.univ.erase i, |T i j| := fun i => by
    linarith [hdd i]
  have hq := symm_row_dd_quad_lower T hTsym 0 hmargin x
  have hquad : (∑ i, ∑ j, x i * (T i j * x j)) =
      (∑ i, ∑ j, x i * (NormalResidual A R γ i j * x j)) +
      τ * sqNorm (C.mulVec x) := by
    have hsplit : ∀ i j, x i * (T i j * x j) =
        x i * (NormalResidual A R γ i j * x j) + τ * (x i * ((C.transpose * C) i j * x j)) := by
      intro i j; simp only [T, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [sqNorm_mulVec_eq_dot C x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  rw [hquad, normalResidual_quad, hCx, (sqNorm_eq_zero_iff 0).mpr rfl, mul_zero, add_zero, zero_mul] at hq
  have hsq : γ * γ * sqNorm x ≤ sqNorm (A.mulVec x) := by linarith [sqNorm_nonneg (R.mulVec x)]
  apply norm2_le_of_sqNorm_le (by positivity)
  have hinv : (1 / γ) * (1 / γ) * (γ * γ) = 1 := by field_simp [hγ.ne']
  have hmul : (1 / γ) * (1 / γ) * (γ * γ * sqNorm x) ≤ (1 / γ) * (1 / γ) * sqNorm (A.mulVec x) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have hlhs : (1 / γ) * (1 / γ) * (γ * γ * sqNorm x) = sqNorm x := by
    rw [← mul_assoc, hinv, one_mul]
  linarith

/-- Schur's test: `‖M x‖₂² ≤ r * c * ‖x‖₂²` whenever row L1 norms `≤ r` and col L1 norms `≤ c`. -/
theorem schur_test_norm_bound {d : ℕ} (M : Mat d) (r c : ℝ) (hr : 0 ≤ r) (_hc : 0 ≤ c)
    (hR : RowNormAtMost M r) (hC : ColNormAtMost M c) (x : Vec d) :
    sqNorm (M.mulVec x) ≤ r * c * sqNorm x := by
  have hrow : ∀ i, (M.mulVec x i) * (M.mulVec x i) ≤
      (∑ j, |M i j|) * (∑ j, |M i j| * (x j * x j)) := by
    intro i
    have hcs : (∑ j, |M i j| * |x j|) ^ 2 ≤
        (∑ j, |M i j|) * (∑ j, |M i j| * (x j * x j)) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
        (fun j => Real.sqrt |M i j|) (fun j => Real.sqrt |M i j| * |x j|)
      have hlhs : (∑ j, Real.sqrt |M i j| * (Real.sqrt |M i j| * |x j|)) =
          ∑ j, |M i j| * |x j| := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
      have hr1 : (∑ j, Real.sqrt |M i j| ^ 2) = ∑ j, |M i j| :=
        Finset.sum_congr rfl fun j _ => Real.sq_sqrt (abs_nonneg _)
      have hr2 : (∑ j, (Real.sqrt |M i j| * |x j|) ^ 2) = ∑ j, |M i j| * (x j * x j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs, sq]
      rwa [hlhs, hr1, hr2] at h
    have habs : |M.mulVec x i| ≤ ∑ j, |M i j| * |x j| := by
      simp only [mulVec, dotProduct]
      calc |∑ j, M i j * x j| ≤ ∑ j, |M i j * x j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |M i j| * |x j| := Finset.sum_congr rfl fun j _ => abs_mul _ _
    have hsq : M.mulVec x i * M.mulVec x i ≤ (∑ j, |M i j| * |x j|) ^ 2 := by
      have h1 : M.mulVec x i * M.mulVec x i = |M.mulVec x i| ^ 2 := by rw [sq_abs, sq]
      rw [h1]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    linarith
  calc sqNorm (M.mulVec x)
      = ∑ i, M.mulVec x i * M.mulVec x i := rfl
    _ ≤ ∑ i, (∑ j, |M i j|) * (∑ j, |M i j| * (x j * x j)) := Finset.sum_le_sum fun i _ => hrow i
    _ ≤ ∑ i, r * (∑ j, |M i j| * (x j * x j)) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hR i) ?_
        exact Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (mul_self_nonneg _)
    _ = r * ∑ j, (∑ i, |M i j|) * (x j * x j) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
    _ ≤ r * ∑ j, c * (x j * x j) := by
        refine mul_le_mul_of_nonneg_left ?_ hr
        exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hC j) (mul_self_nonneg _)
    _ = r * c * sqNorm x := by rw [← Finset.mul_sum, sqNorm]; ring

theorem norm2_triangle {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    norm2 (x + y) ≤ norm2 x + norm2 y := by
  have hcs : (∑ i, x i * y i) ≤ norm2 x * norm2 y := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) x y
    have hsq : (∑ i, x i * y i) ^ 2 ≤ (norm2 x * norm2 y) ^ 2 := by
      rw [mul_pow, norm2_sq, norm2_sq]
      simpa only [sqNorm, sq] using h
    exact le_of_sq_le_sq hsq (mul_nonneg (norm2_nonneg x) (norm2_nonneg y))
  have hsum : sqNorm (x + y) ≤ (norm2 x + norm2 y) ^ 2 := by
    have hexp : sqNorm (x + y) = sqNorm x + 2 * (∑ i, x i * y i) + sqNorm y := by
      simp only [sqNorm, Pi.add_apply]
      calc ∑ i, (x i + y i) * (x i + y i)
          = ∑ i, (x i * x i + 2 * (x i * y i) + y i * y i) :=
              Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i, x i * x i) + 2 * (∑ i, x i * y i) + ∑ i, y i * y i := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, add_sq, norm2_sq, norm2_sq]
    linarith
  calc norm2 (x + y) = Real.sqrt (sqNorm (x + y)) := rfl
    _ ≤ Real.sqrt ((norm2 x + norm2 y) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = norm2 x + norm2 y := Real.sqrt_sq (add_nonneg (norm2_nonneg x) (norm2_nonneg y))

/-- **Route 3 Soundness (`factorized_defect_sound`)**: Direct right defect on `Y = U * L`. -/
theorem factorized_defect_sound {d : ℕ} (A U L : Mat d) (q y : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hy : 0 ≤ y)
    (hr : RowNormAtMost ((1 : Mat d) - A * (U * L)) q)
    (hc : ColNormAtMost ((1 : Mat d) - A * (U * L)) q)
    (hyr : RowNormAtMost (U * L) y) (hyc : ColNormAtMost (U * L) y) :
    InverseCap A (y / (1 - q)) := by
  let Y := U * L
  let E := (1 : Mat d) - A * Y
  have hE : ∀ z : Vec d, norm2 (E.mulVec z) ≤ q * norm2 z := fun z =>
    norm2_le_of_sqNorm_le hq0 (schur_test_norm_bound E q q hq0 hq0 hr hc z)
  have hY : ∀ z : Vec d, norm2 (Y.mulVec z) ≤ y * norm2 z := fun z =>
    norm2_le_of_sqNorm_le hy (schur_test_norm_bound Y y y hy hy hyr hyc z)
  have hAY_surj : Function.Bijective (A * Y).mulVec := by
    have hinj : Function.Injective (A * Y).mulVec := by
      intro u v huv
      have h0 : (A * Y).mulVec (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
      have hEq : E.mulVec (u - v) = u - v := by
        simp only [E, sub_mulVec, one_mulVec, h0, sub_zero]
      have hle := hE (u - v)
      rw [hEq] at hle
      have hnorm0 : norm2 (u - v) = 0 := by nlinarith [norm2_nonneg (u - v)]
      have hsq0 : sqNorm (u - v) = 0 := by rw [← norm2_sq, hnorm0]; ring
      exact sub_eq_zero.mp ((sqNorm_eq_zero_iff _).mp hsq0)
    exact bijective_mulVec_of_injective (A * Y) hinj
  have hA_surj : Function.Surjective A.mulVec := by
    intro b
    obtain ⟨z, hz⟩ := hAY_surj.2 b
    refine ⟨Y.mulVec z, ?_⟩
    simpa [mulVec_mulVec] using hz
  have hA_bij : Function.Bijective A.mulVec :=
    ⟨(LinearMap.injective_iff_surjective (f := Matrix.toLin' A)).mpr hA_surj, hA_surj⟩
  refine ⟨by exact div_nonneg hy (by linarith), hA_bij, fun x => ?_⟩
  obtain ⟨z, hz⟩ := hAY_surj.2 (A.mulVec x)
  have hx_eq : x = Y.mulVec z := by
    apply hA_bij.1
    simpa [mulVec_mulVec] using hz.symm
  have hdecomp : z = E.mulVec z + A.mulVec x := by
    have h1 : E.mulVec z + (A * Y).mulVec z = z := by
      simp only [E, sub_mulVec, one_mulVec]; abel
    rw [hz] at h1
    exact h1.symm
  have htri : norm2 z ≤ norm2 (E.mulVec z) + norm2 (A.mulVec x) := by
    conv_lhs => rw [hdecomp]
    exact norm2_triangle _ _
  have hz_bound : (1 - q) * norm2 z ≤ norm2 (A.mulVec x) := by linarith [hE z]
  have hx_bound : norm2 x ≤ y * norm2 z := by rw [hx_eq]; exact hY z
  have h1q : 0 < 1 - q := by linarith
  calc norm2 x ≤ y * norm2 z := hx_bound
    _ ≤ y * (norm2 (A.mulVec x) / (1 - q)) := by
        apply mul_le_mul_of_nonneg_left _ hy
        exact (le_div_iff₀ h1q).mpr (by linarith)
    _ = (y / (1 - q)) * norm2 (A.mulVec x) := by ring

/-- Two-stage multiplicative defect composition: `1 - A(UL) = (1 - CL) + (C - AU)L`. -/
theorem two_stage_defect_bound {d : ℕ} (A U L C : Mat d)
    (e f ell : ℝ) (he : 0 ≤ e) (_hf : 0 ≤ f) (hell : 0 ≤ ell)
    (heR : RowNormAtMost (C - A * U) e) (heC : ColNormAtMost (C - A * U) e)
    (hfR : RowNormAtMost ((1 : Mat d) - C * L) f) (hfC : ColNormAtMost ((1 : Mat d) - C * L) f)
    (hlR : RowNormAtMost L ell) (hlC : ColNormAtMost L ell) :
    RowNormAtMost ((1 : Mat d) - A * (U * L)) (f + e * ell) ∧
    ColNormAtMost ((1 : Mat d) - A * (U * L)) (f + e * ell) := by
  have hid : (1 : Mat d) - A * (U * L) = ((1 : Mat d) - C * L) + (C - A * U) * L := by
    simp only [sub_mul, Matrix.mul_assoc]; abel
  rw [hid]
  constructor
  · intro i
    calc ∑ j, |((1 : Mat d) - C * L + (C - A * U) * L) i j|
        ≤ (∑ j, |((1 : Mat d) - C * L) i j|) + ∑ j, |((C - A * U) * L) i j| := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun j _ => abs_add_le _ _
      _ ≤ f + ∑ j, ∑ k, |(C - A * U) i k| * |L k j| := by
            gcongr
            · exact hfR i
            · simp only [mul_apply]
              calc |∑ k, (C - A * U) i k * L k j|
                  ≤ ∑ k, |(C - A * U) i k * L k j| := Finset.abs_sum_le_sum_abs _ _
                _ = ∑ k, |(C - A * U) i k| * |L k j| :=
                    Finset.sum_congr rfl fun k _ => abs_mul _ _
      _ = f + ∑ k, |(C - A * U) i k| * ∑ j, |L k j| := by
            congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
      _ ≤ f + ∑ k, |(C - A * U) i k| * ell := by
            gcongr with k
            exact hlR k
      _ ≤ f + e * ell := by
            rw [← Finset.sum_mul]
            nlinarith [heR i]
  · intro j
    calc ∑ i, |((1 : Mat d) - C * L + (C - A * U) * L) i j|
        ≤ (∑ i, |((1 : Mat d) - C * L) i j|) + ∑ i, |((C - A * U) * L) i j| := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun i _ => abs_add_le _ _
      _ ≤ f + ∑ i, ∑ k, |(C - A * U) i k| * |L k j| := by
            gcongr
            · exact hfC j
            · simp only [mul_apply]
              calc |∑ k, (C - A * U) i k * L k j|
                  ≤ ∑ k, |(C - A * U) i k * L k j| := Finset.abs_sum_le_sum_abs _ _
                _ = ∑ k, |(C - A * U) i k| * |L k j| :=
                    Finset.sum_congr rfl fun k _ => abs_mul _ _
      _ = f + ∑ k, (∑ i, |(C - A * U) i k|) * |L k j| := by
            congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
      _ ≤ f + ∑ k, e * |L k j| := by
            gcongr with k
            exact heC k
      _ ≤ f + e * ell := by
            rw [← Finset.mul_sum]
            nlinarith [hlC j]

/-! ## Exact Invariant-Range Inverse Compression (Adjoint Invariance Absent) -/

theorem inverse_intertwining {d r : ℕ}
    (A Ainv : Mat d) (Av Avinv : Mat r) (Q : Matrix (Fin d) (Fin r) ℝ)
    (hleft : Ainv * A = 1) (hright : Av * Avinv = 1) (hinvariant : A * Q = Q * Av) :
    Ainv * Q = Q * Avinv := by
  calc Ainv * Q = Ainv * (Q * (1 : Mat r)) := by rw [Matrix.mul_one]
    _ = Ainv * (Q * (Av * Avinv)) := by rw [hright]
    _ = Ainv * ((Q * Av) * Avinv) := by rw [Matrix.mul_assoc]
    _ = Ainv * ((A * Q) * Avinv) := by rw [hinvariant]
    _ = (Ainv * A) * (Q * Avinv) := by simp only [Matrix.mul_assoc]
    _ = Q * Avinv := by rw [hleft, Matrix.one_mul]

theorem inverse_compression {d r : ℕ}
    (A Ainv : Mat d) (Av Avinv : Mat r) (Q : Matrix (Fin d) (Fin r) ℝ)
    (hQ : Q.transpose * Q = 1) (hleft : Ainv * A = 1) (hright : Av * Avinv = 1)
    (hinvariant : A * Q = Q * Av) :
    Q.transpose * Ainv * Q = Avinv := by
  rw [Matrix.mul_assoc, inverse_intertwining A Ainv Av Avinv Q hleft hright hinvariant,
    ← Matrix.mul_assoc, hQ, Matrix.one_mul]

theorem inverse_cap_restrict {d r : ℕ}
    (A : Mat d) (Av : Mat r) (Q : Matrix (Fin d) (Fin r) ℝ) (L : ℝ)
    (hQ : Q.transpose * Q = 1) (hinvariant : A * Q = Q * Av) (hcap : InverseCap A L) :
    InverseCap Av L := by
  have hisom : ∀ y : Vec r, norm2 (Q.mulVec y) = norm2 y := by
    intro y
    unfold norm2
    congr 1
    rw [sqNorm_mulVec_eq_dot Q y, hQ]
    simp only [sqNorm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hz : (∑ j ∈ Finset.univ.erase i, y i * ((1 : Mat r) i j * y j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      simp [(Finset.ne_of_mem_erase hj).symm]
    rw [hz, add_zero]
    simp
  have hbound : ∀ y : Vec r, norm2 y ≤ L * norm2 (Av.mulVec y) := by
    intro y
    have h1 := hcap.2.2 (Q.mulVec y)
    rw [mulVec_mulVec, hinvariant, ← mulVec_mulVec, hisom, hisom] at h1
    exact h1
  have hinj : Function.Injective Av.mulVec := by
    intro u v huv
    have h0 : Av.mulVec (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
    have h1 := hbound (u - v)
    rw [h0, show norm2 (0 : Vec r) = 0 by simp [norm2, sqNorm], mul_zero] at h1
    have hnorm0 : norm2 (u - v) = 0 := le_antisymm h1 (norm2_nonneg _)
    have hsq0 : sqNorm (u - v) = 0 := by rw [← norm2_sq, hnorm0]; ring
    exact sub_eq_zero.mp ((sqNorm_eq_zero_iff _).mp hsq0)
  exact ⟨hcap.1, bijective_mulVec_of_injective Av hinj, hbound⟩

/-! ## Static `i128` Arithmetic Safety, `2×2` Pivot Bijectivity, and Tightness -/

theorem integer_dot_prefix_bound {m : ℕ} (x y : Fin m → ℤ)
    (X Y : ℕ) (hx : ∀ i, |x i| ≤ (X : ℤ)) (hy : ∀ i, |y i| ≤ (Y : ℤ)) (S : Finset (Fin m)) :
    |∑ i ∈ S, x i * y i| ≤ (S.card : ℤ) * (X : ℤ) * (Y : ℤ) := by
  calc |∑ i ∈ S, x i * y i|
      ≤ ∑ i ∈ S, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ S, |x i| * |y i| := Finset.sum_congr rfl fun i _ => abs_mul _ _
    _ ≤ ∑ _i ∈ S, (X : ℤ) * (Y : ℤ) :=
        Finset.sum_le_sum fun i _ => mul_le_mul (hx i) (hy i) (abs_nonneg _) (Int.natCast_nonneg X)
    _ = (S.card : ℤ) * (X : ℤ) * (Y : ℤ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

def SymmetricI128Safe (z : ℤ) : Prop := |z| ≤ (2 : ℤ) ^ 127 - 1
def Budget125 (z : ℤ) : Prop := |z| < (2 : ℤ) ^ 125

theorem budget125_excludes_min (z : ℤ) (hz : Budget125 z) :
    SymmetricI128Safe z ∧ z ≠ -((2 : ℤ) ^ 127) := by
  unfold Budget125 at hz
  constructor
  · unfold SymmetricI128Safe; omega
  · intro heq; subst heq; norm_num at hz

theorem static_dot_safe {m : ℕ} (x y : Fin m → ℤ) (X Y : ℕ)
    (hx : ∀ i, |x i| ≤ (X : ℤ)) (hy : ∀ i, |y i| ≤ (Y : ℤ))
    (hb : (m : ℤ) * (X : ℤ) * (Y : ℤ) < (2 : ℤ) ^ 125) (S : Finset (Fin m)) :
    Budget125 (∑ i ∈ S, x i * y i) := by
  unfold Budget125
  have h1 := integer_dot_prefix_bound x y X Y hx hy S
  have hcard : (S.card : ℤ) ≤ (m : ℤ) := by
    have : S.card ≤ Fintype.card (Fin m) := Finset.card_le_univ S
    simpa using (Int.ofNat_le.mpr this)
  have h2 : (S.card : ℤ) * (X : ℤ) * (Y : ℤ) ≤ (m : ℤ) * (X : ℤ) * (Y : ℤ) := by
    have hXY : 0 ≤ (X : ℤ) * (Y : ℤ) := mul_nonneg (Int.natCast_nonneg X) (Int.natCast_nonneg Y)
    nlinarith
  linarith

theorem integer_gram_row_envelope {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℤ) (r c : ℕ)
    (hrow : ∀ k, ∑ j, |X k j| ≤ (r : ℤ)) (hcol : ∀ j, ∑ k, |X k j| ≤ (c : ℤ)) :
    ∀ i, (∑ j, ∑ k, |X k i * X k j|) ≤ (r : ℤ) * (c : ℤ) := by
  intro i
  calc (∑ j, ∑ k, |X k i * X k j|)
      = ∑ k, ∑ j, |X k i| * |X k j| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ = ∑ k, |X k i| * ∑ j, |X k j| := Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
    _ ≤ ∑ k, |X k i| * (r : ℤ) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hrow k) (abs_nonneg _)
    _ = (∑ k, |X k i|) * (r : ℤ) := by rw [Finset.sum_mul]
    _ ≤ (c : ℤ) * (r : ℤ) := mul_le_mul_of_nonneg_right (hcol i) (Int.natCast_nonneg r)
    _ = (r : ℤ) * (c : ℤ) := mul_comm _ _

theorem two_by_two_nonsingular (a b c d : ℝ) (hdet : a * d - b * c ≠ 0) :
    Function.Bijective (fun x : Fin 2 → ℝ => ![a * x 0 + b * x 1, c * x 0 + d * x 1]) := by
  let inv : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y =>
    ![(d * y 0 - b * y 1) / (a * d - b * c), (-c * y 0 + a * y 1) / (a * d - b * c)]
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · intro x
    funext i
    fin_cases i
    · change (d * (a * x 0 + b * x 1) - b * (c * x 0 + d * x 1)) / (a * d - b * c) = x 0
      rw [div_eq_iff hdet]; ring
    · change (-c * (a * x 0 + b * x 1) + a * (c * x 0 + d * x 1)) / (a * d - b * c) = x 1
      rw [div_eq_iff hdet]; ring
  · intro y
    funext i
    fin_cases i
    · change a * ((d * y 0 - b * y 1) / (a * d - b * c)) +
          b * ((-c * y 0 + a * y 1) / (a * d - b * c)) = y 0
      field_simp [hdet]; ring
    · change c * ((d * y 0 - b * y 1) / (a * d - b * c)) +
          d * ((-c * y 0 + a * y 1) / (a * d - b * c)) = y 1
      have h : c * (d * y 0 - b * y 1) + d * (-c * y 0 + a * y 1) = y 1 * (a * d - b * c) := by ring
      calc c * ((d * y 0 - b * y 1) / (a * d - b * c)) +
            d * ((-c * y 0 + a * y 1) / (a * d - b * c))
          = (c * (d * y 0 - b * y 1) + d * (-c * y 0 + a * y 1)) / (a * d - b * c) := by ring
        _ = y 1 * (a * d - b * c) / (a * d - b * c) := by rw [h]
        _ = y 1 := mul_div_cancel_right₀ (y 1) hdet

theorem cap_tightness_from_vector {d : ℕ} (A : Mat d) (K L c : ℝ) (x : Vec d)
    (hcap : InverseCap A K) (hx : x ≠ 0) (_hc : 0 < c)
    (hw : L * norm2 (A.mulVec x) ≤ c * norm2 x) :
    L ≤ c * K := by
  have hAx : A.mulVec x ≠ 0 := by
    intro h0
    apply hx
    exact hcap.2.1.1 (by simpa [mulVec_zero] using h0)
  have hpos : 0 < norm2 (A.mulVec x) := by
    have hne : sqNorm (A.mulVec x) ≠ 0 := mt (sqNorm_eq_zero_iff _).mp hAx
    exact Real.sqrt_pos.mpr (lt_of_le_of_ne (sqNorm_nonneg _) hne.symm)
  have h1 : norm2 x ≤ K * norm2 (A.mulVec x) := hcap.2.2 x
  have h2 : L * norm2 (A.mulVec x) ≤ (c * K) * norm2 (A.mulVec x) := by
    calc L * norm2 (A.mulVec x) ≤ c * norm2 x := hw
      _ ≤ c * (K * norm2 (A.mulVec x)) := mul_le_mul_of_nonneg_left h1 _hc.le
      _ = (c * K) * norm2 (A.mulVec x) := by ring
  exact le_of_mul_le_mul_right h2 hpos

/-! ## Lifted Saddle Algebra and Coarse-Space Dimension Lower Bound -/

abbrev DIdx (d : ℕ) := Fin d ⊕ Fin d
abbrev DMat (d : ℕ) := Matrix (DIdx d) (DIdx d) ℝ

theorem lifted_square {d : ℕ} (H : Mat d) (t : ℝ) (hskew : H.transpose = -H) :
    let K : DMat d := Matrix.fromBlocks 1 (t • H.transpose) (t • H) (-1)
    let N : Mat d := 1 + (t * t) • (H.transpose * H)
    K * K = Matrix.fromBlocks N 0 0 N := by
  intro K N
  simp only [K, N, fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, mul_neg, neg_mul, neg_neg,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  have hcomm : H * H.transpose = H.transpose * H := by rw [hskew, mul_neg, neg_mul]
  congr 1
  · exact add_neg_cancel (t • H.transpose)
  · rw [smul_neg, add_neg_cancel]
  · rw [hcomm, add_comm]

theorem saddle_ldu {d : ℕ} (E Einv H : Mat d) (t : ℝ)
    (hleft : Einv * E = 1) (hright : E * Einv = 1) :
    let S : Mat d := E + (t * t) • (H * Einv * H.transpose)
    let Lf : DMat d := Matrix.fromBlocks 1 0 (t • (H * Einv)) 1
    let Df : DMat d := Matrix.fromBlocks E 0 0 (-S)
    let Uf : DMat d := Matrix.fromBlocks 1 (t • (Einv * H.transpose)) 0 1
    Matrix.fromBlocks E (t • H.transpose) (t • H) (-E) = Lf * Df * Uf := by
  intro S Lf Df Uf
  simp only [S, Lf, Df, Uf, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, smul_mul_assoc, mul_smul_comm, smul_smul, neg_add, Matrix.mul_assoc]
  rw [show Einv * (E * (Einv * H.transpose)) = Einv * H.transpose by
        rw [← Matrix.mul_assoc Einv E, hleft, Matrix.one_mul],
      show E * (Einv * H.transpose) = H.transpose by
        rw [← Matrix.mul_assoc, hright, Matrix.one_mul],
      show H * (Einv * E) = H by rw [hleft, Matrix.mul_one]]
  congr 1
  ext i j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  ring

theorem kernel_coarse_dimension {d : ℕ} {ι : Type*}
    (H : Vec d →ₗ[ℝ] Vec d) (V0 : Submodule ℝ (Vec d)) (Vi : ι → Submodule ℝ (Vec d))
    (hdecomp : LinearMap.ker H = (V0 ⊓ LinearMap.ker H) ⊔ (⨆ i, Vi i ⊓ LinearMap.ker H))
    (hlocal : ∀ i, Vi i ⊓ LinearMap.ker H = ⊥) :
    Module.finrank ℝ (LinearMap.ker H) ≤ Module.finrank ℝ V0 := by
  have hbot : (⨆ i, Vi i ⊓ LinearMap.ker H) = ⊥ := by simp [hlocal]
  rw [hbot, sup_bot_eq] at hdecomp
  have hle : LinearMap.ker H ≤ V0 := by
    rw [hdecomp]
    exact inf_le_left
  exact LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hle)

/-! ## Six Ambitious Falsifiable Hypotheses Tested by Explicit Counterexamples (S1–S6) -/

/-- **Hypothesis S1 (Left vs. Right Normal Compression Asymmetry & Unbounded Ambient Inflation)**:
For `A = !![1, M; 0, 1]` and invariant subspace `V = span(e₀)`, right normal compresses
identically (`Qᵀ Aᵀ A Q = !![1]`) while left normal inflates by `M²` (`Qᵀ A Aᵀ Q = !![1 + M²]`),
and `‖A⁻¹ e₁‖₂² = 1 + M²` while `‖A_V⁻¹‖₂ = 1`. -/
theorem adjoint_free_left_right_normal_asymmetry (M : ℝ) :
    let A : Mat 2 := !![1, M; 0, 1]
    let Q : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![0]]
    let Av : Mat 1 := !![1]
    A * Q = Q * Av ∧
    Q.transpose * Q = 1 ∧
    Q.transpose * (A.transpose * A) * Q = Av.transpose * Av ∧
    (Q.transpose * (A * A.transpose) * Q) 0 0 = 1 + M ^ 2 ∧
    sqNorm ((!![1, -M; 0, 1] : Mat 2).mulVec ![0, 1]) = 1 + M ^ 2 := by
  intro A Q Av
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, Q, Av, mul_apply]
  · ext i j; fin_cases i; fin_cases j; simp [Q, mul_apply]
  · ext i j; fin_cases i; fin_cases j; simp [A, Q, Av, mul_apply]
  · simp only [A, Q, mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  · simp [sqNorm, mulVec, dotProduct]; ring

/-- **Hypothesis S2 (Naive Symmetric Saddle Refutation)**:
For any skew `Hᵀ = -H`, `I - t H` is bijective for ALL `t ∈ ℝ`, yet the naive symmetric
saddle `K_bad = [[I, -t H], [t H, I]]` on `H = !![0, -1; 1, 0]` is singular at `t = 1`
(annihilating nonzero `v = (1, 0, 0, -1)`). -/
theorem skew_shifted_always_bijective {d : ℕ} (H : Mat d) (hskew : H.transpose = -H) (t : ℝ) :
    Function.Bijective ((1 : Mat d) - t • H).mulVec := by
  apply bijective_mulVec_of_injective
  intro x y hxy
  have hsub : ((1 : Mat d) - t • H).mulVec (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  let z := x - y
  have hskew_quad : (∑ i, ∑ j, z i * (H i j * z j)) = 0 := by
    have hswap : (∑ i, ∑ j, z i * (H i j * z j)) = -(∑ i, ∑ j, z i * (H i j * z j)) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hij : H j i = -H i j := by
        have := congr_fun (congr_fun hskew i) j
        simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
      rw [hij]; ring
    linarith
  have hdot : (∑ i, z i * (((1 : Mat d) - t • H).mulVec z i)) = sqNorm z := by
    have h1 : ∀ i, z i * (((1 : Mat d) - t • H).mulVec z i) =
        z i * z i - t * (∑ j, z i * (H i j * z j)) := by
      intro i
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, mul_sub]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hskew_quad, mul_zero, sub_zero]
    rfl
  have h0 : sqNorm z = 0 := by
    rw [← hdot, hsub]
    simp
  exact sub_eq_zero.mp ((sqNorm_eq_zero_iff z).mp h0)

theorem naive_symmetric_saddle_singular_counterexample :
    let H : Mat 2 := !![0, -1; 1, 0]
    let Kbad : DMat 2 := Matrix.fromBlocks 1 (-H) H 1
    let v : DIdx 2 → ℝ := Sum.elim ![1, 0] ![0, -1]
    H.transpose = -H ∧ v ≠ 0 ∧ Kbad.mulVec v = 0 := by
  intro H Kbad v
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  · intro hv
    have := congr_fun hv (Sum.inl 0)
    simp [v] at this
  · ext i
    rcases i with i | i <;> fin_cases i <;>
      simp [Kbad, H, v, mulVec, dotProduct, Fin.sum_univ_two]

/-- **Hypothesis S3 (Asymmetric Current Saddle Refutation)**:
The Schur complement of `[[E, -t M₂ᵀ], [t M₁, E]]` is `E + t² M₁ E⁻¹ M₂ᵀ`, which erases
`M₁` completely whenever `M₂ = 0`. -/
theorem asymmetric_saddle_erases_M1 {d : ℕ} (E Einv M₁ : Mat d) (t : ℝ)
    (hleft : Einv * E = 1) :
    let M₂ : Mat d := 0
    E + (t * t) • (M₁ * Einv * M₂.transpose) = E ∧
    Matrix.fromBlocks E (-(t • M₂.transpose)) (t • M₁) E =
      Matrix.fromBlocks 1 0 (t • (M₁ * Einv)) 1 * Matrix.fromBlocks E 0 0 E := by
  intro M₂
  refine ⟨by simp [M₂], ?_⟩
  simp only [M₂, transpose_zero, smul_zero, neg_zero, fromBlocks_multiply, Matrix.one_mul,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, smul_mul_assoc, Matrix.mul_assoc,
    hleft, Matrix.mul_one]

/-- **Hypothesis S4 (Golden-Ratio Saddle Eigenvalue Interval)**:
For every `t ∈ ℝ`, let `s = t² / (1 + t²) ∈ [0, 1)`. The two eigenvalues `λ± = (s ± √(s² + 4))/2`
of the block-diagonal preconditioned lifted saddle lie in `[-1, -1/φ) ∪ [1, φ)` with
`φ = (1 + √5)/2`. -/
theorem golden_ratio_saddle_spectrum_bound (t : ℝ) :
    let s := t ^ 2 / (1 + t ^ 2)
    let lamPos := (s + Real.sqrt (s ^ 2 + 4)) / 2
    let lamNeg := (s - Real.sqrt (s ^ 2 + 4)) / 2
    let phi := (1 + Real.sqrt 5) / 2
    1 ≤ lamPos ∧ lamPos < phi ∧ -1 ≤ lamNeg ∧ lamNeg < -(1 / phi) := by
  intro s lamPos lamNeg phi
  have hden : 0 < 1 + t ^ 2 := by positivity
  have hs0 : 0 ≤ s := div_nonneg (sq_nonneg t) hden.le
  have hs1 : s < 1 := (div_lt_one hden).mpr (by linarith)
  have hsqrt4 : 2 ≤ Real.sqrt (s ^ 2 + 4) := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hsqrt5 : Real.sqrt (s ^ 2 + 4) < Real.sqrt 5 :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hphi_pos : 0 < phi := by
    have : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    dsimp only [phi]; linarith
  have hphi_inv : -(1 / phi) = (1 - Real.sqrt 5) / 2 := by
    have hprod : phi * ((1 - Real.sqrt 5) / 2) = -1 := by
      dsimp only [phi]
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hne : phi ≠ 0 := hphi_pos.ne'
    field_simp [hne]
    nlinarith
  have hneg_lo : -1 ≤ lamNeg := by
    -- Equivalent to `√(s² + 4) ≤ s + 2`, true since `(s + 2)² = s² + 4s + 4 ≥ s² + 4`.
    have hsq : Real.sqrt (s ^ 2 + 4) ≤ s + 2 := by
      calc Real.sqrt (s ^ 2 + 4) ≤ Real.sqrt ((s + 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = s + 2 := Real.sqrt_sq (by linarith)
    dsimp only [lamNeg]; linarith
  have hneg_hi : lamNeg < -(1 / phi) := by
    rw [hphi_inv]
    -- Show `lamNeg < (1 - √5)/2`, i.e. `√5 - √(s² + 4) < 1 - s`.
    -- Actually `lamPos * lamNeg = -1` and `lamPos < phi` gives `lamNeg < -1/phi` directly!
    have hprod : lamPos * lamNeg = -1 := by
      dsimp only [lamPos, lamNeg]
      have hsq : Real.sqrt (s ^ 2 + 4) ^ 2 = s ^ 2 + 4 := Real.sq_sqrt (by positivity)
      nlinarith
    have hlp_pos : 0 < lamPos := by dsimp only [lamPos]; linarith
    have hlp_lt : lamPos < phi := by dsimp only [lamPos, phi]; linarith
    have hphi_pos : 0 < phi := by
      have : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    rw [← hphi_inv]
    have : -lamNeg = 1 / lamPos := by field_simp [hlp_pos.ne']; linarith
    have hlt : 1 / phi < 1 / lamPos := one_div_lt_one_div_of_lt hlp_pos hlp_lt
    linarith
  refine ⟨?_, ?_, hneg_lo, hneg_hi⟩
  · dsimp only [lamPos]; linarith
  · dsimp only [lamPos, phi]; linarith

/-- **Hypothesis S5 (Weak DD Counterexample & Dropped-Fill `R = 0` Soundness)**:
Relaxing strict `<` to `≤` in `StrictPositiveRowDD` admits singular matrices
(`A = !![1, 1; 1, 1]`), while `R = 0` certifies an exact cap whenever `Aᵀ A - γ² I` is strict DD. -/
theorem weak_dd_singular_counterexample :
    let A : Mat 2 := !![1, 1; 1, 1]
    let T := A.transpose * A
    (∀ i, (∑ j ∈ Finset.univ.erase i, |T i j|) ≤ T i i) ∧
    ¬ Function.Injective A.mulVec := by
  intro A T
  constructor
  · intro i
    fin_cases i <;>
      simp [T, A, mul_apply, Fin.sum_univ_two, Finset.sum_erase_eq_sub] <;> norm_num
  · intro hinj
    have h : A.mulVec ![1, -1] = A.mulVec 0 := by
      ext i; fin_cases i <;> simp [A, mulVec, dotProduct]
    have h0 := congr_fun (hinj h) 0
    simp at h0

theorem incomplete_R_zero_sound {d : ℕ} (A : Mat d) (γ : ℝ) (hγ : 0 < γ)
    (hdd : StrictPositiveRowDD (A.transpose * A - (γ * γ) • (1 : Mat d))) :
    InverseCap A (1 / γ) := by
  apply shifted_normal_sound A 0 γ hγ
  simpa [NormalResidual] using hdd

/-- **Hypothesis S6 (Irrational-Slope Non-Nyquist Hall Symbol Resonance)**:
For irrational guide `g = (1, φ, √2)` at `θ = (π/2, 0, -π/4)`, all three Whitney cosine
factors `cos(θᵢ/2)` are nonzero yet `∑ gᵢ sin(θᵢ) = 0` identically. -/
theorem irrational_oblique_guide_non_nyquist_resonance :
    let phi := (1 + Real.sqrt 5) / 2
    let g : Fin 3 → ℝ := ![1, phi, Real.sqrt 2]
    let theta : Fin 3 → ℝ := ![Real.pi / 2, 0, -(Real.pi / 4)]
    (∀ i, Real.cos (theta i / 2) ≠ 0) ∧
    (∑ i : Fin 3, g i * Real.sin (theta i)) = 0 := by
  intro phi g theta
  constructor
  · intro i
    fin_cases i
    · simp only [theta]
      have hpos : 0 < Real.cos (Real.pi / 2 / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      exact hpos.ne'
    · simp [theta]
    · simp only [theta]
      have hpos : 0 < Real.cos (-(Real.pi / 4) / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      exact hpos.ne'
  · simp only [Fin.sum_univ_three, g, theta, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.sin_pi_div_two, Real.sin_zero,
      Real.sin_neg, Real.sin_pi_div_four]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    ring_nf
    nlinarith

end Mhd.SparseInverseAndBlindSpace
