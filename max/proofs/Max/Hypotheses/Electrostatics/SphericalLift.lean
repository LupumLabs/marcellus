import Max.Hypotheses.Electrostatics.AffineProbe
import Max.Hypotheses.Electrostatics.SpanningSites
import Mathlib.Tactic.Positivity

/-! # Folding a spherical support into the closed ball

Coordinates are relative to the sphere center. The normalized squared
distances are affine in the folded point. The smaller inverse branch is
defined on the entire closed ball, including the origin and the rim.
-/

namespace Max.Hypotheses.Electrostatics.SphericalLift

open EuclideanGeometry

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {R : ℝ} {x y u : V} {p : ι → V}

/-- Collapse inversion partners to the same point of the closed ball. -/
def fold (R : ℝ) (x : V) : V := (2 * R ^ 2 / (R ^ 2 + ‖x‖ ^ 2)) • x

def lift (R : ℝ) (u : V) : V := (R / (R + √(R ^ 2 - ‖u‖ ^ 2))) • u

def gap (R : ℝ) (u a : V) : ℝ := R ^ 2 - inner ℝ u a

theorem norm_fold (hr : 0 < R) (x : V) : ‖fold R x‖ ≤ R := by
  rw [fold, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hr.le (sq_nonneg (R - ‖x‖))]

theorem norm_lift (hr : 0 < R) (hu : ‖u‖ ≤ R) : ‖lift R u‖ ≤ R := by
  rw [lift, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (hu.trans (le_add_of_nonneg_right (by positivity))) hr.le

theorem fold_lift (hr : 0 < R) (hu : ‖u‖ ≤ R) : fold R (lift R u) = u := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hu 2))
  let s := √(R ^ 2 - ‖u‖ ^ 2)
  have h : 0 < R + s := add_pos_of_pos_of_nonneg hr (Real.sqrt_nonneg _)
  have eq : 2 * R ^ 2 / (R ^ 2 + (R / (R + s) * ‖u‖) ^ 2) * (R / (R + s)) = 1 := by
    field_simp
    change s ^ 2 = _ at hs
    nlinarith
  rw [fold, lift, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), smul_smul, eq, one_smul]

theorem lift_fold (hr : 0 < R) (hx : ‖x‖ ≤ R) : lift R (fold R x) = x := by
  let D := R ^ 2 + ‖x‖ ^ 2
  have hd : 0 < D := by unfold D; positivity
  have h : 0 ≤ R ^ 2 - ‖x‖ ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have eq : √(R ^ 2 - ‖fold R x‖ ^ 2) = R * (R ^ 2 - ‖x‖ ^ 2) / D := by
    rw [fold, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      ← Real.sqrt_sq (show 0 ≤ R * (R ^ 2 - ‖x‖ ^ 2) / D by positivity)]
    congr 1
    unfold D
    field_simp
    ring
  rw [lift, eq, fold, smul_smul]
  have e : R / (R + R * (R ^ 2 - ‖x‖ ^ 2) / D) * (2 * R ^ 2 / D) = 1 := by
    field_simp
    unfold D
    ring
  rw [e, one_smul]

theorem distance (hr : 0 < R) (x : V) {a : V} (ha : ‖a‖ = R) :
    dist x a ^ 2 = ((R ^ 2 + ‖x‖ ^ 2) / R ^ 2) * gap R (fold R x) a := by
  rw [dist_eq_norm, norm_sub_sq_real, ha, gap, fold, real_inner_smul_left]
  field_simp
  ring

theorem fold_inverse (hr : 0 < R) (x : V) : fold R (inversion 0 R x) = fold R x := by
  by_cases hx : x = 0
  · simp [hx]
  have hn := norm_pos_iff.mpr hx
  rw [fold, fold, inversion, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, dist_zero_right,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), smul_smul]
  congr 1
  field_simp
  ring

/-- The interior inverse and its inversion exhaust the fiber, even at the
center or the rim where the two displayed points coincide. -/
theorem fiber (hr : 0 < R) (hu : ‖u‖ ≤ R) :
    {x | fold R x = u} = {lift R u, inversion 0 R (lift R u)} := by
  ext x
  change fold R x = u ↔ x = lift R u ∨ x = inversion 0 R (lift R u)
  constructor
  · intro h
    rw [← h]
    rcases le_or_gt ‖x‖ R with inside | outside
    · exact Or.inl (lift_fold hr inside).symm
    have hi : ‖inversion 0 R x‖ ≤ R := by
      rw [← dist_zero_right, dist_inversion_center, dist_zero_right,
        div_le_iff₀ (hr.trans outside), sq]
      exact mul_le_mul_of_nonneg_left outside.le hr.le
    right
    rw [← fold_inverse hr x, lift_fold hr hi, inversion_inversion _ hr.ne']
  · rintro (rfl | rfl)
    · exact fold_lift hr hu
    · rw [fold_inverse hr, fold_lift hr hu]

/-- A proposed vector of squared distances is only specified up to scale.
The cone inequality is necessary and sufficient, even when the vector is
constant. For a physical field evaluation one must also exclude zero entries. -/
theorem metric_iff (hr : 0 < R) (radius : ∀ i, ‖p i‖ = R)
    (span : affineSpan ℝ (Set.range p) = ⊤) (z : V) (h : ℝ) :
    (∃ (x : V) (μ : ℝ), 0 < μ ∧
      ∀ i, dist x (p i) ^ 2 = μ * (h - 2 * inner ℝ z (p i))) ↔
      0 < h ∧ 2 * R * ‖z‖ ≤ h := by
  constructor
  · rintro ⟨x, μ, hμ, eq⟩
    have probe (i) : inner ℝ (x - μ • z) (p i) = (‖x‖ ^ 2 + R ^ 2 - μ * h) / 2 := by
      have hi := eq i
      rw [dist_eq_norm, norm_sub_sq_real, radius] at hi
      rw [inner_sub_left, real_inner_smul_left]
      linarith
    obtain ⟨hx, hc⟩ := zero_of_constant_inner span probe
    rw [sub_eq_zero.mp hx, norm_smul, Real.norm_eq_abs, abs_of_pos hμ] at hc
    constructor
    · exact pos_of_mul_pos_right (show 0 < μ * h by
        nlinarith [sq_nonneg (μ * ‖z‖), sq_pos_of_pos hr]) hμ.le
    · apply le_of_mul_le_mul_left _ hμ
      nlinarith [sq_nonneg (R - μ * ‖z‖)]
  · rintro ⟨hh, bound⟩
    let u := (2 * R ^ 2 / h) • z
    have hu : ‖u‖ ≤ R := by
      rw [show u = (2 * R ^ 2 / h) • z from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        div_mul_eq_mul_div, div_le_iff₀ hh]
      nlinarith [mul_le_mul_of_nonneg_left bound hr.le]
    refine ⟨lift R u, (R ^ 2 + ‖lift R u‖ ^ 2) / h, by positivity, fun i => ?_⟩
    rw [distance hr _ (radius i), fold_lift hr hu, gap, show u = (2 * R ^ 2 / h) • z from rfl,
      real_inner_smul_left]
    field_simp

variable [Fintype ι] {q : ι → ℝ}

/-- The strict gaps keep poles out even on the boundary of the ball. -/
def solutions (R : ℝ) (p : ι → V) (q : ι → ℝ) : Set V :=
  {u | ‖u‖ ≤ R ∧ (∀ i, 0 < gap R u (p i)) ∧
    Relation p (fun i => q i / √(gap R u (p i)) ^ 3)}

theorem exceptional (hr : 0 < R) (radius : ∀ i, ‖p i‖ = R) :
    Exceptional p q x ↔ fold R x ∈ solutions R p q := by
  let k := (R ^ 2 + ‖x‖ ^ 2) / R ^ 2
  have hk : 0 < k := by unfold k; positivity
  have away (i) : x ≠ p i ↔ 0 < gap R (fold R x) (p i) := by
    have h : dist x (p i) ^ 2 = k * gap R (fold R x) (p i) := distance hr x (radius i)
    rw [← mul_pos_iff_of_pos_left hk, ← h, sq_pos_iff, dist_ne_zero]
  have hw (i) : weight p q x i =
      (√k ^ 3)⁻¹ * (q i / √(gap R (fold R x) (p i)) ^ 3) := by
    rw [weight, ← Real.sqrt_sq (dist_nonneg (x := x) (y := p i)),
      distance hr x (radius i), Real.sqrt_mul hk.le, mul_pow, div_mul_eq_div_div,
      div_eq_inv_mul]
    ring
  rw [exceptional_iff, solutions, Set.mem_setOf_eq, and_iff_right (norm_fold hr x)]
  have nz : √k ^ 3 ≠ 0 := by positivity
  simp only [away, Relation, hw, ← Finset.mul_sum, mul_smul, ← Finset.smul_sum,
    mul_eq_zero, smul_eq_zero, inv_eq_zero, nz, false_or]

theorem image (hr : 0 < R) (radius : ∀ i, ‖p i‖ = R) (q : ι → ℝ) :
    fold R '' {x | Exceptional p q x} = solutions R p q := by
  ext u
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (exceptional hr radius).mp hx
  · intro h
    have e := fold_lift hr h.1
    exact ⟨lift R u, (exceptional hr radius).mpr (e.symm ▸ h), e⟩

theorem infinite_iff (hr : 0 < R) (radius : ∀ i, ‖p i‖ = R) :
    Set.Infinite {x | Exceptional p q x} ↔ (solutions R p q).Infinite := by
  constructor
  · intro h small
    apply h
    apply ((small.image (lift R)).union ((small.image (lift R)).image (inversion 0 R))).subset
    intro x hx
    have hu := (exceptional hr radius).mp (show Exceptional p q x from hx)
    have mem : x ∈ {y | fold R y = fold R x} := rfl
    rw [fiber hr hu.1] at mem
    rcases mem with e | e
    · exact Or.inl ⟨_, hu, e.symm⟩
    · exact Or.inr ⟨_, ⟨_, hu, rfl⟩, (Set.mem_singleton_iff.mp e).symm⟩
  · rw [← image hr radius q]
    exact Set.Infinite.of_image _

end
end Max.Hypotheses.Electrostatics.SphericalLift
