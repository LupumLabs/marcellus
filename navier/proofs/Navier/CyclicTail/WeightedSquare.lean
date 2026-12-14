import Navier.CyclicTail.Parity
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Weighted row bounds for the square of the symmetric drift

The block bound is on the full pairing of two images of single modes. Thus
paths with the same endpoints are combined before taking absolute values.
The two endpoints may use different estimates, including at a cutoff.
-/

namespace Navier.CyclicTail

open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

private theorem weighted_pair {a b r s x y d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r) (hs : 0 < s)
    (left : d ≤ a * x * y) (right : d ≤ b * y * x) :
    2 * d ≤ a * s * (x ^ 2 / r) + b * r * (y ^ 2 / s) := by
  have h : 2 * x * y ≤ s * (x ^ 2 / r) + r * (y ^ 2 / s) := by
    field_simp
    linarith only [sq_nonneg (s * x - r * y)]
  rcases le_total a b with hab | hba
  · linarith only [left, mul_le_mul_of_nonneg_left h ha,
      mul_le_mul_of_nonneg_right hab (show 0 ≤ r * (y ^ 2 / s) by positivity)]
  · linarith only [right, mul_le_mul_of_nonneg_left h hb,
      mul_le_mul_of_nonneg_right hba (show 0 ≤ s * (x ^ 2 / r) by positivity)]

/-- Weighted Young on a finite set. Taking `d k m = c k m * x k * x m`
for symmetric nonnegative `c` gives the Rayleigh test for a row budget. -/
theorem weighted_young_finset {ι : Type*} (F : Finset ι) (w x : ι → ℝ)
    (c d : ι → ι → ℝ) {δ : ℝ}
    (hw : ∀ k ∈ F, 0 < w k) (hc : ∀ k ∈ F, ∀ m ∈ F, 0 ≤ c k m)
    (symm : ∀ k ∈ F, ∀ m ∈ F, d k m = d m k)
    (cap : ∀ k ∈ F, ∀ m ∈ F, d k m ≤ c k m * x k * x m)
    (rows : ∀ k ∈ F, ∑ m ∈ F, c k m * w m ≤ δ * w k) :
    ∑ k ∈ F, ∑ m ∈ F, d k m ≤ δ * ∑ k ∈ F, x k ^ 2 := by
  let a := fun k m => c k m * w m * (x k ^ 2 / w k)
  have bound : ∑ k ∈ F, ∑ m ∈ F, a k m ≤ δ * ∑ k ∈ F, x k ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have pos := hw k hk
    simp only [a, ← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right (rows k hk)
      (show 0 ≤ x k ^ 2 / w k by positivity)).trans_eq ?_
    field_simp
  have pair : 2 * (∑ k ∈ F, ∑ m ∈ F, d k m) ≤
      ∑ k ∈ F, ∑ m ∈ F, (a k m + a m k) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun m hm => ?_
    exact weighted_pair (hc k hk m hm) (hc m hm k hk) (hw k hk) (hw m hm)
      (cap k hk m hm) ((symm k hk m hm).trans_le (cap m hm k hk))
  simp only [Finset.sum_add_distrib] at pair
  rw [Finset.sum_comm (f := fun k m => a m k)] at pair
  linarith only [pair, bound]

/-- A single trial vector rules out all positive weights for a symmetric
matrix of caps. This applies in particular to a sum of separate path norms. -/
theorem no_weight_of_rayleigh {ι : Type*} (F : Finset ι) (x : ι → ℝ)
    (c : ι → ι → ℝ) {δ : ℝ} (hc : ∀ k ∈ F, ∀ m ∈ F, 0 ≤ c k m)
    (hs : ∀ k ∈ F, ∀ m ∈ F, c k m = c m k)
    (bad : δ * (∑ k ∈ F, x k ^ 2) < ∑ k ∈ F, ∑ m ∈ F, c k m * x k * x m) :
    ¬ ∃ w : ι → ℝ, (∀ k ∈ F, 0 < w k) ∧ (∀ k ∈ F, ∑ m ∈ F, c k m * w m ≤ δ * w k) := by
  rintro ⟨w, hw, hrow⟩
  apply bad.not_ge
  refine weighted_young_finset F w x c _ hw hc ?_ (fun _ _ _ _ => le_rfl) hrow
  intro k hk m hm
  rw [hs k hk m hm]
  ring

namespace Lattice

open ContinuousLinearMap

/-- The symmetric part of H minus the identity. -/
def symDrift : Lattice →L[ℝ] Lattice := (1 / 2 : ℝ) • (drift + adjoint drift)

theorem symDrift_inner (x y : Lattice) : ⟪symDrift x, y⟫_ℝ = ⟪x, symDrift y⟫_ℝ := by
  simp only [symDrift, smul_apply, add_apply, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, adjoint_inner_left, adjoint_inner_right, add_comm]

theorem symDrift_energy (x : Lattice) : ⟪symDrift x, x⟫_ℝ = ⟪drift x, x⟫_ℝ := by
  simp only [symDrift, smul_apply, add_apply, real_inner_smul_left, inner_add_left,
    adjoint_inner_left]
  rw [real_inner_comm x (drift x)]
  ring

theorem square_block (k m : Wave) (u v : Vec) :
    ⟪symDrift (lp.single 2 k u), symDrift (lp.single 2 m v)⟫_ℝ =
    ⟪u, symDrift (symDrift (lp.single 2 m v)) k⟫_ℝ := by
  rw [symDrift_inner, lp.inner_single_left]

/-- A numerical witness must bound the true grouped blocks of B² and
cover every row, including all exterior and diagonal contributions. -/
structure SquareRows (δ : ℝ) (w : Wave → ℝ) (c : Wave → Wave → ℝ) : Prop where
  positive : ∀ k, 0 < w k
  block : ∀ k m (u v : Vec),
    |⟪u, symDrift (symDrift (lp.single 2 m v)) k⟫_ℝ| ≤ c k m * ‖u‖ * ‖v‖
  rows : ∀ k (F : Finset Wave), ∑ m ∈ F, c k m * w m ≤ δ * w k

namespace SquareRows

variable {δ : ℝ} {w : Wave → ℝ} {c : Wave → Wave → ℝ}

private theorem cap_nonneg {k m : Wave} {a : ℝ} (h : ∀ u v : Vec,
    |⟪u, symDrift (symDrift (lp.single 2 m v)) k⟫_ℝ| ≤ a * ‖u‖ * ‖v‖) : 0 ≤ a := by
  let e : Vec := EuclideanSpace.single 0 1
  simpa only [e, PiLp.norm_single, norm_one, mul_one] using (abs_nonneg _).trans (h e e)

/-- A finite stencil needs one sum per row and a proof that it covers
every nonzero block. The listed support can be different for each row. -/
theorem of_support (S : Wave → Finset Wave) (hw : ∀ k, 0 < w k)
    (outside : ∀ k m, m ∉ S k → ∀ v : Vec, symDrift (symDrift (lp.single 2 m v)) k = 0)
    (inside : ∀ k, ∀ m ∈ S k, ∀ u v : Vec,
      |⟪u, symDrift (symDrift (lp.single 2 m v)) k⟫_ℝ| ≤ c k m * ‖u‖ * ‖v‖)
    (cost : ∀ k, ∑ m ∈ S k, c k m * w m ≤ δ * w k) :
    SquareRows δ w (fun k m => if m ∈ S k then c k m else 0) := by
  refine ⟨hw, ?_, ?_⟩
  · intro k m u v
    by_cases hm : m ∈ S k
    · simpa only [if_pos hm] using inside k m hm u v
    · simp [hm, outside k m hm v]
  · intro k F
    simp only [ite_mul, zero_mul, Finset.sum_ite_mem]
    exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun m hm _ =>
      mul_nonneg (cap_nonneg (inside k m hm)) (hw m).le).trans (cost k)

theorem partial_sum (h : SquareRows δ w c) (x : Lattice) (F : Finset Wave) :
    ‖∑ k ∈ F, symDrift (lp.single 2 k (x k))‖ ^ 2 ≤ δ * ∑ k ∈ F, ‖x k‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum]
  refine weighted_young_finset F w (fun k => ‖x k‖) c _ (fun k _ => h.positive k)
    (fun k _ m _ => cap_nonneg (h.block k m)) (fun _ _ _ _ => real_inner_comm _ _)
    (fun k _ m _ => ?_) (fun k _ => h.rows k F)
  rw [square_block]
  exact (le_abs_self _).trans (h.block k m _ _)

/-- Pass to the limit along finite sets. The weights only enter the finite
estimate, so neither their summability nor a uniform lower bound is needed. -/
theorem norm_sq (h : SquareRows δ w c) (x : Lattice) :
    ‖symDrift x‖ ^ 2 ≤ δ * ‖x‖ ^ 2 := by
  have image := (lp.hasSum_single (by norm_num) x).mapL symDrift
  have mass : HasSum (fun k => ‖x k‖ ^ 2) (‖x‖ ^ 2) := realization.parseval x
  rw [HasSum] at image mass
  exact le_of_tendsto_of_tendsto' (image.norm.pow 2) (mass.const_mul δ) (h.partial_sum x)

theorem floor {q : ℝ} (h : SquareRows δ w c) (hq : 0 ≤ q) (budget : δ ≤ q ^ 2) :
    ∀ x, (1 - q) * ‖x‖ ^ 2 ≤ ⟪operator x, x⟫_ℝ := by
  apply (floor_iff_radius q).mpr
  intro x
  have bound : ‖symDrift x‖ ≤ q * ‖x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact (h.norm_sq x).trans (mul_le_mul_of_nonneg_right budget (sq_nonneg _))
  rw [← symDrift_energy, sq, ← mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right bound (norm_nonneg x))

theorem floor_16_25 (h : SquareRows (129600 / 1000000) w c) :
    ∀ x, (16 / 25 : ℝ) * ‖x‖ ^ 2 ≤ ⟪operator x, x⟫_ℝ := by
  rw [show (16 / 25 : ℝ) = 1 - 9 / 25 by norm_num]
  exact h.floor (by norm_num) (by norm_num)

end SquareRows
end Lattice
end
end Navier.CyclicTail

/-- info: 'Navier.CyclicTail.no_weight_of_rayleigh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.no_weight_of_rayleigh

/-- info: 'Navier.CyclicTail.Lattice.SquareRows.of_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.SquareRows.of_support

/-- info: 'Navier.CyclicTail.Lattice.SquareRows.floor_16_25' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.SquareRows.floor_16_25
