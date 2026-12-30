import Navier.RatioCapture.Bits
import Mathlib.Tactic.FieldSimp

/-! Signed residual comparisons and the conductive normalization. -/

namespace Navier.RatioCapture

open Aeneas Aeneas.Std Result WP NavierRatioCapture
open Navier.ExactSumCapture (realValue)
open Navier.ExactRoundCapture (nearestEven)

set_option autoImplicit false
noncomputable section

def polarity (x : ℝ) : ℝ := if x < 0 then -1 else 1

def residual (n d x : ℝ) : ℝ :=
  polarity n * (n - polarity n * polarity d * d * x)

private theorem magnitude (n d x : ℝ) (nz : d ≠ 0) :
    residual n d x = |d| * (|n/d| - x) := by
  rw [abs_div, mul_sub, mul_div_cancel₀ _ (abs_ne_zero.mpr nz)]
  unfold residual
  have cancel (x : ℝ) : polarity x * x = |x| := by
    unfold polarity
    split
    next h => simp [abs_of_neg h]
    next h => simp [abs_of_nonneg (not_lt.mp h)]
  have square : polarity n * polarity n = 1 := by unfold polarity; split <;> norm_num
  rw [← cancel n, ← cancel d]
  change polarity n * (n - polarity n * polarity d * d * x) = _
  linear_combination -polarity d * d * x * square

theorem direction (n d : ℝ) (nz : d ≠ 0) : polarity n * polarity d * |n/d| = n/d := by
  have cancel (x : ℝ) : polarity x * |x| = x := by
    unfold polarity
    split
    next h => simp [abs_of_neg h]
    next h => simp [abs_of_nonneg (not_lt.mp h)]
  have inv : polarity d * d = |d| := by
    unfold polarity
    split
    next h => simp [abs_of_neg h]
    next h => simp [abs_of_nonneg (not_lt.mp h)]
  rw [abs_div, eq_div_iff nz, ← mul_div_assoc, div_mul_eq_mul_div, div_eq_iff (abs_ne_zero.mpr nz),
      ← inv]
  linear_combination polarity d * d * cancel n

variable {T : Type} {n d : ℝ} (fn : core.ops.function.Fn T U64 Bool) (ctx : T)

/-- The search needs only the exact signs, even if a product, a gap or
the unrounded quotient is outside the binary64 range. -/
theorem divide (nz : d ≠ 0)
    (cmp : ∀ w : U64, w.val ≤ lastFinite.val →
      ∃ b, fn.call ctx w = ok b ∧ (b = true ↔ 0 ≤ residual n d (realValue w))) :
    search.floor fn lastFinite ctx ⦃ lo =>
      ∃ h : lo.val ≤ lastFinite.val, ∀ side : I8,
        (0 < side.val ↔ 0 < residual n d (cutoff lo h)) →
        (side.val = 0 ↔ residual n d (cutoff lo h) = 0) →
        search.nearest lo side = ok (nearestEven |n/d| false) ⦄ := by
  have positive := abs_pos.mpr nz
  have tested : ∀ w : U64, w.val ≤ lastFinite.val →
      ∃ b, fn.call ctx w = ok b ∧ (b = true ↔ realValue w ≤ |n/d|) := by
    intro w hw
    obtain ⟨b, call, eq⟩ := cmp w hw
    exact ⟨b, call, by rw [eq, magnitude _ _ _ nz, mul_nonneg_iff_of_pos_left positive, sub_nonneg]⟩
  obtain ⟨lo, run, cut⟩ := spec_imp_exists (bracket (abs_nonneg (n/d)) fn ctx tested)
  rw [run, spec_ok]
  refine ⟨cut.2.1, ?_⟩
  intro side pos zero
  rw [magnitude _ _ _ nz, mul_pos_iff_of_pos_left positive, sub_pos] at pos
  rw [magnitude _ _ _ nz, mul_eq_zero, or_iff_right positive.ne', sub_eq_zero] at zero
  obtain ⟨w, call, bits⟩ := spec_imp_exists
    (nearest_spec lo side (cut.2.1.trans_lt (by unfold lastFinite; scalar_tac)))
  rw [call]
  congr 1
  rw [UScalar.eq_equiv, bits, midpoint (abs_nonneg _) cut]
  simp only [pos, zero]

/-- Both individual fluxes are inward. Normalizing their signed mean
cancels diffusivity and spacing before any rounding. -/
theorem plate_transfer {k g area cells lower upper : ℝ}
    (diffuses : k ≠ 0) (spacing : g ≠ 0) (faces : area ≠ 0)
    (count : cells ≠ 0) (held : lower ≠ upper) (low high : ℝ) :
    let inward := fun wall sum => 2 * g * k * (area * wall - sum) / area
    let conduction := k * (lower - upper) * g / cells
    (inward lower low - inward upper high) / 2 / conduction =
      cells * (area * (lower - upper) + (high - low)) / (area * (lower - upper)) := by
  have gap := sub_ne_zero.mpr held
  dsimp only
  field_simp
  ring

end
/-- info: 'Navier.RatioCapture.direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms direction

/-- info: 'Navier.RatioCapture.divide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms divide

/-- info: 'Navier.RatioCapture.plate_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms plate_transfer

end Navier.RatioCapture
