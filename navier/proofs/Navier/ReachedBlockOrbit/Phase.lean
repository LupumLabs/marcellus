import Navier.FlatDyadicPhase
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Nearest-even receipts on rational operands. Integer carriers can be
removed in even increments. The signed crossing is then the exact word
difference on the chosen short lift. -/

namespace Navier.ReachedBlockOrbit.Phase

open scoped BigOperators

/-- Nearest-even rounding uses closed cells for even words and open cells
for odd words. `operand` is retained with the receipt. -/
structure Word (operand : ℚ) where
  value : ℤ
  close : |(value : ℚ) - operand| ≤ 1 / 2
  even_at_tie : |(value : ℚ) - operand| = 1 / 2 → Even value

def Word.residual {operand : ℚ} (w : Word operand) : ℚ := (w.value : ℚ) - operand

/-- The exact signed quotient checker provides the phase receipt. -/
def Word.ofFraction (num : ℤ) (den : ℕ) (positive : 0 < den) :
    Word ((num : ℚ) / den) :=
  ⟨FlatDyadicPhase.roundEven num den, (FlatDyadicPhase.roundEven_cell num positive).1,
    fun tie => Int.even_iff.mpr ((FlatDyadicPhase.roundEven_cell num positive).2 tie)⟩

def Word.shiftEven {operand : ℚ} (w : Word operand) (carrier : ℤ) :
    Word (operand + 2 * (carrier : ℚ)) := by
  have same : (((w.value + 2 * carrier : ℤ) : ℚ) - (operand + 2 * (carrier : ℚ))) = w.residual := by
    unfold Word.residual
    push_cast
    ring
  refine ⟨w.value + 2 * carrier, by rw [same]; exact w.close, ?_⟩
  intro tie
  rw [same] at tie
  obtain ⟨k, even⟩ := w.even_at_tie tie
  refine ⟨k + carrier, ?_⟩
  omega

theorem Word.residual_shiftEven {x : ℚ} (w : Word x) (carrier : ℤ) :
    (w.shiftEven carrier).residual = w.residual := by
  simp only [Word.residual, Word.shiftEven, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  ring

/-- For phases on a common lift, `x-y` is twice the signed displacement. -/
def crossing {x y : ℚ} (actual : Word x) (reference : Word y) : ℤ :=
  actual.value - reference.value

theorem residual_sub {x y : ℚ} (actual : Word x) (reference : Word y) :
    actual.residual - reference.residual = (crossing actual reference : ℚ) - (x - y) := by
  simp only [Word.residual, crossing, Int.cast_sub]
  ring

/-- A displacement shorter than one half period in operand units can cross
at most one threshold, including a strict transition from a tie atom. -/
theorem crossing_of_short_lift {x y : ℚ} (actual : Word x) (reference : Word y)
    (short : |x - y| < 1) :
    crossing actual reference = -1 ∨ crossing actual reference = 0 ∨ crossing actual reference = 1 := by
  have actualClose := abs_le.mp actual.close
  have referenceClose := abs_le.mp reference.close
  have near := abs_lt.mp short
  have lower : (-2 : ℚ) < (crossing actual reference : ℚ) := by
    simp only [crossing, Int.cast_sub]
    linarith [near.1, actualClose.1, referenceClose.2]
  have upper : (crossing actual reference : ℚ) < (2 : ℚ) := by
    simp only [crossing, Int.cast_sub]
    linarith [near.2, actualClose.2, referenceClose.1]
  have lo : -2 < crossing actual reference := by exact_mod_cast lower
  have hi : crossing actual reference < 2 := by exact_mod_cast upper
  omega

private theorem adjacent_words_impossible {x : ℚ} (u v : Word x)
    (neighbor : u.value = v.value + 1) : False := by
  have step : (u.value : ℚ) = (v.value : ℚ) + 1 := by exact_mod_cast neighbor
  have upper := abs_le.mp u.close
  have lower := abs_le.mp v.close
  have resU : u.residual = 1 / 2 := by unfold Word.residual; linarith [upper.2, lower.1]
  have resV : v.residual = -(1 / 2) := by unfold Word.residual; linarith [upper.2, lower.1]
  have tieU : |u.residual| = 1 / 2 := by rw [resU]; norm_num
  have tieV : |v.residual| = 1 / 2 := by rw [resV]; norm_num
  obtain ⟨i, hi⟩ := u.even_at_tie tieU
  obtain ⟨j, hj⟩ := v.even_at_tie tieV
  omega

theorem Word.value_unique {x : ℚ} (u v : Word x) : u.value = v.value := by
  rcases crossing_of_short_lift u v (by simp) with lo | same | hi
  · exact (adjacent_words_impossible v u (by unfold crossing at lo; omega)).elim
  · unfold crossing at same
    omega
  · exact (adjacent_words_impossible u v (by unfold crossing at hi; omega)).elim

/-- A one-sided operand defect gives a crossing with the same direction. -/
theorem Word.value_mono {x y : ℚ} (u : Word x) (v : Word y) (order : x ≤ y) :
    u.value ≤ v.value := by
  by_contra! reversed
  have next : v.value + 1 ≤ u.value := by omega
  have gap : (v.value : ℚ) + 1 ≤ (u.value : ℚ) := by exact_mod_cast next
  have equal : x = y := le_antisymm order (by
    linarith [(abs_le.mp u.close).2, (abs_le.mp v.close).1])
  subst y
  exact (not_lt_of_ge (u.value_unique v).le) reversed

section Weighted

variable {ι : Type*} [Fintype ι]

/-- Keep the signed crossing sum. Pay only the remaining displacement and
weight transfer in absolute value. The weights may include elapsed time. -/
theorem weighted_crossing_bound {x y : ι → ℚ}
    (actual : ∀ i, Word (x i)) (reference : ∀ i, Word (y i)) (w v : ι → ℚ) :
    |(∑ i, w i * (actual i).residual) - (∑ i, v i * (reference i).residual) -
      (∑ i, w i * (crossing (actual i) (reference i) : ℚ))| ≤
      ∑ i, (|w i| * |x i - y i| + (1 / 2) * |w i - v i|) := by
  have split (i : ι) :
      w i * (actual i).residual - v i * (reference i).residual -
        w i * (crossing (actual i) (reference i) : ℚ) =
      -(w i * (x i - y i)) + (w i - v i) * (reference i).residual := by
    calc
      _ = w i * ((actual i).residual - (reference i).residual) +
          (w i - v i) * (reference i).residual -
          w i * (crossing (actual i) (reference i) : ℚ) := by ring
      _ = _ := by rw [residual_sub]; ring
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [split i]
  calc
    _ ≤ |-(w i * (x i - y i))| + |(w i - v i) * (reference i).residual| := abs_add_le ..
    _ = |w i| * |x i - y i| + |w i - v i| * |(reference i).residual| := by
      simp only [abs_neg, abs_mul]
    _ ≤ _ := by
      rw [mul_comm (1 / 2 : ℚ)]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (reference i).close (abs_nonneg _))

/-- A complete disjoint mask gives a sign margin through the same elapsed
source list. The checker uses two accumulated charges on that list. -/
theorem signed_partition_lower (source : ι → ℚ) (mask : ι → Bool)
    {ρ σ favorable compensation : ℚ} (scale : 0 ≤ ρ)
    (selected : favorable ≤ -σ * (∑ i, if mask i then source i else 0))
    (omitted : σ * (∑ i, if mask i then 0 else source i) ≤ compensation) :
    ρ * (favorable - compensation) ≤ σ * (-ρ * (∑ i, source i)) := by
  have partition : (∑ i, (if mask i then source i else 0)) +
      (∑ i, (if mask i then 0 else source i)) = ∑ i, source i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by cases mask i <;> simp
  rw [← partition]
  calc
    _ ≤ ρ * ((-σ * (∑ i, if mask i then source i else 0)) -
        (σ * (∑ i, if mask i then 0 else source i))) :=
      mul_le_mul_of_nonneg_left (sub_le_sub selected omitted) scale
    _ = _ := by ring

end Weighted

private def upperTie : Word (3 / 2 : ℚ) :=
  ⟨2, by norm_num, fun _ => ⟨1, by decide⟩⟩

private def belowTie (ε : ℚ) (pos : 0 < ε) (small : ε ≤ 1 / 2) : Word (3 / 2 - ε) where
  value := 1
  close := by
    apply abs_le.mpr
    constructor <;> push_cast <;> linarith
  even_at_tie := by
    intro tie
    have nonpositive : (1 : ℚ) - (3 / 2 - ε) ≤ 0 := by linarith
    norm_num only [Int.cast_one, abs_of_nonpos nonpositive] at tie
    linarith

/-- Shrinking the phase displacement alone can leave a residual gap near one. -/
theorem upper_tie_gap (ε : ℚ) (pos : 0 < ε) (small : ε ≤ 1 / 2) :
    ∃ (tie : Word (3 / 2 : ℚ)) (below : Word (3 / 2 - ε)),
      crossing tie below = 1 ∧ tie.residual - below.residual = 1 - ε := by
  refine ⟨upperTie, belowTie ε pos small, rfl, ?_⟩
  rw [residual_sub]
  change (1 : ℚ) - (3 / 2 - (3 / 2 - ε)) = _
  ring

end Navier.ReachedBlockOrbit.Phase
