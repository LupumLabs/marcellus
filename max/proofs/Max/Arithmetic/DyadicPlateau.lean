import Max.Arithmetic.DyadicDeletionExact
import Max.Arithmetic.DyadicValueDepth

/-! The last unit increment certifies the whole remaining profile. -/

namespace Max.Arithmetic.DyadicPencil.Evaluation

open DyadicExchange DyadicFrontier DyadicBlock

set_option autoImplicit false

variable {n V W : ℕ}

/-- The threshold with only the value columns present. -/
def plateau (n : ℕ) := 10 * n ^ 2 + 3 * factorialSum n

theorem actual_le_plateau (hn : 1 ≤ n) (hv : 3 ≤ V) :
    actualDepth n V ≤ plateau n := by
  apply (Deletion.value_threshold n hn _).mp
  have h : Bound n (unit 9 (1 + 2 ^ V)) (actualDepth n V) :=
    (actual_threshold hn hv (scale_depth V)).mpr le_rfl
  intro x z
  simpa [unit] using h x (fun _ => 0)

/-- At the value-only precision, every column agrees with its value column. -/
theorem plateau_reached (hn : 1 ≤ n) (hv : 3 ≤ V) (high : plateau n ≤ V) :
    actualDepth n V = plateau n := by
  apply le_antisymm (actual_le_plateau hn hv)
  have h : (1 + (2 : ℤ)^V) ≡ 1 [ZMOD 2 ^ plateau n] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd, add_sub_cancel_left]
    exact pow_dvd_pow _ high
  rw [actualDepth, ← actual_threshold hn hv (scale_depth V)]
  apply (DyadicBlock.congr (w := unit 9 1) ?_).mpr
  · exact (Deletion.value_threshold n hn _).mpr le_rfl
  intro x q
  apply exists_congr
  intro z
  have he := (h.pow z).mul_left (9 ^ x)
  exact ⟨fun e => e.trans he, fun e => e.trans he.symm⟩

private theorem next (hn : 1 ≤ n) (hv : 3 ≤ V) :
    actualDepth n V + actualDepth n (V+1+1) ≤ 2 * actualDepth n (V+1) := by
  have hc := concave hn (show 4 ≤ V+1 by omega)
  rwa [ConcaveAt, Nat.add_sub_cancel] at hc

/-- A flat or falling step forces the next value to be the ceiling:
concavity forbids any subsequent increase. -/
private theorem flat (hn : 1 ≤ n) (hv : 3 ≤ V)
    (h : actualDepth n (V+1) ≤ actualDepth n V) :
    actualDepth n (V+1) = plateau n := by
  have bound (j : ℕ) : actualDepth n (V+j+1) ≤ actualDepth n (V+j) ∧
      actualDepth n (V+j+1) ≤ actualDepth n (V+1) := by
    induction j with
    | zero => exact ⟨h, le_rfl⟩
    | succ j ih =>
      rw [← Nat.add_assoc]
      have := next hn (show 3 ≤ V+j by omega)
      omega
  have := (bound (plateau n)).2
  rw [plateau_reached hn (by omega) (by omega)] at this
  exact le_antisymm (actual_le_plateau hn (by omega)) this

theorem flat_iff (hn : 1 ≤ n) (hv : 3 ≤ V) :
    actualDepth n (V+1) = actualDepth n V ↔ actualDepth n V = plateau n := by
  have hi := actual_le_plateau hn (show 3 ≤ V+1 by omega)
  exact ⟨fun e => e.symm.trans (flat hn hv e.le),
    fun e => (flat hn hv (hi.trans_eq e.symm)).trans e.symm⟩

/-- Once the increment is at most one, integrality and concavity force
unit growth up to the value-only threshold, then constant depth forever. -/
theorem final_segment (hn : 1 ≤ n) (hv : 3 ≤ V)
    (h : actualDepth n (V+1) ≤ actualDepth n V + 1) (hw : V ≤ W) :
    actualDepth n W = min (plateau n) (actualDepth n V + (W-V)) := by
  suffices actualDepth n W = min (plateau n) (actualDepth n V + (W-V)) ∧
      actualDepth n (W+1) ≤ actualDepth n W + 1 from this.1
  induction W, hw using Nat.le_induction with
  | base => exact ⟨by rw [Nat.sub_self, Nat.add_zero, min_eq_right (actual_le_plateau hn hv)], h⟩
  | succ W hw ih =>
    have := next hn (show 3 ≤ W by omega)
    have hi := actual_le_plateau hn (show 3 ≤ W+1 by omega)
    by_cases hl : actualDepth n (W+1) ≤ actualDepth n W
    · have := flat hn (by omega) hl
      omega
    omega

end Max.Arithmetic.DyadicPencil.Evaluation
