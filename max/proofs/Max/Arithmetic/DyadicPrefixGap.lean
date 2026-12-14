import Max.Arithmetic.DyadicPencilReturnSharp
import Max.Arithmetic.DyadicUniversalProfile

/-! A single period detects whether the coefficient bound is exact for every
prefix. Any positive gap recurs and accumulates without bound. -/

namespace Max.Arithmetic.DyadicThreeSlope

open DyadicPencil.Evaluation DyadicPencil.Evaluation.Deletion Finset

set_option autoImplicit false

noncomputable section

variable {V : ℕ}

/-- Use the coefficient envelope for each block and keep the factorial costs. -/
def coefficientDepth (K V : ℕ) :=
  DyadicBlockSplit.depth K (fun n =>
    ambientDepth n V + min (simplified n (2 ^ V)) (coupled n (2 ^ V)))

def gap (K V : ℕ) := ∑ i ∈ range K, excess (i + 1) V

theorem universal_split (K V : ℕ) :
    universalDepth K V = coefficientDepth K V + gap K V := by
  unfold universalDepth coefficientDepth DyadicBlockSplit.depth gap
  rw [← sum_range_reflect (fun i => excess (i + 1) V), ← Fin.sum_univ_eq_sum_range,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [show K - 1 - j.val + 1 = K - j.val by omega]
  dsimp only [actualDepth, excess]
  omega

theorem gap_zero_iff (K V : ℕ) :
    gap K V = 0 ↔ ∀ n, 1 ≤ n → n ≤ K → Separated n (2 ^ V) := by
  rw [gap, sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [mem_range, excess_zero_iff]
  constructor
  · intro h n hn hk
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact h i (by omega)
  exact fun h i hi => h _ (by omega) (by omega)

theorem gap_period (hv : 3 ≤ V) (K : ℕ) :
    gap (period V + K) V = gap (period V) V + gap K V := by
  unfold gap
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  have hh : (2 : ℤ) ^ V ≠ 0 := by positivity
  rw [Nat.add_assoc, excess, coupled_return hh (period_returns hv),
    simplified_return hh (period_returns hv), Nat.add_sub_add_left, excess]

private theorem gap_blocks (hv : 3 ≤ V) (j r : ℕ) :
    gap (period V * j + r) V = j * gap (period V) V + gap r V := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, Nat.add_comm (period V * j), Nat.add_assoc, gap_period hv, ih, Nat.succ_mul]
    omega

theorem gap_remainder (hv : 3 ≤ V) (K : ℕ) :
    gap K V = K / period V * gap (period V) V + gap (K % period V) V := by
  simpa only [Nat.div_add_mod] using gap_blocks hv (K / period V) (K % period V)

theorem one_period (hv : 3 ≤ V) :
    universalDepth (period V) V = coefficientDepth (period V) V ↔
      ∀ n, 1 ≤ n → Separated n (2 ^ V) := by
  rw [universal_split, Nat.add_eq_left]
  refine ⟨fun hz n hn => (gap_zero_iff n V).mp ?_ n hn le_rfl,
    fun all => (gap_zero_iff _ _).mpr fun n hn _ => all n hn⟩
  rw [gap_remainder hv, hz, mul_zero, zero_add]
  exact (gap_zero_iff _ _).mpr fun m hm hk =>
    (gap_zero_iff _ _).mp hz m hm (hk.trans (Nat.mod_lt _ (by unfold period; positivity)).le)

/-- A bounded additive error, however large, forces exactness. -/
theorem bounded_iff_exact (hv : 3 ≤ V) :
    (∃ B, ∀ K, universalDepth K V ≤ coefficientDepth K V + B) ↔
      ∀ K, universalDepth K V = coefficientDepth K V := by
  refine ⟨?_, fun h => ⟨0, fun K => (h K).le⟩⟩
  rintro ⟨B, bound⟩ K
  have hz : gap (period V) V = 0 := by
    have h := bound (period V * (B + 1) + 0)
    rw [universal_split, Nat.add_le_add_iff_left, gap_blocks hv] at h
    by_contra! pos
    have := Nat.le_mul_of_pos_right (B + 1) (Nat.pos_of_ne_zero pos)
    omega
  have all := (one_period hv).mp (by rw [universal_split, hz, Nat.add_zero])
  rw [universal_split, (gap_zero_iff K V).mpr (fun n hn _ => all n hn), Nat.add_zero]

/-- One exact prefix at each neighbor suffices for every prefix at this center. -/
theorem concave_of_periods (hv : 4 ≤ V)
    (left : universalDepth (period (V - 1)) (V - 1) = coefficientDepth (period (V - 1)) (V - 1))
    (right : universalDepth (period (V + 1)) (V + 1) = coefficientDepth (period (V + 1)) (V + 1))
    (K : ℕ) : universalDepth K (V - 1) + universalDepth K (V + 1) ≤ 2 * universalDepth K V :=
  universal_concave_of_separated hv fun n hn _ =>
    ⟨(one_period (by omega)).mp left n hn, (one_period (by omega)).mp right n hn⟩

/-- At depth three the odd blocks each contribute one bit. -/
theorem gap_three (K : ℕ) : gap K 3 = (K + 1) / 2 := by
  induction K with
  | zero => rfl
  | succ k ih =>
    rw [gap, sum_range_succ, ← gap, ih, excess, show (2 : ℤ)^3 = 8 by decide,
      three_cost (by omega)]
    omega

end
end Max.Arithmetic.DyadicThreeSlope
