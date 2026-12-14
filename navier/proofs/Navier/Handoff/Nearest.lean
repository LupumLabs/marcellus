import Navier.Handoff.WordOrder

/-! Global nearest-even selection from adjacent positive finite words. -/

open Aeneas Aeneas.Std NavierArithmeticSource

namespace Navier.SourceProofs.Handoff.Rounding

def NearestEven (n d : Nat) (chosen : Std.U64) : Prop :=
  ∀ other : Std.U64, FiniteWord other →
    Nat.dist n (d * Word.magnitude chosen) ≤ Nat.dist n (d * Word.magnitude other) ∧
      (chosen ≠ other → Nat.dist n (d * Word.magnitude chosen) =
        Nat.dist n (d * Word.magnitude other) → chosen.val % 2 = 0)

private theorem scaled_strict (d : Nat) (positive : 0 < d) (left right : Std.U64)
    (left_finite : FiniteWord left) (right_finite : FiniteWord right)
    (ordered : left.val < right.val) : d * Word.magnitude left < d * Word.magnitude right :=
  Nat.mul_lt_mul_of_pos_left (magnitude_strict_mono left right left_finite right_finite ordered) positive

theorem nearest_exact (n d : Nat) (chosen : Std.U64) (finite : FiniteWord chosen)
    (positive : 0 < d) (exact_value : n = d * Word.magnitude chosen) : NearestEven n d chosen := by
  intro other other_finite
  rw [exact_value, Nat.dist_self]
  refine ⟨Nat.zero_le _, ?_⟩
  intro distinct tied
  have different : chosen.val ≠ other.val := by intro same; apply distinct; scalar_tac
  rcases Nat.lt_or_gt_of_ne different with before | after
  · have := scaled_strict d positive chosen other finite other_finite before
    unfold Nat.dist at tied
    omega
  · have := scaled_strict d positive other chosen other_finite finite after
    unfold Nat.dist at tied
    omega

theorem nearest_lower (n d : Nat) (lower upper : Std.U64)
    (lower_finite : FiniteWord lower) (upper_finite : FiniteWord upper) (positive : 0 < d)
    (adjacent : upper.val = lower.val + 1)
    (below : d * Word.magnitude lower ≤ n) (above : n ≤ d * Word.magnitude upper)
    (closer : n - d * Word.magnitude lower ≤ d * Word.magnitude upper - n)
    (tie : n - d * Word.magnitude lower = d * Word.magnitude upper - n → lower.val % 2 = 0) :
    NearestEven n d lower := by
  intro other other_finite
  rw [Nat.dist_eq_sub_of_le_right below]
  by_cases same : other = lower
  · subst other
    simp [Nat.dist_eq_sub_of_le_right below]
  by_cases before : other.val < lower.val
  · have strict := scaled_strict d positive other lower other_finite lower_finite before
    rw [Nat.dist_eq_sub_of_le_right (Nat.le_of_lt (strict.trans_le below))]
    constructor
    · omega
    · intro _ equal
      omega
  · have at_least : upper.val ≤ other.val := by
      have different : other.val ≠ lower.val := by intro equal; apply same; scalar_tac
      omega
    have ordered := Nat.mul_le_mul_left d (magnitude_mono upper other upper_finite other_finite at_least)
    rw [Nat.dist_eq_sub_of_le (above.trans ordered)]
    refine ⟨by omega, ?_⟩
    intro _ equal
    exact tie (by omega)

theorem nearest_upper (n d : Nat) (lower upper : Std.U64)
    (lower_finite : FiniteWord lower) (upper_finite : FiniteWord upper) (positive : 0 < d)
    (adjacent : upper.val = lower.val + 1)
    (below : d * Word.magnitude lower ≤ n) (above : n ≤ d * Word.magnitude upper)
    (closer : d * Word.magnitude upper - n ≤ n - d * Word.magnitude lower)
    (tie : n - d * Word.magnitude lower = d * Word.magnitude upper - n → upper.val % 2 = 0) :
    NearestEven n d upper := by
  intro other other_finite
  rw [Nat.dist_eq_sub_of_le above]
  by_cases same : other = upper
  · subst other
    simp [Nat.dist_eq_sub_of_le above]
  by_cases after : upper.val < other.val
  · have strict := scaled_strict d positive upper other upper_finite other_finite after
    rw [Nat.dist_eq_sub_of_le (above.trans (Nat.le_of_lt strict))]
    constructor
    · omega
    · intro _ equal
      omega
  · have at_most : other.val ≤ lower.val := by
      have different : other.val ≠ upper.val := by intro equal; apply same; scalar_tac
      omega
    have ordered := Nat.mul_le_mul_left d (magnitude_mono other lower other_finite lower_finite at_most)
    rw [Nat.dist_eq_sub_of_le_right (ordered.trans below)]
    refine ⟨by omega, ?_⟩
    intro _ equal
    exact tie (by omega)

theorem even_bit (word : Std.U64) : (word &&& 1#u64 = 0#u64) ↔ word.val % 2 = 0 := by
  have bits : (word &&& 1#u64).val = word.val % 2 := by
    simp only [UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod word.val 1
  constructor <;> intro even <;> scalar_tac

end Navier.SourceProofs.Handoff.Rounding

/-- info: 'Navier.SourceProofs.Handoff.Rounding.nearest_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Rounding.nearest_exact

/-- info: 'Navier.SourceProofs.Handoff.Rounding.nearest_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Rounding.nearest_lower

/-- info: 'Navier.SourceProofs.Handoff.Rounding.nearest_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Rounding.nearest_upper

/-- info: 'Navier.SourceProofs.Handoff.Rounding.even_bit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Rounding.even_bit
