import Navier.Stokes3FrameInitCapture.ProductRange

/-! An exact offline certificate for the checked Q48 product on ordered operand boxes. -/

open Aeneas Aeneas.Std

namespace Navier.Stokes3FrameInitCapture.ProductRangeBox

open ProductRange

set_option autoImplicit false

def Ordered (box : Words) : Prop := (endpoint box 0).val ≤ (endpoint box 1).val

def Subinterval (inner outer : Words) : Prop :=
  (endpoint outer 0).val ≤ (endpoint inner 0).val ∧ Ordered inner ∧
    (endpoint inner 1).val ≤ (endpoint outer 1).val

def UniformlySucceeds (left right : Words) : Prop :=
  ∀ x y, Subinterval x left → Subinterval y right → ∃ out, run x y = .ok out

/-- Test the outer order and corner bounds using reducible signed-word limits. -/
def check (left right : Words) : Bool :=
  let a := (endpoint left 0).val
  let b := (endpoint left 1).val
  let c := (endpoint right 0).val
  let d := (endpoint right 1).val
  decide (a ≤ b ∧ c ≤ d ∧ I128.rMin < lowerProduct a b c d ∧ upperProduct a b c d ≤ I128.rMax)

private def singleton (x : I128) : Words := Array.make 2#usize [x, x]

@[simp] private theorem singleton_endpoint (x : I128) (i : Fin 2) : endpoint (singleton x) i = x := by
  fin_cases i <;> rfl

private theorem endpoint_in {inner outer : Words} (h : Subinterval inner outer) (i : Fin 2) :
    (endpoint outer 0).val ≤ (endpoint inner i).val ∧ (endpoint inner i).val ≤ (endpoint outer 1).val := by
  fin_cases i
  · exact ⟨h.1, le_trans h.2.1 h.2.2⟩
  · exact ⟨le_trans h.1 h.2.1, h.2.2⟩

private theorem within_corners {a b c d p q : Int} (hp : a ≤ p ∧ p ≤ b) (hq : c ≤ q ∧ q ≤ d) :
    lowerProduct a b c d ≤ p * q ∧ p * q ≤ upperProduct a b c d := by
  suffices bounds : (lowerProduct a b c d : ℝ) ≤ (p : ℝ) * q ∧
      (p : ℝ) * q ≤ (upperProduct a b c d : ℝ) by exact_mod_cast bounds
  apply FrameValuesArithmetic.Internal.corners_contain (a : ℝ) b c d p q
    (lowerProduct a b c d) (upperProduct a b c d)
    (by exact_mod_cast hp.1) (by exact_mod_cast hp.2)
    (by exact_mod_cast hq.1) (by exact_mod_cast hq.2)
  all_goals
    norm_cast
    first | unfold lowerProduct | unfold upperProduct
    omega

/-- Singleton subintervals require a strict lower corner bound for the rounding step. -/
theorem uniformly_succeeds_iff (left right : Words) (leftOrder : Ordered left) (rightOrder : Ordered right) :
    UniformlySucceeds left right ↔
      I128.min < lowerProduct (endpoint left 0).val (endpoint left 1).val (endpoint right 0).val (endpoint right 1).val ∧
      upperProduct (endpoint left 0).val (endpoint left 1).val (endpoint right 0).val (endpoint right 1).val ≤ I128.max := by
  constructor
  · intro uniform
    have corner (p q : I128)
        (hp : (endpoint left 0).val ≤ p.val ∧ p.val ≤ (endpoint left 1).val)
        (hq : (endpoint right 0).val ≤ q.val ∧ q.val ≤ (endpoint right 1).val) :
        I128.min < p.val * q.val ∧ p.val * q.val ≤ I128.max := by
      have admitted := (succeeds_iff (singleton p) (singleton q)).1
        (uniform (singleton p) (singleton q)
          (by simpa [Subinterval, Ordered] using hp)
          (by simpa [Subinterval, Ordered] using hq))
      simpa [lowerProduct, upperProduct] using And.intro admitted.2.2 admitted.2.1
    have ac := corner (endpoint left 0) (endpoint right 0) ⟨le_rfl, leftOrder⟩ ⟨le_rfl, rightOrder⟩
    have ad := corner (endpoint left 0) (endpoint right 1) ⟨le_rfl, leftOrder⟩ ⟨rightOrder, le_rfl⟩
    have bc := corner (endpoint left 1) (endpoint right 0) ⟨leftOrder, le_rfl⟩ ⟨le_rfl, rightOrder⟩
    have bd := corner (endpoint left 1) (endpoint right 1) ⟨leftOrder, le_rfl⟩ ⟨rightOrder, le_rfl⟩
    simp only [lowerProduct, upperProduct, lt_min_iff, max_le_iff]
    exact ⟨⟨⟨ac.1, ad.1⟩, ⟨bc.1, bd.1⟩⟩, ⟨⟨ac.2, ad.2⟩, ⟨bc.2, bd.2⟩⟩⟩
  · intro ⟨lo, hi⟩ x y xIn yIn
    apply (succeeds_iff x y).2
    have corner (i j : Fin 2) := within_corners (endpoint_in xIn i) (endpoint_in yIn j)
    have ac := corner 0 0
    have ad := corner 0 1
    have bc := corner 1 0
    have bd := corner 1 1
    unfold Admitted lowerProduct upperProduct at *
    omega

theorem check_eq_true_iff (left right : Words) :
    check left right = true ↔ Ordered left ∧ Ordered right ∧ UniformlySucceeds left right := by
  rw [check, decide_eq_true_eq, show I128.rMin = I128.min from I128.min_eq.symm,
    show I128.rMax = I128.max from I128.max_eq.symm]
  constructor
  · rintro ⟨leftOrder, rightOrder, bounds⟩
    exact ⟨leftOrder, rightOrder, (uniformly_succeeds_iff left right leftOrder rightOrder).2 bounds⟩
  · rintro ⟨leftOrder, rightOrder, uniform⟩
    exact ⟨leftOrder, rightOrder, (uniformly_succeeds_iff left right leftOrder rightOrder).1 uniform⟩

/-- The full product reaches zero, while the singleton at `I128.MIN * 1` overflows in rounding. -/
theorem outer_success_without_uniform_success :
    let left : Words := Array.make 2#usize [Aeneas.Std.core.num.I128.MIN, 0#i128]
    let right : Words := Array.make 2#usize [0#i128, 1#i128]
    (∃ out, run left right = .ok out) ∧ ¬ UniformlySucceeds left right := by
  dsimp only
  constructor
  · exact (succeeds_iff _ _).2 (by decide)
  · intro uniform
    have checked := (check_eq_true_iff _ _).2 ⟨by unfold Ordered; decide, by unfold Ordered; decide, uniform⟩
    change false = true at checked
    cases checked

end Navier.Stokes3FrameInitCapture.ProductRangeBox

/-- info: 'Navier.Stokes3FrameInitCapture.ProductRangeBox.check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ProductRangeBox.check

/-- info: 'Navier.Stokes3FrameInitCapture.ProductRangeBox.uniformly_succeeds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ProductRangeBox.uniformly_succeeds_iff

/-- info: 'Navier.Stokes3FrameInitCapture.ProductRangeBox.check_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ProductRangeBox.check_eq_true_iff

/-- info: 'Navier.Stokes3FrameInitCapture.ProductRangeBox.outer_success_without_uniform_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.ProductRangeBox.outer_success_without_uniform_success
