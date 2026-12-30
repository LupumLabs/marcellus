import Navier.StepEnvelopeCapture.Aligned

/-! Instantiate the extracted policy with the checked arithmetic.
The undefined forms zero times infinity and division by zero are excluded
by the policy proof. -/

namespace Navier.StepEnvelopeCapture

open Aeneas Aeneas.Std Result WP NavierStepSignificandCapture NavierStepRootsCapture
open NavierStepEnvelopeCapture Navier.StepReciprocalCapture

set_option autoImplicit false
noncomputable section

def product : Amount → Amount → Result Amount
  | .zero, .overflow | .overflow, .zero => fail .panic
  | .zero, _ | _, .zero => ok .zero
  | .finite a, .finite b => do
    let p ← significand.product a.sig b.sig
    upper (a.exp.val+b.exp.val) p
  | _, _ => ok .overflow

theorem mul_spec (a : Positive) {b : Amount} {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : x ≤ a.value) (hb : Covers b y) :
    product (.finite a) b ⦃ c => Covers c (x * y) ⦄ := by
  cases b with
  | overflow => simp [product, Covers]
  | zero => simp [product, Covers, le_antisymm (show y ≤ 0 from hb) hy]
  | finite b =>
    obtain ⟨p, run, _, _, bound⟩ := spec_imp_exists
      (StepSignificandCapture.product_spec _ _ _ _ a.norm b.norm)
    obtain ⟨z, up, encloses⟩ := spec_imp_exists (ceiling_upper _ _ _ (bound a.exp.val b.exp.val))
    simp only [product, run, bind_tc_ok, up, spec_ok]
    exact encloses.weaken (mul_le_mul ha hb hy (hx.trans ha))

def quotient : Amount → Amount → Result Amount
  | .zero, .finite _ => ok .zero
  | .overflow, .finite _ => ok .overflow
  | .finite a, .finite b => do
    let p ← significand.quotient a.sig b.sig
    upper (a.exp.val-b.exp.val) p
  | _, _ => fail .panic

theorem div_spec {a : Amount} (b : Positive) {x y : ℝ} (hx : 0 ≤ x)
    (ha : Covers a x) (hb : b.value ≤ y) :
    quotient a (.finite b) ⦃ c => Covers c (x / y) ⦄ := by
  cases a with
  | zero => simp [quotient, Covers, le_antisymm (show x ≤ 0 from ha) hx]
  | overflow => simp [quotient, Covers]
  | finite a =>
    obtain ⟨p, run, _, _, bound⟩ := spec_imp_exists
      (StepSignificandCapture.quotient_spec _ _ _ _ a.norm b.norm)
    obtain ⟨z, up, encloses⟩ := spec_imp_exists (ceiling_upper _ _ _ (bound a.exp.val b.exp.val))
    simp only [quotient, run, bind_tc_ok, up, spec_ok]
    exact encloses.weaken (div_le_div₀ a.pos.le ha b.pos hb)

def squareRoot (h : Hints) (d : roots.Direction) : Amount → Result Amount
  | .zero => ok .zero
  | .overflow => ok .overflow
  | .finite a => do
    let p ← roots.sqrt a.sig (decide (a.exp.val % 2 ≠ 0)) (h.square a) d
    upper (a.exp.val / 2) p

theorem square_spec (h : Hints) (d : roots.Direction) (a : Positive) :
    ∃ b : Positive, squareRoot h d (.finite a) = ok (.finite b) ∧
      StepRootsCapture.Directed d 2 a.value b.value := by
  let odd := decide (a.exp.val % 2 ≠ 0)
  obtain ⟨p, run, lo, hi, q, norm, directed⟩ := spec_imp_exists
    (StepRootsCapture.sqrt_spec a.sig a.m a.norm odd (h.square a) d)
  have fits : bottom ≤ a.exp.val / 2 + p.2.val ∧ a.exp.val / 2 + p.2.val ≤ top := by
    unfold bottom top
    scalar_tac
  obtain ⟨b, up, rep⟩ := stored p _ q norm fits
  have exp : 2 * (a.exp.val / 2) + (odd.toNat : ℤ) = a.exp.val := by
    unfold odd
    by_cases zero : a.exp.val % 2 = 0 <;> simp [zero] <;> omega
  refine ⟨b, ?_, ?_⟩
  · unfold odd at run
    simp only [squareRoot, run, up, bind_tc_ok]
  · specialize directed (a.exp.val/2)
    rw [exp] at directed
    rw [rep]
    exact directed

def residue (a : Positive) : U32 :=
  UScalar.ofNatCore (a.exp.val % 3).toNat (by scalar_tac)

def cubeRoot (h : Hints) (d : roots.Direction) : Amount → Result Amount
  | .zero => ok .zero
  | .overflow => ok .overflow
  | .finite a => do
    let p ← roots.cbrt a.sig (residue a) (h.cube a) d
    upper (a.exp.val / 3) p

theorem cube_spec (h : Hints) (d : roots.Direction) (a : Positive) :
    ∃ b : Positive, cubeRoot h d (.finite a) = ok (.finite b) ∧
      StepRootsCapture.Directed d 3 a.value b.value := by
  have rem : (residue a).val = (a.exp.val % 3).toNat := UScalar.ofNatCore_val_eq _
  obtain ⟨p, run, lo, hi, q, norm, directed⟩ := spec_imp_exists
    (StepRootsCapture.cbrt_spec a.sig a.m a.norm (residue a) (by omega) (h.cube a) d)
  have fits : bottom ≤ a.exp.val / 3 + p.2.val ∧ a.exp.val / 3 + p.2.val ≤ top := by
    unfold bottom top
    scalar_tac
  obtain ⟨b, up, rep⟩ := stored p _ q norm fits
  refine ⟨b, ?_, ?_⟩
  · simp only [cubeRoot, run, up, bind_tc_ok]
  · specialize directed (a.exp.val / 3)
    rw [show 3 * (a.exp.val / 3) + ((residue a).val:ℤ) = a.exp.val by omega] at directed
    rw [rep]
    exact directed

def arithmetic (h : Hints) : envelope.Bound Amount where
  coremarkerCopyInst := ⟨{ clone := ok }⟩
  add := aligned sum
  mul := product
  div := quotient
  max := aligned higher
  hypot := aligned (norm h)
  sqrt := squareRoot h .Up
  sqrt_down := squareRoot h .Down
  cbrt := cubeRoot h .Up
  cbrt_down := cubeRoot h .Down

end

/-- info: 'Navier.StepEnvelopeCapture.mul_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mul_spec

/-- info: 'Navier.StepEnvelopeCapture.div_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms div_spec

/-- info: 'Navier.StepEnvelopeCapture.square_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms square_spec

/-- info: 'Navier.StepEnvelopeCapture.cube_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cube_spec

end Navier.StepEnvelopeCapture
