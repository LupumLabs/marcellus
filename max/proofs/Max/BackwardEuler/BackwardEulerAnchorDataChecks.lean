import Max.BackwardEuler.BackwardEulerAnchorLoopChecks
import Max.BackwardEuler.BackwardEulerAnchorArithmetic
import Max.BackwardEuler.BackwardEulerMomentAnchors

/-! # Reading the submitted finite anchor matrices -/

namespace Max.BackwardEulerAnchorChecks

open Aeneas Aeneas.Std Result
open MaxBackwardEulerWindowSource.euler_word.window
open MaxBackwardEulerWindowSource.euler_word.window.arithmetic
open MaxBackwardEulerWindowSource.euler_word.window.anchor_arithmetic
open Max.BackwardEulerWindowArithmetic
open Max.BackwardEulerAnchorArithmetic
open Max.BackwardEulerWindowGrouped (ratioAt ratioAt_read scalar_add_value scalar_mul_value next_value)
open Max.SwitchedQuadraticReadCapture (index_of_ok)
open Max.BackwardEulerMomentAnchors (Certificate)

set_option autoImplicit false

abbrev degreeCount (c : anchors.AnchorCertificate) := c.degrees.val.length

abbrev nodeCount (c : anchors.AnchorCertificate) := c.nodes.val.length

abbrev width (c : anchors.AnchorCertificate) := degreeCount c + 1

def degreeAt (c : anchors.AnchorCertificate) (i : ℕ) : ℕ :=
  (c.degrees.val[i]?.getD 0#u64).val

def degree (c : anchors.AnchorCertificate) (i : Fin (degreeCount c)) : ℕ := degreeAt c i.val

def nodeAt (c : anchors.AnchorCertificate) (i : ℕ) : ℚ := ratioAt c.nodes i

def node (c : anchors.AnchorCertificate) (i : Fin (nodeCount c)) : ℚ := nodeAt c i.val

def signedAt (s : Slice SignedRatio) (i : ℕ) : ℚ :=
  (s.val[i]?.map signedRatioValue).getD 0

def mixAt (c : anchors.AnchorCertificate) (j k : ℕ) : ℚ := ratioAt c.mix (j * width c + k)

def fittedAt (c : anchors.AnchorCertificate) (i j : ℕ) : ℚ := signedAt c.fitted (i * width c + j)

def inverseAt (c : anchors.AnchorCertificate) (i j : ℕ) : ℚ := signedAt c.inverse (i * width c + j)

def decoded (c : anchors.AnchorCertificate) : Certificate (nodeCount c) (degreeCount c) where
  mix i j := mixAt c i.val j.val
  fitted i j := fittedAt c i.val j.val
  inverse i j := inverseAt c i.val j.val
  radius := ratioValue c.radius
  precision := c.precision.val

def target (gamma : Fraction) (c : anchors.AnchorCertificate) (i : Fin (degreeCount c)) : ℚ :=
  (1 + fractionValue gamma * (degree c i : ℚ))⁻¹

theorem degreeAt_read {c : anchors.AnchorCertificate} {i : Usize} {d : U64}
    (h : c.degrees.index_usize i = ok d) : degreeAt c i.val = d.val := by
  simp [degreeAt, index_of_ok h]

theorem signedAt_read {s : Slice SignedRatio} {i : Usize} {r : SignedRatio}
    (h : s.index_usize i = ok r) :
    signedAt s i.val = signedRatioValue r := by
  simp [signedAt, index_of_ok h]

theorem signed_slot {s : Slice SignedRatio} {slot : Usize} {r : SignedRatio} {f : SignedFraction}
    (read : s.index_usize slot = ok r) (newRun : SignedFraction.new r = ok (some f)) :
    signedValid f ∧ signedValue f = signedAt s slot.val := by
  obtain ⟨valid, valEq⟩ := signed_new_spec newRun
  exact ⟨valid, valEq.trans (signedAt_read read).symm⟩

theorem width_value {c : anchors.AnchorCertificate} {w : Usize} (h : c.degrees.len + 1#usize = ok w) :
    w.val = width c := by rw [next_value h, Slice.len_val]

theorem slot_value {c : anchors.AnchorCertificate} {w row col offset slot : Usize}
    (hw : w.val = width c) (mul : row * w = ok offset) (add : offset + col = ok slot) :
    slot.val = row.val * width c + col.val := by
  rw [scalar_add_value add, scalar_mul_value mul, hw]

theorem mixAt_read {c : anchors.AnchorCertificate} {w row col offset slot : Usize} {r : Ratio}
    (hw : w.val = width c) (mul : row * w = ok offset) (add : offset + col = ok slot)
    (h : c.mix.index_usize slot = ok r) : mixAt c row.val col.val = ratioValue r := by
  simpa only [mixAt, ← slot_value hw mul add] using ratioAt_read h

theorem mixAt_nonneg (c : anchors.AnchorCertificate) (j k : ℕ) : 0 ≤ mixAt c j k :=
  Max.BackwardEulerWindowGrouped.ratioAt_nonneg _ _

theorem single_degree_sum {c : anchors.AnchorCertificate} (one : degreeCount c = 1)
    (f : Fin (degreeCount c) → ℚ) : (∑ i, f i) = f ⟨0, by omega⟩ := by
  refine Finset.sum_eq_single _ (fun i _ different => ?_) (by simp)
  have inside := i.isLt
  exact (different (Fin.ext (by omega))).elim

end Max.BackwardEulerAnchorChecks
