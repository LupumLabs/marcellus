import Navier.ProbeCapture.Weights

/-! A weighted difference can overflow before it is added to the first
endpoint. Keep both products and the endpoint in the exact accumulator. -/

namespace Navier.ProbeCapture

open Aeneas Aeneas.Std Result WP
open Navier.ExactSumCapture
open Navier.ExactSumCapture.Worker (negated negated_spec)
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section
open scoped Classical

def affine (a b t : ℝ) := a + t * (b - a)

def terms (a b t : U64) : Plan :=
  ((Plan.zero.add a).product (.triple t b unit)).product (.triple (negated t) a unit)

theorem rounded {a b t : U64} (ha : Finite a) (hb : Finite b) (ht : Finite t)
    (scratch : Storage) :
    report (terms a b t).run scratch ⦃ w =>
      let x := affine (realValue a) (realValue b) (decoded t)
      Correct x (decide (x < 0)) w ⦄ := by
  have ready : (terms a b t).admitted := by
    unfold Finite at ha hb ht
    simp [terms, Plan.admitted, Contribution.finite, (negated_spec t).1, ha, hb, ht,
      show exponent unit < 2047 by decide]
  have value : (terms a b t).real = affine (realValue a) (realValue b) (decoded t) := by
    simp [terms, Plan.real, Contribution.real, (negated_spec t).2, decoded, affine]
    ring
  have room := (terms a b t).capacity ready (by simp [terms, Plan.smallPartials])
    (by simp [terms, Plan.terms])
  obtain ⟨w, spec, out⟩ := (terms a b t).total_eq (terms a b t) ready ready room room rfl
  rw [value] at spec
  rw [(out scratch).1, spec_ok]
  exact spec

/-- Finite words use numerical equality, including the two zeros. -/
def blend (scratch : Storage) (a b t : U64) : Result U64 :=
  if decoded t = 0 ∨ realValue a = realValue b then ok a
  else if decoded t = 1 then ok b
  else report (terms a b t).run scratch

/-- Unused corners contain finite placeholders. They do not constrain the interval. -/
def Inside (lo hi : ℝ) (active : Prop) (w : U64) : Prop :=
  Finite w ∧ (active → lo ≤ realValue w ∧ realValue w ≤ hi)

private theorem between {a b t : ℝ} (order : a ≤ b) (low : 0 ≤ t) (high : t ≤ 1) :
    a ≤ affine a b t ∧ affine a b t ≤ b := by
  have pos := sub_nonneg.mpr order
  exact ⟨le_add_of_nonneg_right (mul_nonneg low pos),
    (add_le_add_right (mul_le_of_le_one_left pos high) _).trans_eq (by ring)⟩

theorem blend_spec {lo hi : ℝ} {p : Prop} {a b t : U64} (scratch : Storage)
    (ht : ScaledWeight t) (ha : Inside lo hi (p ∧ decoded t ≠ 1) a)
    (hb : Inside lo hi (p ∧ decoded t ≠ 0) b) :
    blend scratch a b t ⦃ w => Inside lo hi p w ⦄ := by
  unfold blend
  split
  next shortcut =>
    rw [spec_ok]
    refine ⟨ha.1, fun hp => ?_⟩
    by_cases last : decoded t = 1
    · have same := shortcut.resolve_left (by rw [last]; exact one_ne_zero)
      rw [same]
      exact hb.2 ⟨hp, by rw [last]; exact one_ne_zero⟩
    exact ha.2 ⟨hp, last⟩
  next other =>
    have first := not_or.mp other |>.1
    split
    · rw [spec_ok]
      exact ⟨hb.1, fun hp => hb.2 ⟨hp, first⟩⟩
    next last =>
      obtain ⟨w, out, spec⟩ := spec_imp_exists (rounded ha.1 hb.1 ht.1 scratch)
      rw [out, spec_ok]
      rcases le_total (realValue a) (realValue b) with ab | ba
      · have h := between ab ht.2.1 ht.2.2
        obtain ⟨fw, left, right⟩ := interval ha.1 hb.1 h.1 h.2 spec
        exact ⟨fw, fun hp => ⟨(ha.2 ⟨hp, last⟩).1.trans left,
          right.trans (hb.2 ⟨hp, first⟩).2⟩⟩
      · have h := between ba (sub_nonneg.mpr ht.2.2) (sub_le_self _ ht.2.1)
        rw [show affine (realValue b) (realValue a) (1 - decoded t) =
          affine (realValue a) (realValue b) (decoded t) by unfold affine; ring] at h
        obtain ⟨fw, left, right⟩ := interval hb.1 ha.1 h.1 h.2 spec
        exact ⟨fw, fun hp => ⟨(hb.2 ⟨hp, first⟩).1.trans left,
          right.trans (ha.2 ⟨hp, last⟩).2⟩⟩

end
/-- info: 'Navier.ProbeCapture.rounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rounded

/-- info: 'Navier.ProbeCapture.blend_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blend_spec

end Navier.ProbeCapture
