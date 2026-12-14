import Navier.Stokes3ViscosityProducerCapture.Representation

/-! Source contact for the active register length. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic

namespace Navier.Stokes3ViscosityProducerCapture

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

def LengthMeaning (words : Words) (n : Usize) : Prop :=
  n.val ≤ 160 ∧ ZeroSuffix words n.val ∧
    ∀ j : Fin 160, j.val + 1 = n.val → limb words j ≠ 0#u64

/-- The emitted scan stops immediately above the last nonzero limb. -/
theorem length_spec (words : Words) : length words ⦃ n => LengthMeaning words n ⦄ := by
  unfold length
  rw [LIMBS, CERTIFICATE_LIMBS]
  unfold length_loop
  apply loop.spec_decr_nat
    (measure := fun n : Usize => n.val)
    (inv := fun n => n.val ≤ 160 ∧ ZeroSuffix words n.val)
    (post := LengthMeaning words)
    (body := fun n => length_loop.body words n)
    (x := 160#usize)
  · intro n invariant
    obtain ⟨bounded, suffix⟩ := invariant
    unfold length_loop.body
    by_cases empty : n = 0#usize
    · subst n
      simp only [bne_self_eq_false, Bool.false_eq_true, reduceIte, spec_ok]
      refine ⟨bounded, suffix, ?_⟩
      intro j equal
      change j.val + 1 = 0 at equal
      omega
    · have positive : 0 < n.val := by scalar_tac
      obtain ⟨previous, decreased, previousValue⟩ :=
        spec_imp_exists (Usize.sub_spec (x := n) (y := 1#usize) (by scalar_tac))
      have within : previous.val < 160 := by scalar_tac
      have predecessor : previous.val + 1 = n.val := by scalar_tac
      let position : Fin 160 := ⟨previous.val, within⟩
      have read : Array.index_usize words previous = ok (limb words position) :=
        limb_read words previous within
      simp only [bne_iff_ne, if_pos empty, decreased, bind_tc_ok, read]
      by_cases zero : limb words position = 0#u64
      · simp only [zero, reduceIte, spec_ok]
        refine ⟨⟨within.le, ?_⟩, by omega⟩
        intro j after
        by_cases same : j = position
        · simpa [same] using zero
        · have different : j.val ≠ previous.val := fun h => same (Fin.ext h)
          exact suffix j (by omega)
      · simp only [if_neg zero, spec_ok, LengthMeaning]
        refine ⟨bounded, suffix, ?_⟩
        intro j equal
        have same : j = position := Fin.ext (by change j.val = previous.val; omega)
        simpa [same] using zero
  · refine ⟨le_rfl, ?_⟩
    intro j after
    exact False.elim (Nat.not_le_of_lt j.isLt after)

theorem length_successful (words : Words) (n : Usize) (called : length words = ok n) :
    LengthMeaning words n := by
  obtain ⟨out, call, meaning⟩ := spec_imp_exists (length_spec words)
  rw [called] at call
  have same : n = out := Result.ok.inj call
  simpa only [← same] using meaning

end Navier.Stokes3ViscosityProducerCapture
