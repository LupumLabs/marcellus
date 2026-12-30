import Max.Hypotheses.PolyMax.Five.Verification
import Max.Hypotheses.PolyMax.Witness

/-! # Five positive charges with at least 24 regular equilibria

The rational boxes certify a lower bound at fixed integer data. A second
result allows an arbitrarily small displacement of one site to ensure
regularity of every equilibrium, retaining the lower bound.
-/

namespace Max.Hypotheses.PolyMax.Five

open Electrostatics OneSite

set_option autoImplicit false
noncomputable section

def positions := latticeSite ∘ sites

def strengths (i : Fin 5) : ℝ := charges i

theorem injective_positions : Function.Injective positions :=
  latticeSite_injective.comp distinct

theorem positive_strengths (i : Fin 5) : 0 < strengths i := by
  unfold strengths
  exact_mod_cast positive i

def certificate : Certificate 5 24 := ⟨sites,charges,boxes⟩

theorem valid : certificate.Valid :=
  ⟨by decide,distinct,fun i => (positive i).ne',checked⟩

/-- The triangle vertices have strength 243 and both axial charges have
strength 1. No assertion of exhaustiveness is needed. -/
theorem twenty_four :
    ∃ x : Fin 24 → Space, Function.Injective x ∧ ∀ j, Nondegenerate positions strengths (x j) :=
  valid.roots

theorem lower_bound {B : ℕ → ℕ} (count : IsolatedBound B) : 24 ≤ B 5 :=
  valid.le count

/-- The classical proposed bound fails already for positive data. -/
theorem not_classical_bound : ¬ IsolatedBound (fun n => (n - 1)^2) := by
  intro count
  have h := lower_bound count
  norm_num at h

/-- If regularity of the entire locus is required, the same five strengths
work arbitrarily close to the integer configuration. -/
theorem nearby_all_regular (i : Fin 5) {δ : ℝ} (hd : 0 < δ) :
    ∃ h : Space, h ≠ 0 ∧ ‖h‖ < δ ∧ Function.Injective (move positions i h) ∧
      (∀ x, Equilibrium (move positions i h) strengths x →
        Nondegenerate (move positions i h) strengths x) ∧
      ∃ y : Fin 24 → Space, Function.Injective y ∧
        ∀ j, Nondegenerate (move positions i h) strengths (y j) := by
  obtain ⟨x,inj,reg⟩ := twenty_four
  let old (j : Fin 24) : isolatedLocus positions strengths :=
    ⟨x j,(reg j).1,(reg j).isolated.mono fun _ e eq => e eq.2⟩
  have hi : Function.Injective old := fun _ _ e =>
    inj (congrArg (fun a : isolatedLocus positions strengths => a.val) e)
  obtain ⟨h,ne,lt,sep,all,y,hy,roots⟩ := regularize_in injective_positions
    (positive_strengths i).ne' hd (D := Set.univ) (fun _ _ => Filter.univ_mem)
  exact ⟨h,ne,lt,sep,all,y ∘ old,hy.comp hi,fun j => (roots (old j)).2⟩

end
end Max.Hypotheses.PolyMax.Five
