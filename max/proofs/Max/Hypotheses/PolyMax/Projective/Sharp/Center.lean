import Max.Hypotheses.PolyMax.Projective.Sharp.Prescribe
import Max.Hypotheses.PolyMax.Projective.Moments.Converse

/-! # A full supply of labels at one prescribed upper slot -/

namespace Max.Hypotheses.PolyMax.Projective.Moments

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

variable {n a : ℕ} {t c : Fin (n+1) → ℝ} {u : ℂ}

private theorem frozen (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (hu : 0 < u.im) :
    ∃ w : Fin (n+1) → ℝ, (∀ j, 0 < c j * w j) ∧
      ∀ k < budget c, moment (offsets t) w u k = 0 := by
  let y : Fin (budget c) → ℂ := fun _ => u
  have up : Upper y := fun _ => hu
  obtain ⟨monic,size,pos⟩ := shape (t 0) up
  obtain ⟨w,same,sol⟩ := prescribe ht nz (le_refl (budget c)) monic size pos 1
  have cov := (solution_iff up).mp sol
  rw [show (fun _ : Fin (budget c) => 2*((1 : ℝ)-1)) = 0 from funext fun _ => by
    simp,weights_zero] at cov
  exact ⟨w,same,fun k hk => cov u k (by simpa [y])⟩

/-- Keep the frozen weights when changing the number of slots and their
exponents. They determine all the row orders at the chosen center. -/
theorem concentrate (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (hu : 0 < u.im)
    (pos : 0 < budget c) (r : Fin a → ℝ) :
    ∃ v : Fin (n+1) → ℝ, (∀ j, 0 < c j * v j) ∧
      system (offsets t) v r (fun _ => u) = 0 ∧
      budget c ≤ rowOrder (offsets t) (weights (offsets t) v r (fun _ => u)) u := by
  obtain ⟨w,same,van⟩ := frozen ht nz hu
  have hn : NoPole (offsets t) (fun _ : Fin a => u) := fun _ _ => form_ne hu _
  have off (j) : form (offsets t j) u ≠ 0 := form_ne hu _
  have hz := van 0 pos
  rw [moment_zero] at hz
  have ord := order_spec (offsets_strict ht).injective
    (show ∃ j, w j ≠ 0 from ⟨0,right_ne_zero_of_mul (same 0).ne'⟩) off hz
  refine ⟨thaw (offsets t) w r (fun _ => u),fun j => ?_,?_,?_⟩
  · unfold thaw
    rw [← mul_div_assoc]
    apply div_pos (same j)
    apply Finset.prod_pos
    intro i _
    rw [factor_eq]
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (off j)) _
  · funext i
    rw [system,weights_thaw _ _ hn]
    exact hz
  · rw [weights_thaw _ _ hn]
    exact le_of_not_gt fun lt => ord.2.2.2 (van _ lt)

theorem constant_count (u : ℂ) (L : ℂ → ℕ) (a : ℕ) :
    ((words (fun _ : Fin a => u) L).filter Function.Injective).card =
      a.factorial * (L u).choose a := by
  let z := fun _ : Fin a => u
  have one : arrangements z = {z} := by
    ext v
    rw [arrangements,Finset.mem_image,Finset.mem_singleton]
    exact ⟨by rintro ⟨_,_,rfl⟩; rfl,by rintro rfl; exact ⟨Equiv.refl _,mem_univ _,rfl⟩⟩
  have h := allocation_eq z L
  rw [one,sum_singleton] at h
  rw [← h]
  by_cases ha : a = 0
  · subst a; simp [multiplicity]
  have : Nonempty (Fin a) := ⟨⟨0,Nat.pos_of_ne_zero ha⟩⟩
  have img : Finset.univ.image z = {u} := by
    ext v
    simp [z,eq_comm]
  rw [multiplicity,img,Finset.prod_singleton]
  simp [z]

end
end Max.Hypotheses.PolyMax.Projective.Moments
