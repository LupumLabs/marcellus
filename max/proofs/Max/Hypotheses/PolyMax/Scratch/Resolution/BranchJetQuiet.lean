import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetDisk

/-! # A refusal test for a reduced signal

If the real reduced equation is identically zero throughout a chart,
no complex continuation compatible with that chart can ever meet the
coefficient test. This includes arbitrarily smaller certified disks.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetQuiet

open Electrostatics BranchChartLine BranchJetDisk Finset

set_option autoImplicit false
noncomputable section

variable {n L M k J : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x e : Space} {ρ A : ℝ} {f : ℂ → ℂ} {C : Param p q x e L M}

theorem interval (h : Disk C f ρ A) (gain : Signal f ρ A k J)
    {T : Finset ℝ} (near : ∀ t ∈ T, |t| ≤ ρ) (zero : ∀ t ∈ T, residual C t = 0) :
    T.card ≤ J+3*k := by
  classical
  rw [← card_image_of_injective T Complex.ofReal_injective]
  apply BranchJetHolomorphic.count h.pos gain.1 h.hol h.bound gain.2
  · intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact near t ht
  intro z hz
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
  rw [h.physical _ (near t ht),zero t ht,Complex.ofReal_zero]

theorem refusal (h : Disk C f ρ A)
    (quiet : ∀ t : ℝ, |t| ≤ radius p x M → residual C t = 0) :
    ¬ Signal f ρ A k J := by
  intro gain
  obtain ⟨T,sub,sz⟩ := (Set.Icc_infinite (show -ρ < ρ by linarith [h.pos])).exists_subset_card_eq
    (J+3*k+1)
  have near (t) (ht : t ∈ T) := abs_le.mpr (sub ht)
  have bad := interval h gain near fun t ht => quiet t ((near t ht).trans h.fits)
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetQuiet
