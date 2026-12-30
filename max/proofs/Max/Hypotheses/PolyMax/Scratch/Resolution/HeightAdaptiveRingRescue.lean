import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRingPayment

/-! # Restriction restores the degree-one count at the same radius

The first two equations are used exactly to restrict to the axis.
The third is paid by a projected Taylor certificate on the restricted
set. This proves count one by the signed moment argument in the same
radius-r ball, independently of the mass parameter. Neither the
nonvanishing of the remaining nonlinear scalar nor a complex disk
count enters this proof. The compression here is special to the ring.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRingRescue

open Electrostatics BranchJetRing BranchJetRingChart BranchFlatMoment BranchFlatCost
open HeightAdaptiveRingSurface HeightAdaptiveRingPayment HeightAdaptiveRingFailure
open HeightAdaptiveMap MvPolynomial

set_option autoImplicit false
noncomputable section

variable {ε : ℝ} {ι : Type} [Fintype ι] {v : ι → Space}

theorem close (box : UnitBox v) (i : ι) :
    ‖standard.point 0 r (v i)‖ ≤ BranchJetAxis.width := by
  rw [Chart.point,zero_add,norm_smul,Real.norm_eq_abs,abs_of_pos rp]
  apply (mul_le_mul_of_nonneg_left (HeightAdaptiveMap.norm standard box i) rp.le).trans
  norm_num [r,t,BranchJetAxis.width]

theorem sample (C : BranchJetAxis.Chart ε) (lo : 0 < ε)
    (box : UnitBox v) (inj : Function.Injective v)
    (zeros : ∀ i, field p (q ε) (standard.point 0 r (v i)) = 0) :
    Fintype.card ι ≤ 1 := by
  have inside (i) : standard.point 0 r (v i) ∈ locus ε := by
    refine ⟨close box i,?_⟩
    simp [Surface,zeros i]
  have last := (HeightAdaptiveRestriction.component (model C lo) box inside zeros).mono
    (paid lo)
  rw [identity] at last
  have small (j : Fin 3) (ne : j ≠ 2) (i : ι) : v i j = 0 := by
    have h := (line C (close box i)).mp (inside i).2
    have eq := congrArg (fun y : Space => y j) h
    simp [Chart.point,usual,e,BranchFlatModel.basis,ne] at eq
    exact eq.resolve_left rp.ne'
  suffices Fintype.card ι ≤ 1^3 by simpa using this
  apply BranchFlatCost.count inj box (by norm_num : (1:ℝ)/2^20 < 1)
  intro j
  rcases eq_or_ne j 2 with rfl|ne
  · simpa only [eval_X,pow_one] using last
  simpa only [small j ne,pow_one] using
    (constant 0 v).mono (by norm_num : |(0:ℝ)| ≤ 1/2^20)

theorem physical (lo : 0 < ε) (hi : ε ≤ 1/4) :
    {x | Equilibrium p (q ε) x ∧ ‖x‖ ≤ r}.encard = 1 := by
  obtain ⟨C⟩ := BranchJetAxis.chart lo.le hi
  let U := {x | Equilibrium p (q ε) x ∧ ‖x‖ ≤ r}
  have zero : (0:Space) ∈ U := ⟨root ε,by rw [norm_zero]; exact rp.le⟩
  apply le_antisymm
  · change U.encard ≤ 1
    rw [← Nat.cast_one (R := ℕ∞)]
    apply HeightAnnulusReal.finite_test
    intro T sub
    let w (x : T) := r⁻¹ • x.val
    have eq (x : T) : standard.point 0 r (w x) = x := by
      rw [Chart.point,usual,zero_add,show w x = _ from rfl,smul_inv_smul₀ rp.ne']
    have inj : Function.Injective w := fun x y hx =>
      Subtype.ext ((eq x).symm.trans ((congrArg (standard.point 0 r) hx).trans (eq y)))
    have box : UnitBox w := by
      intro i j
      rw [← Real.norm_eq_abs]
      apply (PiLp.norm_apply_le _ _).trans
      rw [show w i = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),
        inv_mul_le_iff₀ rp,mul_one]
      exact (sub _ i.property).2
    simpa using sample C lo box inj (fun i => by rw [eq]; exact (sub i i.property).1.2)
  exact le_trans (Set.encard_singleton (0:Space)).ge
    (Set.encard_mono (Set.singleton_subset_iff.mpr zero))

theorem comparison (D : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ Nondegenerate p (q ε) 0 ∧ Reject ε D ∧
      (∃ lo : 0 < ε, HeightAdaptiveIdeal.bill standard (fun _ : Fin 1 =>
        HeightAdaptiveRingPayment.combine lo) (X 2) ≤ 1/2^20) ∧
      {x | Equilibrium p (q ε) x ∧ ‖x‖ ≤ r}.encard = 1 := by
  obtain ⟨ε,lo,hi,reg,_,_,_,fail⟩ := example_for D
  exact ⟨ε,lo,hi,reg,fail,⟨lo,bill_le lo⟩,physical lo hi⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRingRescue
