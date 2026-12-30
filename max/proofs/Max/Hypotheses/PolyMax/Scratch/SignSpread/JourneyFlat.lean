import Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyTransfer

/-! # Full collapse at every start of a copied table

The single-source first derivative bound forces the entire spatial
Jacobian to be small relative to the unsigned slope. A large table
then rules out every short pure-power identity on the same population,
even when the proposed coefficient budget is fixed arbitrarily high.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyFlat

open Electrostatics Challenge Set Filter Topology StableTip JourneyTransfer CancelOrders Conditioned

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)
open Resolution Resolution.Component BranchFlatNormal BranchSpectrum BranchPhysical

variable {n B K D a b d : ℕ} [NeZero n] {A : P n} {R E : Type*}
  {x : R → Space} {i : E → Fin n} {y : E → Tip} {L : R → E → Prop} {z : Space}

theorem flat (off : ∀ l, z ≠ A.1 l) (small : Small D 0 A z)
    (pos : 1 ≤ D) (le : d ≤ D) : Flat A.1 A.2 z d := by
  have h := small ⟨1,by omega⟩
  change 2^D * ‖iteratedFDeriv ℝ 1 (field A.1 A.2) z‖ * dist z (A.1 0)^3 < |A.2 0| at h
  rw [norm_iteratedFDeriv_one] at h
  have low : |A.2 0| / dist z (A.1 0)^3 ≤ slope A.1 A.2 z :=
    Finset.single_le_sum (f := fun l => |A.2 l| / dist z (A.1 l)^3)
      (fun _ _ => by positivity) (Finset.mem_univ 0)
  have p := dist_pos.mpr (off 0)
  have hi := (lt_div_iff₀ (by positivity : 0 < dist z (A.1 0)^3)).mpr h
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) le)
    (norm_nonneg _)).trans (hi.le.trans (low.trans ?_))
  exact le_mul_of_one_le_left ((by positivity : 0 ≤ |A.2 0| / dist z (A.1 0)^3).trans low)
    (by norm_num)

theorem failed [Fintype R] (h : Copy (tau a) B K D A x i y L) (inj : Function.Injective x)
    (big : b^3 < Fintype.card R) (bd : b ≤ d) (fine : 2*level d+24 ≤ 2^a)
    (le : level d ≤ D) (r : R) : BranchFlatPopulation.Failed A.1 A.2 (x r) b d := by
  have joint := h.severe.joint
  have roots := joint.table.regular
  obtain ⟨_,_,_,⟨start,_⟩,_,all⟩ := h.paths
  have sm := (all _ (start r)).2.2.1
  have f := flat (A := A) (roots r).1.1 sm (by unfold level at le; omega) le
  refine ⟨f,?_⟩
  intro m mb control
  have eq : d-m+m = d := by omega
  have f' : Flat A.1 A.2 (x r) (level (d-m+m)) := by rwa [eq]
  have bound := BranchFlatCount.component (j := a) ⟨0,joint.data.active 0⟩ (roots r).1
    f' control (by rwa [eq])
  have sub : range x ⊆ cluster A.1 A.2 (x r) a := by
    rintro _ ⟨s,rfl⟩
    exact ⟨CancelCost.roots joint.shared r s,(roots s).1⟩
  have paid := inj.encard_range.trans ((encard_mono sub).trans bound)
  rw [ENat.card_eq_coe_fintype_card,ENat.coe_le_coe] at paid
  exact big.not_ge (paid.trans (Nat.pow_le_pow_left mb _))

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyFlat
