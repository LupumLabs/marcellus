import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDosePaid
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseRoster

/-! # Projected dose support as an independent exit through K306
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseResidual

open Challenge Filter JointMixedNetworkPrice JointDosePaid
set_option autoImplicit false
noncomputable section

variable {M k R a J K H A B d : ℕ}

def Target (M k R a J K H A B d : ℕ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], JointOrderTarget.Choice m M k R a J K fun p q j T F =>
    remaining p q j T F R H ≤ A*maxCount (m+1) + B*(m+1)^d

theorem improve (h : JointOrderBudget.Residual M k R a J K H A B d) :
    Target M k R a J K H A B d := by
  filter_upwards [h] with m ok
  intro _
  obtain ⟨p,q,z,s,τ,j,u,r,b,f,g,o,P,F,hf,le⟩ := ok
  exact ⟨p,q,z,s,τ,j,u,r,b,f,g,o,P,F,hf,(reduces _ _ _ _ _ _ _).trans le⟩

theorem reduce (h : Target M k R a J K H A B d) :
    JointOrderTarget.Target M k R a J K (A+4*H) B d := by
  filter_upwards [h] with m ok
  intro _
  obtain ⟨p,q,z,s,τ,j,u,r,b,f,g,o,P,F,hf,le⟩ := ok
  refine ⟨p,q,z,s,τ,j,u,r,b,f,g,o,P,F,hf,?_⟩
  have high := Nat.mul_le_mul_left (4*H) (kept_le s τ u)
  have cmp := budget r b hf.large.1.rich hf.good H
  exact cmp.trans ((Nat.add_le_add le high).trans_eq (by ring))

theorem degree (h : Target M k R a J K H A B d) :
    ∃ C : ℕ, IsolatedBound (fun n => C*n^(max (max d (56+a)) (A+4*H+106))) :=
  JointOrderTarget.degree (reduce h)

theorem polynomial (h : Target M k R a J K H A B d) : PolynomialMaxwell := by
  obtain ⟨C,b⟩ := degree h
  exact ⟨C,_,b⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseResidual
