import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderCapacity

/-! # Angular capacity on one maximizing family reaches K274 -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderBudget

open Electrostatics Challenge Level RaySurface Filter JointOrderTarget
open JointMixedNetworkPrice JointOrderCapacity JointOrderReuse

set_option autoImplicit false
noncomputable section

variable {M k R a J K L A B d : ℕ}

def Residual (M k R a J K L A B d : ℕ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], Choice m M k R a J K fun p q j T F =>
    due p q j T F L ≤ A*maxCount (m+1) + B*(m+1)^d

theorem reduce (h : Residual M k R a J K L A B d) :
    Target M k R a J K (A+4*L) B d := by
  filter_upwards [h] with m ok
  intro _
  obtain ⟨p,q,z,s,τ,j,u,r,b,f,g,o,P,F,hf,le⟩ := ok
  refine ⟨p,q,z,s,τ,j,u,r,b,f,g,o,P,F,hf,?_⟩
  have high := Nat.mul_le_mul_left (4*L) (kept_le s τ u)
  have cmp := budget r b hf.large.1.rich hf.good L
  refine cmp.trans ((Nat.add_le_add le high).trans_eq ?_)
  ring

theorem degree (h : Residual M k R a J K L A B d) :
    ∃ C : ℕ, IsolatedBound (fun n => C * n^(max (max d (56+a)) (A+4*L+106))) :=
  JointOrderTarget.degree (reduce h)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderBudget
