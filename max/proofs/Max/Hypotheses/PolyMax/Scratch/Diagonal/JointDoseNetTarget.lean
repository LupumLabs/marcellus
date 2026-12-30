import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseNet

/-! # The K306 remainder after both-end probe payments

Choose one family once. Its actual incidences are screened
before taking the residual excess and diversity.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseNetTarget

open Challenge Filter JointMixedNetworkPrice JointDoseNet
set_option autoImplicit false
noncomputable section

variable {M k R a J K h H A B d : ℕ}

def Target (M k R a J K h H A B d : ℕ) :=
  ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], JointOrderTarget.Choice m M k R a J K fun p q j T F =>
    net p q j T F R h H ≤ A*maxCount (m+1) + B*(m+1)^d

theorem improve (H : ℕ) (old : JointDoseResidual.Target M k R a J K h A B d) :
    Target M k R a J K h H A B d := by
  filter_upwards [old] with m ok
  intro _
  obtain ⟨p,q,z,s,τ,j,u,r,b,f,g,o,P,F,hf,le⟩ := ok
  exact ⟨p,q,z,s,τ,j,u,r,b,f,g,o,P,F,hf,(before _ _ _ _ _ _ _ _).trans le⟩

theorem reduce (goal : Target M k R a J K h H A B d) :
    JointDoseResidual.Target M k R a J K h (A+12*H) B d := by
  filter_upwards [goal] with m ok
  intro _
  obtain ⟨p,q,z,s,τ,j,u,r,b,f,g,o,P,F,hf,le⟩ := ok
  refine ⟨p,q,z,s,τ,j,u,r,b,f,g,o,P,F,hf,?_⟩
  have hi := Nat.mul_le_mul_left (12*H) (kept_le s τ u)
  exact (price r b hf.large.1.sub hf.good R h H).trans
    ((Nat.add_le_add le hi).trans_eq (by ring))

theorem degree (goal : Target M k R a J K h H A B d) :
    ∃ C : ℕ, IsolatedBound (fun n => C*n^(max (max d (56+a)) (A+12*H+4*h+106))) :=
  JointDoseResidual.degree (reduce goal)

theorem polynomial (goal : Target M k R a J K h H A B d) : PolynomialMaxwell :=
  JointDoseResidual.polynomial (reduce goal)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseNetTarget
