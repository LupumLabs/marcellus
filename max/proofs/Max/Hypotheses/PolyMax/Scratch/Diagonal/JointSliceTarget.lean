import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceExcess
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedReuseTarget

/-! # A sufficient excess-donor estimate on one family at a time

The maximizing witness, floor, receiver, bearing, original exclusions,
linear depth and strict 7/8 cutoff are unchanged. The new test only
asks about the sum of the numbers of donors beyond three per start
in a single family surviving the chosen number of rounds. For a
single round the conditional degree from K260 is unchanged.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceTarget

open Electrostatics Challenge Level RaySurface SignSpread Filter
  JointWeakDeleteGeneric JointWeakFloor JointMixedKept JointMixedStar
  JointMixedNetworkPrice JointMixedReuseTarget JointSliceRounds JointSliceExcess

set_option autoImplicit false
noncomputable section

variable {n M m R a A B d : ℕ}

def Test (n M m R a A B d : ℕ) [NeZero n] : Prop :=
  ∃ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (u : Plane),
    Ready p q ∧ DeleteStart.Full p q ∧ Floor p q τ ∧ Hub q j ∧ Cheap s τ u ∧
      ∀ F, Chain p q j (kept s τ 8 u) M m R (n^a) F →
        excess (kept s τ 8 u) F ≤ A*maxCount n + B*n^d

def Target (M m R a A B d : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], Test n M m R a A B d

theorem from_reuse (h : JointMixedReuseTarget.Target R A B d) (M m a : ℕ) :
    Target M m R a A B d := by
  filter_upwards [h] with n ok
  intro _
  obtain ⟨p,q,z,s,τ,j,u,r,f,g,b,o,le⟩ := ok
  exact ⟨p,q,z,s,τ,j,u,r,f,g,b,o,fun _ chain => (old chain).trans le⟩

theorem star (h : Target M m R a A B d) :
    ∃ C, Star (A+3) C (max d (56+a)) := by
  obtain ⟨K,price⟩ := comparison M m R
  refine ⟨B+K,?_⟩
  filter_upwards [h] with n ok
  intro _
  obtain ⟨p,q,z,s,τ,j,u,r,f,g,b,o,le⟩ := ok
  obtain ⟨F,chain,pay⟩ := price r b (kept s τ 8 u) a
  have cap := le F chain
  have retained := kept_le s τ u
  have lo := Nat.mul_le_mul_left B (Nat.pow_le_pow_right (NeZero.pos n) (le_max_left d (56+a)))
  have hi := Nat.mul_le_mul_left K (Nat.pow_le_pow_right (NeZero.pos n) (le_max_right d (56+a)))
  refine ⟨p,q,z,s,τ,j,u,r,f,g,b,o,?_⟩
  rw [population r b,add_mul,add_mul]
  omega

theorem donor (h : Target M m R a A B d) :
    ∃ C, JointMixedOne.Target 8 ((A+3)/2+1) C (max d (56+a)) := by
  obtain ⟨C,pay⟩ := star h
  exact ⟨C,JointMixedReuseTarget.donor pay⟩

theorem degree (h : Target M m R a A B d) :
    ∃ C : ℕ, IsolatedBound (fun n => C * n^(max (max d (56+a)) (A+103))) := by
  obtain ⟨C,pay⟩ := star h
  have large : 56 ≤ max d (56+a) := by omega
  simpa only [max_eq_left large,add_assoc] using star_degree pay

theorem polynomial (h : Target M m R a A B d) : PolynomialMaxwell := by
  obtain ⟨C,le⟩ := degree h
  exact ⟨C,max (max d (56+a)) (A+103),le⟩

theorem forced (no : ¬ PolynomialMaxwell) (M m R a A B d : ℕ) :
    ∃ᶠ n : ℕ in atTop, ∃ _inst : NeZero n,
      ∀ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
        (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (u : Plane),
        Ready p q → DeleteStart.Full p q → Floor p q τ → Hub q j → Cheap s τ u →
        ∃ F, Chain p q j (kept s τ 8 u) M m R (n^a) F ∧
          A*maxCount n + B*n^d < excess (kept s τ 8 u) F := by
  have fail : ¬ Target M m R a A B d := fun h => no (polynomial h)
  unfold Target Test at fail
  push Not at fail
  exact fail

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceTarget
