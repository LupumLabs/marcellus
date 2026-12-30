import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchNet

/-! # Per-size alternatives on a single prepared maximizer

The winning route can vary arbitrarily with the size. A
polynomially rare supply of voting starts with a fixed number
of omitted labels suffices on the first branch. On the second
branch the original screen receipts and the full leading-column
payment are taken before the two remaining charges.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchFork

open Electrostatics Challenge Filter JointMixedNetwork JointDoseNet JointBatchNet
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {M k R a J K h H A B d c D e n : ℕ}

def Either (R h H c D e A B d : ℕ) [NeZero n] (p : Fin n → Space)
    (q : Fin n → ℝ) (j : Fin n) (T : Finset Space) (F : Finset (Edge n)) :=
  T.card ≤ D*n^e*(JointBatchRoll.rows p q j T F (2*n^17) 1 c).card + B*n^55 ∨
    due p q j T F R h H (T \ JointBatchRoll.rows p q j T F (2*n^17) 1 c) ≤
      A*maxCount n + B*n^d

def Target (M k R a J K h H c D e A B d : ℕ) :=
  ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], JointOrderTarget.Choice m M k R a J K
    (Either R h H c D e A B d)

theorem mono [NeZero n] (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (T : Finset Space) (F : Finset (Edge n)) (R h H : ℕ) {U : Finset Space} (sub : U ⊆ T) :
    due p q j T F R h H U ≤ net p q j T F R h H := by
  refine le_trans ?_ (Finset.sum_le_sum_of_subset sub)
  refine Finset.sum_le_sum fun x _ => Nat.add_le_add ?_ ?_
  · exact Nat.sub_le_sub_right (Finset.sum_le_sum_of_subset sub) _
  exact Finset.sum_le_sum_of_subset sub

theorem reduce (goal : Target M k R a J K h H c D e A B d) :
    ∃ C, JointDoseNetTarget.Target M k R a J K h H A C (max d (c+57+e)) := by
  obtain ⟨U,cap⟩ := JointBatchRoll.polynomial c
  obtain ⟨V,fee⟩ := JointBatchNet.polynomial c
  refine ⟨D*U*4+B+4*V,?_⟩
  filter_upwards [goal,eventually_ge_atTop (c+4)] with m ok high
  intro inst
  obtain ⟨p,q,z,s,τ,j,u,r,b,f,g,o,P,F,hf,win⟩ := ok
  refine ⟨p,q,z,s,τ,j,u,r,b,f,g,o,P,F,hf,?_⟩
  let T := JointMixedKept.kept s τ 8 u
  let n := m+1
  have np : 0 < n := Nat.succ_pos _
  have hn : c+4 < n := Nat.lt_succ_of_le high
  have one : 1 ≤ n^17 := pow_pos np _
  let t := max d (c+57+e)
  have up (v : ℕ) (lt : v ≤ t) : n^v ≤ n^t := Nat.pow_le_pow_right np lt
  have sub := hf.large.1.sub
  rcases win with many|cheap
  · have paid := cap r b sub hf.good hn one
    have cnt := JointBatchNet.bound r b sub R h H
    apply cnt.trans
    apply (Nat.mul_le_mul_left n (many.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ paid) _))).trans
    calc
      _ = D*U*4*n^(c+57+e) + B*n^56 := by
        dsimp only [n]
        rw [pow_add _ (c+57),pow_succ _ (c+56),pow_succ _ 55]
        ring
      _ ≤ D*U*4*n^t + B*n^t := Nat.add_le_add
        (Nat.mul_le_mul_left _ (up _ (le_max_right ..)))
        (Nat.mul_le_mul_left _ (up _ (by unfold t; omega)))
      _ ≤ A*maxCount n + (D*U*4+B+4*V)*n^t := by
        rw [add_mul,add_mul]
        omega
  apply (fee r b sub hf.good hn one R h H).trans
  refine (Nat.add_le_add cheap (Nat.mul_le_mul_left _ (up (c+57)
    (by unfold t; omega)))).trans ?_
  have hd := Nat.mul_le_mul_left B (up d (le_max_left ..))
  change A*maxCount n + B*n^d + V*4^1*n^t ≤ A*maxCount n + (D*U*4+B+4*V)*n^t
  rw [pow_one,mul_comm V,add_mul,add_mul]
  omega

def Four (M k R a J K h H A B d : ℕ) :=
  ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], JointOrderTarget.Choice m M k R a J K fun p q j T F =>
    T.card ≤ 4096*(JointBatchClass.rows p q j T F (2*(m+1)^17) 4).card + B*(m+1)^55 ∨
      net p q j T F R h H ≤ A*maxCount (m+1)+B*(m+1)^d

theorem four (goal : Four M k R a J K h H A B d) :
    Target M k R a J K h H 3 4096 0 A B d := by
  filter_upwards [goal,eventually_ge_atTop 7] with m ok large
  intro inst
  obtain ⟨p,q,z,s,τ,j,u,r,b,f,g,o,P,F,hf,win⟩ := ok
  refine ⟨p,q,z,s,τ,j,u,r,b,f,g,o,P,F,hf,?_⟩
  rcases win with win|win
  · left
    rw [pow_zero,mul_one]
    exact win.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Finset.card_le_card (JointBatchLead.rows (H := 3) r b hf.large.1.sub hf.good
        (by omega)))) _)
  exact Or.inr ((mono p q j _ F R h H Finset.sdiff_subset).trans win)

theorem degree (goal : Target M k R a J K h H c D e A B d) :
    ∃ C : ℕ, IsolatedBound (fun n =>
      C*n^(max (max (max d (c+57+e)) (56+a)) (A+12*H+4*h+106))) :=
  JointDoseNetTarget.degree (reduce goal).choose_spec

theorem statement (goal : Target M k R a J K h H c D e A B d) :
    ∃ C d : ℕ, ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (p : Fin n → Space),
      Function.Injective p → (∀ j, q j ≠ 0) →
      (∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x) →
      (equilibria q p).encard ≤ (C*n^d : ℕ) :=
  Challenge.polynomial_iff.mpr (JointDoseNetTarget.polynomial (reduce goal).choose_spec)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchFork
