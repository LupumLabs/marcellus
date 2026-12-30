import Max.Hypotheses.PolyMax.Diagonal.RayMomentRate
import Max.Hypotheses.PolyMax.Diagonal.RayMomentField
import Max.Hypotheses.PolyMax.Resolution.BranchCuspTensor

/-! # Simultaneous transport bounds at any homogeneous order

Each transfer pays its magnitude times its endpoint separation.
A radial kernel of order d charges the nearer endpoint distance
to the power d+1. Thus a single price controls any number of edges,
with no loss for shared labels or vanishing charges.
-/

namespace Max.Hypotheses.PolyMax.Diagonal.RayMomentField

open Resolution.BranchCuspKernel RaySignedPlan RaySignedPair Finset
set_option autoImplicit false
noncomputable section

variable {n l d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {T : Plan n l}
  {x : Space} {r : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K F G : Space → E}

theorem identity (orig : Sources p q K F) (added : Sources p (add q T) K G)
    (off : ∀ i, x ≠ p i) :
    G x - F x =
      ∑ j, T.strength j • (K (x-p (T.left j)) - K (x-p (T.right j))) := by
  rw [orig x off,added x off]
  simp only [add,add_smul,sum_smul,sum_add_distrib,add_sub_cancel_left]
  rw [sum_comm]
  simp [sub_smul,ite_smul,sum_sub_distrib,smul_sub]

theorem rate [CompleteSpace E] (rad : Radial K d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n l : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {T : Plan n l}
      {F G : Space → E} {x : Space}, Sources p q K F → Sources p (add q T) K G →
      (∀ i, x ≠ p i) → ‖G x-F x‖ ≤ C * edges p T x d := by
  obtain ⟨C,cp,ok⟩ := RayMomentRate.pair rad
  refine ⟨C,cp,?_⟩
  intro n l p q T F G x f g off
  rw [identity f g off,edges,mul_sum]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro j _
  let a := p (T.left j)
  let b := p (T.right j)
  have rp : 0 < radius x a b := lt_min (dist_pos.mpr (off _)) (dist_pos.mpr (off _))
  have h := ok _ rp (x-a) (x-b) (by rw [← dist_eq_norm]; exact min_le_left ..)
    (by rw [← dist_eq_norm]; exact min_le_right ..)
  rw [show x-a-(x-b) = b-a by abel,← dist_eq_norm b a,dist_comm b a] at h
  rw [norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq ?_
  dsimp [a,b]
  ring

end
end Max.Hypotheses.PolyMax.Diagonal.RayMomentField
/-! # Signed changes in the first three physical derivatives

One universal constant works for every finite plan. In particular
the second field derivative changes by at most this constant times
the total transported moment divided by the fifth power of a common
clearance, even when the number of extra labels varies.
-/

namespace Max.Hypotheses.PolyMax.Diagonal.RayMomentCap

open Electrostatics RaySignedPlan RayMomentField
open Resolution.BranchCuspKernel Resolution.BranchCuspImplicit
set_option autoImplicit false
noncomputable section
open scoped Resolution.BranchCuspTensor

variable {n l m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {C r : ℝ} {f : Fin n → Fin m} {P : Fin m → Space} {Q : Fin m → ℝ}

structure Cap (C : ℝ) : Prop where
  one : 1 ≤ C
  first : ∀ {n l : ℕ} {p : Fin n → Space} {x : Space} (q : Fin n → ℝ)
    (a : Plan n l), (∀ i, x ≠ p i) → ‖J p (add q a) x - J p q x‖ ≤ C * edges p a x 3
  second : ∀ {n l : ℕ} {p : Fin n → Space} {x : Space} (q : Fin n → ℝ)
    (a : Plan n l), (∀ i, x ≠ p i) → ‖H p (add q a) x - H p q x‖ ≤ C * edges p a x 4
  third : ∀ {n l : ℕ} {p : Fin n → Space} {x : Space} (q : Fin n → ℝ)
    (a : Plan n l), (∀ i, x ≠ p i) → ‖T p (add q a) x - T p q x‖ ≤ C * edges p a x 5

set_option maxHeartbeats 500000 in
theorem uniform : ∃ C : ℝ, Cap C := by
  have d := radial_deriv radial
  have h := radial_deriv d
  obtain ⟨A,ap,ca⟩ := rate d
  obtain ⟨B,_,cb⟩ := rate h
  obtain ⟨D,_,cd⟩ := rate (radial_deriv h)
  refine ⟨max A (max B D),le_max_of_le_left ap,?_,?_,?_⟩
  · intro n l p x q a off
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..)
      (RayMomentField.nonneg p a x 3))
    exact ca (sources_deriv radial (sources p q)) (sources_deriv radial (sources p (add q a))) off
  · intro n l p x q a off
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left ..))
      (RayMomentField.nonneg p a x 4))
    exact cb (sources_deriv d (sources_deriv radial (sources p q)))
      (sources_deriv d (sources_deriv radial (sources p (add q a)))) off
  intro n l p x q a off
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right ..))
    (RayMomentField.nonneg p a x 5))
  exact cd (sources_deriv h (sources_deriv d (sources_deriv radial (sources p q))))
    (sources_deriv h (sources_deriv d (sources_deriv radial (sources p (add q a))))) off

end
end Max.Hypotheses.PolyMax.Diagonal.RayMomentCap
