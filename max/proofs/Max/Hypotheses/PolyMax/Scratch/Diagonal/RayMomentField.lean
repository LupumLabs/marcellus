import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentRate
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedPair

/-! # Simultaneous transport bounds at any homogeneous order

Each transfer pays its magnitude times its endpoint separation.
A radial kernel of order d charges the nearer endpoint distance
to the power d+1. Thus a single price controls any number of edges,
with no loss for shared labels or vanishing charges.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentField

open Resolution.BranchCuspKernel RaySignedPlan RaySignedPair Finset
set_option autoImplicit false
noncomputable section

variable {n l d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {T : Plan n l}
  {x : Space} {r : ℝ}

def edges (p : Fin n → Space) (T : Plan n l) (x : Space) (d : ℕ) :=
  ∑ j, |T.strength j| * dist (p (T.left j)) (p (T.right j)) /
    radius x (p (T.left j)) (p (T.right j)) ^ (d+1)

theorem radius_nn (x a b : Space) : 0 ≤ radius x a b := le_min dist_nonneg dist_nonneg

theorem nonneg (p : Fin n → Space) (T : Plan n l) (x : Space) (d : ℕ) :
    0 ≤ edges p T x d := by
  apply sum_nonneg
  intro j _
  have := radius_nn x (p (T.left j)) (p (T.right j))
  positivity

theorem absolute (rp : 0 < r) (gap : ∀ i, r ≤ dist x (p i)) (T : Plan n l) (d : ℕ) :
    edges p T x d ≤ moment p T / r^(d+1) := by
  rw [moment,sum_div]
  exact sum_le_sum fun _ _ => div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ rp.le (le_min (gap _) (gap _)) _)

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
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentField
