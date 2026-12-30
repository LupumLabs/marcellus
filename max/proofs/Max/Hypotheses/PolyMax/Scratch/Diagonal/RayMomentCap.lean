import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentField
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedEmbed
import Max.Hypotheses.PolyMax.Resolution.BranchCuspTensor

/-! # Signed changes in the first three physical derivatives

One universal constant works for every finite plan. In particular
the second field derivative changes by at most this constant times
the total transported moment divided by the fifth power of a common
clearance, even when the number of extra labels varies.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentCap

open Electrostatics RaySignedPlan RayMomentField RaySignedEmbed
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

theorem cap (h : Cap C) (ext : Extends f p q P Q) (rp : 0 < r)
    (gap : ∀ j, r ≤ dist x (P j)) (a : Plan m l) :
    ‖J P (add Q a) x - J p q x‖ ≤ 24 * moment P a / r^4 ∧
    ‖H P (add Q a) x - H p q x‖ ≤ C * moment P a / r^5 := by
  refine ⟨(RaySignedEmbed.cap ext rp gap a).2,?_⟩
  have eq : H p q = H P Q := by rw [H,H,J,J,same ext]
  rw [eq,mul_div_assoc]
  exact (h.second Q a (fun i => dist_pos.mp (rp.trans_le (gap i)))).trans
    (mul_le_mul_of_nonneg_left (absolute rp gap a 4) (zero_le_one.trans h.one))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentCap
