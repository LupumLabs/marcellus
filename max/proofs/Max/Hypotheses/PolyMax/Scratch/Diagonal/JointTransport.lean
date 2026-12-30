import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRays

/-! # The price of discarding all signed transport successes

A plan may have as many edges as desired, including repeated labels.
Its assignments are fixed across space. A single set of discarded
positions covers all plans in the list and all tested layouts.
At any other reached position all those tests fail simultaneously.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTransport

open Electrostatics Level RayAtlas RayReached RaySignedPlan RaySignedList RaySignedOrders
open JointShelter RayCopyArea Set MeasureTheory

set_option autoImplicit false
noncomputable section

open scoped ENNReal
open Challenge.Path (P)

variable {n h l : ℕ} [NeZero n] {S : Set Space}

variable {ι : Type} [Fintype ι] {x : Space} {p : Fin n → Space} {q : Fin n → ℝ}

def fee (n c : ℕ) := RayFoldBuy.base n + c * RayDipoleMenu.price n

theorem price (n : ℕ) (ι : Type) [Fintype ι] :
    RayGaugeArea.price n (Fintype.card (Index n ι)) = fee n (Fintype.card ι) := by
  have a := RaySignedList.identity n 0 0 ι
  rw [RaySignedArea.cost,RayFoldLoss.cost,RayClusterLoss.price] at a
  rw [fee,RayFoldBuy.base]
  omega

def discard (p : Fin n → Space) (q : Fin n → ℝ)
    (π : ι → Plan n l) (h : ℕ) :=
  {x | RayFoldHard.weight h ≤ RaySignedFee.weight p q (menu p q π) x}

theorem measurable (p : Fin n → Space) (q : Fin n → ℝ)
    (π : ι → Plan n l) (h : ℕ) : MeasurableSet (discard p q π h) :=
  measurableSet_le measurable_const (RaySignedFee.measurable ..)

theorem estimate (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (net : (∑ i, q i) ≠ 0) (sub : S ⊆ Domain p q) (B : Atlas S)
    (π : ι → Plan n l) (h : ℕ) :
    RaySpatial.mass p q B (discard p q π h) ≤
      (↑((2^h)^2 * fee n (Fintype.card ι) : ℕ) : ℝ≥0∞) := by
  have le := mul_meas_ge_le_lintegral (μ := RaySpatial.mass p q B)
    (RaySignedFee.measurable p q (menu p q π)) (RayFoldHard.weight h)
  rw [← price n ι,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  apply (ENNReal.inv_mul_le_iff (by positivity) (by finiteness)).mp
  exact le.trans (RaySignedFee.estimate hp hq net sub B (positive _ _ π))

variable {π : ι → Plan n l}

theorem hard (legal : x ∈ Domain p q) {b : ℕ} {D : ℝ}
    (out : x ∉ RayFoldLoss.paid p q h b D) (miss : x ∉ discard p q π h) :
    RayFoldHard.Hard p q h b D x := by
  apply RayFoldHard.hard legal
  rintro (paid|buy)
  · exact out paid
  exact miss (le_trans buy ((RaySignedMenu.better legal).trans (dominates p q π x)))

theorem fails (legal : x ∈ Domain p q) (miss : x ∉ discard p q π h)
    (a : ι) (i : Fin n) (s : Finset (Fin n)) (lay : RaySplit.Layout p x (p i) s) :
    ¬ Budget p (remain q (π a)) (π a) x (p i) s (2^h * ‖field p q x‖) := by
  obtain ⟨j,hj⟩ := RayLengths.layout (legal.1.1 i) lay.least
  rw [RayFoldHard.unique lay hj]
  intro ok
  have one := one_le_pow₀ (n := h) (show (1:ℝ) ≤ 2 by norm_num)
  have hit := RaySignedList.paid legal π a hj one ok
  rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat] at hit
  exact miss hit

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTransport
