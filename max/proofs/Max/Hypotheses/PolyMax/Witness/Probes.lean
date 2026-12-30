import Max.Hypotheses.PolyMax.Witness.Test
import Mathlib.Analysis.Convex.Combination

/-! # Convex enclosure of a sup norm ball by coordinate probes -/

namespace Max.Hypotheses.PolyMax.Witness

open Finset Metric

set_option autoImplicit false

variable {σ : Type*} [Fintype σ] [Nonempty σ] [DecidableEq σ]

/-- The sup norm ball of radius r lies in the convex hull of the 2D
signed axis probes at distance Dr from its center. -/
theorem mem_of_probes {S : Set (σ → ℝ)} (conv : Convex ℝ S)
    {x y : σ → ℝ} {r : ℝ} (hr : 0 < r) (samples : ∀ b, probe x r b ∈ S)
    (hy : y ∈ closedBall x r) : y ∈ S := by
  let n : ℝ := Fintype.card σ
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let z (i : σ) := x + Pi.single i (n * (y i - x i))
  have line (i : σ) : z i ∈ S := by
    have d : |y i - x i| ≤ r := by
      rw [mem_closedBall, dist_eq_norm] at hy
      exact (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm (y - x) i).trans hy)
    obtain ⟨lo,hi⟩ := abs_le.mp d
    let a := (r + (y i - x i)) / (2*r)
    let b := (r - (y i - x i)) / (2*r)
    have pos : 0 < 2*r := by positivity
    have ha : 0 ≤ a := div_nonneg (by linarith) pos.le
    have hb : 0 ≤ b := div_nonneg (by linarith) pos.le
    have sum : a + b = 1 := by unfold a b; field_simp; ring
    have eq : a • probe x r (i,true) + b • probe x r (i,false) = z i := by
      funext j
      by_cases e : j = i
      · subst j
        simp only [probe, z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Bool.false_eq_true, ↓reduceIte]
        change a * (x i + n*r) + b * (x i + -(n*r)) = _
        unfold a b
        field_simp
        ring
      simp only [probe, z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne e,
        add_zero, ← add_mul, sum, one_mul]
    exact eq ▸ conv (samples (i,true)) (samples (i,false)) ha hb sum
  have one : ∑ _i : σ, n⁻¹ = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn.ne'
  have s := conv.sum_mem (w := fun _ : σ => n⁻¹) (t := univ)
    (fun _ _ => (inv_pos.mpr hn).le) one (fun i _ => line i)
  have eq : ∑ i, n⁻¹ • z i = y := by
    rw [← smul_sum]
    funext i
    simp only [Pi.smul_apply, Finset.sum_apply, z, Pi.add_apply, sum_add_distrib, sum_const, card_univ,
      Pi.single_apply, sum_ite_eq, mem_univ, ↓reduceIte, smul_eq_mul, nsmul_eq_mul]
    change n⁻¹ * (n * x i + n * (y i - x i)) = _
    field_simp
    ring
  exact eq ▸ s

end Max.Hypotheses.PolyMax.Witness
