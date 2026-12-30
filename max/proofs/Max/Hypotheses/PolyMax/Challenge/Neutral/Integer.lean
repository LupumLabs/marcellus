import Max.Hypotheses.PolyMax.Challenge.Fixed.Variation
import Max.Hypotheses.PolyMax.Challenge.Neutral.Maximum
import Max.Hypotheses.PolyMax.Challenge.Neutral.Sums

/-! # A neutral integer maximizer with no accidental short relations -/

namespace Max.Hypotheses.PolyMax.Challenge.Neutral

open Electrostatics Filter Topology Set Fixed Realization

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {q : Fin n → ℝ}

/-- Keep the signs as well as the exact mass constraint. -/
theorem integer_model (hn : 0 < n) (hq : ∀ i, q i ≠ 0) (net : ∑ i, q i = 0)
    (h : ℕ) :
    ∃ u : Fin n → ℤ, (∀ i, 0 < (u i : ℝ) * q i) ∧ (∑ i, u i) = 0 ∧
      Independent h (fun i => (u i : ℝ)) ∧ record q ≤ record (fun i => (u i : ℝ)) := by
  obtain ⟨r,⟨zero,d,v,rat⟩,sign,le⟩ :=
    ((frequently_rational hn net h).and_eventually (record_near hn hq)).exists
  obtain ⟨s,u,hs,eq⟩ := clear_denominators v
  have pos : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have same : (fun i => (u i : ℝ)) = (s:ℝ) • r := by rw [← rat]; exact funext eq
  have live (i) : r i ≠ 0 := left_ne_zero_of_mul (sign i).ne'
  have mass : ∑ i, (u i : ℝ) = 0 := by
    rw [show ∑ i, (u i : ℝ) = ∑ i, ((s:ℝ) • r) i from congrArg (∑ i, · i) same]
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,zero,mul_zero]
  refine ⟨u,fun i => ?_,by exact_mod_cast mass,same.symm ▸ d.smul pos.ne',?_⟩
  · rw [congrFun same,Pi.smul_apply,smul_eq_mul,mul_assoc]
    exact mul_pos pos (sign i)
  rw [same,record_smul hn live pos.ne']
  exact le

theorem integer_maximum (hn : 2 ≤ n) (h : ℕ) :
    ∃ u : Fin n → ℤ, (∀ i, u i ≠ 0) ∧ (∑ i, u i) = 0 ∧
      Independent h (fun i => (u i : ℝ)) ∧ record (fun i => (u i : ℝ)) = maximum n := by
  obtain ⟨q,hq,net,eq⟩ := maximizing hn
  obtain ⟨u,sign,zero,d,le⟩ := integer_model (by omega) hq net h
  have live (i) : (u i : ℝ) ≠ 0 := left_ne_zero_of_mul (sign i).ne'
  refine ⟨u,fun i => Int.cast_ne_zero.mp (live i),zero,d,?_⟩
  exact le_antisymm (le_maximum live (by exact_mod_cast zero)) (eq ▸ le)

end
end Max.Hypotheses.PolyMax.Challenge.Neutral
