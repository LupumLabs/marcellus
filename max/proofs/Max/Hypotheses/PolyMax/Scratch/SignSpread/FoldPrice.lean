import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldComplete
import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventRestriction

/-! # Least derivative cost and the consequences of narrowness

For a simple physical event the set of passing bit depths is a
nonempty upper interval. A narrow endpoint at B bits forces a
lower bound on its first passing bit. Consequently there is a unit
direction in which all four derivatives are small at once.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldPrice

open EventModel EventZeros EventBarrier FoldControl FoldGain FoldInjective

set_option autoImplicit false
noncomputable section


variable {n K L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {i : Fin n} {x : Space}

def cost (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) :=
  sInf {K | Gain p q i x K}

theorem mono (live : q i ≠ 0) (off : ∀ j, x ≠ p j) (h : Gain p q i x K) (le : K ≤ L) :
    Gain p q i x L := by
  intro v
  have m : 0 < massAt p q i x := EventModel.positive p q i x off live
  have t : tol L ≤ tol K := by
    unfold tol
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) le)
  rcases h v with ⟨a,hit⟩|hit
  · refine Or.inl ⟨a,le_trans ?_ hit⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right t (norm_nonneg _))
      (by unfold first; positivity)
  refine Or.inr (le_trans ?_ hit)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right t (norm_nonneg _))
    (by unfold third; positivity)

theorem paid (live : q i ≠ 0) (z : Vanishing p q i x) (good : Regular p q i x) :
    cost p q i x ≤ K ↔ Gain p q i x K := by
  have ne : {k | Gain p q i x k}.Nonempty := FoldComplete.finite live z good
  exact ⟨mono live z.1 (Nat.sInf_mem ne),fun h => Nat.sInf_le h⟩

theorem narrow :
    ∃ B : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {i : Fin n} {x : Space} {L : ℕ}, q i ≠ 0 → Vanishing p q i x →
      Regular p q i x → EventRestriction.Narrow p q i L x → L < 2*cost p q i x+B := by
  obtain ⟨B,r⟩ := FoldPrecision.resolved
  refine ⟨B,?_⟩
  intro n _ p q i x L live z good thin
  by_contra! le
  obtain ⟨d,ball,out⟩ := r live z ((paid live z good).mp le_rfl) le
  obtain ⟨y,eq,small⟩ := thin.2 d ball
  exact out y eq small

def Weak (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) (K : ℕ) :=
  ∃ u : Space, ‖u‖ = 1 ∧
    (∀ a, |fderiv ℝ (value p q i x a) 0 u| < tol K * first p q i x) ∧
    |fderiv ℝ (volume p q i x) 0 u| < tol K * third p q i x

theorem weak_iff (live : q i ≠ 0) (z : Vanishing p q i x) (good : Regular p q i x) :
    K < cost p q i x ↔ Weak p q i x K := by
  rw [← not_le,paid live z good]
  refine ⟨FoldGain.weak,?_⟩
  rintro ⟨v,hv,rows,det⟩ lower
  rcases lower v with ⟨a,le⟩|le
  · exact (rows a).not_ge (by simpa only [hv,mul_one] using le)
  exact det.not_ge (by simpa only [hv,mul_one] using le)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldPrice
