import Max.Hypotheses.PolyMax.Annulus.Fractional.Count
import Max.Hypotheses.PolyMax.Annulus.Rate

/-! # A tunable rate for the two-scale count -/

namespace Max.Hypotheses.PolyMax.Annulus.Fractional

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {n m : ℕ}

private theorem absorb {k K : ℕ} {M L a T : ℝ}
    (hm : 0 < m) (hM : 2 ≤ M) (hk : k^3 ≤ K*m^2)
    (small : a ≤ 1) (wide : 1 ≤ T) :
    budget n m k M L a T ≤ 2^(n-m) * (128*(n:ℝ)^3) * Real.exp
      (4 + 2000*(K+1:ℝ)*T*(m:ℝ)^((2:ℝ)/3)*Real.log M +
        7200*a*Real.log L + m*Real.exp (-a*Real.log T)) := by
  have half : (1:ℝ)/2 ≤ Real.log M := by
    have inv := one_div_le_one_div_of_le (by norm_num) hM
    linarith [Real.one_sub_inv_le_log_of_pos (show 0 < M by linarith),one_div M]
  have lg : 0 ≤ Real.log M := by linarith
  have tp : 0 ≤ T := by linarith
  have power : 1 ≤ (m:ℝ)^((2:ℝ)/3) :=
    Real.one_le_rpow (by exact_mod_cast hm) (by norm_num)
  let x := (K+1:ℝ) * (m:ℝ)^((2:ℝ)/3)
  have big : 1 ≤ x := one_le_mul_of_one_le_of_one_le (by simp) power
  have le : (k:ℝ) ≤ x := cube_bound hk
  have a1 : a ≤ T := small.trans wide
  have u : a * k * Real.log M ≤ T*x*Real.log M := by gcongr
  have v : T * k * Real.log M ≤ T*x*Real.log M := by gcongr
  have w : T * (1/2) ≤ T*x*Real.log M :=
    mul_le_mul (le_mul_of_one_le_right tp big) half (by norm_num) (by unfold x; positivity)
  unfold budget
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  unfold x at u v w
  linarith only [u,v,w,show 0 ≤ T by linarith]

/-- The strength scale L costs a factor L^(7200a) with *no* factor
of the crossing count in its exponent. -/
theorem selected :
    ∃ C : ℝ, 0 < C ∧ ∀ {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
      {u : Fin m ↪ Fin n} {M L : ℝ}, 0 < m → Function.Injective p →
      Controlled p q u L → Geometry (p ∘ u) M → ∀ {a T : ℝ}, 0 < a → a ≤ 1 → 1 ≤ T →
      ((isolatedLocus p q).ncard : ℝ) ≤ 2^(n-m) * (128*(n:ℝ)^3) * Real.exp
        (4 + C*T*(m:ℝ)^((2:ℝ)/3)*Real.log M +
          7200*a*Real.log L + m*Real.exp (-a*Real.log T)) := by
  obtain ⟨K,hK⟩ := count
  refine ⟨2000*(K+1:ℝ),by positivity,?_⟩
  intro n m p q u M L hm hp h g a T ha small wide
  obtain ⟨k,le,cmp⟩ := hK hm hp h g
  exact (cmp a T ha (by linarith)).trans (absorb hm g.two le small wide)

end
end Max.Hypotheses.PolyMax.Annulus.Fractional
