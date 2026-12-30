import Max.Hypotheses.PolyMax.Annulus.Sample.Select
import Max.Hypotheses.PolyMax.Annulus.Sample.Rate
import Max.Hypotheses.PolyMax.Annulus.Fractional

/-! # Subexponential Maxwell counts with a bounded number of protected sites -/

namespace Max.Hypotheses.PolyMax.Annulus.Sample

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Fractional

/-- The error tolerance and minimum sample size depend only on the
polynomial scale exponent and the requested exponential rate. -/
theorem accurate (A : ℕ) {ε : ℝ} (pe : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {p : Fin n → Space}
      {q : Fin n → ℝ} {u : Fin m ↪ Fin n} {M : ℝ}, Function.Injective p → 0 < m →
      Controlled p q u M → Geometry p M → M ≤ (n:ℝ)^A →
      (m:ℝ)⁻¹ ≤ δ → Tracks p u δ →
      (isolatedLocus p q).encard ≤ (⌊Real.exp (ε*n)⌋₊ : ℕ) := by
  obtain ⟨ρ,pr,test⟩ := Sample.threshold pe (by norm_num : (0:ℝ) < 1/6)
  let δ := ρ / (2*A+1:ℝ)
  have pd : 0 < δ := by unfold δ; positivity
  have cost : (δ + δ) * (A:ℝ) ≤ ρ := by
    have eq : δ * (2*A+1:ℝ) = ρ := div_mul_cancel₀ _ (by positivity)
    linarith only [eq,pd]
  refine ⟨δ,pd,?_⟩
  filter_upwards [test,small_power A pr,eventually_ge_atTop 1]
    with n check big hn m p q u M inj hm ctrl g scale sz freq
  have le := Real.log_le_log ctrl.positive scale
  refine check inj hm ctrl g pd.le freq ((mul_le_mul_of_nonneg_left le (by positivity)).trans big) ?_
  rw [Real.log_pow] at le
  have lg := Real.log_nonneg (by linarith [ctrl.two] : 1 ≤ M)
  have pn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  calc
    _ ≤ (δ + δ) * ((A:ℝ)*Real.log n) := by gcongr
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right cost pn

/-- Choose the protected sites from the positions alone. All other
strengths may be arbitrarily weak or zero, independently of one another. -/
theorem protect (A : ℕ) {ε : ℝ} (pe : 0 < ε) :
    ∃ B : ℕ, ∀ᶠ n : ℕ in atTop, ∀ p : Fin n → Space,
      ∃ m, 0 < m ∧ m ≤ B ∧ ∃ u : Fin m ↪ Fin n,
        ∀ {q : Fin n → ℝ} {M : ℝ}, Function.Injective p →
        Controlled p q u M → Geometry p M → M ≤ (n:ℝ)^A →
        (isolatedLocus p q).encard ≤ (⌊Real.exp (ε*n)⌋₊ : ℕ) := by
  obtain ⟨δ,pd,test⟩ := accurate A pe
  obtain ⟨C,pc,sample⟩ := select
  have tend : Tendsto (fun m : ℕ => (m:ℝ)^((1:ℝ)/3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨m,pm,sz,err⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop δ⁻¹)).and
      (tend.eventually (eventually_ge_atTop (C/δ))))).exists
  refine ⟨2*m,?_⟩
  filter_upwards [test,eventually_ge_atTop m] with n use mn p
  obtain ⟨l,ml,small,u,freq⟩ := sample p pm mn
  have hl := pm.trans_le ml
  refine ⟨l,hl,small.le,u,fun {_ _} inj ctrl g scale =>
    use inj hl ctrl g scale ?_ (freq.mono ?_)⟩
  · exact (inv_le_comm₀ (by positivity) pd).mpr
      (sz.trans (Nat.cast_le.mpr ml))
  · exact (div_le_iff₀ (by positivity)).mpr
      ((div_le_iff₀ pd).mp err |>.trans_eq (mul_comm ..))

end
end Max.Hypotheses.PolyMax.Annulus.Sample
