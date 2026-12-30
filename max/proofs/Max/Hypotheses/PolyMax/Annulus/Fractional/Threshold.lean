import Max.Hypotheses.PolyMax.Annulus.Fractional.Rate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Subexponential growth with log spread on the n log n scale -/

namespace Max.Hypotheses.PolyMax.Annulus.Fractional

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {δ ε η s C M S : ℝ}

private theorem overhead (pos : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 128 * (n:ℝ)^3 * Real.exp 4 ≤ Real.exp (δ*n) := by
  let A := 128 * Real.exp 4
  have pa : 0 < A := by unfold A; positivity
  have asym := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 3
    (Real.one_lt_exp_iff.mpr pos)
  filter_upwards [asym.bound (inv_pos.mpr pa)] with n h
  rw [show 128 * (n:ℝ)^3 * Real.exp 4 = A * (n:ℝ)^3 by unfold A; ring,
    mul_comm δ,Real.exp_nat_mul,← le_inv_mul_iff₀ pa]
  simpa only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^3),
    abs_of_nonneg (by positivity : 0 ≤ (Real.exp δ)^n)] using h

private theorem combine (pc : 0 < C) (pn : 0 < Real.log n) (mn : m ≤ n) (ps : 0 < s)
    (hM : 1 ≤ M) (pd : 0 < δ) (sing : Real.exp (-(s*η)) ≤ ε/2)
    (cost : (2+C+7200*s)*δ = ε/2)
    (lost : ((n-m:ℕ):ℝ) ≤ δ*n) (geo : (n:ℝ)^η * Real.log M ≤ δ*(n:ℝ)^((1:ℝ)/3))
    (charge : S ≤ δ*n*Real.log n) (tiny : 128*(n:ℝ)^3 * Real.exp 4 ≤ Real.exp (δ*n)) :
    2^(n-m) * (128*(n:ℝ)^3) * Real.exp
      (4 + C*(n:ℝ)^η*(m:ℝ)^((2:ℝ)/3)*Real.log M +
        7200*(s/Real.log n)*S + m*Real.exp (-(s/Real.log n)*Real.log ((n:ℝ)^η))) ≤
      Real.exp (ε*n) := by
  have np : 0 < (n:ℝ) := zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg n)).mp pn)
  have log : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have signs : (2:ℝ)^(n-m) ≤ Real.exp (δ*n) := by
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) log).trans lost
  have spatial : C*(n:ℝ)^η*(m:ℝ)^((2:ℝ)/3)*Real.log M ≤ C*δ*n := by
    calc
      _ = C*(m:ℝ)^((2:ℝ)/3) * ((n:ℝ)^η * Real.log M) := by ring
      _ ≤ C*(n:ℝ)^((2:ℝ)/3) * (δ*(n:ℝ)^((1:ℝ)/3)) := by
        have lg := Real.log_nonneg hM
        gcongr
      _ = C*δ*((n:ℝ)^((2:ℝ)/3) * (n:ℝ)^((1:ℝ)/3)) := by ring
      _ = _ := by rw [← Real.rpow_add np]; norm_num
  have vertical : 7200*(s/Real.log n)*S ≤ 7200*s*δ*n := by
    refine (mul_le_mul_of_nonneg_left charge (by positivity : 0 ≤ 7200*(s/Real.log n))).trans_eq ?_
    field_simp
  have edge : (m:ℝ)*Real.exp (-(s/Real.log n)*Real.log ((n:ℝ)^η)) ≤ (ε/2)*n := by
    rw [Real.log_rpow np,show -(s/Real.log n)*(η*Real.log n) = -(s*η) by field_simp,mul_comm]
    exact mul_le_mul sing (Nat.cast_le.mpr mn) (by positivity) ((Real.exp_pos _).le.trans sing)
  rw [Real.exp_add,Real.exp_add,Real.exp_add,
    ← mul_assoc,← mul_assoc,← mul_assoc,mul_assoc ((2:ℝ)^(n-m)) (128 * _) (Real.exp 4)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul signs tiny (by positivity) (by positivity))
      (Real.exp_pos _).le) (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  simp only [← Real.exp_add,Real.exp_le_exp]
  linarith only [spatial,vertical,edge,congrArg (fun y : ℝ => y*n) cost]

/-- The power is s/log n for a fixed s. The cutoff n^η makes the
residual sign cost arbitrarily small while geometry is still cheap. -/
theorem tune (pc : 0 < C) (pe : 0 < ε) (ph : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∃ a T : ℝ, 0 < a ∧ a ≤ 1 ∧ 1 ≤ T ∧
      ∀ {m : ℕ} {M S : ℝ}, m ≤ n → 1 ≤ M →
      ((n-m:ℕ):ℝ) ≤ δ*n → (n:ℝ)^η * Real.log M ≤ δ*(n:ℝ)^((1:ℝ)/3) →
      S ≤ δ*n*Real.log n →
      2^(n-m) * (128*(n:ℝ)^3) * Real.exp
        (4 + C*T*(m:ℝ)^((2:ℝ)/3)*Real.log M + 7200*a*S + m*Real.exp (-a*Real.log T)) ≤
        Real.exp (ε*n) := by
  obtain ⟨r,pr,sign⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually
      (gt_mem_nhds (show 0 < ε/2 by positivity)))).exists
  let s := r/η
  have ps : 0 < s := div_pos pr ph
  let δ := (ε/2)/(2+C+7200*s)
  have pd : 0 < δ := by unfold δ; positivity
  have cost : (2+C+7200*s)*δ = ε/2 := mul_div_cancel₀ _ (by positivity)
  have edge : Real.exp (-(s*η)) ≤ ε/2 := by unfold s; rw [div_mul_cancel₀ _ ph.ne']; exact sign.le
  refine ⟨δ,pd,?_⟩
  have large := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop s)
  filter_upwards [large,overhead pd,eventually_ge_atTop 1] with n big tiny one
  have pn : 0 < Real.log n := ps.trans_le big
  refine ⟨s/Real.log n,(n:ℝ)^η,div_pos ps pn,(div_le_one pn).mpr big,
    Real.one_le_rpow (by exact_mod_cast one : (1:ℝ) ≤ n) ph.le,?_⟩
  intro m M S mn hM lost geo charge
  exact combine pc pn mn ps hM pd edge cost lost geo charge tiny

/-- The omitted fraction, geometric scale, and log spread have separate budgets. -/
theorem threshold (pe : 0 < ε) (ph : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {p : Fin n → Space}
      {q : Fin n → ℝ} {u : Fin m ↪ Fin n} {M L : ℝ}, 0 < m → Function.Injective p →
      Controlled p q u L → Geometry (p ∘ u) M →
      ((n-m:ℕ):ℝ) ≤ δ*n → (n:ℝ)^η * Real.log M ≤ δ*(n:ℝ)^((1:ℝ)/3) →
      Real.log L ≤ δ*n*Real.log n →
      (isolatedLocus p q).encard ≤ (⌊Real.exp (ε*n)⌋₊ : ℕ) := by
  obtain ⟨C,pc,cmp⟩ := selected
  obtain ⟨δ,pd,rate⟩ := tune pc pe ph
  refine ⟨δ,pd,?_⟩
  filter_upwards [rate] with n hn m p q u M L hm hp h g lost geo charge
  obtain ⟨a,T,ha,small,wide,upper⟩ := hn
  have mn : m ≤ n := by simpa using Fintype.card_le_of_injective u u.injective
  have le := (cmp hm hp h g ha small wide).trans (upper mn (by linarith [g.two]) lost geo charge)
  exact Set.encard_le_coe_iff_finite_ncard_le.mpr
    ⟨(isolated_equilibria_finite p q).1,Nat.le_floor le⟩

end
end Max.Hypotheses.PolyMax.Annulus.Fractional
