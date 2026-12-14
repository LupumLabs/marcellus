import Navier.Stokes3Analytic.Observation.FinitePolynomialNormal
import Navier.Stokes3Analytic.Uniqueness

/-! A finite reference polynomial controls the positive-radius restarts of a mild solution.
The resulting solution has the unweighted regularity required for the terminal normal bound. -/

namespace Navier.Stokes3Analytic.Observation.FinitePolynomialExistence

open Set MeasureTheory Bilinear Mild Local Regularity Continuation Dissipation
open Reference FinitePath PhysicalTimePolynomial FinitePolynomialNormal
open scoped ENNReal

private noncomputable def referenceChain (nu T V D ε b : ℝ)
    (time : 0 < T) (velocity : 0 ≤ V) (gradient : 0 ≤ D) (defect : 0 ≤ ε)
    (barrier : gronwallBound 0 (Continuation.rate nu D V b) ε T ≤ b) : Chain nu 1 where
  step i := if i = 0 then ⟨0, T, V, D, ε, 0, b⟩ else ⟨T, 0, 0, 0, 0, b, 0⟩
  admitted i hi := by
    interval_cases i
    change 0 < T ∧ 0 ≤ V ∧ 0 ≤ D ∧ 0 ≤ ε ∧ 0 ≤ (0 : ℝ)
    exact ⟨time, velocity, gradient, defect, le_rfl⟩
  consecutive i hi := by
    interval_cases i
    simp
  barrier i hi := by
    interval_cases i
    simpa [Substep.bound] using barrier
  handoff i hi := by
    interval_cases i
    simpa [Substep.bound] using barrier

private theorem weighted_dissipation_le {ρ W : ℝ} {L : Lengths} {S : Finset Mode} {z : Coeff}
    (finite : OnCarrier S z) (nonneg : 0 ≤ W) (weights : ∀ l ∈ S, weight ρ L l ≤ W) :
    dissipation ρ L z ≤ ENNReal.ofReal W * dissipation 0 L z := by
  unfold dissipation
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun l => ?_
  by_cases hl : l ∈ S
  · rw [← ENNReal.ofReal_mul nonneg, Trace.weight_zero, one_mul, mul_assoc]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (weights l hl) (mul_nonneg (sq_nonneg _) (norm_nonneg _)))
  · simp [finite l hl]

/-- One finite carrier and its convolution carrier suffice for the restart bounds. A uniform
weight cap converts the same finite unweighted per-power sums used for the terminal scalar.
The one-cell reference barrier supplies every short local restart through time `T`. -/
theorem exists_through {nu ρ h T M G K0 Jd W b ε : ℝ} {n : ℕ} {L : Lengths} {S : Finset Mode}
    {c : Fin 4 → Coeff} {A D : Fin 4 → ℝ} {δ : ℕ → ℝ}
    (viscous : 0 < nu) (radius : 0 < ρ) (length : 0 < h) (steps : 0 < n) (horizon : T = n * h)
    (finite : ∀ j, OnCarrier S (c j)) (real : IsReal (c 0)) (mean : MeanZero (c 0))
    (solenoidal : ∀ j, Solenoidal L (c j))
    (mass : ∀ j, (∑ l ∈ S, ‖c j l‖) ≤ A j)
    (gradient : ∀ j, (∑ l ∈ S, ‖kappa L l‖ * ‖c j l‖) ≤ D j)
    (defects : ∀ j : Fin 7, (∑ l ∈ S ∪ Residual.sumCarrier S S,
      ‖Residual.residualCoefficients nu L 2 (c 0) c j l‖) ≤ δ j)
    (weight_nonneg : 0 ≤ W) (weights : ∀ l ∈ S ∪ Residual.sumCarrier S S, weight ρ L l ≤ W)
    (force : (∑ l ∈ S, weight ρ L l * ‖Residual.diagonal nu L (c 0) l‖) ≤ G)
    (kernel : J nu h ≤ Jd) (selfMap : K0 + h * G + Jd * M ^ 2 ≤ M) (contraction : 2 * M * Jd < 1)
    (residual : W * PolynomialBarrier.residual (Finset.range 7) δ T ≤ ε)
    (ceiling : W * horizonCap A T + b ≤ K0)
    (barrier : gronwallBound 0 (Continuation.rate nu (W * horizonCap D T) (W * horizonCap A T) b)
      ε T ≤ b) :
    ∃ u, Gluing.Solves nu ρ L M (c 0) (Residual.forcing nu L (c 0)) T u ∧
      PathIn 0 L T u ∧ InH 0 L (u T) ∧ (∫⁻ t in Ioc 0 T, dissipation 0 L (u t)) ≠ ∞ ∧
      ∀ w, PathIn 0 L T w → (∀ t ∈ Icc 0 T, Solenoidal L (w t)) →
        (∀ t ∈ Icc 0 T, w t = Local.mild nu L (c 0) (Residual.forcing nu L (c 0)) w t) →
        ∀ t ∈ Icc 0 T, w t = u t := by
  let V := W * horizonCap A T
  let D₀ := W * horizonCap D T
  let v := value c
  let d := defect nu L (c 0) c
  let g₀ := Residual.diagonal nu L (c 0)
  have time : 0 < T := horizon ▸ mul_pos (by exact_mod_cast steps) length
  have at_end : T ∈ Icc 0 T := ⟨time.le, le_rfl⟩
  have facts := supplies_reference (U := c 0) rfl finite nu L T solenoidal
  have v_finite (t : ℝ) : OnCarrier S (v t) := by
    rw [show v t = Residual.polynomial c t from value_eq c t]
    exact Residual.polynomial_onCarrier finite t
  have d_finite (t : ℝ) : OnCarrier (S ∪ Residual.sumCarrier S S) (d t) :=
    defect_onCarrier rfl finite nu L t
  have weighted_path : PathIn ρ L T v :=
    pathIn (fun t _ => v_finite t) (fun l _ => PathIn.continuousOn_coeff facts.path l)
  have mass_le (j : Fin 4) : normRho 0 L (c j) ≤ A j := by
    simpa only [normRho_eq_sum (finite j) 0 L, Trace.weight_zero, one_mul] using mass j
  have gradient_le (j : Fin 4) : H 0 L (c j) ≤ D j := by
    simpa only [H_eq_sum (finite j) 0 L, Trace.weight_zero, one_mul] using gradient j
  have unweighted_caps (t : ℝ) (ht : t ∈ Icc 0 T) :
      normRho 0 L (v t) ≤ horizonCap A T ∧ H 0 L (v t) ≤ horizonCap D T :=
    value_caps finite L mass_le gradient_le ht
  have norm_le {R : Finset Mode} {z : Coeff} (support : OnCarrier R z)
      (inside : R ⊆ S ∪ Residual.sumCarrier S S) : normRho ρ L z ≤ W * normRho 0 L z := by
    simp only [normRho_eq_sum support, Trace.weight_zero, one_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun l hl =>
      mul_le_mul_of_nonneg_right (weights l (inside hl)) (norm_nonneg _)
  have velocity (t : ℝ) (ht : t ∈ Icc 0 T) : normRho ρ L (v t) ≤ V :=
    (norm_le (v_finite t) Finset.subset_union_left).trans
      (mul_le_mul_of_nonneg_left (unweighted_caps t ht).1 weight_nonneg)
  have damping (t : ℝ) (ht : t ∈ Icc 0 T) : H ρ L (v t) ≤ D₀ := by
    have moment : H ρ L (v t) ≤ W * H 0 L (v t) := by
      simp only [H_eq_sum (v_finite t), Trace.weight_zero, one_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_right
        (weights l (Finset.mem_union_left _ hl)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    exact moment.trans (mul_le_mul_of_nonneg_left (unweighted_caps t ht).2 weight_nonneg)
  have defect_le (j : Fin 7) : normRho 0 L (Residual.residualCoefficients nu L 2 (c 0) c j) ≤ δ j :=
    (defect_coefficient_norm_eq_sum rfl finite nu L j).le.trans (defects j)
  have defect_nonneg (q : ℕ) (hq : q ∈ Finset.range 7) : 0 ≤ δ q :=
    (normRho_nonneg 0 L _).trans (defect_le ⟨q, Finset.mem_range.mp hq⟩)
  have defect_bound (t : ℝ) (ht : t ∈ Icc 0 T) : normRho ρ L (d t) ≤ ε := by
    have later : PolynomialBarrier.residual (Finset.range 7) δ t ≤
        PolynomialBarrier.residual (Finset.range 7) δ T :=
      Finset.sum_le_sum fun q hq =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 q) (defect_nonneg q hq)
    exact (norm_le (d_finite t) (fun _ hl => hl)).trans
      ((mul_le_mul_of_nonneg_left ((defect_norm_le rfl finite nu L δ defect_le ht.1).trans later)
        weight_nonneg).trans residual)
  have weighted_dissipation : (∫⁻ t in Ioc 0 T, dissipation ρ L (v t)) ≠ ∞ := by
    have bound : (∫⁻ t in Ioc 0 T, dissipation ρ L (v t)) ≤
        ∫⁻ t in Ioc 0 T, ENNReal.ofReal W * dissipation 0 L (v t) :=
      lintegral_mono fun t => weighted_dissipation_le (v_finite t) weight_nonneg
        (fun l hl => weights l (Finset.mem_union_left _ hl))
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at bound
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top facts.finiteDissipation) bound
  have force_finite := Residual.diagonal_onCarrier (finite 0) nu L
  have force_real : IsReal g₀ := Residual.diagonal_real real nu L
  have force_mean : MeanZero g₀ := by
    change Residual.diagonal nu L (c 0) 0 = 0
    simp [Residual.diagonal, show c 0 0 = 0 from mean]
  have force_solenoidal : Solenoidal L g₀ := by
    intro l
    simp only [g₀, Residual.diagonal, PiLp.smul_apply, smul_eq_mul,
      mul_left_comm _ ((nu * ‖kappa L l‖ ^ 2 : ℝ) : ℂ), ← Finset.mul_sum, solenoidal 0 l, mul_zero]
  have force_X : InX ρ L g₀ := inX force_finite ρ L
  have force_cap : normRho ρ L g₀ ≤ G := (normRho_eq_sum force_finite ρ L).trans_le force
  have source : ForcingPath ρ L T G (Residual.forcing nu L (c 0)) :=
    ForcingPath.const force_X force_real force_mean force_solenoidal force_cap
  have V₀ : 0 ≤ V := (normRho_nonneg ρ L _).trans (velocity T at_end)
  have D₀_nonneg : 0 ≤ D₀ := (tsum_nonneg (moment_term_nonneg ρ L (v T))).trans (damping T at_end)
  have ε₀ : 0 ≤ ε := (normRho_nonneg ρ L _).trans (defect_bound T at_end)
  have b₀ : 0 ≤ b :=
    (gronwallBound_nonneg (K := Continuation.rate nu D₀ V b) le_rfl ε₀ time.le).trans barrier
  have initial_cap : normRho ρ L (c 0) ≤ K0 := by
    have start := velocity 0 ⟨le_rfl, time.le⟩
    change normRho ρ L (value c 0) ≤ V at start
    rw [facts.atZero] at start
    exact start.trans ((le_add_of_nonneg_right b₀).trans ceiling)
  let chain := referenceChain nu T V D₀ ε b time V₀ D₀_nonneg ε₀ barrier
  have starts : chain.time 0 = 0 := rfl
  have finishes : chain.time 1 = T := rfl
  have cell {i : ℕ} (hi : i < 1) : i = 0 := by omega
  have on_horizon {i : ℕ} (hi : i < 1) :
      Icc (chain.time i) (chain.time i + (chain.step i).h) = Icc 0 T := by
    rw [cell hi]
    simp [chain, referenceChain, Chain.time]
  have reference {i : ℕ} (hi : i < 1) : (chain.step i).V = V ∧ (chain.step i).D = D₀ ∧
      (chain.step i).ε = ε ∧ (chain.step i).b = b := by
    rw [cell hi]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have value_bound (i : ℕ) (hi : i < 1) (t : ℝ) (ht : t ∈ Icc (chain.time i)
      (chain.time i + (chain.step i).h)) : normRho ρ L (v t) ≤ (chain.step i).V := by
    rw [(reference hi).1]
    exact velocity t (on_horizon hi ▸ ht)
  have restart := Gluing.restart_schema_of_chain (n := n) (δ := h) (M := M) (K0 := K0) (u0 := c 0)
    (g := Residual.forcing nu L (c 0)) chain viscous length horizon starts finishes
    (fun i hi t ht => weighted_path.inX (on_horizon hi ▸ ht)) value_bound
    (fun i hi => by rw [(reference hi).1, (reference hi).2.2.2]; exact ceiling)
    (by change normRho ρ L (c 0 - value c 0) ≤ 0; rw [facts.atZero]; simp [normRho])
    (fun k _ hk _ partial_solution => by
      have order : (k : ℝ) * h ≤ T := horizon ▸
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) length.le
      refine Error.dini_of_reference (d := fun _ => d) chain viscous radius.le starts source
        weighted_path facts.solenoidal ?_ ?_ ?_ value_bound ?_ ?_ ?_ ?_ order partial_solution
      · intro i hi l
        rw [on_horizon hi]
        exact facts.continuousDefect l
      · exact fun _ _ t _ => inX (d_finite t) ρ L
      · intro i hi l s hs t ht order
        exact facts.duhamel l s (on_horizon hi ▸ hs) t (on_horizon hi ▸ ht) order
      · exact fun _ _ t _ => inH (v_finite t) ρ L
      · intro i hi t ht
        rw [(reference hi).2.1]
        exact damping t (on_horizon hi ▸ ht)
      · intro i hi t ht
        rw [(reference hi).2.2.1]
        exact defect_bound t (on_horizon hi ▸ ht)
      · intro i hi
        rw [cell hi]
        simpa [chain, referenceChain, Chain.time] using weighted_dissipation)
  obtain ⟨u, solution, unique⟩ := Uniqueness.exists_through_wiener viscous radius.le length horizon
    (inX (finite 0) ρ L) real mean (solenoidal 0) initial_cap source kernel selfMap contraction restart
  have source_zero : ForcingPath 0 L T G (Residual.forcing nu L (c 0)) :=
    ForcingPath.const (Spectrum.inX_of_le radius.le force_X).1 force_real force_mean force_solenoidal
      ((Spectrum.inX_of_le radius.le force_X).2.trans force_cap)
  exact ⟨u, solution, Uniqueness.pathIn_zero radius.le solution.1,
    Physical.inH_zero radius (solution.1.inX at_end),
    Error.dissipation_finite viscous le_rfl source_zero (Uniqueness.solves_of_le radius.le solution),
    unique⟩

/-- Directed coefficient caps for the primary degree-two fixture in physical time. -/
noncomputable def degreeTwoDefectCap (q : ℕ) : ℝ :=
  if q = 0 then 152 / 2 ^ 32 else if q = 1 then 2824 / 2 ^ 32 else
    if q = 2 then 4704 / 1000 else if q = 3 then 548 / 1000 else if q = 4 then 494 / 1000 else 0

/-- Restart arithmetic with the directed degree-two residual caps. The finite
velocity, gradient, Fourier weight, and forcing bounds are supplied separately. -/
theorem degree_two_restart_checks {V D : ℝ} {δ : ℕ → ℝ}
    (velocity : 0 ≤ V ∧ V ≤ 818 / 1000) (gradient : D ≤ 3822 / 1000)
    (defects : ∀ q ∈ Finset.range 7, δ q ≤ degreeTwoDefectCap q) :
    J (1 / 20) (1 / 512) ≤ 1 / 5 ∧
    (1 : ℝ) + 1 / 512 * 3 + 1 / 5 * 2 ^ 2 ≤ 2 ∧ (2 : ℝ) * 2 * (1 / 5) < 1 ∧
    (21 / 20 : ℝ) * PolynomialBarrier.residual (Finset.range 7) δ (1 / 16) ≤ 1 / 50 ∧
    (21 / 20 : ℝ) * V + 1 / 100 ≤ 1 ∧
    gronwallBound 0 (Continuation.rate (1 / 20) (21 / 20 * D) (21 / 20 * V) (1 / 100))
        (1 / 50) (1 / 16) < 1 / 100 := by
  have kernel := (J_mono (nu := 1 / 20) (by norm_num) (show (1 / 512 : ℝ) ≤ 1 / 500 by norm_num)).trans
    (J_fixture ▸ J_fixture_lt_one_fifth.le)
  let t := (1 / 16 : ℝ)
  have residual_le : (21 / 20 : ℝ) * PolynomialBarrier.residual (Finset.range 7) δ t ≤ 1 / 50 := by
    refine (mul_le_mul_of_nonneg_left
      (show PolynomialBarrier.residual (Finset.range 7) δ t ≤
          PolynomialBarrier.residual (Finset.range 7) degreeTwoDefectCap t from
        Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (defects q hq) (by positivity))
      (by norm_num : (0 : ℝ) ≤ 21 / 20)).trans ?_
    norm_num [PolynomialBarrier.residual, degreeTwoDefectCap, t, Finset.sum_range_succ]
  refine ⟨kernel, by norm_num, by norm_num, residual_le, by linarith [velocity.2], ?_⟩
  have rate_le : Continuation.rate (1 / 20) (21 / 20 * D) (21 / 20 * V) (1 / 100) ≤ 9 := by
    have square : (21 / 20 * V + 1 / 100) ^ 2 ≤ ((21 / 20 : ℝ) * (818 / 1000) + 1 / 100) ^ 2 :=
      pow_le_pow_left₀ (by linarith [velocity.1]) (by linarith [velocity.2]) _
    calc
      _ ≤ Continuation.rate (1 / 20) (21 / 20 * (3822 / 1000)) (21 / 20 * (818 / 1000)) (1 / 100) :=
        add_le_add (mul_le_mul_of_nonneg_left gradient (by norm_num))
          (div_le_div_of_nonneg_right square (by norm_num))
      _ ≤ 9 := by norm_num [Continuation.rate]
  have exponential : Real.exp (9 * t) ≤ 17 / 8 :=
    (exp_le_taylorUpper (n := 1) (by norm_num [t]) (by norm_num [t]) Nat.one_pos).trans
      (by norm_num [taylorUpper, Finset.sum_range_succ, t])
  exact ((gronwallBound_mono_rate (ε := 1 / 50) (x := t) le_rfl (by norm_num)
    (by norm_num [t]) rate_le).trans
    (gronwallBound_le_sum (J := 1 / 8) le_rfl (by norm_num) (by norm_num) exponential
      (fun _ => by norm_num) (fun impossible => by norm_num at impossible))).trans_lt (by norm_num)

end Navier.Stokes3Analytic.Observation.FinitePolynomialExistence

/-- info: 'Navier.Stokes3Analytic.Observation.FinitePolynomialExistence.exists_through' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.FinitePolynomialExistence.exists_through

/-- info: 'Navier.Stokes3Analytic.Observation.FinitePolynomialExistence.degree_two_restart_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.FinitePolynomialExistence.degree_two_restart_checks
