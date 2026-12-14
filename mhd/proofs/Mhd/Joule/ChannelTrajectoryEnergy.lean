import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mhd.Joule.ChannelHeatCertificate

/-! Integrated error heat for a trajectory with a mass residual. The energy argument
uses the nonnegative damping form and applies to absolutely continuous paths. -/

namespace Mhd.ChannelTrajectoryEnergy

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

/-- Compose an absolutely continuous path with a Lipschitz map on its image. -/
theorem absolutelyContinuous_comp_lipschitzOnWith
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {a b : ℝ} {f : ℝ → X} {g : X → Y} {s : Set X} {K : ℝ≥0}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : LipschitzOnWith K g s)
    (hmap : MapsTo f (uIcc a b) s) : AbsolutelyContinuousOnInterval (g ∘ f) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  have hK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  obtain ⟨δ, hδ, hsmall⟩ := hf (ε / ((K : ℝ) + 1)) (div_pos hε hK)
  refine ⟨δ, hδ, ?_⟩
  intro intervals hintervals hlength
  have hdist := lipschitzOnWith_iff_dist_le_mul.mp hg
  calc
    _ ≤ ∑ i ∈ Finset.range intervals.1,
          ((K : ℝ) + 1) * dist (f (intervals.2 i).1) (f (intervals.2 i).2) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hx, hy⟩ := hintervals.1 i hi
      exact (hdist _ (hmap hx) _ (hmap hy)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)
    _ < ε := by
      rw [← Finset.mul_sum, ← lt_div_iff₀' hK]
      exact hsmall intervals hintervals hlength

/-- An absolutely continuous nonnegative energy driven by an integrable residual
controls the terminal energy plus twice the integrated nonnegative dissipation. -/
theorem terminal_energy_add_integral_le {a b : ℝ} (hab : a ≤ b)
    {energy dissipation defect : ℝ → ℝ}
    (henergy : AbsolutelyContinuousOnInterval energy a b)
    (hdiss : IntervalIntegrable dissipation volume a b)
    (hdefect : IntervalIntegrable defect volume a b)
    (henergy_nonneg : ∀ t ∈ Icc a b, 0 ≤ energy t)
    (hdiss_nonneg : ∀ t ∈ Icc a b, 0 ≤ dissipation t)
    (hdefect_nonneg : ∀ t ∈ Icc a b, 0 ≤ defect t)
    (hderiv : ∀ᵐ t : ℝ, t ∈ Icc a b →
      deriv energy t ≤ -2 * dissipation t + 2 * Real.sqrt (energy t) * defect t) :
    energy b + 2 * (∫ t in a..b, dissipation t) ≤
      (Real.sqrt (energy a) + ∫ t in a..b, defect t) ^ 2 := by
  let balance (t : ℝ) := energy t + 2 * (∫ s in a..t, dissipation s)
  have hbalance_ac : AbsolutelyContinuousOnInterval balance a b :=
    henergy.fun_add ((hdiss.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).const_mul 2)
  have henergy_le_balance (t : ℝ) (ht : t ∈ Icc a b) : energy t ≤ balance t := by
    have hnonneg : 0 ≤ ∫ s in a..t, dissipation s :=
      intervalIntegral.integral_nonneg ht.1 fun s hs => hdiss_nonneg s ⟨hs.1, hs.2.trans ht.2⟩
    dsimp [balance]
    linarith only [hnonneg]
  have hbalance_nonneg (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ balance t :=
    (henergy_nonneg t ht).trans (henergy_le_balance t ht)
  have hbalance_left : balance a = energy a := by simp [balance]
  have hregularized (ε : ℝ) (hε : 0 < ε) :
      Real.sqrt (balance b + ε) ≤ Real.sqrt (balance a + ε) + ∫ t in a..b, defect t := by
    let shifted (t : ℝ) := balance t + ε
    let root (t : ℝ) := Real.sqrt (shifted t)
    have hshifted_ac : AbsolutelyContinuousOnInterval shifted a b :=
      hbalance_ac.fun_add ((LipschitzWith.const ε).lipschitzOnWith.absolutelyContinuousOnInterval)
    obtain ⟨upper, hupper⟩ := hshifted_ac.exists_bound
    have hshifted_mem : MapsTo shifted (uIcc a b) (Icc ε upper) := by
      intro t ht
      have hnonneg := hbalance_nonneg t (uIcc_of_le hab ▸ ht)
      exact ⟨le_add_of_nonneg_left hnonneg, (le_abs_self (shifted t)).trans (hupper t ht)⟩
    have hsmooth : ContDiffOn ℝ 1 Real.sqrt (Icc ε upper) := by
      intro x hx
      exact (Real.contDiffAt_sqrt (hε.trans_le hx.1).ne').contDiffWithinAt
    obtain ⟨K, hK⟩ := hsmooth.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
    have hroot_ac : AbsolutelyContinuousOnInterval root a b :=
      absolutelyContinuous_comp_lipschitzOnWith hshifted_ac hK hshifted_mem
    have hroot_deriv : deriv root ≤ᵐ[volume.restrict (Icc a b)] defect := by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [henergy.ae_differentiableAt, hdiss.ae_hasDerivAt_integral, hderiv]
        with t hdiff hintegral hbound ht
      have ht' : t ∈ uIcc a b := uIcc_of_le hab ▸ ht
      have hpos : 0 < shifted t := add_pos_of_nonneg_of_pos (hbalance_nonneg t ht) hε
      have hshifted_deriv : HasDerivAt shifted (deriv energy t + 2 * dissipation t) t :=
        ((hdiff ht').hasDerivAt.add ((hintegral ht' a left_mem_uIcc).const_mul 2)).add_const ε
      rw [(hshifted_deriv.sqrt hpos.ne').deriv, div_le_iff₀ (mul_pos zero_lt_two (Real.sqrt_pos.2 hpos))]
      have hsqrt : Real.sqrt (energy t) ≤ Real.sqrt (shifted t) :=
        Real.sqrt_le_sqrt ((henergy_le_balance t ht).trans (le_add_of_nonneg_right hε.le))
      have hmul := mul_le_mul_of_nonneg_right hsqrt (hdefect_nonneg t ht)
      linarith only [hbound ht, hmul]
    have hintegral := intervalIntegral.integral_mono_ae_restrict hab
      hroot_ac.intervalIntegrable_deriv hdefect hroot_deriv
    rw [hroot_ac.integral_deriv_eq_sub] at hintegral
    change root b ≤ root a + _
    linarith only [hintegral]
  have hroot_le : Real.sqrt (balance b) ≤ Real.sqrt (balance a) + ∫ t in a..b, defect t := by
    have hlimit : Tendsto (fun ε : ℝ => Real.sqrt (balance a + ε) + ∫ t in a..b, defect t)
        (𝓝[>] 0) (𝓝 (Real.sqrt (balance a) + ∫ t in a..b, defect t)) := by
      have hcont : Continuous (fun ε : ℝ => Real.sqrt (balance a + ε) + ∫ t in a..b, defect t) :=
        (Real.continuous_sqrt.comp (continuous_const.add continuous_id)).add continuous_const
      simpa only [ContinuousWithinAt, add_zero] using
        hcont.continuousAt.continuousWithinAt (s := Ioi 0) (x := 0)
    apply ge_of_tendsto hlimit
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
    exact (Real.sqrt_le_sqrt (le_add_of_nonneg_right (mem_Ioi.mp hε).le)).trans
      (hregularized ε hε)
  rw [hbalance_left] at hroot_le
  have hroot_sq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot_le 2
  rw [Real.sq_sqrt (hbalance_nonneg b ⟨hab, le_rfl⟩)] at hroot_sq
  exact hroot_sq

section InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The form integral of a trajectory. A positive form gives its heat over a forward interval. -/
noncomputable def integratedHeat (A : V →L[ℝ] V) (path : ℝ → V) (a b : ℝ) : ℝ :=
  ∫ t in a..b, ⟪path t, A (path t)⟫_ℝ

theorem integratedHeat_nonneg {a b : ℝ} (hab : a ≤ b) {A : V →L[ℝ] V} (hA : A.IsPositive)
    (path : ℝ → V) : 0 ≤ integratedHeat A path a b :=
  intervalIntegral.integral_nonneg_of_forall hab fun t => hA.inner_nonneg_right (path t)

/-- The mass-coordinate residual of the reconstruction for the unforced equation. -/
noncomputable def massResidual (A : V →L[ℝ] V) (reconstruction : ℝ → V) (t : ℝ) : V :=
  deriv reconstruction t + A (reconstruction t)

private theorem intervalIntegrable_form {a b : ℝ} (A : V →L[ℝ] V) {path : ℝ → V}
    (hpath : AbsolutelyContinuousOnInterval path a b) :
    IntervalIntegrable (fun t => ⟪path t, A (path t)⟫_ℝ) volume a b := by
  have hcont := hpath.continuousOn
  exact (hcont.inner (A.continuous.comp_continuousOn hcont)).intervalIntegrable

/-- The energy estimate for the error equation `e' = -A e - r` in a real inner product space. -/
theorem terminal_error_energy_add_integratedHeat_le {a b : ℝ} (hab : a ≤ b)
    (A : V →L[ℝ] V) (hA : A.IsPositive) {error residual : ℝ → V}
    (herror : AbsolutelyContinuousOnInterval error a b)
    (hresidual : IntervalIntegrable (fun t => ‖residual t‖) volume a b)
    (hdynamics : ∀ᵐ t : ℝ, t ∈ Icc a b →
      HasDerivAt error (-(A (error t)) - residual t) t) :
    ‖error b‖ ^ 2 + 2 * integratedHeat A error a b ≤
      (‖error a‖ + ∫ t in a..b, ‖residual t‖) ^ 2 := by
  have hnorm : AbsolutelyContinuousOnInterval (fun t => ‖error t‖) a b :=
    absolutelyContinuous_comp_lipschitzOnWith herror lipschitzWith_one_norm.lipschitzOnWith
      (mapsTo_univ _ _)
  have henergy : AbsolutelyContinuousOnInterval (fun t => ‖error t‖ ^ 2) a b := by
    simpa only [pow_two] using hnorm.fun_mul hnorm
  rw [integratedHeat, ← Real.sqrt_sq (norm_nonneg (error a))]
  refine terminal_energy_add_integral_le hab henergy (intervalIntegrable_form A herror) hresidual
    (fun _ _ => sq_nonneg _) (fun t _ => hA.inner_nonneg_right (error t))
    (fun _ _ => norm_nonneg _) ?_
  filter_upwards [hdynamics] with t ht htmem
  rw [(ht htmem).norm_sq.deriv, inner_sub_right, inner_neg_right, Real.sqrt_sq (norm_nonneg _)]
  have hwork := real_inner_le_norm (error t) (-residual t)
  rw [inner_neg_right, norm_neg] at hwork
  linarith only [hwork]

private theorem terminal_trajectory_error_energy_add_integratedHeat_le
    [FiniteDimensional ℝ V] {a b : ℝ} (hab : a ≤ b)
    (A : V →L[ℝ] V) (hA : A.IsPositive) {y reconstruction : ℝ → V}
    (hy : AbsolutelyContinuousOnInterval y a b)
    (hyode : ∀ᵐ t : ℝ, t ∈ Icc a b → HasDerivAt y (-(A (y t))) t)
    (hreconstruction : AbsolutelyContinuousOnInterval reconstruction a b)
    (hresidual : IntervalIntegrable (fun t => ‖massResidual A reconstruction t‖) volume a b) :
    ‖y b - reconstruction b‖ ^ 2 + 2 * integratedHeat A (y - reconstruction) a b ≤
      (‖y a - reconstruction a‖ + ∫ t in a..b, ‖massResidual A reconstruction t‖) ^ 2 := by
  have hdynamics : ∀ᵐ t : ℝ, t ∈ Icc a b →
      HasDerivAt (y - reconstruction)
        (-(A ((y - reconstruction) t)) - massResidual A reconstruction t) t := by
    filter_upwards [hyode, hreconstruction.boundedVariationOn.ae_differentiableAt_of_mem_uIcc]
      with t hy' hreconstruction' ht
    have hr := (hreconstruction' (uIcc_of_le hab ▸ ht)).hasDerivAt
    have hformula : -(A (y t)) - deriv reconstruction t =
        -(A ((y - reconstruction) t)) - massResidual A reconstruction t := by
      simp only [massResidual, Pi.sub_apply, map_sub]
      abel
    rw [← hformula]
    exact (hy' ht).sub hr
  exact terminal_error_energy_add_integratedHeat_le hab A hA
    (hy.sub hreconstruction) hresidual hdynamics

/-- Heat of the error between an exact unforced trajectory and an absolutely continuous
reconstruction, controlled by the initial error and the integral of the actual mass residual.
The exact equation is required almost everywhere on `[a,b]`. -/
theorem integratedHeat_error_le [FiniteDimensional ℝ V] {a b : ℝ} (hab : a ≤ b)
    (A : V →L[ℝ] V) (hA : A.IsPositive) {y reconstruction : ℝ → V}
    (hy : AbsolutelyContinuousOnInterval y a b)
    (hyode : ∀ᵐ t : ℝ, t ∈ Icc a b → HasDerivAt y (-(A (y t))) t)
    (hreconstruction : AbsolutelyContinuousOnInterval reconstruction a b)
    (hresidual : IntervalIntegrable (fun t => ‖massResidual A reconstruction t‖) volume a b) :
    integratedHeat A (y - reconstruction) a b ≤
      (‖y a - reconstruction a‖ + ∫ t in a..b, ‖massResidual A reconstruction t‖) ^ 2 / 2 := by
  have henergy := terminal_trajectory_error_energy_add_integratedHeat_le hab A hA
    hy hyode hreconstruction hresidual
  linarith only [henergy, sq_nonneg ‖y b - reconstruction b‖]

/-- A channel dominated by the damping form inherits the same integrated error bound in
square-root heat units. For a positive channel these are its trajectory seminorm units. -/
theorem sqrt_integratedHeat_error_le [FiniteDimensional ℝ V] {a b : ℝ} (hab : a ≤ b)
    (A K : V →L[ℝ] V) (hA : A.IsPositive) (hKA : ∀ x, ⟪x, K x⟫_ℝ ≤ ⟪x, A x⟫_ℝ)
    {y reconstruction : ℝ → V}
    (hy : AbsolutelyContinuousOnInterval y a b)
    (hyode : ∀ᵐ t : ℝ, t ∈ Icc a b → HasDerivAt y (-(A (y t))) t)
    (hreconstruction : AbsolutelyContinuousOnInterval reconstruction a b)
    (hresidual : IntervalIntegrable (fun t => ‖massResidual A reconstruction t‖) volume a b) :
    Real.sqrt (integratedHeat K (y - reconstruction) a b) ≤
      Real.sqrt (integratedHeat A (y - reconstruction) a b) ∧
    Real.sqrt (integratedHeat A (y - reconstruction) a b) ≤
      (‖y a - reconstruction a‖ + ∫ t in a..b, ‖massResidual A reconstruction t‖) / Real.sqrt 2 := by
  constructor
  · apply Real.sqrt_le_sqrt
    exact intervalIntegral.integral_mono_on hab (intervalIntegrable_form K (hy.sub hreconstruction))
      (intervalIntegrable_form A (hy.sub hreconstruction)) fun t _ => hKA ((y - reconstruction) t)
  · have hbudget : 0 ≤ ‖y a - reconstruction a‖ + ∫ t in a..b, ‖massResidual A reconstruction t‖ :=
      add_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg_of_forall hab fun _ => norm_nonneg _)
    have hsqrt := Real.sqrt_le_sqrt (integratedHeat_error_le hab A hA hy hyode hreconstruction hresidual)
    rwa [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hbudget] at hsqrt

/-- Outputs dominated in sum by the damping form share one mass-residual heat budget. -/
theorem partition_error_le [FiniteDimensional ℝ V] {ι W : Type*} [Fintype ι]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {a b : ℝ} (hab : a ≤ b)
    (A : V →L[ℝ] V) (hA : A.IsPositive) (output : ι → V →L[ℝ] W)
    (dominated : ∀ x, (∑ j, ‖output j x‖ ^ 2) ≤ ⟪x, A x⟫_ℝ)
    {y reconstruction : ℝ → V}
    (hy : AbsolutelyContinuousOnInterval y a b)
    (hyode : ∀ᵐ t : ℝ, t ∈ Icc a b → HasDerivAt y (-(A (y t))) t)
    (hreconstruction : AbsolutelyContinuousOnInterval reconstruction a b)
    (hresidual : IntervalIntegrable (fun t => ‖massResidual A reconstruction t‖) volume a b) :
    (∑ j, (Real.sqrt (∫ t in a..b, ‖output j (y t)‖ ^ 2) -
      Real.sqrt (∫ t in a..b, ‖output j (reconstruction t)‖ ^ 2)) ^ 2) ≤
      (‖y a - reconstruction a‖ + ∫ t in a..b, ‖massResidual A reconstruction t‖) ^ 2 / 2 :=
  (ChannelHeatCertificate.integrated_partition_error_le output y reconstruction hab
    hy.continuousOn hreconstruction.continuousOn _ (intervalIntegrable_form A (hy.sub hreconstruction))
    (fun t _ => dominated (y t - reconstruction t))).trans
    (integratedHeat_error_le hab A hA hy hyode hreconstruction hresidual)

private theorem add_budget_sq_le {u budget heat charge : ℝ} (hheat : 0 ≤ heat)
    (hbudget : 0 ≤ budget) (hcharge : 0 ≤ charge) (hbound : u ^ 2 + heat ≤ budget ^ 2) :
    (u + charge) ^ 2 + heat ≤ (budget + charge) ^ 2 := by
  have hu : u ≤ budget := le_of_sq_le_sq (by linarith only [hbound, hheat]) hbudget
  have hmul := mul_le_mul_of_nonneg_right hu hcharge
  nlinarith only [hbound, hmul]

/-- Across `n + 1` absolutely continuous reconstruction pieces, the error budget charges
every piece's mass residual and all `n` interior mismatches of the endpoint traces. -/
theorem integratedHeat_pieces_error_le [FiniteDimensional ℝ V] {n : ℕ}
    (node : ℕ → ℝ) (hnodes : Monotone node) (A : V →L[ℝ] V) (hA : A.IsPositive)
    {y : ℝ → V} {reconstruction : ℕ → ℝ → V}
    (hy : AbsolutelyContinuousOnInterval y (node 0) (node (n + 1)))
    (hyode : ∀ᵐ t : ℝ, t ∈ Icc (node 0) (node (n + 1)) → HasDerivAt y (-(A (y t))) t)
    (hreconstruction : ∀ i ≤ n, AbsolutelyContinuousOnInterval (reconstruction i) (node i) (node (i + 1)))
    (hresidual : ∀ i ≤ n, IntervalIntegrable (fun t => ‖massResidual A (reconstruction i) t‖)
      volume (node i) (node (i + 1))) :
    (∑ i ∈ Finset.range (n + 1), integratedHeat A (y - reconstruction i) (node i) (node (i + 1))) ≤
      (‖y (node 0) - reconstruction 0 (node 0)‖ +
        (∑ i ∈ Finset.range (n + 1), ∫ t in node i..node (i + 1), ‖massResidual A (reconstruction i) t‖) +
        (∑ i ∈ Finset.range n, ‖reconstruction i (node (i + 1)) - reconstruction (i + 1) (node (i + 1))‖)) ^ 2 / 2 := by
  let start (i : ℕ) := ‖y (node i) - reconstruction i (node i)‖
  let finish (i : ℕ) := ‖y (node (i + 1)) - reconstruction i (node (i + 1))‖
  let jump (i : ℕ) := ‖reconstruction i (node (i + 1)) - reconstruction (i + 1) (node (i + 1))‖
  let defect (i : ℕ) := ∫ t in node i..node (i + 1), ‖massResidual A (reconstruction i) t‖
  let heat (i : ℕ) := integratedHeat A (y - reconstruction i) (node i) (node (i + 1))
  let totalHeat (i : ℕ) := ∑ j ∈ Finset.range i, heat j
  let budget (i : ℕ) := start 0 + (∑ j ∈ Finset.range i, defect j) + (∑ j ∈ Finset.range i, jump j)
  have hsteps (i : ℕ) : node i ≤ node (i + 1) := hnodes (Nat.le_succ i)
  have hdefect (i : ℕ) : 0 ≤ defect i :=
    intervalIntegral.integral_nonneg_of_forall (hsteps i) fun _ => norm_nonneg _
  have hheat (i : ℕ) : 0 ≤ 2 * totalHeat i :=
    mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ => integratedHeat_nonneg (hsteps j) hA _)
  have hbudget (i : ℕ) : 0 ≤ budget i :=
    add_nonneg (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun j _ => hdefect j))
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hstage (i : ℕ) (hi : i ≤ n) : (finish i) ^ 2 + 2 * heat i ≤ (start i + defect i) ^ 2 := by
    have hsubset : Icc (node i) (node (i + 1)) ⊆ Icc (node 0) (node (n + 1)) :=
      fun _ ht => ⟨(hnodes (Nat.zero_le i)).trans ht.1, ht.2.trans (hnodes (Nat.succ_le_succ hi))⟩
    have hyi : AbsolutelyContinuousOnInterval y (node i) (node (i + 1)) := by
      apply hy.mono
      simpa only [uIcc_of_le (hsteps i), uIcc_of_le (hnodes (Nat.zero_le (n + 1)))] using hsubset
    have hyodei := hyode.mono fun _ ht hx => ht (hsubset hx)
    exact terminal_trajectory_error_energy_add_integratedHeat_le (hsteps i) A hA
      hyi hyodei (hreconstruction i hi) (hresidual i hi)
  have hjump (i : ℕ) : start (i + 1) ≤ finish i + jump i := by
    dsimp only [start, finish, jump]
    rw [show y (node (i + 1)) - reconstruction (i + 1) (node (i + 1)) =
      (y (node (i + 1)) - reconstruction i (node (i + 1))) +
        (reconstruction i (node (i + 1)) - reconstruction (i + 1) (node (i + 1))) by abel]
    exact norm_add_le _ _
  have hfinish (i : ℕ) (hi : i ≤ n)
      (hbefore : (start i) ^ 2 + 2 * totalHeat i ≤ (budget i) ^ 2) :
      (finish i) ^ 2 + 2 * totalHeat (i + 1) ≤ (budget i + defect i) ^ 2 := by
    have hcharged := add_budget_sq_le (hheat i) (hbudget i) (hdefect i) hbefore
    rw [show totalHeat (i + 1) = totalHeat i + heat i from Finset.sum_range_succ heat i]
    linarith only [hcharged, hstage i hi]
  have hbefore (i : ℕ) (hi : i ≤ n) : (start i) ^ 2 + 2 * totalHeat i ≤ (budget i) ^ 2 := by
    induction i with
    | zero => simp [totalHeat, budget]
    | succ i ih =>
      have hi' := Nat.le_of_succ_le hi
      have hjump_nonneg : 0 ≤ jump i := norm_nonneg _
      have hcharged := add_budget_sq_le (hheat (i + 1)) (add_nonneg (hbudget i) (hdefect i))
        hjump_nonneg (hfinish i hi' (ih hi'))
      have hstart := pow_le_pow_left₀ (show 0 ≤ start (i + 1) from norm_nonneg _) (hjump i) 2
      rw [show budget (i + 1) = budget i + defect i + jump i by
        simp only [budget, Finset.sum_range_succ]
        abel]
      exact (add_le_add hstart le_rfl).trans hcharged
  have hfinal := hfinish n le_rfl (hbefore n le_rfl)
  have hbudget_final : budget n + defect n =
      start 0 + (∑ i ∈ Finset.range (n + 1), defect i) + (∑ i ∈ Finset.range n, jump i) := by
    simp only [budget, Finset.sum_range_succ]
    abel
  rw [hbudget_final] at hfinal
  change totalHeat (n + 1) ≤
    (start 0 + (∑ i ∈ Finset.range (n + 1), defect i) + (∑ i ∈ Finset.range n, jump i)) ^ 2 / 2
  linarith only [hfinal, sq_nonneg (finish n)]

end InnerProduct

/-- info: 'Mhd.ChannelTrajectoryEnergy.terminal_energy_add_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms terminal_energy_add_integral_le

/-- info: 'Mhd.ChannelTrajectoryEnergy.terminal_error_energy_add_integratedHeat_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms terminal_error_energy_add_integratedHeat_le

/-- info: 'Mhd.ChannelTrajectoryEnergy.integratedHeat_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integratedHeat_error_le

/-- info: 'Mhd.ChannelTrajectoryEnergy.sqrt_integratedHeat_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sqrt_integratedHeat_error_le

/-- info: 'Mhd.ChannelTrajectoryEnergy.partition_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partition_error_le

/-- info: 'Mhd.ChannelTrajectoryEnergy.integratedHeat_pieces_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integratedHeat_pieces_error_le

end Mhd.ChannelTrajectoryEnergy
