import Mhd.Hall.HallPlanarPad

/-!
# Two exact Hall midpoint roots at every axial guide strength

For every periodic cube of side at least 13, the material is identically
one and the guide is an arbitrary constant in the third direction. All
fluctuations are periodic curls. The common initial fluctuation and both
midpoints are purely axial. At physical spacing d = 1/n, the guide trial
has margin one and residual less than 363 d³/t, with full step size 2t.
-/

namespace Mhd.HallPlanarPair

open HallAdjoint (Triple dot)
open HallAdjoint.Periodic (pair)
open HallMidpoint
open HallTerminalObservation (nativeSize)
open NativeHallGuide

noncomputable section

def guide (G : ℝ) : Triple := (0, 0, G)

/-- Common starting fluctuation. The denominator is 64 × 65². -/
def start (n : ℕ) (d t : ℝ) : Density (Site n) :=
  axial (pad n startRows) (d^2 / (270400 * t)) 0

/-- Midpoint fluctuation on either branch. -/
def stage (n : ℕ) (d t : ℝ) (s : Bool) : Density (Site n) :=
  axial (pad n (stageRows s)) (d^2 / (65 * t)) 0

/-- Total endpoint, including the guide. -/
def endpoint (n : ℕ) (d t G : ℝ) (s : Bool) : Density (Site n) :=
  (2 : ℝ) • stage n d t s - start n d t + constant (guide G)

variable {n : ℕ} (hn : 13 ≤ n) {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (G : ℝ)
include hn hd ht

private theorem start_eq (s : Bool) :
    start n d t = stage n d t s - t •
      rate (grid n d hd) (fun _ ↦ 1) (stage n d t s + constant (guide G)) := by
  have hg (f : Plane n) (a : ℝ) : axial f a 0 + constant (guide G) = axial f a G := by
    funext p
    simp [axial, constant, guide]
  rw [start, stage, hg, axial_rate, pad_stencil hn, ← startRows_eq s]
  funext ⟨i,j,k⟩
  simp [axial, pad, smul_eq_mul]
  field_simp
  ring

theorem stage_root (s : Bool) :
    midpointResidual (grid n d hd) (fun _ ↦ 1) (guide G) (2*t)
      (start n d t) (stage n d t s) = 0 := by
  rw [midpointResidual, start_eq hn hd ht G s, show 2*t/2 = t by ring]
  abel

/-- Same equation with no background subtracted from the unknown or the data. -/
theorem total_root (s : Bool) :
    midpointResidual (grid n d hd) (fun _ ↦ 1) 0 (2*t)
      (start n d t + constant (guide G)) (stage n d t s + constant (guide G)) = 0 := by
  have hc : (constant 0 : Density (Site n)) = 0 := rfl
  rw [midpointResidual, hc, add_zero, add_sub_add_right_eq_sub]
  exact stage_root hn hd ht G s

theorem start_in_range : start n d t ∈ LinearMap.range (curl (grid n d hd)) := by
  rw [start_eq hn hd ht 0 true]
  exact (LinearMap.range (curl (grid n d hd))).sub_mem (pad_curl hn true d hd _)
    ((LinearMap.range (curl (grid n d hd))).smul_mem _ (rate_in_range _ _ _))

theorem stage_ne : stage n d t true ≠ stage n d t false := by
  intro h
  apply pad_ne hn
  funext i j
  have he := congrArg (fun u : Density (Site n) ↦ (u (i,j,i)).2.2) h
  simp only [stage, axial, add_zero] at he
  exact Int.cast_injective (mul_left_cancel₀ (by positivity) he)

theorem endpoint_root (s : Bool) :
    faradayResidual (grid n d hd) (fun _ ↦ 1) (2*t)
      (start n d t + constant (guide G)) (endpoint n d t G s) = 0 := by
  rw [endpoint, faradayResidual_eq_two_smul,
    show midpoint (start n d t) ((2 : ℝ) • stage n d t s - start n d t) =
      stage n d t s by unfold NativeHallGuide.midpoint; module,
    stage_root hn hd ht G, smul_zero]

theorem endpoint_ne : endpoint n d t G true ≠ endpoint n d t G false := by
  intro h
  exact stage_ne hn hd ht (smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0)
    (sub_left_inj.mp (add_right_cancel h)))

/-- Exact distinct midpoint and endpoint solutions, on a single fixed guide sector. -/
theorem two_roots :
    start n d t ∈ LinearMap.range (curl (grid n d hd)) ∧
    stage n d t true ≠ stage n d t false ∧
    (∀ s, stage n d t s ∈ LinearMap.range (curl (grid n d hd)) ∧
      midpointResidual (grid n d hd) (fun _ ↦ 1) (guide G) (2*t)
        (start n d t) (stage n d t s) = 0) ∧
    endpoint n d t G true ≠ endpoint n d t G false ∧
    ∀ s, faradayResidual (grid n d hd) (fun _ ↦ 1) (2*t)
      (start n d t + constant (guide G)) (endpoint n d t G s) = 0 :=
  ⟨start_in_range hn hd ht, stage_ne hn hd ht,
    fun s ↦ ⟨pad_curl hn s d hd _, stage_root hn hd ht G s⟩,
    endpoint_ne hn hd ht G, endpoint_root hn hd ht G⟩

omit hn ht in
/-- In total-field coordinates, the guide trial has the full margin one. -/
theorem guide_coercive :
    DirectionalCoercive (grid n d hd) (fun _ ↦ 1) (2*t) (constant (guide G)) 1 := by
  intro u _
  obtain ⟨a, ha⟩ := rate_in_range (grid n d hd) (fun _ ↦ 1) u
  rw [← ha, curl_adjoint, current_constant]
  simp [metricPair, pair, dot]

/-- Residual in total coordinates, with the prescribed guide itself as the trial. -/
def trialResidual (n : ℕ) (d : ℝ) (hd : 0 < d) (t G : ℝ) :=
  midpointResidual (grid n d hd) (fun _ ↦ 1) 0 (2*t)
    (start n d t + constant (guide G)) (constant (guide G))

omit hn ht in
theorem trialResidual_eq : trialResidual n d hd t G = -start n d t := by
  have hc : (constant 0 : Density (Site n)) = 0 := rfl
  have hr : rate (grid n d hd) (fun _ ↦ 1) (constant (guide G)) = 0 := by
    change -curl _ (bilinearElectric _ _ (constant (guide G)) (constant (guide G))) = _
    rw [bilinearElectric_constant_left, map_zero, neg_zero]
  rw [trialResidual, midpointResidual, hc, add_zero, hr, smul_zero]
  abel

omit hn hd ht in
private theorem pair_axial (f : Plane n) (a : ℝ) :
    pair (axial f a 0) (axial f a 0) = n * a^2 * (∑ i, ∑ j, (f i j : ℝ)^2) := by
  simp [pair, axial, dot, Fintype.sum_prod_type, ← sq, mul_pow, ← Finset.mul_sum, mul_assoc]
  ring

omit ht in
theorem trial_residual_sq :
    nativeSize (grid n d hd) (trialResidual n d hd t G) ^ 2 =
    d^3 * n * (d^2 / (270400 * t))^2 * 9621014907830514 := by
  have hs : (∑ i, ∑ j, (pad n startRows i j : ℝ)^2) = 9621014907830514 := by
    exact_mod_cast pad_start_sq hn
  rw [trialResidual_eq, ← neg_one_smul ℝ, nativeSize_smul, abs_neg, abs_one, one_mul,
    nativeSize_sq, start, metricPair, pair_axial, hs]
  simp only [grid, Grid.volume]
  ring

/-- On the unit three-torus, the physical residual is strictly below 363 d³/t. -/
theorem trial_residual_bound (hunit : d * n = 1) :
    nativeSize (grid n d hd) (trialResidual n d hd t G) < 363 * d^3 / t := by
  apply (sq_lt_sq₀ (nativeSize_nonneg _ _) (by positivity)).mp
  rw [trial_residual_sq hn]
  calc
    _ = (d * n) * (d^3 / t)^2 * (9621014907830514 / 270400^2) := by ring
    _ < (363 * d^3 / t)^2 := by
      rw [hunit, one_mul, mul_div_assoc, mul_pow]
      rw [mul_comm (363^2 : ℝ)]
      exact mul_lt_mul_of_pos_left (by norm_num) (by positivity)

omit hn hd in
/-- Every sufficiently fine unit cube admits a counterexample for every
guide strength, so the strength may even be chosen after the mesh size. -/
theorem no_uniform_threshold {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G : ℝ, ∃ hd : 0 < (n : ℝ)⁻¹,
      let d := (n : ℝ)⁻¹
      let m := grid n d hd
      start n d t ∈ LinearMap.range (curl m) ∧
      DirectionalCoercive m (fun _ ↦ 1) (2*t) (constant (guide G)) 1 ∧
      nativeSize m (trialResidual n d hd t G) < ε ∧
      stage n d t true + constant (guide G) ≠ stage n d t false + constant (guide G) ∧
      ∀ s, midpointResidual m (fun _ ↦ 1) 0 (2*t)
        (start n d t + constant (guide G)) (stage n d t s + constant (guide G)) = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (363 / (ε*t))
  refine ⟨max 13 N, ?_⟩
  intro n h G
  obtain ⟨hn, hn'⟩ := max_le_iff.mp h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hd := inv_pos.mpr hn0
  refine ⟨hd, start_in_range hn hd ht, guide_coercive hd G, ?_,
    fun he ↦ stage_ne hn hd ht (add_right_cancel he), total_root hn hd ht G⟩
  apply (trial_residual_bound hn hd ht G (inv_mul_cancel₀ hn0.ne')).trans
  have hn3 : (n : ℝ) ≤ (n : ℝ)^3 := le_self_pow₀ hn1 (by decide)
  have hlt := hN.trans_le ((Nat.cast_le.mpr hn').trans hn3)
  rw [div_lt_iff₀ (by positivity)] at hlt
  rw [div_lt_iff₀ ht, inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  exact hlt.trans_eq (mul_comm _ _)

omit hn hd ht in
private theorem row_bounds : ∀ s i j,
    |startRows i j| ≤ 166 * 270400 ∧
    |4160 * stageRows s i j| ≤ 166 * 270400 ∧
    |8320 * stageRows s i j - startRows i j| ≤ 166 * 270400 := by decide +kernel

omit hn hd in
/-- The total fields stay uniformly away from zero in the axial component
once the grid resolves the prescribed guide. This includes both endpoints. -/
theorem nonvanishing (hG : 166 * d^2 / t < |G| / 2) (p : Site n) (s : Bool) :
    |G| / 2 < |(start n d t p).2.2 + G| ∧
    |G| / 2 < |(stage n d t s p).2.2 + G| ∧
    |G| / 2 < |(endpoint n d t G s p).2.2| := by
  have h (x : ℝ) (hx : |x| ≤ 166 * 270400) :
      |G| / 2 < |d^2 / (270400 * t) * x + G| := by
    have hsmall : |d^2 / (270400 * t) * x| < |G| / 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ d^2 / (270400 * t))]
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx (by positivity))
      rw [show d^2 / (270400 * t) * (166 * 270400) = 166 * d^2 / t by ring]
      exact hG
    have htri := abs_sub_abs_le_abs_sub G (d^2 / (270400 * t) * x + G)
    rw [sub_add_cancel_right, abs_neg] at htri
    linarith
  obtain ⟨h₀,hm,he⟩ := row_bounds s (clip p.1) (clip p.2.1)
  simp [endpoint, start, stage, axial, constant, guide, pad, smul_eq_mul]
  refine ⟨h (startRows (clip p.1) (clip p.2.1)) (by exact_mod_cast h₀), ?_, ?_⟩
  · rw [show ∀ x : ℝ, d^2 / (65*t) * x = d^2 / (270400*t) * (4160*x) by intro x; ring]
    apply h
    exact_mod_cast hm
  · rw [show ∀ x y : ℝ, 2 * (d^2 / (65*t) * x) - d^2 / (270400*t) * y =
        d^2 / (270400*t) * (8320*x - y) by intro x y; ring]
    apply h
    exact_mod_cast he

/-- info: 'Mhd.HallPlanarPair.nonvanishing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonvanishing

/-- info: 'Mhd.HallPlanarPair.two_roots' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_roots

/-- info: 'Mhd.HallPlanarPair.trial_residual_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trial_residual_bound

/-- info: 'Mhd.HallPlanarPair.no_uniform_threshold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_uniform_threshold

end

end Mhd.HallPlanarPair
