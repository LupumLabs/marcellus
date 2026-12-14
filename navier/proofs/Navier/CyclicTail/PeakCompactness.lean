import Navier.CyclicTail.PeakExtremizer
import Navier.CyclicTail.PeakRate
import Navier.CyclicTail.TransientGrowth

/-! Joint compactness of maximizing sequences with varying time, amplitude
and input. One terminal contraction suffices. -/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open Filter Topology
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

private theorem twentieth (t : ℝ) :
    Real.exp (rateScore (1 / 20) t) = ‖weightedFlow t‖ := by
  rw [rateScore, sub_self, zero_mul, zero_add, Real.exp_log (weightedFlow_pos _)]

theorem peak_of_terminal (terminal : ‖weightedFlow (7 / 10)‖ < 1) :
    ∃ t ∈ Set.Icc (0 : ℝ) (7 / 10), ‖weightedFlow t‖ = peak ∧
      ∀ s : ℝ, 0 ≤ s → ‖weightedFlow s‖ ≤ peak := by
  obtain ⟨t, ht, win⟩ := ratePeakTime_exists (by norm_num : (0 : ℝ) < 7 / 10)
    (r := 1 / 20) (Real.exp_lt_one_iff.mp (by rwa [twentieth]))
  rw [← win.twentieth, win.value, twentieth]
  refine ⟨t, ht, rfl, fun s hs => ?_⟩
  rw [← twentieth, ← twentieth t]
  exact Real.exp_le_exp.mpr (win.2 s hs)

theorem large_peak (bound : ∀ s : ℝ, 0 ≤ s → ‖weightedFlow s‖ ≤ peak) :
    1 < peak := by
  refine lt_of_lt_of_le ?_ (bound (1 / 15) (by norm_num))
  rw [weightedFlow, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact one_lt_mul_of_le_of_lt (Real.one_le_exp_iff.mpr (by norm_num))
    ((by norm_num : (1 : ℝ) < 100168 / 100000).trans amplification)

private theorem late_gain (bound : ∀ s : ℝ, 0 ≤ s → ‖weightedFlow s‖ ≤ peak)
    {t : ℝ} (ht : 7 / 10 ≤ t) :
    ‖weightedFlow t‖ ≤ ‖weightedFlow (7 / 10)‖ * peak := by
  have h := (weightedFlow_submul (7 / 10) (t - 7 / 10)).trans
    (mul_le_mul_of_nonneg_left (bound _ (sub_nonneg.mpr ht)) (norm_nonneg _))
  rwa [add_sub_cancel] at h

/-- A terminal contraction yields a transverse unit maximizer and
stationarity at both ends of its orbit. -/
theorem peak_extremizer (terminal : ‖weightedFlow (7 / 10)‖ < 1) :
    ∃ t ∈ Set.Ioo (0 : ℝ) (7 / 10), ‖weightedFlow t‖ = peak ∧
      FiniteDimensional ℝ (topInputs (weightedFlow t)) ∧
      ∃ x : Lattice, ‖x‖ = 1 ∧ exterior 2 x = x ∧ (∀ k, transverse k (x k)) ∧
        ‖weightedFlow t x‖ = peak ∧ ⟪x, atAmplitude 20 x⟫_ℝ = 1 / 20 ∧
        ⟪weightedFlow t x, atAmplitude 20 (weightedFlow t x)⟫_ℝ = 1 / 20 * peak ^ 2 := by
  obtain ⟨t, ht, eq, bound⟩ := peak_of_terminal terminal
  have high : 1 < ‖weightedFlow t‖ := (large_peak bound).trans_eq eq.symm
  have pos : 0 < t := by
    refine ht.1.lt_of_ne fun he => ?_
    rw [← he, weightedFlow, zero_div, Real.exp_zero, one_smul, zero_smul,
      NormedSpace.exp_zero] at high
    exact high.not_ge ContinuousLinearMap.norm_id_le
  have early : t < 7 / 10 := ht.2.lt_of_ne fun e =>
    (e ▸ high : 1 < ‖weightedFlow (7 / 10)‖).not_ge terminal.le
  have gt : Real.exp (-(19 / 20) * t) < ‖gainMap t 20‖ :=
    lt_trans (Real.exp_lt_one_iff.mpr (by linarith)) high
  obtain ⟨hne, hfin⟩ := gainMap_finite t 20 gt
  obtain ⟨x, hx, att⟩ := topInputs_unit hne
  have mem : x ∈ topInputs (gainMap t 20) :=
    (mem_topInputs _ _).mpr (by rw [hx, mul_one]; exact att)
  have win (s : ℝ) (hs : 0 ≤ s) : ‖gainMap s 20‖ ≤ ‖gainMap t 20‖ :=
    (bound s hs).trans_eq eq.symm
  obtain ⟨a, b⟩ := gainMap_stationary pos ((Real.exp_pos _).trans gt) win mem
  have atPeak : ‖gainMap t 20 x‖ = peak := att.trans eq
  rw [hx, one_pow, mul_one] at a
  rw [atPeak] at b
  exact ⟨t, ⟨pos, early⟩, eq, hfin, x, hx, gainMap_exterior gt mem,
    gainMap_transverse gt mem, atPeak, a, b⟩

/-- Large times either contain a full endpoint contraction or pay a
uniform scalar discount for their shorter effective exposure. -/
private theorem tight_times (terminal : ‖weightedFlow (7 / 10)‖ < 1)
    (bound : ∀ s : ℝ, 0 ≤ s → ‖weightedFlow s‖ ≤ peak) :
    ∃ c < peak, ∀ t a : ℝ, 1 ≤ t → |a| ≤ 20 → ‖gainMap t a‖ ≤ c := by
  let q := max ‖weightedFlow (7 / 10)‖ (Real.exp (-(19 / 20) * (3 / 10)))
  have pos := zero_lt_one.trans (large_peak bound)
  refine ⟨q * peak, mul_lt_of_lt_one_left pos (max_lt terminal
    (Real.exp_lt_one_iff.mpr (by norm_num))), fun t a ht ha => ?_⟩
  have h0 := zero_le_one.trans ht
  by_cases full : 7 / 10 ≤ t * |a| / 20
  · exact (family_le h0 ha).trans ((late_gain bound full).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) pos.le))
  rw [gainMap, family_norm]
  exact mul_le_mul ((Real.exp_le_exp.mpr (by linarith : -(19 / 20) * (t - t * |a| / 20) ≤
    -(19 / 20) * (3 / 10))).trans (le_max_right ..)) (bound _ (by positivity))
    (norm_nonneg _) ((norm_nonneg _).trans (le_max_left ..))

private theorem gain_continuous : Continuous (fun p : ℝ × ℝ => gainMap p.1 p.2) := by
  have exp : Continuous (NormedSpace.exp : (Lattice →L[ℝ] Lattice) → _) :=
    continuous_iff_continuousAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).continuousAt
  simp only [gainMap_factor]
  exact Continuous.smul (by fun_prop) (exp.comp (Continuous.smul (by fun_prop) continuous_const))

/-- Compactness here is strong in the lattice norm. Neither the winning
time nor a leading singular direction needs to be unique. -/
theorem peak_subseq (terminal : ‖weightedFlow (7 / 10)‖ < 1)
    (t a : ℕ → ℝ) (x : ℕ → Lattice) (time : ∀ n, 0 ≤ t n) (amp : ∀ n, |a n| ≤ 20)
    (unit : ∀ n, ‖x n‖ = 1)
    (near : Tendsto (fun n => ‖gainMap (t n) (a n) (x n)‖) atTop (𝓝 peak)) :
    ∃ (s b : ℝ) (y : Lattice) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (t ∘ φ) atTop (𝓝 s) ∧ Tendsto (a ∘ φ) atTop (𝓝 b) ∧
      Tendsto (x ∘ φ) atTop (𝓝 y) ∧ s ∈ Set.Ioo (0 : ℝ) (7 / 10) ∧ |b| = 20 ∧
      ‖y‖ = 1 ∧ exterior 2 y = y ∧ (∀ k, transverse k (y k)) ∧ ‖gainMap s b y‖ = peak := by
  obtain ⟨_, _, _, bound⟩ := peak_of_terminal terminal
  obtain ⟨c, hc, late⟩ := tight_times terminal bound
  have test (n : ℕ) : ‖gainMap (t n) (a n) (x n)‖ ≤ ‖gainMap (t n) (a n)‖ := by
    simpa only [unit, mul_one] using (gainMap (t n) (a n)).le_opNorm (x n)
  let p := fun n => (t n, a n)
  have visits : ∀ᶠ n in atTop, p n ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-20 : ℝ) 20 := by
    filter_upwards [near.eventually (lt_mem_nhds hc)] with n hn
    exact ⟨⟨time n, le_of_not_gt fun h => hn.not_ge ((test n).trans (late _ _ h.le (amp n)))⟩,
      abs_le.mp (amp n)⟩
  obtain ⟨⟨s, b⟩, ⟨hs, hb⟩, ψ, hψ, lim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq' visits.frequently
  let G := gainMap s b
  have op : Tendsto (fun n => gainMap (t (ψ n)) (a (ψ n))) atTop (𝓝 G) :=
    (gain_continuous.tendsto _).comp lim
  have hi : ‖G‖ ≤ peak := family_bound bound hs.1 (abs_le.mpr hb)
  have eq : ‖G‖ = peak := hi.antisymm (le_of_tendsto_of_tendsto
    (near.comp hψ.tendsto_atTop) op.norm (Eventually.of_forall fun n => test (ψ n)))
  have big := large_peak bound
  have pos : 0 < s := by
    refine hs.1.lt_of_ne fun e => ?_
    have low := family_le hs.1 (abs_le.mpr hb)
    change ‖G‖ ≤ _ at low
    rw [eq, ← e, zero_mul, zero_div, weightedFlow, zero_div, Real.exp_zero, one_smul,
      zero_smul, NormedSpace.exp_zero] at low
    exact big.not_ge (low.trans ContinuousLinearMap.norm_id_le)
  obtain ⟨endpoint, wins⟩ := (family_peak_iff bound pos (abs_le.mpr hb)).mp eq
  have early : s < 7 / 10 := by
    by_contra! h
    exact (mul_lt_of_lt_one_left (zero_lt_one.trans big) terminal).not_ge
      (wins.symm.trans_le (late_gain bound h))
  have excess : Real.exp (-(19 / 20) * s) < ‖G‖ :=
    (Real.exp_lt_one_iff.mpr (by linarith)).trans (big.trans_eq eq.symm)
  have fixed : Tendsto (fun n => ‖G (x (ψ n))‖) atTop (𝓝 ‖G‖) := by
    have lo := (near.comp hψ.tendsto_atTop).sub (op.sub_const G).norm
    simp only [sub_self, norm_zero, sub_zero, ← eq] at lo
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo tendsto_const_nhds ?_ ?_
    · intro n
      refine sub_le_iff_le_add'.mpr ((norm_le_norm_sub_add _ _).trans (add_le_add_left ?_ _))
      simpa only [unit, mul_one, sub_apply] using
        (gainMap (t (ψ n)) (a (ψ n)) - G).le_opNorm (x (ψ n))
    · intro n
      simpa only [unit, mul_one] using G.le_opNorm (x (ψ n))
  obtain ⟨y, φ, hφ, conv, norm, att⟩ :=
    gainMap_subseq excess (x ∘ ψ) (fun n => unit _) fixed
  have mem : y ∈ topInputs G := (mem_topInputs _ _).mpr (by rwa [norm, mul_one])
  exact ⟨s, b, y, ψ ∘ φ, hψ.comp hφ,
    ((continuous_fst.tendsto (s, b)).comp lim).comp hφ.tendsto_atTop,
    ((continuous_snd.tendsto (s, b)).comp lim).comp hφ.tendsto_atTop, conv, ⟨pos, early⟩, endpoint, norm,
    gainMap_exterior excess mem, gainMap_transverse excess mem, att.trans eq⟩

end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.peak_of_terminal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.peak_of_terminal

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.peak_extremizer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.peak_extremizer

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.peak_subseq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.peak_subseq

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.large_peak' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.large_peak
