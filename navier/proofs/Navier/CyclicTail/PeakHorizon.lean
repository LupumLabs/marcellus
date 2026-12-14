import Navier.CyclicTail.ExposureError
import Navier.CyclicTail.PeakFamily
import Navier.CyclicTail.TransientGrowthMetric

/-!
# From finitely many observation times to the true transient peak

The signed grid controls the candidate window. The base grid takes over at
11/20. One strict contraction then suffices for the whole half-line.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

set_option autoImplicit false
noncomputable section

def peakUpper : ℝ := Real.sqrt (309798732 / 299896151)
def peakLower : ℝ := 10159728 / 10000000

/-- Operator inequalities still owed by the numerical replay. -/
structure PeakNodes : Prop where
  signed : ∀ i : ℕ, 35 ≤ i → i ≤ 110 → ‖weightedFlow (i / (200 : ℝ))‖ ≤
    if i ≤ 47 ∨ 65 ≤ i then 10157 / 10000 else 5081 / 5000
  late : ∀ i : ℕ, 22 ≤ i → i ≤ 27 → ‖weightedFlow (i / (40 : ℝ))‖ ≤ 2027 / 2000
  terminal : ‖weightedFlow (7 / 10)‖ ≤ 993 / 1000

theorem peak_rounding : peakLower < peakUpper ∧ peakUpper < 1016375932 / 1000000000 := by
  unfold peakLower peakUpper
  constructor
  · apply Real.lt_sqrt_of_sq_lt
    norm_num
  · rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num

/-- Include both grid endpoints, assigning the last node to the final cell. -/
theorem cell_cover {a b : ℕ} {t n : ℝ} (hn : 0 < n) (hab : a < b)
    (lo : a / n ≤ t) (hi : t ≤ b / n) :
    ∃ i : ℕ, a ≤ i ∧ i < b ∧ t ∈ Set.Icc (i / n) (((i + 1 : ℕ) : ℝ) / n) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : (b : ℝ) / n ≤ t
    · exact ⟨b, by omega, by omega, h, hi⟩
    have ab : a < b := by
      by_contra! le
      exact h ((div_le_div_of_nonneg_right (by exact_mod_cast le) hn.le).trans lo)
    obtain ⟨i, ha, hb, ht⟩ := ih ab (le_of_not_ge h)
    exact ⟨i, ha, by omega, ht⟩

private theorem growth {t d : ℝ} (ht : 0 ≤ t) (hd : t ≤ d) (small : d ≤ 1) :
    ‖weightedFlow t‖ ≤ 1 / (1 - 8849 / 100000 * d) := by
  rw [weightedFlow, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, exposureFlow_const]
  refine (mul_le_mul_of_nonneg_left (exposure_floor _ _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, abs_of_nonneg (by positivity : 0 ≤ t * 20)]
  refine (Real.exp_le_exp.mpr (show _ ≤ 8849 / 100000 * d by linarith)).trans ?_
  exact Real.exp_bound_div_one_sub_of_interval (by linarith) (by linarith)

theorem weightedFlow_add (s t : ℝ) :
    weightedFlow (s + t) = weightedFlow s * weightedFlow t := by
  simp only [weightedFlow, exposureFlow_const, smul_mul_assoc, mul_smul_comm, smul_smul,
    exposureFlow_add, add_div, add_mul, Real.exp_add]
  rw [mul_comm (Real.exp (s / 20))]

theorem weightedFlow_submul (s t : ℝ) :
    ‖weightedFlow (s + t)‖ ≤ ‖weightedFlow s‖ * ‖weightedFlow t‖ := by
  rw [weightedFlow_add]
  exact norm_mul_le _ _

private theorem grid_bound {a b : ℕ} {t c : ℝ} (hab : a < b)
    (lo : (a : ℝ) / 200 ≤ t) (hi : t ≤ (b : ℝ) / 200)
    (nodes : ∀ i : ℕ, a ≤ i → i ≤ b → ‖weightedFlow (i / (200 : ℝ))‖ ≤ c) :
    ‖weightedFlow t‖ ^ 2 ≤ c ^ 2 / (1 - 207698 / 1875 * (1 / 200) ^ 2 / 8) := by
  obtain ⟨i, ha, hb, ht⟩ := cell_cover (by norm_num) hab lo hi
  have width : ((i + 1 : ℕ) : ℝ) / 200 - i / 200 = 1 / 200 := by push_cast; ring
  have bound := cell_bound (ht.1.trans ht.2) (by rw [width]; norm_num)
    (nodes i ha hb.le) (nodes (i + 1) (by omega) hb) ht
  rwa [width] at bound

private theorem PeakNodes.late_bound (h : PeakNodes) {t : ℝ}
    (lo : 11 / 20 ≤ t) (hi : t ≤ 7 / 10) : ‖weightedFlow t‖ < peakLower := by
  obtain ⟨i, ha, hb, ht⟩ := cell_cover (a := 22) (b := 28) (n := 40)
    (by norm_num) (by decide) (by norm_num; linarith) (by norm_num; linarith)
    (t := t)
  have hw : t - i / 40 ≤ 1 / 40 := by
    have := ht.2
    push_cast at this
    linarith
  have step := growth (sub_nonneg.mpr ht.1) hw (by norm_num)
  have bound := (weightedFlow_submul (i / 40) (t - i / 40)).trans
    (mul_le_mul (h.late i ha (by omega)) step (norm_nonneg _) (by norm_num))
  rw [add_sub_cancel] at bound
  exact lt_of_le_of_lt bound (by norm_num [peakLower])

/-- The grid localizes every above-threshold observation before the terminal time.
This also applies to winners at nearby rates after removing the rate tilt. -/
theorem PeakNodes.slab (h : PeakNodes) {t : ℝ} (ht : 0 ≤ t) (hi : t ≤ 7 / 10) :
    ‖weightedFlow t‖ ≤ peakUpper ∧
      (peakLower < ‖weightedFlow t‖ → t ∈ Set.Ioo (47 / 200) (13 / 40)) := by
  suffices split : ‖weightedFlow t‖ < peakLower ∨
      (‖weightedFlow t‖ ≤ peakUpper ∧ t ∈ Set.Ioo (47 / 200) (13 / 40)) by
    rcases split with low | ⟨bound, loc⟩
    · exact ⟨(low.trans peak_rounding.1).le, fun high => (high.not_ge low.le).elim⟩
    exact ⟨bound, fun _ => loc⟩
  by_cases early : t ≤ 7 / 40
  · exact .inl ((growth ht early (by norm_num)).trans_lt (by norm_num [peakLower]))
  by_cases late : 11 / 20 ≤ t
  · exact .inl (h.late_bound late hi)
  have outer {a b : ℕ} (ab : a < b) (lo : a / (200 : ℝ) ≤ t) (up : t ≤ b / (200 : ℝ))
      (start : 35 ≤ a) (stop : b ≤ 110) (side : b ≤ 47 ∨ 65 ≤ a) :
      ‖weightedFlow t‖ < peakLower := by
    have bound := grid_bound (c := 10157 / 10000) ab lo up fun i ha hb => by
      simpa only [if_pos (show i ≤ 47 ∨ 65 ≤ i by omega)] using
        h.signed i (by omega) (by omega)
    by_contra! bad
    exact (pow_le_pow_left₀ (by norm_num [peakLower]) bad 2).not_gt
      (bound.trans_lt (by norm_num [peakLower]))
  by_cases left : t ≤ 47 / 200
  · exact .inl (outer (a := 35) (b := 47) (by decide) (by norm_num; linarith)
      (by norm_num; linarith) (by decide) (by decide) (by decide))
  by_cases right : 13 / 40 ≤ t
  · exact .inl (outer (a := 65) (b := 110) (by decide) (by norm_num; linarith)
      (by norm_num; linarith) (by decide) (by decide) (by decide))
  refine .inr ⟨?_, lt_of_not_ge left, lt_of_not_ge right⟩
  have bound := grid_bound (a := 47) (b := 65) (c := 5081 / 5000) (t := t) (by decide)
    (by norm_num; linarith) (by norm_num; linarith) fun i ha hb => by
      refine (h.signed i (by omega) (by omega)).trans ?_
      split <;> norm_num
  exact Real.le_sqrt_of_sq_le (bound.trans (by norm_num))

/-- Apply the contraction only to a nonnegative remainder. -/
private theorem PeakNodes.extend (h : PeakNodes) {c : ℝ}
    (slab : ∀ s ∈ Set.Icc (0 : ℝ) (7 / 10), ‖weightedFlow s‖ ≤ c)
    (t : ℝ) (ht : 0 ≤ t) : ‖weightedFlow t‖ ≤ c := by
  obtain ⟨n, hn⟩ := exists_nat_gt (t * 10 / 7)
  induction n generalizing t with
  | zero => norm_num at hn; linarith
  | succ n ih =>
    by_cases hi : t ≤ 7 / 10
    · exact slab t ⟨ht, hi⟩
    have rest := ih (t - 7 / 10) (by linarith) (by push_cast at hn; linarith)
    have step := (weightedFlow_submul (7 / 10) (t - 7 / 10)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (h.terminal.trans (by norm_num)))
    rw [add_sub_cancel] at step
    exact step.trans rest

/-- Maximum over time and all real amplitudes in the closed box. -/
def peak : ℝ := sSup {v : ℝ | ∃ t a : ℝ, 0 ≤ t ∧ |a| ≤ 20 ∧
    ‖Real.exp (t / 20) • NormedSpace.exp (t • (-atAmplitude a))‖ = v}

theorem PeakNodes.attained (h : PeakNodes) :
    ∃ t ∈ Set.Icc (0 : ℝ) (7 / 10), ‖weightedFlow t‖ = peak ∧
      ∀ s : ℝ, 0 ≤ s → ‖weightedFlow s‖ ≤ peak := by
  have cont : Continuous (fun s => ‖weightedFlow s‖) := by
    have exp : Continuous (NormedSpace.exp : (Lattice →L[ℝ] Lattice) → _) :=
      continuous_iff_continuousAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).continuousAt
    exact Continuous.norm ((show Continuous (fun s : ℝ => Real.exp (s / 20)) by fun_prop).smul
      (exp.comp (continuous_id.smul continuous_const)))
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 7 / 10)) cont.continuousOn
  have bound := h.extend (c := ‖weightedFlow t‖) (fun s hs => hmax hs)
  have eq : peak = ‖weightedFlow t‖ := by
    rw [peak, family_sup]
    apply IsGreatest.csSup_eq
    exact ⟨⟨t, ht.1, rfl⟩, by rintro _ ⟨s, hs, rfl⟩; exact bound s hs⟩
  rw [eq]
  exact ⟨t, ht, rfl, bound⟩

/-- A finer mesh is needed only inside the open window. The endpoints
are already on the signed grid for every positive subdivision count. -/
theorem PeakNodes.winning_cell (h : PeakNodes) (high : peakLower < peak)
    (m : ℕ) (hm : 0 < m) :
    ∃ (i : ℕ) (t : ℝ), 47 * m ≤ i ∧ i < 65 * m ∧
      t ∈ Set.Icc (i / (200 * (m : ℝ))) (((i + 1 : ℕ) : ℝ) / (200 * m)) ∧
      ‖weightedFlow t‖ = peak := by
  obtain ⟨t, ht, eq, _⟩ := h.attained
  have loc := (h.slab ht.1 ht.2).2 (high.trans_eq eq.symm)
  obtain ⟨i, lo, hi, hcell⟩ := cell_cover (a := 47 * m) (b := 65 * m)
    (n := 200 * (m : ℝ)) (t := t) (by positivity) (by omega)
    (by push_cast; field_simp; linarith only [loc.1])
    (by push_cast; field_simp; linarith only [loc.2])
  exact ⟨i, t, lo, hi, hcell, eq⟩

theorem PeakNodes.upper (h : PeakNodes) : peak ≤ peakUpper := by
  obtain ⟨t, ht, eq, _⟩ := h.attained
  exact eq ▸ (h.slab ht.1 ht.2).1

theorem PeakNodes.metric_gap (h : PeakNodes) {M : Lattice →L[ℝ] Lattice} {m b : ℝ}
    (metric : CommonMetric M m b (1 / 20)) :
    peak < 513 / 500 ∧ 513 / 500 < Real.sqrt (b / m) :=
  ⟨h.upper.trans_lt (peak_rounding.2.trans (by norm_num)),
    metric_twentieth metric.positive metric.selfAdjoint metric.scale
      (metric.dissipation 20 (by norm_num) _)⟩

/-- Localization depends only on the height, independently of its witness. -/
theorem PeakNodes.localize (h : PeakNodes) (low : peakLower < peak) :
    ∀ t a : ℝ, 0 ≤ t → |a| ≤ 20 →
      ‖Real.exp (t / 20) • NormedSpace.exp (t • (-atAmplitude a))‖ = peak →
      |a| = 20 ∧ t ∈ Set.Ioo (47 / 200) (13 / 40) := by
  obtain ⟨_, _, _, bound⟩ := h.attained
  intro t a ht ha atPeak
  have pos : 0 < t := by
    by_contra! hz
    have lt := low.trans_le (atPeak.symm.le.trans (family_le ht ha))
    rw [le_antisymm hz ht, zero_mul, zero_div] at lt
    exact (h.slab le_rfl (by norm_num)).2 lt |>.1.not_ge (by norm_num)
  obtain ⟨amp, eq⟩ := (family_peak_iff bound pos ha).mp atPeak
  refine ⟨amp, ?_⟩
  have high := low.trans_eq eq.symm
  by_cases hi : t ≤ 7 / 10
  · exact (h.slab ht hi).2 high
  have step := (weightedFlow_submul (7 / 10) (t - 7 / 10)).trans
    (mul_le_mul h.terminal ((bound _ (by linarith)).trans h.upper) (norm_nonneg _) (by norm_num))
  rw [add_sub_cancel] at step
  unfold peakLower at high
  linarith only [high, step, peak_rounding.2]

/-- No uniqueness of the maximizing time or of a singular vector is needed. -/
theorem PeakNodes.enclosure (h : PeakNodes)
    (lower : peakLower < ‖weightedFlow (11 / 40)‖) :
    peakLower < peak ∧ peak ≤ peakUpper ∧ peak - peakLower < 403132 / 1000000000 ∧
    ∀ t a : ℝ, 0 ≤ t → |a| ≤ 20 →
      ‖Real.exp (t / 20) • NormedSpace.exp (t • (-atAmplitude a))‖ = peak →
      |a| = 20 ∧ t ∈ Set.Ioo (47 / 200) (13 / 40) := by
  obtain ⟨_, _, _, bound⟩ := h.attained
  have low := lower.trans_le (bound _ (by norm_num))
  refine ⟨low, h.upper, ?_, ?_⟩
  · unfold peakLower
    linarith only [h.upper, peak_rounding.2]
  exact h.localize low

end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.peak_rounding' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.peak_rounding

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.slab' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.slab

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.attained' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.attained

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.upper

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.metric_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.metric_gap

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.enclosure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.enclosure

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.weightedFlow_submul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.weightedFlow_submul

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.localize' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.localize
