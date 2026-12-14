import Navier.Analysis.PeakCell
import Navier.CyclicTail.PeakExtremizer
import Navier.CyclicTail.PeakRate

/-!
# Two endpoint tests for a global peak branch

At a positive winning time every norming input has the requested Rayleigh
quotient at both ends of its orbit. A single violation excludes a time,
even at a tie. Ordering of winners then traps a whole rate interval.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open Set ContinuousLinearMap Navier.Analysis.PeakCell
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {r t : ℝ}

/-- Both tests use the original weighted flow at rate 1/20. -/
theorem RatePeakTime.rayleigh (ht : RatePeakTime r t) (pos : 0 < t)
    {x : Lattice} (hx : ‖x‖ = 1) (top : ‖weightedFlow t x‖ = ‖weightedFlow t‖) :
    ⟪x, atAmplitude 20 x⟫_ℝ = r ∧
      ⟪weightedFlow t x, atAmplitude 20 (weightedFlow t x)⟫_ℝ = r * ‖weightedFlow t x‖ ^ 2 := by
  let w (s : ℝ) := Real.exp ((r - 1 / 20) * s)
  have localMax : IsLocalMax (fun s => w s ^ 2 * ‖weightedFlow s x‖ ^ 2) t := by
    refine IsMaxOn.isLocalMax (s := Ici (0 : ℝ)) ?_ (Ici_mem_nhds pos)
    intro s hs
    have le := Real.exp_le_exp.mpr (ht.2 s hs)
    simp only [rateScore, Real.exp_add, Real.exp_log (weightedFlow_pos _)] at le
    change w s ^ 2 * _ ≤ w t ^ 2 * _
    rw [← mul_pow, ← mul_pow, top]
    refine pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) ?_ 2
    exact (mul_le_mul_of_nonneg_left (by simpa [hx] using (weightedFlow s).le_opNorm x)
      (Real.exp_pos _).le).trans le
  have d := ((hasDerivAt_id' t).div_const 20).exp
  have left : HasDerivAt (fun s => weightedFlow s x)
      ((1 / 20 : ℝ) • weightedFlow t x - weightedFlow t (atAmplitude 20 x)) t := by
    refine (d.smul ((hasDerivAt_exp_smul_const (-atAmplitude 20) t).clm_apply
      (hasDerivAt_const t x))).congr_deriv ?_
    simp only [weightedFlow, mul_apply_eq_comp, neg_apply, map_neg, smul_apply, map_zero, add_zero]
    module
  have right : HasDerivAt (fun s => weightedFlow s x)
      ((1 / 20 : ℝ) • weightedFlow t x - atAmplitude 20 (weightedFlow t x)) t := by
    refine (d.smul ((hasDerivAt_exp_smul_const' (-atAmplitude 20) t).clm_apply
      (hasDerivAt_const t x))).congr_deriv ?_
    simp only [weightedFlow, mul_apply_eq_comp, neg_apply, smul_apply, map_smul, map_zero, add_zero]
    module
  have dw := (((hasDerivAt_id' t).const_mul (r - 1 / 20)).exp.pow 2)
  have e := localMax.hasDerivAt_eq_zero (dw.mul left.norm_sq)
  have f := localMax.hasDerivAt_eq_zero (dw.mul right.norm_sq)
  have mem := (mem_topInputs (weightedFlow t) x).mpr (by rw [top, hx, mul_one])
  rw [topInputs, Module.End.mem_eigenspace_iff] at mem
  change adjoint (weightedFlow t) (weightedFlow t x) = _ at mem
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    ← adjoint_inner_left, mem, real_inner_smul_left, top] at e
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at f
  have nz := (pow_pos (Real.exp_pos ((r - 1 / 20) * t)) 2).ne'
  constructor
  · apply mul_left_cancel₀ (pow_pos (weightedFlow_pos t) 2).ne'
    apply mul_left_cancel₀ nz
    norm_num at e
    linarith only [e]
  · apply mul_left_cancel₀ nz
    norm_num at f
    linarith only [f]

/-- One witness suffices. Neither a common sign nor simplicity is required. -/
def RayleighMiss (r t : ℝ) : Prop :=
  ∃ x : Lattice, ‖x‖ = 1 ∧ ‖weightedFlow t x‖ = ‖weightedFlow t‖ ∧
    (⟪x, atAmplitude 20 x⟫_ℝ ≠ r ∨
     ⟪weightedFlow t x, atAmplitude 20 (weightedFlow t x)⟫_ℝ ≠ r * ‖weightedFlow t x‖ ^ 2)

theorem RayleighMiss.excludes (h : RayleighMiss r t) (pos : 0 < t) : ¬ RatePeakTime r t := by
  obtain ⟨x, hx, top, miss⟩ := h
  intro ht
  obtain ⟨left, right⟩ := ht.rayleigh pos hx top
  exact miss.elim (· left) (· right)

/-- A quadratic test on high inputs. The Gram residual penalty vanishes on
the norming space. The trial eigenvalue need only span the high band. -/
theorem RayleighMiss.of_form {lo hi : ℝ} (low : lo ≤ ‖weightedFlow t‖ ^ 2)
    (high : ‖weightedFlow t‖ ^ 2 ≤ hi)
    (test : ∀ m ∈ Icc lo hi, ∃ a b c : ℝ, ∀ x : Lattice, ‖x‖ = 1 →
      exterior 2 x = x → lo ≤ ‖weightedFlow t x‖ ^ 2 →
      c * ‖adjoint (weightedFlow t) (weightedFlow t x) - m • x‖ ^ 2 <
        a * (⟪x, atAmplitude 20 x⟫_ℝ - r) +
        b * (⟪weightedFlow t x, atAmplitude 20 (weightedFlow t x)⟫_ℝ -
          r * ‖weightedFlow t x‖ ^ 2)) :
    RayleighMiss r t := by
  obtain ⟨x, hx, ext, top⟩ := gainMap_attained t 20
  change ‖weightedFlow t x‖ = ‖weightedFlow t‖ at top
  obtain ⟨a, b, c, cert⟩ := test _ ⟨low, high⟩
  have strict := cert x hx ext (by rwa [top])
  have mem := (mem_topInputs (weightedFlow t) x).mpr (by rw [top, hx, mul_one])
  rw [topInputs, Module.End.mem_eigenspace_iff] at mem
  change adjoint (weightedFlow t) (weightedFlow t x) = _ at mem
  refine ⟨x, hx, top, or_iff_not_imp_left.mpr fun h e => ?_⟩
  simp [mem, not_not.mp h, e] at strict

/-- Removing the tilt costs at most the rate radius times the slab width
in log gain. The rounded witness still clears the original grid cutoff. -/
theorem RatePeakTime.above_cutoff (ht : RatePeakTime r t)
    (rate : r ∈ Icc (0.0499986 : ℝ) 0.0500014) (early : t ≤ 7 / 10)
    (high : 1.0159738 ≤ ‖weightedFlow 0.27609‖) :
    peakLower < ‖weightedFlow t‖ := by
  have loss : |(r - 1 / 20) * (0.27609 - t)| ≤ 0.0000014 * (7 / 10) := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith only [rate.1], by linarith only [rate.2]⟩)
      (abs_le.mpr ⟨by linarith only [early], by linarith only [ht.1]⟩) (abs_nonneg _)
      (by norm_num)
  have le := ht.2 0.27609 (by norm_num)
  unfold rateScore at le
  have adj : Real.exp (-0.0000014 * (7 / 10) + Real.log ‖weightedFlow 0.27609‖)
      ≤ Real.exp (Real.log ‖weightedFlow t‖) :=
    Real.exp_le_exp.mpr (by linarith only [le, (abs_le.mp loss).1])
  rw [Real.exp_add, Real.exp_log (weightedFlow_pos _), Real.exp_log (weightedFlow_pos _)] at adj
  exact lt_of_lt_of_le (by norm_num [peakLower])
    ((mul_le_mul (Real.add_one_le_exp (-0.0000014 * (7 / 10))) high
      (by norm_num) (Real.exp_pos _).le).trans adj)

/-- Check the early side only at the lower rate and the late side only
at the upper rate. Height comparisons and Rayleigh misses both suffice. -/
theorem PeakNodes.bracket (h : PeakNodes)
    (high : 1.0159738 ≤ ‖weightedFlow 0.27609‖)
    (left : ∀ t ∈ Ioo (47 / 200 : ℝ) 0.27608, peakLower < ‖weightedFlow t‖ →
      ¬ RatePeakTime 0.0499986 t)
    (right : ∀ t ∈ Ioo (0.27610 : ℝ) (13 / 40), peakLower < ‖weightedFlow t‖ →
      ¬ RatePeakTime 0.0500014 t)
    (rate : r ∈ Ioo (0.0499986 : ℝ) 0.0500014) (ht : RatePeakTime r t) :
    t ∈ Ioo (0.27608 : ℝ) 0.27610 := by
  have pos : (0 : ℝ) < 7 / 10 := by norm_num
  obtain ⟨a, ha, wa⟩ := ratePeakTime_exists pos
    (rate_terminal h.terminal (show (0.0499986 : ℝ) < 3 / 50 by norm_num))
  obtain ⟨b, hb, wb⟩ := ratePeakTime_exists pos
    (rate_terminal h.terminal (show (0.0500014 : ℝ) < 3 / 50 by norm_num))
  have above := wa.above_cutoff (left_mem_Icc.mpr (by norm_num)) ha.2 high
  have below := wb.above_cutoff (right_mem_Icc.mpr (by norm_num)) hb.2 high
  have lo := ((h.slab ha.1 ha.2).2 above).1
  have hi := ((h.slab hb.1 hb.2).2 below).2
  have ap := wa.pos_of_rayleigh (by norm_num)
  have tp := ht.pos_of_rayleigh (by linarith only [rate.1])
  constructor
  · refine lt_of_le_of_lt (le_of_not_gt fun lt => ?_) (wa.strictMono ht rate.1 ap)
    exact left a ⟨lo, lt⟩ above wa
  · refine lt_of_lt_of_le (ht.strictMono wb rate.2 tp) (le_of_not_gt fun lt => ?_)
    exact right b ⟨lt, hi⟩ below wb

/-- The sector comparison is local in time and needed only above the cutoff. -/
structure PeakCellComparison (μ : ℝ → ℝ) : Prop where
  high : 1.0159738 ^ 2 ≤ μ 0.27609
  positive : ∀ t ∈ Icc (0.27608 : ℝ) 0.27610, 0 < μ t
  included : ∀ t ∈ Icc (0.27608 : ℝ) 0.27610, μ t ≤ ‖weightedFlow t‖ ^ 2
  rivals : ∀ t ∈ Ioo (0.27608 : ℝ) 0.27610, peakLower < ‖weightedFlow t‖ →
    ‖weightedFlow t‖ ^ 2 ≤ μ t

variable {μ : ℝ → ℝ}

private theorem PeakCellComparison.center (h : PeakCellComparison μ) :
    1.0159738 ≤ ‖weightedFlow 0.27609‖ :=
  le_of_sq_le_sq (h.high.trans (h.included _ ⟨by norm_num, by norm_num⟩)) (norm_nonneg _)

private theorem PeakCellComparison.transfer (h : PeakCellComparison μ)
    (rate : r ∈ Ioo (0.0499986 : ℝ) 0.0500014) (ht : RatePeakTime r t)
    (mem : t ∈ Ioo (0.27608 : ℝ) 0.27610) :
    IsMaxOn (tilt (fun s => Real.log (μ s) / 2) (r - 1 / 20)) (Icc 0.27608 0.27610) t := by
  have above := ht.above_cutoff (Ioo_subset_Icc_self rate) (by linarith only [mem.2]) h.center
  have upper := Real.log_le_log (pow_pos (weightedFlow_pos t) 2) (h.rivals t mem above)
  intro s hs
  have lower := Real.log_le_log (h.positive s hs) (h.included s hs)
  have win := ht.2 s (by linarith only [hs.1])
  rw [Real.log_pow, Nat.cast_ofNat] at lower upper
  unfold rateScore at win
  change Real.log (μ s) / 2 + (r - 1 / 20) * s ≤ Real.log (μ t) / 2 + (r - 1 / 20) * t
  linarith only [lower, upper, win]

/-- The first derivative is the unique global time. Its derivative is the
reciprocal of the sector's negative log curvature at that time. -/
theorem PeakNodes.global_continuation (h : PeakNodes) (cmp : PeakCellComparison μ)
    (cell : Certificate (fun t => Real.log (μ t) / 2) 0.27608 0.27610 0.27609 0.00000344 0.49)
    (lower : ∀ t ∈ Icc (0.27608 : ℝ) 0.27610,
      -1 ≤ deriv (deriv (fun s => Real.log (μ s) / 2)) t)
    (left : ∀ t ∈ Ioo (47 / 200 : ℝ) 0.27608, peakLower < ‖weightedFlow t‖ →
      ¬ RatePeakTime 0.0499986 t)
    (right : ∀ t ∈ Ioo (0.27610 : ℝ) (13 / 40), peakLower < ‖weightedFlow t‖ →
      ¬ RatePeakTime 0.0500014 t)
    (rate : r ∈ Ioo (0.0499986 : ℝ) 0.0500014) :
    (∃! t, RatePeakTime r t) ∧ DifferentiableAt ℝ logRatePeak r ∧
      deriv logRatePeak r ∈ Ioo (0.27608 : ℝ) 0.27610 ∧
      RatePeakTime r (deriv logRatePeak r) ∧
      HasDerivAt (deriv logRatePeak)
        (-deriv (deriv (fun s => Real.log (μ s) / 2)) (deriv logRatePeak r))⁻¹ r ∧
      deriv (deriv logRatePeak) r ∈ Icc 1 (100 / 49) := by
  obtain ⟨T, spec⟩ := peak_cell_continuation cell lower
  have shift (q : ℝ) (hq : q ∈ Ioo (0.0499986 : ℝ) 0.0500014) :
      |q - 1 / 20| < 0.0000014 :=
    abs_lt.mpr ⟨by linarith only [hq.1], by linarith only [hq.2]⟩
  have branch (q : ℝ) (hq : q ∈ Ioo (0.0499986 : ℝ) 0.0500014) :
      (∃! t, RatePeakTime q t) ∧ RatePeakTime q (T (q - 1 / 20)) ∧
      HasDerivAt logRatePeak (T (q - 1 / 20)) q := by
    obtain ⟨v, _, uniq⟩ := cell.unique (peak_cell_margin (shift q hq))
    obtain ⟨inside, win, _⟩ := spec _ (shift q hq)
    have only (t : ℝ) (ht : RatePeakTime q t) : t = T (q - 1 / 20) := by
      have mem := h.bracket cmp.center left right hq ht
      exact (uniq t ⟨Ioo_subset_Icc_self mem, cmp.transfer hq ht mem⟩).trans
        (uniq _ ⟨Ioo_subset_Icc_self inside, win⟩).symm
    obtain ⟨a, b, ha, hb, da, db⟩ := ratePeak_derivatives (by norm_num)
      (rate_terminal h.terminal (show q < 3 / 50 by linarith only [hq.2]))
    have peakAt : RatePeakTime q (T (q - 1 / 20)) := (only a ha.1) ▸ (show RatePeakTime q a from ha.1)
    refine ⟨⟨_, peakAt, only⟩, peakAt, ?_⟩
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp), only a ha.1] at da
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp), only b hb.1] at db
    exact hasDerivAt_iff_tendsto_slope_left_right.mpr ⟨da, db⟩
  obtain ⟨unique, win, d⟩ := branch r rate
  obtain ⟨inside, _, dt, bound⟩ := spec _ (shift r rate)
  have second : HasDerivAt (deriv logRatePeak) (deriv T (r - 1 / 20)) r := by
    have comp := dt.differentiableAt.hasDerivAt.comp r ((hasDerivAt_id' r).sub_const (1 / 20))
    rw [mul_one] at comp
    apply comp.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.eventually_mem rate] with q hq
    exact (branch q hq).2.2.deriv
  rw [d.deriv, second.deriv]
  exact ⟨unique, d.differentiableAt, inside, win, second.congr_deriv dt.deriv, bound⟩

end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.RatePeakTime.rayleigh' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.RatePeakTime.rayleigh

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.RayleighMiss.excludes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.RayleighMiss.excludes

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.RayleighMiss.of_form' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.RayleighMiss.of_form

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.RatePeakTime.above_cutoff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.RatePeakTime.above_cutoff

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.bracket' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.bracket

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.global_continuation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.global_continuation
