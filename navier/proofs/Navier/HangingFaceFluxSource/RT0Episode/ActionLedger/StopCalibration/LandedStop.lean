import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Unique
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Display

/-! # Lost smoothness and an interior stop in the landed class

Three landed unit cells in the RT₀ model, all wet on the unit square:

* amount `1`, first column `(10, 10, 1, 1)`, second `(1, 1, 0, 0)`: net-free traces, constant mass
  `1`, form `101 v₁² + 20 v₁v₂ + v₂²`;
* amount `1`, first column `(-36, -44, 4, -4)`, second `(1, 1, 0, 0)`: mass `1 + 16x₁`, form
  `(40v₁ - v₂)² + (32/3) v₁²`;
* amount `17`, first column `(-44, -36, -4, 4)`, second `(1, 1, 0, 0)`: mass `17 - 16x₁`, the same
  form.

On the unit square the landed action is the form `a v₁² + 2b v₁v₂ + c v₂²` with
`a = 101 + (4832/3) k`, `b = 10 - 40k`, `c = 1 + k`, `k = 1/(1 + 16x₁) + 1/(17 - 16x₁)`: the
three-cell metric of `Interior` with its rank-one forms made definite by `(32/3) v₁²`, which
`Display.displayed_iff` allows. The analysis of `Interior` carries over. For `T = 1`, `τ = 1/2` and
level `x₁ + x₂ = 2` there is a unique minimizer over landed competitors (absolutely continuous from
`(0, 0)` in the unit square with forward rates, the contact at `1/2` and integrable landed action);
it holds `x₂ = 1/2` with zero rate while `x₁` crosses `[x₀, 1 - x₀]` inside the open square, and its
velocity is not differentiable when it lands on that segment, at an interior time of the first slab.
So lost smoothness and interior stops both occur in the landed class.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.LandedStop

open PotentialLower (Coord rate AC Cell action)
open Slope Route
open Interior (weight weight_eq weight_symm weight_bounds weight_pos weight_strictAntiOn
  weight_continuousOn weight_zero weight_half ib ic)
open Navier.HangingFaceFlux.RepairContract.OldOptimum (Faces)

noncomputable section

/-! ## The landed cells -/

/-- Three unit cells; see the module summary. -/
def landedCells : Fin 3 → Cell :=
  ![⟨ActiveControls.unitSquare 0, 1, ⟨10, 10, 1, 1⟩, ⟨1, 1, 0, 0⟩⟩,
    ⟨ActiveControls.unitSquare 0, 1, ⟨-36, -44, 4, -4⟩, ⟨1, 1, 0, 0⟩⟩,
    ⟨ActiveControls.unitSquare 0, 17, ⟨-44, -36, -4, 4⟩, ⟨1, 1, 0, 0⟩⟩]

theorem landed_mass (x : Coord) :
    (landedCells 0).mass x = 1 ∧ (landedCells 1).mass x = 1 + 16 * x.1 ∧
      (landedCells 2).mass x = 17 - 16 * x.1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [landedCells, Cell.mass, Cell.faces, ActiveControls.unitSquare,
      Navier.HangingFaceFlux.RepairContract.OldOptimum.Faces.net] <;> ring

theorem landed_wet {x : Coord} (hx : x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (i : Fin 3) :
    0 < (landedCells i).mass x := by
  obtain ⟨m₀, m₁, m₂⟩ := landed_mass x
  have h₁ := hx.1.1
  have h₂ := hx.1.2
  fin_cases i
  · change 0 < (landedCells 0).mass x
    rw [m₀]
    norm_num
  · change 0 < (landedCells 1).mass x
    rw [m₁]
    linarith
  · change 0 < (landedCells 2).mass x
    rw [m₂]
    linarith

/-- `a = 101 + (4832/3) k`. -/
def la (x : ℝ) : ℝ := 101 + 4832 / 3 * weight x

/-- The landed action is the form `[[a, b], [b, c]]` with `b = 10 - 40k`, `c = 1 + k`. -/
theorem landed_action_eq {x : Coord} (hx : x.1 ∈ Icc (0 : ℝ) 1) (v : Coord) :
    action landedCells x v = form la ib ic x v := by
  have h₁ : 1 + 16 * x.1 ≠ 0 := by linarith [hx.1]
  have h₂ : 17 - 16 * x.1 ≠ 0 := by linarith [hx.2]
  obtain ⟨m₀, m₁, m₂⟩ := landed_mass x
  simp only [action, Fin.sum_univ_three, m₀, m₁, m₂]
  simp only [landedCells, Cell.quadratic, PhaseLift.cellQuadratic, Cell.faces,
    ActiveControls.unitSquare, Navier.HangingFaceFlux.RepairContract.OldOptimum.Faces.meanSq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, form, la, ib, ic, weight]
  field_simp
  ring

/-- The threshold as a function of `k`: `B(k) = (10 - 40k)/√(101 + (4832/3)k)`. -/
def thresholdK (k : ℝ) : ℝ := threshold (101 + 4832 / 3 * k) (10 - 40 * k)

/-- The release threshold `B(k(x))`. -/
def release (x : ℝ) : ℝ := thresholdK (weight x)

/-- The calibrated slope `u_s(x)`. -/
def stopSlope (s x : ℝ) : ℝ := slope (la x) (ib x) (ic x) s

/-- `φ_s(x) = min_{u ≥ 0} (F(x, u) - su)`. -/
def stopCost (s x : ℝ) : ℝ := cost (la x) (ib x) (ic x) s

/-! ## Coefficients and the threshold -/

theorem elliptic {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : Elliptic (la x) (ib x) (ic x) := by
  have k := weight_pos hx
  refine ⟨by unfold la; positivity, ?_⟩
  unfold la ib ic
  nlinarith

/-- `ac - b² = 1 + (7535/3) k + (32/3) k²`. -/
theorem det_eq (x : ℝ) :
    la x * ic x - ib x ^ 2 = 1 + 7535 / 3 * weight x + 32 / 3 * weight x ^ 2 := by
  unfold la ib ic
  ring

theorem thresholdK_hasDerivAt {k : ℝ} (hk : 0 ≤ k) :
    HasDerivAt thresholdK ((2 * (101 + 4832 / 3 * k) * (-40) - (10 - 40 * k) * (4832 / 3)) /
      (2 * (101 + 4832 / 3 * k) * Real.sqrt (101 + 4832 / 3 * k))) k := by
  have ha : HasDerivAt (fun k : ℝ => 101 + 4832 / 3 * k) (4832 / 3) k := by
    simpa using ((hasDerivAt_id' k).const_mul (4832 / 3 : ℝ)).const_add 101
  have hb : HasDerivAt (fun k : ℝ => 10 - 40 * k) (-40) k := by
    simpa using ((hasDerivAt_id' k).const_mul (40 : ℝ)).const_sub 10
  exact threshold_hasDerivAt ha hb (by positivity : (0 : ℝ) < 101 + 4832 / 3 * k)

theorem thresholdK_strictAntiOn : StrictAntiOn thresholdK (Ici 0) := by
  have cont : ContinuousOn thresholdK (Ici 0) := fun k hk =>
    (thresholdK_hasDerivAt hk).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) cont fun k hk => ?_
  rw [interior_Ici] at hk
  have hk' : (0 : ℝ) ≤ k := le_of_lt hk
  rw [(thresholdK_hasDerivAt hk').deriv]
  have p := Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 101 + 4832 / 3 * k)
  exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)

theorem release_strictMonoOn : StrictMonoOn release (Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  have kx := (weight_pos ⟨hx.1, hx.2.trans (by norm_num)⟩).le
  have ky := (weight_pos ⟨hy.1, hy.2.trans (by norm_num)⟩).le
  exact thresholdK_strictAntiOn (show (0 : ℝ) ≤ weight y from ky)
    (show (0 : ℝ) ≤ weight x from kx) (weight_strictAntiOn hx hy hxy)

theorem release_continuousOn : ContinuousOn release (Icc 0 1) := by
  have hw := weight_continuousOn
  refine ContinuousOn.div (continuousOn_const.sub (continuousOn_const.mul hw))
    (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add (continuousOn_const.mul hw)))
    fun x hx => (Real.sqrt_pos.2 (by linarith [weight_pos hx])).ne'

theorem release_symm (x : ℝ) : release (1 - x) = release x := by
  rw [release, release, weight_symm]

theorem release_eq (x : ℝ) : release x = threshold (la x) (ib x) := rfl

theorem release_zero_bounds : release 0 < 0 ∧ release 0 ^ 2 < 1 := by
  have e : release 0 = (10 - 40 * (18 / 17)) / Real.sqrt (101 + 4832 / 3 * (18 / 17)) := by
    rw [release, weight_zero]
    rfl
  have p := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 101 + 4832 / 3 * (18 / 17))
  rw [e]
  constructor
  · exact div_neg_of_neg_of_pos (by norm_num) p
  · rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num

theorem release_half_pos : 0 < release (1 / 2) := by
  have e : release (1 / 2) = (10 - 40 * (2 / 9)) / Real.sqrt (101 + 4832 / 3 * (2 / 9)) := by
    rw [release, weight_half]
    rfl
  rw [e]
  exact div_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num))

/-! ## The central stopped interval -/

theorem stopSlope_symm (s x : ℝ) : stopSlope s (1 - x) = stopSlope s x := by
  simp only [stopSlope, la, ib, ic, weight_symm]

theorem sq_lt_ic {s x : ℝ} (hs : s ^ 2 < 1) (hx : x ∈ Icc (0 : ℝ) 1) : s ^ 2 < ic x := by
  unfold ic
  linarith [weight_pos hx]

theorem central_stop {s : ℝ} (lo : release 0 < s) (hi : s ≤ 0) :
    ∃ x₀ ∈ Ioo (0 : ℝ) (1 / 2), release x₀ = s ∧
      ∀ x ∈ Icc (0 : ℝ) 1, stopSlope s x = 0 ↔ x ∈ Icc x₀ (1 - x₀) := by
  have hs : s ^ 2 < 1 := by
    have := release_zero_bounds.2
    nlinarith [release_zero_bounds.1]
  have mem : s ∈ Ioo (release 0) (release (1 / 2)) := ⟨lo, hi.trans_lt release_half_pos⟩
  obtain ⟨x₀, hx₀, e⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (release_continuousOn.mono (Icc_subset_Icc le_rfl (by norm_num))) mem
  refine ⟨x₀, hx₀, e, fun x hx => ?_⟩
  have m₀ : x₀ ∈ Icc (0 : ℝ) (1 / 2) := ⟨hx₀.1.le, hx₀.2.le⟩
  have zero_iff {y : ℝ} (hy : y ∈ Icc (0 : ℝ) (1 / 2)) : stopSlope s y = 0 ↔ x₀ ≤ y := by
    have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans (by norm_num)⟩
    rw [stopSlope, (elliptic hy').slope_eq_zero_iff (sq_lt_ic hs hy'), ← release_eq, ← e]
    exact release_strictMonoOn.le_iff_le m₀ hy
  rcases le_total x (1 / 2) with h | h
  · rw [zero_iff ⟨hx.1, h⟩]
    constructor
    · intro h'
      exact ⟨h', by linarith [hx₀.2]⟩
    · exact fun h' => h'.1
  · rw [← stopSlope_symm, zero_iff ⟨by linarith [hx.2], by linarith⟩]
    constructor
    · intro h'
      exact ⟨by linarith [hx₀.2], by linarith⟩
    · intro h'
      linarith [h'.2]

/-! ## The total rise -/

theorem stopSlope_zero (x : ℝ) :
    stopSlope 0 x = max 0 ((40 * weight x - 10) / (1 + weight x)) := by
  simp only [stopSlope, Slope.slope, Slope.root, ib, ic, zero_mul, zero_div, add_zero]
  congr 1
  ring

theorem stopSlope_zero_ge {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 8) ∪ Icc (7 / 8) 1) :
    290 / 71 ≤ stopSlope 0 x := by
  have key {y : ℝ} (hy : y ∈ Icc (0 : ℝ) (1 / 8)) : 290 / 71 ≤ stopSlope 0 y := by
    have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans (by norm_num)⟩
    have k : 20 / 51 ≤ weight y := by
      unfold weight
      have a : 1 / 3 ≤ 1 / (1 + 16 * y) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith [hy.1])]
        linarith [hy.2]
      have b : 1 / 17 ≤ 1 / (17 - 16 * y) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith [hy.2])]
        linarith [hy.1]
      linarith
    rw [stopSlope_zero]
    refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ (by linarith [weight_pos hy'])]
    linarith
  rcases hx with h | h
  · exact key h
  · rw [← sub_sub_cancel 1 x, stopSlope_symm]
    exact key ⟨by linarith [h.2], by linarith [h.1]⟩

theorem stop_admissible {s : ℝ} (hs : s ^ 2 < 1) : Admissible la ib ic s where
  ca := continuousOn_const.add (continuousOn_const.mul weight_continuousOn)
  cb := continuousOn_const.sub (continuousOn_const.mul weight_continuousOn)
  cc := continuousOn_const.add weight_continuousOn
  elliptic := fun _ hx => elliptic hx
  below := fun _ hx => sq_lt_ic hs hx

theorem stopSlope_continuousOn {s : ℝ} (hs : s ^ 2 < 1) :
    ContinuousOn (stopSlope s) (Icc 0 1) :=
  (stop_admissible hs).slope_continuousOn

theorem rise_zero : 145 / 142 ≤ ∫ x in (0 : ℝ)..1, stopSlope 0 x := by
  have cont := stopSlope_continuousOn (s := 0) (by norm_num)
  have ii (p q : ℝ) (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p ≤ q) :
      IntervalIntegrable (stopSlope 0) volume p q :=
    (cont.mono (Icc_subset_Icc hp hq)).intervalIntegrable_of_Icc hpq
  have g₁ : 290 / 71 * (1 / 8 - 0) ≤ ∫ x in (0 : ℝ)..1 / 8, stopSlope 0 x := by
    have := intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (ii 0 (1 / 8) le_rfl (by norm_num) (by norm_num)) fun x hx =>
        stopSlope_zero_ge (Or.inl hx)
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
  have g₂ : 0 ≤ ∫ x in (1 / 8 : ℝ)..7 / 8, stopSlope 0 x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ => le_max_left _ _
  have g₃ : 290 / 71 * (1 - 7 / 8) ≤ ∫ x in (7 / 8 : ℝ)..1, stopSlope 0 x := by
    have := intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (ii (7 / 8) 1 (by norm_num) le_rfl (by norm_num)) fun x hx =>
        stopSlope_zero_ge (Or.inr hx)
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 (1 / 8) le_rfl (by norm_num)
      (by norm_num)) (ii (1 / 8) 1 (by norm_num) le_rfl (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (1 / 8) (7 / 8) (by norm_num)
      (by norm_num) (by norm_num)) (ii (7 / 8) 1 (by norm_num) le_rfl (by norm_num))]
  linarith

theorem rise_release_zero : ∫ x in (0 : ℝ)..1, stopSlope (release 0) x = 0 := by
  have hs := release_zero_bounds.2
  refine (intervalIntegral.integral_congr fun x hx => ?_).trans intervalIntegral.integral_zero
  rw [uIcc_of_le zero_le_one] at hx
  rw [stopSlope, (elliptic hx).slope_eq_zero_iff (sq_lt_ic hs hx), ← release_eq]
  rcases le_total x (1 / 2) with h | h
  · exact release_strictMonoOn.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨hx.1, h⟩ hx.1
  · rw [← release_symm x]
    exact release_strictMonoOn.monotoneOn ⟨le_rfl, by norm_num⟩
      ⟨by linarith [hx.2], by linarith⟩ (by linarith [hx.2])

theorem exists_unit_rise :
    ∃ s ∈ Ioo (release 0) 0, ∫ x in (0 : ℝ)..1, stopSlope s x = 1 := by
  obtain ⟨neg, sq⟩ := release_zero_bounds
  have below : ∀ s ∈ Icc (release 0) 0, ∀ x ∈ Icc (0 : ℝ) 1, s ^ 2 < ic x := by
    intro s hs x hx
    have : s ^ 2 ≤ release 0 ^ 2 := by nlinarith [hs.1, hs.2]
    exact sq_lt_ic (this.trans_lt sq) hx
  have cont := rise_continuousOn (s₀ := release 0) (s₁ := 0)
    (continuousOn_const.add (continuousOn_const.mul weight_continuousOn))
    (continuousOn_const.sub (continuousOn_const.mul weight_continuousOn))
    (continuousOn_const.add weight_continuousOn) (fun _ hx => elliptic hx) below
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc neg.le cont
    (show (1 : ℝ) ∈ Icc (∫ x in (0 : ℝ)..1, slopeAt la ib ic (release 0) x)
      (∫ x in (0 : ℝ)..1, slopeAt la ib ic 0 x) from ⟨by
        change (1 : ℝ) ≥ ∫ x in (0 : ℝ)..1, stopSlope (release 0) x
        rw [rise_release_zero]
        norm_num, by
        change (1 : ℝ) ≤ ∫ x in (0 : ℝ)..1, stopSlope 0 x
        linarith [rise_zero]⟩)
  change ∫ x in (0 : ℝ)..1, stopSlope s x = 1 at e
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 fun h => ?_, lt_of_le_of_ne hs.2 fun h => ?_⟩, e⟩
  · rw [← h, rise_release_zero] at e
    norm_num at e
  · rw [h] at e
    linarith [rise_zero]

theorem half_rise {s : ℝ} (hs : s ^ 2 < 1) (rise : ∫ x in (0 : ℝ)..1, stopSlope s x = 1) :
    ∫ x in (0 : ℝ)..1 / 2, stopSlope s x = 1 / 2 := by
  have cont := stopSlope_continuousOn hs
  have i₁ := (cont.mono (Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable_of_Icc
    (μ := volume) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have i₂ := (cont.mono (Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable_of_Icc
    (μ := volume) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have mirror : ∫ x in (1 / 2 : ℝ)..1, stopSlope s x = ∫ x in (0 : ℝ)..1 / 2, stopSlope s x := by
    have e := intervalIntegral.integral_comp_sub_left (fun x => stopSlope s x)
      (a := 1 / 2) (b := 1) (1 : ℝ)
    simp only [stopSlope_symm] at e
    rw [e]
    norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals i₁ i₂, mirror] at rise
  linarith

/-! ## The landed lower bound -/

/-- Lower bound in the landed class. For `B(k(0)) < s ≤ 0`, every absolutely continuous path from
`(0, 0)` on `[0, 1]` in the unit square with forward rates, meeting `x₁ + x₂ = 2` at time `1/2`,
with integrable landed action, has landed action at least `2 (∫₀¹ φ_s + s)²`. -/
theorem landed_lower {s : ℝ} (lo : release 0 < s) (hi : s ≤ 0) {r : ℝ → Coord}
    (hr : AC r 0 1) (start : r 0 = (0, 0))
    (states : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (forward : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2)
    (hit : (r (1 / 2)).1 + (r (1 / 2)).2 = 2)
    (finite : IntegrableOn (fun t => action landedCells (r t) (rate r t)) (Ioc 0 1)) :
    2 * ((∫ x in (0 : ℝ)..1, stopCost s x) + s) ^ 2 ≤
      ∫ t in (0 : ℝ)..1, action landedCells (r t) (rate r t) := by
  have hs : s ^ 2 < 1 := by
    have := release_zero_bounds.2
    nlinarith [release_zero_bounds.1]
  have h := stop_admissible hs
  set E := fun t => action landedCells (r t) (rate r t) with hE
  have half : r (1 / 2) = (1, 1) := by
    have m := states (1 / 2) (by norm_num)
    exact Prod.ext (by linarith [m.1.2, m.2.2]) (by linarith [m.1.2, m.2.2])
  have eqForm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : E t = form la ib ic (r t) (rate r t) :=
    landed_action_eq (states t ht).1 _
  have Enonneg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ E t := by
    rw [eqForm t ht]
    have hx := (states t ht).1
    exact form_nonneg (elliptic hx).pos (elliptic hx).det _
  have sub : uIcc (0 : ℝ) (1 / 2) ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl (by norm_num)
  have finL : IntegrableOn E (Ioc 0 (1 / 2)) :=
    finite.mono_set (Ioc_subset_Ioc le_rfl (by norm_num))
  have finR : IntegrableOn E (Ioc (1 / 2) 1) :=
    finite.mono_set (Ioc_subset_Ioc (by norm_num) le_rfl)
  have formFin : IntegrableOn (fun t => form la ib ic (r t) (rate r t)) (Ioc 0 (1 / 2)) :=
    IntegrableOn.congr_fun finL (fun t ht => eqForm t ⟨ht.1.le, ht.2.trans (by norm_num)⟩)
      measurableSet_Ioc
  have costGe (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 1 ≤ stopCost s x := by
    refine le_trans ?_ ((elliptic hx).cost_ge hi)
    rw [det_eq]
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ (by unfold ic; linarith [weight_pos hx])]
    unfold ic
    nlinarith [weight_pos hx]
  have nonneg : 0 ≤ (∫ x in (0 : ℝ)..1, stopCost s x) + s := by
    have : (1 : ℝ) * (1 - 0) ≤ ∫ x in (0 : ℝ)..1, stopCost s x := by
      have ci : IntervalIntegrable (stopCost s) volume 0 1 :=
        h.cost_continuousOn.intervalIntegrable_of_Icc zero_le_one
      have := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const ci costGe
      rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
    nlinarith [release_zero_bounds.2, release_zero_bounds.1]
  have act := calibration_action (a := la) (b := ib) (c := ic) (φ := stopCost s)
    (by norm_num : (0 : ℝ) < 1 / 2) h.cost_continuousOn
    (fun x hx u hu => (elliptic hx).cost_le (sq_lt_ic hs hx) hu)
    (fun x _ => hi.trans (Real.sqrt_nonneg _))
    (fun x hx => ⟨(elliptic hx).pos, (elliptic hx).det⟩) nonneg
    (hr.mono sub) start half (fun t ht => (states t ⟨ht.1, ht.2.trans (by norm_num)⟩).1)
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl (by norm_num)) forward) formFin
  have iL := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 finL
  have iR := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)).2 finR
  have left : ∫ t in (0 : ℝ)..1 / 2, E t = ∫ t in (0 : ℝ)..1 / 2, form la ib ic (r t) (rate r t) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le (by norm_num)] at ht
      exact eqForm t ⟨ht.1, ht.2.trans (by norm_num)⟩
  have right : 0 ≤ ∫ t in (1 / 2 : ℝ)..1, E t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t ht =>
      Enonneg t ⟨(show (0 : ℝ) ≤ 1 / 2 by norm_num).trans ht.1, ht.2⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals iL iR, left]
  rw [sub_zero] at act
  have : ((∫ x in (0 : ℝ)..1, stopCost s x) + s) ^ 2 / (1 / 2) =
      2 * ((∫ x in (0 : ℝ)..1, stopCost s x) + s) ^ 2 := by ring
  rw [this] at act
  linarith

/-! ## The landing kink -/

theorem weight_hasDerivAt {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt weight (-16 / (1 + 16 * x) ^ 2 + 16 / (17 - 16 * x) ^ 2) x := by
  have h₁ : 1 + 16 * x ≠ 0 := by linarith [hx.1]
  have h₂ : 17 - 16 * x ≠ 0 := by linarith [hx.2]
  have d₁ := (hasDerivAt_const x (1 : ℝ)).div
    (((hasDerivAt_id' x).const_mul (16 : ℝ)).const_add 1) h₁
  have d₂ := (hasDerivAt_const x (1 : ℝ)).div
    (((hasDerivAt_id' x).const_mul (16 : ℝ)).const_sub 17) h₂
  refine (d₁.add d₂).congr_deriv ?_
  field_simp
  ring

/-- At the landing point `x₀ < 1/2` the slope has derivative `R'(x₀) < 0` from the left and `0`
from the right, so it is not differentiable there. -/
theorem stopSlope_landing {s x₀ : ℝ} (hs : s ^ 2 < 1) (hs₀ : s < 0)
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) (1 / 2)) (e : release x₀ = s)
    (zero : ∀ x ∈ Icc (0 : ℝ) 1, stopSlope s x = 0 ↔ x ∈ Icc x₀ (1 - x₀)) :
    ¬ DifferentiableAt ℝ (stopSlope s) x₀ := by
  have m : x₀ ∈ Icc (0 : ℝ) 1 := ⟨hx₀.1.le, hx₀.2.le.trans (by norm_num)⟩
  have k := weight_pos m
  have ell := elliptic m
  set k' := -16 / (1 + 16 * x₀) ^ 2 + 16 / (17 - 16 * x₀) ^ 2 with hk'
  have k'neg : k' < 0 := by
    have p₁ : 0 < 1 + 16 * x₀ := by linarith [hx₀.1]
    have p₂ : 0 < 17 - 16 * x₀ := by linarith [hx₀.2]
    have lt : (1 + 16 * x₀) ^ 2 < (17 - 16 * x₀) ^ 2 := by nlinarith [hx₀.2]
    have : 16 / (17 - 16 * x₀) ^ 2 < 16 / (1 + 16 * x₀) ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) lt
    rw [hk', neg_div]
    linarith
  have hw := weight_hasDerivAt m
  have ha : HasDerivAt la (4832 / 3 * k') x₀ := (hw.const_mul _).const_add _
  have hb : HasDerivAt ib (-(40 * k')) x₀ := (hw.const_mul (40 : ℝ)).const_sub 10
  have hc : HasDerivAt ic k' x₀ := hw.const_add 1
  have hb0 : ib x₀ ≠ 0 := by
    have : ib x₀ = s * Real.sqrt (la x₀) := by
      rw [← e, release_eq, threshold, div_mul_cancel₀ _ (Real.sqrt_pos.2 ell.pos).ne']
    rw [this]
    exact mul_ne_zero hs₀.ne (Real.sqrt_pos.2 ell.pos).ne'
  obtain ⟨-, hR⟩ := root_hasDerivAt_release ha hb hc ell (sq_lt_ic hs m) hb0 e.symm
  set ρ := (ib x₀ * (4832 / 3 * k') - 2 * la x₀ * -(40 * k')) /
    (2 * (la x₀ * ic x₀ - ib x₀ ^ 2))
  have ρneg : ρ < 0 := by
    have num : ib x₀ * (4832 / 3 * k') - 2 * la x₀ * -(40 * k') =
        k' * (4832 / 3 * (10 - 40 * weight x₀) + 80 * (101 + 4832 / 3 * weight x₀)) := by
      unfold ib la
      ring
    have pos : 0 < 4832 / 3 * (10 - 40 * weight x₀) + 80 * (101 + 4832 / 3 * weight x₀) := by
      nlinarith
    have den : 0 < 2 * (la x₀ * ic x₀ - ib x₀ ^ 2) := by
      rw [det_eq]
      positivity
    exact div_neg_of_neg_of_pos (by rw [num]; exact mul_neg_of_neg_of_pos k'neg pos) den
  have left : HasDerivWithinAt (stopSlope s) ρ (Icc 0 x₀) x₀ := by
    refine hR.hasDerivWithinAt.congr_of_mem (fun x hx => ?_) ⟨hx₀.1.le, le_rfl⟩
    have hxm : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans m.2⟩
    have hle : release x ≤ s := by
      rw [← e]
      exact release_strictMonoOn.monotoneOn ⟨hx.1, hx.2.trans hx₀.2.le⟩
        ⟨hx₀.1.le, hx₀.2.le⟩ hx.2
    have hr : 0 ≤ root (la x) (ib x) (ic x) s := by
      rcases hle.lt_or_eq with h | h
      · exact ((elliptic hxm).root_pos_iff (sq_lt_ic hs hxm)).2 h |>.le
      · exact ((elliptic hxm).root_eq_zero_iff (sq_lt_ic hs hxm)).2 h.symm |>.ge
    exact max_eq_right hr
  have right : HasDerivWithinAt (stopSlope s) 0 (Icc x₀ (1 / 2)) x₀ := by
    refine (hasDerivWithinAt_const x₀ _ (0 : ℝ)).congr_of_mem (fun x hx => ?_)
      ⟨le_rfl, hx₀.2.le⟩
    exact (zero x ⟨hx₀.1.le.trans hx.1, hx.2.trans (by norm_num)⟩).2
      ⟨hx.1, by linarith [hx.2, hx₀.2]⟩
  intro hd
  have e₁ := ((uniqueDiffOn_Icc hx₀.1) x₀ ⟨hx₀.1.le, le_rfl⟩).eq_deriv _
    hd.hasDerivAt.hasDerivWithinAt left
  have e₂ := ((uniqueDiffOn_Icc hx₀.2) x₀ ⟨le_rfl, hx₀.2.le⟩).eq_deriv _
    hd.hasDerivAt.hasDerivWithinAt right
  linarith

/-! ## The landed minimizer -/

private theorem const_integral {f : ℝ → ℝ} {p q c : ℝ} (hpq : p ≤ q)
    (h : ∀ t ∈ Ioo p q, f t = c) :
    IntervalIntegrable f volume p q ∧ ∫ t in p..q, f t = c * (q - p) := by
  have ae : (fun _ => c) =ᵐ[volume.restrict (Ioc p q)] f := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(volume : Measure ℝ).ae_ne q] with t hq ht
    exact (h t ⟨ht.1, lt_of_le_of_ne ht.2 hq⟩).symm
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hpq).2
    ((intervalIntegrable_const (c := c)).1.congr_fun_ae ae), ?_⟩
  rw [intervalIntegral.integral_congr_Ioo_of_le hpq (g := fun _ => c) (fun t ht => h t ht),
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Headline (decides R1 and R2 in the landed class). For the landed cells, wet on the unit
square (`landed_wet`), with `T = 1`, `τ = 1/2` and level `x₁ + x₂ = 2`, there are a momentum
`s < 0`, a point `x₀ ∈ (0, 1/2)`, times `0 < t₁ < t₂ < 1/2` and a path `r` such that: `r` is
Lipschitz from `(0, 0)` to `(1, 1)` in the unit square with forward rates, first meets the level
at `1/2` with `x₁ + x₂ < 2` before, and has integrable landed action; it costs no more than any
absolutely continuous competitor in the unit square with forward rates, the contact at `1/2` and
integrable landed action, and every competitor costing no more is `r` on `[0, 1]`; on `[t₁, t₂]` it
holds `x₂ = 1/2` with zero rate while `x₁` runs from `x₀` to `1 - x₀`, inside the open square; and
its velocity is not differentiable at `t₁`, an interior time of the first slab. -/
theorem landed_stop_kink :
    ∃ s ∈ Ioo (release 0) 0, ∃ x₀ ∈ Ioo (0 : ℝ) (1 / 2), ∃ t₁ ∈ Ioo (0 : ℝ) (1 / 2),
      ∃ t₂ ∈ Ioo t₁ (1 / 2), ∃ r : ℝ → Coord,
      (ActiveControls.Lipschitz r 0 1 ∧ AC r 0 1 ∧ r 0 = (0, 0) ∧ r 1 = (1, 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, r t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
        (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2) ∧
        (r (1 / 2)).1 + (r (1 / 2)).2 = 2 ∧
        (∀ t ∈ Ico (0 : ℝ) (1 / 2), (r t).1 + (r t).2 < 2) ∧
        IntegrableOn (fun t => action landedCells (r t) (rate r t)) (Ioc 0 1)) ∧
      (∀ r' : ℝ → Coord, AC r' 0 1 → r' 0 = (0, 0) →
        (∀ t ∈ Icc (0 : ℝ) 1, r' t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) →
        (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ (rate r' t).1 ∧ 0 ≤ (rate r' t).2) →
        (r' (1 / 2)).1 + (r' (1 / 2)).2 = 2 →
        IntegrableOn (fun t => action landedCells (r' t) (rate r' t)) (Ioc 0 1) →
        ∫ t in (0 : ℝ)..1, action landedCells (r t) (rate r t) ≤
          ∫ t in (0 : ℝ)..1, action landedCells (r' t) (rate r' t) ∧
        (∫ t in (0 : ℝ)..1, action landedCells (r' t) (rate r' t) ≤
          ∫ t in (0 : ℝ)..1, action landedCells (r t) (rate r t) →
          ∀ t ∈ Icc (0 : ℝ) 1, r' t = r t)) ∧
      (∀ t ∈ Icc t₁ t₂, (r t).2 = 1 / 2 ∧ (r t).1 ∈ Icc x₀ (1 - x₀)) ∧
      (∀ t ∈ Ioo t₁ t₂, (rate r t).2 = 0) ∧ (r t₁).1 = x₀ ∧ (r t₂).1 = 1 - x₀ ∧
      ¬ DifferentiableAt ℝ (rate r) t₁ := by
  obtain ⟨s, ⟨lo, hi⟩, rise⟩ := exists_unit_rise
  have hs : s ^ 2 < 1 := by
    have := release_zero_bounds.2
    nlinarith [release_zero_bounds.1]
  obtain ⟨x₀, hx₀, e, zero⟩ := central_stop lo hi.le
  have h := stop_admissible hs
  have hτ : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨lip, ac, r0, r1, mem, fw, rτ, before, formEq, after⟩ := h.route_spec hτ h1 rise
  obtain ⟨-, routeCost⟩ := h.route_form_integral hτ h1 rise
  set r := h.route (1 / 2)
  set ℓ := arc la ib ic s 1
  have conv (q : ℝ → Coord) (hq : ∀ t ∈ Icc (0 : ℝ) 1, q t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
      ∫ t in (0 : ℝ)..1, action landedCells (q t) (rate q t) =
        ∫ t in (0 : ℝ)..1, form la ib ic (q t) (rate q t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    exact landed_action_eq (hq t ht).1 _
  have cost : ∫ t in (0 : ℝ)..1, action landedCells (r t) (rate r t) = 2 * ℓ ^ 2 := by
    rw [conv r mem, routeCost]
    ring
  have ellEq : ℓ = (∫ x in (0 : ℝ)..1, stopCost s x) + s := by
    have := h.ell_eq
    change ℓ = (∫ x in (0 : ℝ)..1, stopCost s x) + s * ∫ x in (0 : ℝ)..1, stopSlope s x at this
    rw [this, rise, mul_one]
  have finR : IntegrableOn (fun t => action landedCells (r t) (rate r t)) (Ioc 0 1) := by
    obtain ⟨fi, -⟩ := h.route_form_integral hτ h1 rise
    exact IntegrableOn.congr_fun fi (fun t ht => (landed_action_eq (mem t
      (Ioc_subset_Icc_self ht)).1 _).symm) measurableSet_Ioc
  have hx₁ : 1 - x₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩
  have hx₀' : x₀ ∈ Ioo (0 : ℝ) 1 := ⟨hx₀.1, hx₀.2.trans (by norm_num)⟩
  set t₁ := Admissible.passage (a := la) (b := ib) (c := ic) (s := s) (1 / 2) x₀
  set t₂ := Admissible.passage (a := la) (b := ib) (c := ic) (s := s) (1 / 2) (1 - x₀)
  have ht₁ := h.passage_mem hτ hx₀'
  have ht₂ := h.passage_mem hτ hx₁
  have c₁ : h.clock (1 / 2) t₁ = x₀ := h.clock_passage hτ x₀
  have c₂ : h.clock (1 / 2) t₂ = 1 - x₀ := h.clock_passage hτ (1 - x₀)
  have lt : t₁ < t₂ := by
    have := h.ell_pos
    have a := h.arc_strictMono (show x₀ < 1 - x₀ by linarith [hx₀.2])
    show arc la ib ic s x₀ * (1 / 2) / ℓ < arc la ib ic s (1 - x₀) * (1 / 2) / ℓ
    gcongr
  have clockMem {t : ℝ} (ht : t ∈ Icc t₁ t₂) : h.clock (1 / 2) t ∈ Icc x₀ (1 - x₀) := by
    have m := (h.clock_strictMono hτ).monotone
    exact ⟨c₁ ▸ m ht.1, c₂ ▸ m ht.2⟩
  have zeroOn {y : ℝ} (hy : y ∈ Icc x₀ (1 - x₀)) : stopSlope s y = 0 :=
    (zero y ⟨hx₀.1.le.trans hy.1, hy.2.trans (by linarith [hx₀.1])⟩).2 hy
  have heightMid {y : ℝ} (hy : y ∈ Icc x₀ (1 - x₀)) : height la ib ic s y = 1 / 2 := by
    have fc := frozen_continuous (Admissible.slope_continuousOn h)
    have split := intervalIntegral.integral_add_adjacent_intervals
      (fc.intervalIntegrable (μ := volume) 0 (1 / 2))
      (fc.intervalIntegrable (μ := volume) (1 / 2) y)
    have tail : ∫ z in (1 / 2 : ℝ)..y, frozen (slopeAt la ib ic s) z = 0 := by
      refine (intervalIntegral.integral_congr fun z hz => ?_).trans intervalIntegral.integral_zero
      have hz' : z ∈ Icc x₀ (1 - x₀) := by
        rcases le_total (1 / 2) y with hy' | hy'
        · rw [uIcc_of_le hy'] at hz
          exact ⟨by linarith [hz.1, hx₀.2], hz.2.trans hy.2⟩
        · rw [uIcc_of_ge hy'] at hz
          exact ⟨hy.1.trans hz.1, by linarith [hz.2, hx₀.2]⟩
      have hz'' : z ∈ Icc (0 : ℝ) 1 := ⟨hx₀.1.le.trans hz'.1, hz'.2.trans (by linarith [hx₀.1])⟩
      rw [frozen_eq hz'']
      exact zeroOn hz'
    have headEq : ∫ z in (0 : ℝ)..1 / 2, frozen (slopeAt la ib ic s) z =
        ∫ z in (0 : ℝ)..1 / 2, stopSlope s z := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [uIcc_of_le (by norm_num)] at hz
      exact frozen_eq ⟨hz.1, hz.2.trans (by norm_num)⟩
    unfold height
    rw [← split, tail, headEq, half_rise hs rise, add_zero]
  refine ⟨s, ⟨lo, hi⟩, x₀, hx₀, t₁, ht₁, t₂, ⟨lt, ht₂.2⟩, r,
    ⟨lip, ac, r0, r1, mem, fw, ?_, ?_, finR⟩, ?_, ?_, ?_, ?_, ?_,
    h.rate_not_differentiableAt hτ hx₀' (stopSlope_landing hs hi hx₀ e zero)⟩
  · rw [rτ]
    norm_num
  · intro t ht
    have m := mem t ⟨ht.1, ht.2.le.trans (by norm_num)⟩
    linarith [before t ht, m.2.2]
  · intro r' hr' start' states' forward' hit' finite'
    have low := landed_lower lo hi.le hr' start' states' forward' hit' finite'
    rw [← ellEq] at low
    refine ⟨by rw [cost]; exact low, fun minimal => ?_⟩
    have half : r' (1 / 2) = (1, 1) := by
      have m := states' (1 / 2) (by norm_num)
      exact Prod.ext (by linarith [m.1.2, m.2.2]) (by linarith [m.1.2, m.2.2])
    have formFin : IntegrableOn (fun t => form la ib ic (r' t) (rate r' t)) (Ioc 0 1) :=
      IntegrableOn.congr_fun finite' (fun t ht => landed_action_eq (states' t
        (Ioc_subset_Icc_self ht)).1 _) measurableSet_Ioc
    rw [cost, conv r' states'] at minimal
    exact h.unique hτ h1 rise hr' start' half states' forward' formFin (by linarith)
  · intro t ht
    have ht' : t ≤ 1 / 2 := ht.2.trans ht₂.2.le
    rw [show r t = _ from h.route_left ht']
    exact ⟨heightMid (clockMem ht), clockMem ht⟩
  · intro t ht
    have ht' : t < 1 / 2 := ht.2.trans ht₂.2
    rw [h.route_rate_left ht']
    have cm := clockMem ⟨ht.1.le, ht.2.le⟩
    have cm' : h.clock (1 / 2) t ∈ Icc (0 : ℝ) 1 :=
      ⟨hx₀.1.le.trans cm.1, cm.2.trans (by linarith [hx₀.1])⟩
    change frozen (slopeAt la ib ic s) (h.clock (1 / 2) t) * h.clockSpeed (1 / 2) t = 0
    rw [frozen_eq cm']
    change stopSlope s (h.clock (1 / 2) t) * _ = 0
    rw [zeroOn cm, zero_mul]
  · rw [show r t₁ = _ from h.route_left ht₁.2.le]
    exact c₁
  · rw [show r t₂ = _ from h.route_left ht₂.2.le]
    exact c₂

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.LandedStop
