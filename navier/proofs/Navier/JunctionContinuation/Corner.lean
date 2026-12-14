import Navier.JunctionContinuation.NamedTrace

/-! A strictly downstream axial trace in every incident octant reduces the
full named-trace corner problem to the high-layer transverse square. -/

open Filter MeasureTheory Set
open scoped Topology

namespace Navier.JunctionContinuation

open Navier.FirstGateTransferSource (AffineFlow)
open Navier.FirstGateTransferSource.AffineFlow (directed)

/-- The first bit is the axial side. The pair of remaining bits is in
transverse order. -/
abbrev Octant := Bool × Sector

def Octant.Open (s : Octant) (x y z : ℝ) : Prop :=
  0 < directed s.1 x ∧ s.2.Open y z

def Octant.Closed (s : Octant) (x y z : ℝ) : Prop :=
  0 ≤ directed s.1 x ∧ s.2.Closed y z

structure Cube where
  layer : Bool → Square
  xNormal : Sector → ℝ
  xSlope : Octant → ℝ

def Cube.flowX (cube : Cube) (s : Octant) : AffineFlow :=
  { intercept := cube.xNormal s.2, slope := cube.xSlope s }

@[simp] theorem Cube.rateX_zero (cube : Cube) (s : Octant) :
    (cube.flowX s).rate 0 = cube.xNormal s.2 := by
  simp [Cube.flowX, AffineFlow.rate]

def Cube.flowY (cube : Cube) (s : Octant) : AffineFlow :=
  (cube.layer s.1).flowY s.2

def Cube.flowZ (cube : Cube) (s : Octant) : AffineFlow :=
  (cube.layer s.1).flowZ s.2

def Cube.StrictInward (cube : Cube) (s : Octant) : Prop :=
  0 < directed s.1 (cube.xNormal s.2) ∧ (cube.layer s.1).StrictInward s.2

/-- The four shared axial face values give one positive floor for all eight
trace extensions near the corner, regardless of their affine slopes. -/
theorem Cube.axial_floor {cube : Cube} (axial : ∀ s, 0 < cube.xNormal s) :
    ∃ radius > 0, ∃ margin > 0,
      ∀ x : ℝ, |x| < radius → ∀ s : Octant, margin ≤ (cube.flowX s).rate x := by
  let south := min (cube.xNormal (false, false)) (cube.xNormal (true, false))
  let north := min (cube.xNormal (false, true)) (cube.xNormal (true, true))
  let least := min south north
  have leastPos : 0 < least :=
    lt_min (lt_min (axial _) (axial _)) (lt_min (axial _) (axial _))
  have leastLe (s : Sector) : least ≤ cube.xNormal s := by
    rcases s with ⟨a, b⟩
    cases a <;> cases b
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have near : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ s : Octant, least / 2 < (cube.flowX s).rate x := by
    refine Filter.eventually_all.2 fun s => ?_
    have continuous : Continuous (cube.flowX s).rate := by
      unfold AffineFlow.rate
      exact continuous_const.add (continuous_const.mul continuous_id)
    have atZero : least / 2 < (cube.flowX s).rate 0 := by
      rw [Cube.rateX_zero]
      exact (half_lt_self leastPos).trans_le (leastLe s.2)
    exact continuous.continuousAt.eventually (lt_mem_nhds atZero)
  obtain ⟨radius, hRadius, covered⟩ := Metric.eventually_nhds_iff.1 near
  refine ⟨radius, hRadius, least / 2, half_pos leastPos, fun x hx s => (covered ?_ s).le⟩
  simpa [Real.dist_eq] using hx

def Cube.OpenGerm (cube : Cube) (s : Octant) (x y z : ℝ → ℝ) (duration : ℝ) : Prop :=
  ∃ stop ∈ Ioc 0 duration,
    (∀ t ∈ Ioc 0 stop, s.Open (x t) (y t) (z t)) ∧
    ∀ t ∈ Icc 0 stop, x t = (cube.flowX s).evolve 0 t ∧
      y t = (cube.flowY s).evolve 0 t ∧ z t = (cube.flowZ s).evolve 0 t

/-- The measuring label ranges over all eight incident voxels. Each field is
the affine extension of its named voxel, in translated corner coordinates. -/
structure NamedCornerTrace (cube : Cube) (x y z : ℝ → ℝ) (duration : ℝ) : Prop where
  positive : 0 < duration
  startX : x 0 = 0
  startY : y 0 = 0
  startZ : z 0 = 0
  acX : AbsolutelyContinuousOnInterval x 0 duration
  acY : AbsolutelyContinuousOnInterval y 0 duration
  acZ : AbsolutelyContinuousOnInterval z 0 duration
  selection : ∃ label : ℝ → Octant, Measurable label ∧
    ∀ᵐ t ∂volume.restrict (Ioo 0 duration), (label t).Closed (x t) (y t) (z t) ∧
      HasDerivAt x ((cube.flowX (label t)).rate (x t)) t ∧
      HasDerivAt y ((cube.flowY (label t)).rate (y t)) t ∧
      HasDerivAt z ((cube.flowZ (label t)).rate (z t)) t

/-- A strict inward candidate gives a genuine three-coordinate affine path.
Inside a voxel star, the elapsed interval can be shortened before any other
voxel boundary, clock tick, or physical terminal. -/
theorem Cube.namedTrace_of_strictInward {cube : Cube} {s : Octant} {T : ℝ}
    (inward : cube.StrictInward s) (hT : 0 < T) :
    NamedCornerTrace cube ((cube.flowX s).evolve 0) ((cube.flowY s).evolve 0)
      ((cube.flowZ s).evolve 0) T := by
  refine ⟨hT, by simp, by simp, by simp, ac_evolve _ _ _ _, ac_evolve _ _ _ _,
    ac_evolve _ _ _ _, (fun _ => s), measurable_const, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  refine ⟨⟨(directed_evolve_pos (by simpa using inward.1) ht.1).le, ?_⟩,
    (cube.flowX s).hasDerivAt_evolve_rate 0 t, (cube.flowY s).hasDerivAt_evolve_rate 0 t,
    (cube.flowZ s).hasDerivAt_evolve_rate 0 t⟩
  exact ⟨(directed_evolve_pos (by simpa [Cube.flowY] using inward.2.1) ht.1).le,
    (directed_evolve_pos (by simpa [Cube.flowZ] using inward.2.2) ht.1).le⟩

namespace NamedCornerTrace

variable {cube : Cube} {x y z : ℝ → ℝ} {duration : ℝ}

private theorem axial_near_start (path : NamedCornerTrace cube x y z duration)
    (axial : ∀ s, 0 < cube.xNormal s) :
    ∃ stop ∈ Ioc 0 duration, ∀ t ∈ Icc 0 stop, ∀ s : Octant, 0 < (cube.flowX s).rate (x t) := by
  have continuous : ContinuousOn x (Icc 0 duration) := by
    simpa [uIcc_of_le path.positive.le] using path.acX.continuousOn
  obtain ⟨radius, hRadius, margin, hMargin, floor⟩ := Cube.axial_floor axial
  have atInitial : (0 : ℝ) ∈ Icc 0 duration := ⟨le_rfl, path.positive.le⟩
  have near : ∀ᶠ t in 𝓝[Icc 0 duration] 0, |x t| < radius := by
    apply (continuous.abs 0 atInitial).eventually (gt_mem_nhds ?_)
    simpa [path.startX] using hRadius
  obtain ⟨timeRadius, radiusPos, covered⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 near)
  let stop := min duration (timeRadius / 2)
  have stopPos : 0 < stop := lt_min path.positive (by positivity)
  have stopLe : stop ≤ duration := min_le_left _ _
  refine ⟨stop, ⟨stopPos, stopLe⟩, fun t ht s => hMargin.trans_le (floor (x t) ?_ s)⟩
  apply covered ?_ ⟨ht.1, ht.2.trans stopLe⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  exact ht.2.trans_lt ((min_le_right _ _).trans_lt (by linarith))

theorem enters_high_layer (path : NamedCornerTrace cube x y z duration)
    (axial : ∀ s, 0 < cube.xNormal s) :
    ∃ stop ∈ Ioc 0 duration, ∀ t ∈ Ioc 0 stop, 0 < x t := by
  obtain ⟨stop, hstop, positive⟩ := path.axial_near_start axial
  obtain ⟨label, _, ode⟩ := path.selection
  refine ⟨stop, hstop, fun t ht => ?_⟩
  have moves := ac_strict_add ht.1
    (ac_on_subinterval path.acX le_rfl ht.1.le (ht.2.trans hstop.2)) ?_
  · rwa [path.startX] at moves
  filter_upwards [ae_on_subinterval ode le_rfl (ht.2.trans hstop.2),
    ae_restrict_mem measurableSet_Ioo] with u trace hu
  rw [trace.2.1.deriv]
  exact positive u ⟨hu.1.le, hu.2.le.trans ht.2⟩ (label u)

private theorem high_of_closed {s : Octant} {a b c : ℝ}
    (xPos : 0 < a) (closed : s.Closed a b c) : s.1 = true :=
  (side_eq_of_directed_pos_nonneg (a := true) xPos closed.1).symm

private theorem project_high (path : NamedCornerTrace cube x y z duration)
    {stop : ℝ} (hstop : stop ∈ Ioc 0 duration) (high : ∀ t ∈ Ioc 0 stop, 0 < x t) :
    NamedTrace (cube.layer true) y z stop := by
  obtain ⟨label, measurableLabel, ode⟩ := path.selection
  refine ⟨hstop.1, path.startY, path.startZ,
    ac_on_subinterval path.acY le_rfl hstop.1.le hstop.2,
    ac_on_subinterval path.acZ le_rfl hstop.1.le hstop.2,
    (fun t => (label t).2), measurableLabel.snd, ?_⟩
  filter_upwards [ae_on_subinterval ode le_rfl hstop.2,
    ae_restrict_mem measurableSet_Ioo] with t kinematics ht
  have layer := high_of_closed (high t ⟨ht.1, ht.2.le⟩) kinematics.1
  exact ⟨kinematics.1.2, by simpa only [Cube.flowY, layer] using kinematics.2.2.1,
    by simpa only [Cube.flowZ, layer] using kinematics.2.2.2⟩

/-- Every full named-trace germ is in one strict high-layer sector. The
downstream coordinate also agrees with that sector's affine evolution. -/
theorem germ (path : NamedCornerTrace cube x y z duration)
    (axial : ∀ s, 0 < cube.xNormal s) (nonzero : (cube.layer true).Nonzero)
    (potential : (cube.layer true).PotentialCompatible) :
    ∃! s : Octant, cube.StrictInward s ∧ cube.OpenGerm s x y z duration := by
  obtain ⟨highStop, hHighStop, high⟩ := path.enters_high_layer axial
  obtain ⟨sector, ⟨inward, stop, hstop, inside, agreesYZ⟩, _⟩ :=
    (path.project_high hHighStop high).germ nonzero potential
  have stopByDuration : stop ≤ duration := hstop.2.trans hHighStop.2
  have enters : ∀ t ∈ Ioc 0 stop, Octant.Open (true, sector) (x t) (y t) (z t) :=
    fun t ht => ⟨high t ⟨ht.1, ht.2.trans hstop.2⟩, inside t ht⟩
  obtain ⟨label, _, ode⟩ := path.selection
  have selected : ∀ᵐ t ∂volume.restrict (Ioo 0 stop), label t = (true, sector) ∧
      HasDerivAt x ((cube.flowX (true, sector)).rate (x t)) t := by
    filter_upwards [ae_on_subinterval ode le_rfl stopByDuration,
      ae_restrict_mem measurableSet_Ioo] with t kinematics ht
    have point := enters t ⟨ht.1, ht.2.le⟩
    have same : label t = (true, sector) :=
      Prod.ext (high_of_closed point.1 kinematics.1)
        (point.2.eq_of_closed kinematics.1.2).symm
    exact ⟨same, by simpa only [same] using kinematics.2.1⟩
  have agreesX := affine_evolve_of_ae hstop.1.le
    (ac_on_subinterval path.acX le_rfl hstop.1.le stopByDuration)
    (selected.mono fun _ ht => ht.2)
  refine ⟨(true, sector), ⟨⟨axial sector, inward⟩,
    ⟨stop, ⟨hstop.1, stopByDuration⟩, enters, ?_⟩⟩, ?_⟩
  · intro t ht
    exact ⟨by simpa [path.startX] using agreesX t ht, agreesYZ t ht⟩
  · rintro r ⟨_, otherStop, hOtherStop, otherEnters, _⟩
    let t := min stop otherStop
    have ht : 0 < t := lt_min hstop.1 hOtherStop.1
    have here := enters t ⟨ht, min_le_left _ _⟩
    have there := otherEnters t ⟨ht, min_le_right _ _⟩
    exact Prod.ext (side_eq_of_directed_pos_nonneg there.1 here.1.le)
      (there.2.eq_of_closed here.2.closed)

end NamedCornerTrace

/-- The possible cube successors are exactly the strict high-layer square
successors when the axial rates at the incident planes are all downstream. -/
theorem Cube.strictInward_iff_high {cube : Cube} {s : Octant}
    (axial : ∀ r, 0 < cube.xNormal r) :
    cube.StrictInward s ↔ s.1 = true ∧ (cube.layer true).StrictInward s.2 := by
  rcases s with ⟨side, sector⟩
  have downstream := axial sector
  cases side <;> simp [Cube.StrictInward, directed, downstream, downstream.not_gt]

end Navier.JunctionContinuation
