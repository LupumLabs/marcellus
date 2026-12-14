import Navier.FreeSurfaceResponseCurl.MovingWetStage.Residual
import Navier.FreeSurfaceResponseCurl.MovingWetStage.Shape
import Navier.FreeSurfaceResponseCurl.WetChartHandoff.Successor
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! Contact with the full height band, Cartesian weak rows and the original B5 receipt. -/

namespace Navier.FreeSurfaceResponseCurl.MovingWetStage.Physical

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open NonlinearWetStage (FrozenCell)
open ReciprocalGraph
open Transport (SlabVelocity SmoothVelocity)
open GraphKinetic (PeriodicVelocity columnMean)
open Stretching (cartesianGradient)
open WetChartHandoff (Following carried)
open scoped BigOperators ContDiff RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000

noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι]

local notation "V" => Coordinates (Fin n)
local notation "H" => HeightEnergy ι
local notation "Z" => EnergyState V H

def graph (p : Parameters) (band : Band ι) (h : H) : Horizontal → ℝ :=
  surface p band (heightPhases h)

theorem graph_smooth (p : Parameters) (band : Band ι) (h : H) :
    ContDiff ℝ ∞ (graph p band h) :=
  frozenGeometry_smooth p band false h

/-- The complete graph includes both phases of every nonzero pair and
has no constant mode. Its volume per horizontal area is the bed depth. -/
theorem graph_mean_zero (p : Parameters) (band : Band ι) (h : H) :
    normalizedMean p (graph p band h) = 0 := by
  let a := fun m => WithLp.toLp 2 (heightPhases h m)
  have angular : (fun x => graph p band h (p.fundamental⁻¹ • x)) = bandHeight band a := by
    funext x
    simp only [graph, surface, a, smul_smul, mul_inv_cancel₀ p.fundamental_pos.ne', one_smul]
  rw [normalizedMean, angular]
  change patchMean (fun x => ∑ m, height (band.frequency m).wavevector (a m) x) = 0
  rw [patchMean_sum _ (fun m => height_continuous (band.frequency m).wavevector (a m))]
  apply Finset.sum_eq_zero
  intro m _
  let k := (band.frequency m).wavevector
  let co := fun x => Real.cos (angle k x)
  let si := fun x => Real.sin (angle k x)
  have cosCont : Continuous co := by unfold co angle; fun_prop
  have sinCont : Continuous si := by unfold si angle; fun_prop
  have cosScaled : Continuous ((a m) 0 • co) := by
    change Continuous (fun x => (a m) 0 * co x)
    exact cosCont.const_mul _
  have sinScaled : Continuous ((a m) 1 • si) := by
    change Continuous (fun x => (a m) 1 * si x)
    exact sinCont.const_mul _
  have expand : height k (a m) = Real.sqrt 2 • ((a m) 0 • co + (a m) 1 • si) :=
    funext (height_apply k (a m))
  rw [expand, patchMean_smul, patchMean_add cosScaled sinScaled, patchMean_smul, patchMean_smul]
  simp [co, si, patchMean_cos, patchMean_sin, k, (band.frequency m).nonzero]

private theorem graph_affine (p : Parameters) (band : Band ι) (h dh : H) (t : ℝ) :
    graph p band (h + t • dh) = affineGraph (graph p band h) (graph p band dh) t := by
  funext x
  simp only [graph, surface_eq_sum, affineGraph, heightPhases, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

omit [Fintype ι] in
private theorem phase_smooth (p : Parameters) (band : Band ι) (m : ι) (ph : Fin 2) :
    ContDiff ℝ ∞ (phaseField p band m ph) := by
  change ContDiff ℝ ∞ (fun x => phaseField p band m ph x)
  simp only [phaseField, height_apply, angle, Pi.smul_apply, smul_eq_mul]
  fun_prop

omit [Fintype ι] in
private theorem phase_periodic (p : Parameters) (band : Band ι) (m : ι) (ph : Fin 2)
    (x : Horizontal) (j : Fin 2) :
    phaseField p band m ph (x + p.period • Pi.single j 1) = phaseField p band m ph x := by
  have scale : p.fundamental * p.period = period := by
    simpa only [period, mul_one] using p.turn_coordinate 1
  simp only [phaseField, smul_add, smul_smul, scale, height_periodic]

private theorem graph_periodic (p : Parameters) (band : Band ι) (h : H) (x : Horizontal) (j : Fin 2) :
    graph p band h (x + p.period • Pi.single j 1) = graph p band h x := by
  simp only [graph, surface_eq_sum, phase_periodic]

/-- The exact graph operators in the root statement use the complete
elevation, both phases, and one common Cartesian velocity synthesis. -/
structure Assembly (p : Parameters) (band : Band ι) (velocity : V → SlabVelocity) (s : System V H) : Prop where
  mass : ∀ h test u, inner ℝ test (s.mass h u) =
    WetVolume.massPair p (graph p band h) (velocity test) (velocity u)
  strain : ∀ h test u, inner ℝ test (s.strain h u) =
    WetVolume.viscousPair p (graph p band h) (velocity test) (velocity u)
  trace : ∀ h u, heightPhases (s.trace h u) = projectedFlux p band (graph p band h) (velocity u)
  stiffness : ∀ h i, s.stiffness h i = phaseStiffness p band i * h i
  convection : ∀ h test u v, inner ℝ test (s.convection h u v) =
    columnMean p (graph p band h) (convectionDensity p (velocity test) (velocity u) (velocity v))

variable {p : Parameters} {band : Band ι}
  {velocity : Coordinates (Fin n) → SlabVelocity} {s : System (Coordinates (Fin n)) (HeightEnergy ι)}

theorem Assembly.pressure_contact (physical : Assembly p band velocity s)
    (smooth : ∀ u, SmoothVelocity (velocity u)) (h : H) (test : V) :
    inner ℝ test (-(s.trace h).adjoint (s.stiffness h)) =
      restoringWork p band (graph p band h) (heightPhases h) (velocity test) := by
  rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
    restoringWork_eq_negative_transpose p band (graph_smooth p band h) _ (smooth test), ← physical.trace]
  congr 1
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  unfold potentialPair
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ph _ => ?_
  rw [physical.stiffness]
  rfl

/-- The actual weak rows pair the full time term with wet mass, use the
physical restoring work, and move each chart with its own projected flux. -/
theorem Assembly.raw_rows (physical : Assembly p band velocity s)
    (smooth : ∀ u, SmoothVelocity (velocity u)) (z : Fin 2 → Z)
    (solves : ∀ j, s.rawRow z j = 0) (j : Fin 2) :
    let a := inverseTableau (fun k => z k - s.source) j
    let v := velocity (z j).fst
    let h := (z j).snd
    let top := graph p band h
    (∀ test, WetVolume.massPair p top (velocity test) (velocity a.fst) + s.duration *
      (WetVolume.viscousPair p top (velocity test) v +
        columnMean p top (convectionDensity p (velocity test) v v) -
        restoringWork p band top (heightPhases h) (velocity test) - inner ℝ test (s.wind j)) = 0) ∧
    heightPhases a.snd = fun m ph => s.duration * projectedFlux p band top v m ph := by
  intro a v h top
  have row := solves j
  change (s.mass h a.fst + s.duration •
    (s.strain h (z j).fst + (s.trace h).adjoint (s.stiffness h) +
      s.convection h (z j).fst (z j).fst - s.wind j), a.snd - s.duration • s.trace h (z j).fst) = 0 at row
  constructor
  · intro test
    have tested := congrArg (fun r : V × H => inner ℝ test r.1) row
    simp only [Prod.fst_zero, inner_zero_right, inner_add_right, inner_sub_right, real_inner_smul_right,
      physical.mass, physical.strain, physical.convection] at tested
    have restoring := physical.pressure_contact smooth h test
    rw [inner_neg_right] at restoring
    change _ + s.duration * (_ + _ - _ - _) = 0
    linarith only [tested, congrArg (fun u : ℝ => s.duration * u) restoring]
  · have kin := congrArg Prod.snd row
    rw [Prod.snd_zero, sub_eq_zero] at kin
    rw [kin]
    funext m ph
    change s.duration * heightPhases (s.trace h (z j).fst) m ph = _
    rw [physical.trace]

theorem Assembly.mass_shape (physical : Assembly p band velocity s)
    (smooth : ∀ u, SmoothVelocity (velocity u)) (h dh : H) (d : s.ShapeAt h) (test u : V) :
    inner ℝ test (d.dMass dh u) = normalizedMean p (fun x =>
      let z := graph p band h x
      (p.physical.1.density * ∑ i : Fin 3, velocity test z x i * velocity u z x i) * graph p band dh x) := by
  have derivative := d.massDeriv.clm_apply (hasFDerivAt_const u h)
  have line := ((innerSL ℝ test).hasFDerivAt.comp h derivative).hasLineDerivAt dh
  have operator : HasDerivAt (fun t : ℝ => inner ℝ test (s.mass (h + t • dh) u))
      (inner ℝ test (d.dMass dh u)) 0 := by
    simpa [HasLineDerivAt] using line
  simp_rw [physical.mass, graph_affine] at operator
  have profile := massPair_affine_hasDerivAt p (graph_smooth p band h).continuous
    (graph_smooth p band dh).continuous (smooth test) (smooth u) 0
  simpa only [affineGraph, zero_mul, add_zero] using operator.unique profile

theorem Assembly.strain_shape (physical : Assembly p band velocity s)
    (smooth : ∀ u, SmoothVelocity (velocity u)) (h dh : H) (d : s.ShapeAt h) (test u : V) :
    inner ℝ test (d.dStrain dh u) = normalizedMean p (fun x =>
      let z := graph p band h x
      (p.physical.1.viscosity / 2 * ∑ i : Fin 3, ∑ j : Fin 3,
        ReciprocalGraph.strain (velocity test) z x i j * ReciprocalGraph.strain (velocity u) z x i j) *
        graph p band dh x) := by
  have derivative := d.strainDeriv.clm_apply (hasFDerivAt_const u h)
  have line := ((innerSL ℝ test).hasFDerivAt.comp h derivative).hasLineDerivAt dh
  have operator : HasDerivAt (fun t : ℝ => inner ℝ test (s.strain (h + t • dh) u))
      (inner ℝ test (d.dStrain dh u)) 0 := by
    simpa [HasLineDerivAt] using line
  simp_rw [physical.strain, graph_affine] at operator
  have profile := viscousPair_affine_hasDerivAt p (graph_smooth p band h).continuous
    (graph_smooth p band dh).continuous (smooth test) (smooth u) 0
  simpa only [affineGraph, zero_mul, add_zero] using operator.unique profile

theorem Assembly.convection_shape (physical : Assembly p band velocity s)
    (smooth : ∀ u, SmoothVelocity (velocity u)) (h dh : H) (d : s.ShapeAt h) (test u v : V) :
    inner ℝ test (d.dConvection dh u v) = normalizedMean p (fun x =>
      convectionDensity p (velocity test) (velocity u) (velocity v) (graph p band h x) x *
        graph p band dh x) := by
  have derivative := (d.convectionDeriv.clm_apply (hasFDerivAt_const u h)).clm_apply (hasFDerivAt_const v h)
  have line := ((innerSL ℝ test).hasFDerivAt.comp h derivative).hasLineDerivAt dh
  have operator : HasDerivAt (fun t : ℝ => inner ℝ test (s.convection (h + t • dh) u v))
      (inner ℝ test (d.dConvection dh u v)) 0 := by
    simpa [HasLineDerivAt] using line
  simp_rw [physical.convection, graph_affine] at operator
  have profile := convectionPair_affine_hasDerivAt p (graph_smooth p band h).continuous
    (graph_smooth p band dh).continuous (smooth test) (smooth u) (smooth v) 0
  simpa only [affineGraph, zero_mul, add_zero] using operator.unique profile

theorem Assembly.trace_shape (physical : Assembly p band velocity s)
    (h dh : H) (d : s.ShapeAt h) (u : V) (m : ι) (ph : Fin 2)
    (smooth : SmoothVelocity (velocity u)) (periodic : PeriodicVelocity p (velocity u))
    (solenoidal : ∀ z x, ∑ j, cartesianGradient (velocity u) z x j j = 0)
    (bed : ∀ x, velocity u (-p.physical.1.depth) x 2 = 0) :
    d.dTrace dh u (m, ph) = normalizedMean p (fun x =>
      (∑ j : Fin 2, horizontalPartial (phaseField p band m ph) x j *
        velocity u (graph p band h x) x j.castSucc) * graph p band dh x) := by
  have derivative := d.traceDeriv.clm_apply (hasFDerivAt_const u h)
  have line := ((PiLp.proj 2 (fun _ : PhaseIndex ι => ℝ) (m, ph)).hasFDerivAt.comp h
    derivative).hasLineDerivAt dh
  have operator : HasDerivAt (fun t : ℝ => (s.trace (h + t • dh) u) (m, ph))
      (d.dTrace dh u (m, ph)) 0 := by
    simpa [HasLineDerivAt] using line
  have expand (t : ℝ) : (s.trace (h + t • dh) u) (m, ph) = normalizedMean p (fun x =>
      phaseField p band m ph x * GraphFlux.graphFlux (velocity u) (affineGraph (graph p band h) (graph p band dh) t) x) := by
    change heightPhases (s.trace (h + t • dh) u) m ph = _
    rw [physical.trace, graph_affine]
    simp only [projectedFlux, project, mul_comm]
  simp_rw [expand] at operator
  have profile := graphFluxPair_affine_hasDerivAt p (graph_smooth p band h) (graph_smooth p band dh)
    (phase_smooth p band m ph) smooth periodic (graph_periodic p band h) (graph_periodic p band dh)
    (phase_periodic p band m ph) solenoidal bed 0
  simpa only [affineGraph, zero_mul, add_zero] using operator.unique profile

/-- A moving branch keeps the same carried B4 state, B5 duration and
both prescribed wind rows as the incoming-chart freeze. -/
structure FollowingContact {c : FrozenCell n ι} {b : c.Branch} {ball : c.Ball b}
    (candidate : c.StoredCandidate b ball) (next : Following c) (system : System V H) : Prop where
  prior : c.Matches
  assembly : Assembly c.receipt.parameters c.rows.band c.velocity system
  source : system.source = (carried c b candidate).decode
  duration : system.duration = next.duration
  wind : system.wind = next.wind

theorem FollowingContact.incoming_graph {c : FrozenCell n ι} {b : c.Branch} {ball : c.Ball b}
    {candidate : c.StoredCandidate b ball} {next : Following c} {system : System V H}
    (contact : FollowingContact candidate next system) :
    WetChartHandoff.followingGraph c b candidate true = graph c.receipt.parameters c.rows.band system.source.snd := by
  simp only [WetChartHandoff.followingGraph, if_true, WetChartHandoff.endpointGraph, contact.prior.parameters,
    frozenGeometry, Bool.false_eq_true, if_false, contact.source, graph]

end
end Navier.FreeSurfaceResponseCurl.MovingWetStage.Physical
