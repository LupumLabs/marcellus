import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.GeometryContact
import Navier.FreeSurfaceResponseCurl.WetVolume.Ldl
import Navier.FreeSurfaceResponseCurl.WetVolume.Matrix

/-! The dense wet-volume audit uses distinct mass and strain rows in the
wet and slab solves. The report subtracts the decoded height endpoints
before applying one physical observer and rounding to femtometres. -/

namespace Navier.FreeSurfaceResponseCurl.WetVolume

open Aeneas Aeneas.Std Result
open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open NavierReciprocalGraphDecisionSource
open GraphKinetic (columnSpectrum constantCoefficient)
open GraphFlux (ExactSpectrum)
open GraphFlux.ExactSpectrum (value)
open ResidualPolynomial (RationalParameters)
open ReciprocalGraph
open Transport (SlabVelocity SmoothVelocity)
open scoped RealInnerProductSpace BigOperators ContDiff

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

noncomputable section

variable {ν ι : Type}

/-- The captured matrix intervals and their exact dense operands. -/
structure FormRows {ν : Type} (A : Matrix ν ν ℝ) where
  intervals : ν → ν → Bounds
  contains : ∀ i j, (intervals i j).Contains (A i j)

def FormRows.rational (a : Matrix ν ν ℚ) : FormRows (fun i j => (a i j : ℝ)) :=
  ⟨fun i j => Interval.exact (a i j), fun i j => Interval.exact_contains (a i j)⟩

def FormRows.radical (rootTwo : Bounds) (root : rootTwo.Contains (Real.sqrt 2))
    (a : Matrix ν ν GraphFlux.Radical) : FormRows (fun i j => GraphFlux.ExactSpectrum.realRadical (a i j)) :=
  ⟨fun i j => Interval.embed rootTwo (a i j), fun i j => Interval.embed_contains rootTwo root (a i j)⟩

private def rootTwo160 : Bounds := Interval.sqrt (Interval.exact 2)

private theorem rootTwo160_contains : rootTwo160.Contains (Real.sqrt 2) :=
  Interval.sqrt_contains (Interval.exact_contains 2)

def massEntryIntervals (p : RationalParameters) (r : ExactSpectrum) (U : ν → VelocityProfiles) :
    FormRows (massMatrix p r U) :=
  FormRows.radical rootTwo160 rootTwo160_contains (fun i j =>
    constantCoefficient (columnSpectrum p.depth r (massDensity p.density (U i) (U j))))

def strainEntryIntervals (p : RationalParameters) (r : ExactSpectrum) (G : ν → GradientProfiles) :
    FormRows (viscousMatrix p r G) :=
  FormRows.radical rootTwo160 rootTwo160_contains (fun i j =>
    constantCoefficient (columnSpectrum p.depth r (strainDensity p.viscosity (G i) (G j))))

/-- Both branches use the same source, trace, restoring coefficients,
duration, and weak wind load in the native coordinates. -/
structure StepRows (ν ι : Type) where
  parameters : Parameters
  band : Band ι
  trace : Trace ν (PhaseIndex ι)
  duration : ℝ
  wind : Fin 2 → Coordinates ν
  source : StateWords ν (PhaseIndex ι)

private def StepRows.restoring (s : StepRows ν ι) : PhaseIndex ι → ℝ :=
  phaseStiffness s.parameters s.band

private theorem StepRows.restoring_pos (s : StepRows ν ι) (i : PhaseIndex ι) : 0 < s.restoring i :=
  phaseStiffness_pos s.parameters s.band i

private def StepRows.traceEntry (s : StepRows ν ι) (h : PhaseIndex ι) (v : ν) : Bounds :=
  Interval.grid (s.trace.intervals h v)

private theorem StepRows.trace_contains (s : StepRows ν ι) (h : PhaseIndex ι) (v : ν) :
    (s.traceEntry h v).Contains (s.trace.matrix h v) :=
  Interval.grid_contains (s.trace.contained h v)

variable {n : ℕ} [Fintype ι] [DecidableEq ι]

local notation "V" => Coordinates (Fin n)
local notation "H" => HeightEnergy ι
local notation "Z" => EnergyState V H

def StepRows.frozenGraph (s : StepRows (Fin n) ι) : Horizontal → ℝ :=
  frozenGeometry s.parameters s.band false s.source.decode.snd

/-- Each factor is derived from the same entry intervals used to form
the raw rows. The exact symmetry check and positive interval pivots
certify the corresponding exact mass and strain operators. -/
structure AuditedBranch (n : ℕ) (ι : Type) (M K : Matrix (Fin n) (Fin n) ℝ) where
  massRows : FormRows M
  strainRows : FormRows K
  massSymmetric : ∀ i j, M i j = M j i
  strainSymmetric : ∀ i j, K i j = K j i
  massPositive : ∀ i, 0 < (Ldl.schurPivotIntervals massRows.intervals i).lower
  strainPositive : ∀ i, 0 < (Ldl.schurPivotIntervals strainRows.intervals i).lower
  stages : Fin 2 → StateWords (Fin n) (PhaseIndex ι)
  forward : Fin 2 → Fin n → Bounds

namespace AuditedBranch

variable {M K : Matrix (Fin n) (Fin n) ℝ} (b : AuditedBranch n ι M K) (s : StepRows (Fin n) ι)

def massFactor : Ldl M :=
  Ldl.ofSchur M b.massRows.intervals (fun i j _ => b.massRows.contains i j) b.massSymmetric b.massPositive

def strainFactor : Ldl K :=
  Ldl.ofSchur K b.strainRows.intervals (fun i j _ => b.strainRows.contains i j) b.strainSymmetric b.strainPositive

def metric : Metric V H := b.massFactor.metric s.restoring s.restoring_pos

def approximate (j : Fin 2) : Z := (b.stages j).decode

def Solves (stage : Fin 2 → Z) : Prop :=
  Stages ((b.metric s).viscous (rowMap K)) ((b.metric s).flux (rowMap s.trace.matrix))
    s.duration ((b.metric s).state s.source.decode)
    (fun j => WithLp.toLp 2 ((b.metric s).dual (s.wind j), 0)) stage

omit [DecidableEq ι] in
theorem exactStages_exists_unique (duration : 0 ≤ s.duration) : ∃! stage, b.Solves s stage :=
  ReciprocalGraph.exact_stages_exists_unique _
    ((b.metric s).viscous_nonneg _ b.strainFactor.nonnegative) _ _ duration _ _

/-- Weak Cartesian equations with the original frozen graph used for
both surface terms and `top` used as the volume integration limit. -/
def PhysicalStages (top : Horizontal → ℝ) (u : V → SlabVelocity) (stages : Fin 2 → Z) : Prop :=
  ∀ j,
    let z := (b.metric s).unscale (stages j)
    let d := inverseTableau (fun i => (b.metric s).unscale (stages i) - s.source.decode) j
    heightPhases d.snd = (fun m ph => s.duration * projectedFlux s.parameters s.band s.frozenGraph (u z.fst) m ph) ∧
    ∀ test : V,
      massPair s.parameters top (u test) (u d.fst) + s.duration * viscousPair s.parameters top (u test) (u z.fst) =
        s.duration * (inner ℝ test (s.wind j) + restoringWork s.parameters s.band s.frozenGraph (heightPhases z.snd) (u test))

omit [DecidableEq ι] in
private theorem physicalStages_of_solves (top : Horizontal → ℝ) (u : V → SlabVelocity)
    (smooth : ∀ a, SmoothVelocity (u a))
    (trace : IsGraphTrace s.parameters s.band s.trace s.frozenGraph u)
    (mass : ∀ a v, inner ℝ a (rowMap M v) = massPair s.parameters top (u a) (u v))
    (strain : ∀ a v, inner ℝ a (rowMap K v) = viscousPair s.parameters top (u a) (u v))
    (stages : Fin 2 → Z) (solves : b.Solves s stages) : b.PhysicalStages s top u stages := by
  intro j
  dsimp only
  let z := (b.metric s).unscale (stages j)
  let d := inverseTableau (fun i => (b.metric s).unscale (stages i) - s.source.decode) j
  have raw := (b.metric s).raw_zero_of_exact_stages (rowMap K) (rowMap s.trace.matrix)
    s.duration s.source.decode s.wind stages solves j
  constructor
  · have row := congrArg (fun r : Z => r.snd) raw
    change d.snd - s.duration • rowMap s.trace.matrix z.fst = 0 at row
    rw [show d.snd = s.duration • rowMap s.trace.matrix z.fst from sub_eq_zero.mp row]
    funext m ph
    change s.duration * heightPhases (rowMap s.trace.matrix z.fst) m ph =
      s.duration * projectedFlux s.parameters s.band s.frozenGraph (u z.fst) m ph
    rw [trace z.fst]
  · intro test
    have row := congrArg (fun r : Z => r.fst) raw
    change (b.metric s).mass d.fst + s.duration • (rowMap K z.fst +
      (rowMap s.trace.matrix).adjoint ((b.metric s).stiffness z.snd) - s.wind j) = 0 at row
    have work := congrArg (inner ℝ test) row
    simp only [inner_add_right, real_inner_smul_right, inner_sub_right, inner_zero_right] at work
    have pressure := graph_trace_pressure s.parameters s.band s.trace s.frozenGraph
      (frozenGeometry_smooth s.parameters s.band false s.source.decode.snd) u smooth trace (b.metric s)
      (finiteMetric_stiffness _ _ _ b.massFactor.pivot_pos s.restoring_pos) z.snd test
    rw [inner_neg_right, neg_eq_iff_eq_neg] at pressure
    change inner ℝ test ((rowMap s.trace.matrix).adjoint ((b.metric s).stiffness z.snd)) = _ at pressure
    have massEq : (b.metric s).mass = rowMap M := b.massFactor.mass_eq _ _
    rw [massEq, mass, strain, pressure] at work
    change massPair s.parameters top (u test) (u d.fst) + s.duration * viscousPair s.parameters top (u test) (u z.fst) =
      s.duration * (inner ℝ test (s.wind j) + restoringWork s.parameters s.band s.frozenGraph (heightPhases z.snd) (u test))
    linarith only [work]

private def timeRow {α : Type} (old : α → ℝ) (stages : Fin 2 → α → ℝ) (j : Fin 2) (i : α) : Bounds :=
  Interval.dot Finset.univ (fun k => Interval.exact (inverseCoefficient j k))
    (fun k => (Interval.exact (stages k i)).sub (Interval.exact (old i)))

private theorem timeRow_contains {α : Type} (old : α → ℝ) (stages : Fin 2 → α → ℝ) (j : Fin 2) (i : α) :
    (timeRow old stages j i).Contains (∑ k, inverseCoefficient j k * (stages k i - old i)) :=
  Interval.dot_contains Finset.univ (fun _ _ => Interval.exact_contains _)
    (fun _ _ => Bounds.sub_contains (Interval.exact_contains _) (Interval.exact_contains _))

private def velocityTime (j : Fin 2) (v : Fin n) : Bounds :=
  timeRow (fun i => s.source.decode.fst i) (fun k i => (b.approximate k).fst i) j v

private def heightTime (j : Fin 2) (h : PhaseIndex ι) : Bounds :=
  timeRow (fun i => s.source.decode.snd i) (fun k i => (b.approximate k).snd i) j h

omit [DecidableEq ι] in
private theorem velocityTime_contains (j : Fin 2) (v : Fin n) :
    (b.velocityTime s j v).Contains ((inverseTableau (fun k => b.approximate k - s.source.decode) j).fst v) := by
  rw [inverseTableau_source, Fin.sum_univ_two]
  have h := timeRow_contains (fun i => s.source.decode.fst i) (fun k i => (b.approximate k).fst i) j v
  rw [Fin.sum_univ_two] at h
  exact h

omit [DecidableEq ι] in
private theorem heightTime_contains (j : Fin 2) (h : PhaseIndex ι) :
    (b.heightTime s j h).Contains ((inverseTableau (fun k => b.approximate k - s.source.decode) j).snd h) := by
  rw [inverseTableau_source, Fin.sum_univ_two]
  have row := timeRow_contains (fun i => s.source.decode.snd i) (fun k i => (b.approximate k).snd i) j h
  rw [Fin.sum_univ_two] at row
  exact row

def momentumRow (j : Fin 2) (v : Fin n) : Bounds :=
  let mass := Interval.dot Finset.univ (b.massRows.intervals v) (b.velocityTime s j)
  let viscosity := Interval.dot Finset.univ (b.strainRows.intervals v)
    (fun i => Interval.exact ((b.approximate j).fst i))
  let pressure := Interval.dot Finset.univ (fun h => s.traceEntry h v)
    (fun h => Interval.mul (Interval.exact (s.restoring h)) (Interval.exact ((b.approximate j).snd h)))
  let spatial := (Interval.add viscosity pressure).sub (Interval.exact (s.wind j v))
  Interval.add mass (Interval.mul (Interval.exact s.duration) spatial)

def heightRow (j : Fin 2) (h : PhaseIndex ι) : Bounds :=
  (b.heightTime s j h).sub (Interval.mul (Interval.exact s.duration)
    (Interval.dot Finset.univ (s.traceEntry h) (fun v => Interval.exact ((b.approximate j).fst v))))

private def residual (j : Fin 2) : Z :=
  (b.metric s).rawResidual (rowMap K) (rowMap s.trace.matrix) s.duration s.source.decode s.wind b.approximate j

theorem momentumRow_contains (j : Fin 2) (v : Fin n) : (b.momentumRow s j v).Contains ((b.residual s j).fst v) := by
  let d := inverseTableau (fun k => b.approximate k - s.source.decode) j
  let z := b.approximate j
  change (b.momentumRow s j v).Contains ((b.metric s).mass d.fst v +
    s.duration * (rowMap K z.fst v + (rowMap s.trace.matrix).adjoint ((b.metric s).stiffness z.snd) v - s.wind j v))
  have stiffnessRow (h : PhaseIndex ι) : (b.metric s).stiffness z.snd h = s.restoring h * z.snd h :=
    finiteMetric_stiffness _ _ _ b.massFactor.pivot_pos s.restoring_pos _ _
  rw [metric, b.massFactor.mass_eq, rowMap_apply, rowMap_apply, rowMap_adjoint]
  change (b.momentumRow s j v).Contains (_ + s.duration * (_ +
    (∑ h, s.trace.matrix h v * ((b.metric s).stiffness z.snd h)) - s.wind j v))
  simp only [stiffnessRow]
  exact Interval.add_contains
    (Interval.dot_contains Finset.univ (fun i _ => b.massRows.contains v i)
      (fun i _ => b.velocityTime_contains s j i))
    (Interval.mul_contains (Interval.exact_contains _)
      (Bounds.sub_contains (Interval.add_contains
        (Interval.dot_contains Finset.univ (fun i _ => b.strainRows.contains v i)
          (fun _ _ => Interval.exact_contains _))
        (Interval.dot_contains Finset.univ (fun h _ => s.trace_contains h v)
          (fun _ _ => Interval.mul_contains (Interval.exact_contains _) (Interval.exact_contains _))))
        (Interval.exact_contains _)))

omit [DecidableEq ι] in
theorem heightRow_contains (j : Fin 2) (h : PhaseIndex ι) : (b.heightRow s j h).Contains ((b.residual s j).snd h) := by
  change (b.heightRow s j h).Contains
    ((inverseTableau (fun k => b.approximate k - s.source.decode) j).snd h -
      s.duration * rowMap s.trace.matrix (b.approximate j).fst h)
  rw [rowMap_apply]
  exact Bounds.sub_contains (b.heightTime_contains s j h)
    (Interval.mul_contains (Interval.exact_contains _) (Interval.dot_contains Finset.univ
      (fun v _ => s.trace_contains h v) (fun _ _ => Interval.exact_contains _)))

/-- Equality of every captured forward interval with its native row update. -/
def ForwardChecked : Prop := ∀ j, b.massFactor.forward (b.momentumRow s j) (b.forward j)

def residualBounds : Bounds := Bounds.sum Finset.univ fun j =>
  let height := Bounds.sum Finset.univ (fun h => Interval.mul (Interval.exact (s.restoring h))
    (Interval.square (b.heightRow s j h)))
  Interval.mul (Interval.exact (weight j)) (Interval.add (b.massFactor.dualSquare (b.forward j)) height)

/-- The weighted outward sum encloses the two native duration-scaled
weak residuals in the mass-dual and height-primal norms. -/
theorem residualBounds_contains (checked : b.ForwardChecked s) :
    (b.residualBounds s).Contains ((b.metric s).budget (rowMap K) (rowMap s.trace.matrix)
      s.duration s.source.decode s.wind b.approximate) := by
  have row (j : Fin 2) :
      (Interval.add (b.massFactor.dualSquare (b.forward j)) (Bounds.sum Finset.univ (fun h =>
        Interval.mul (Interval.exact (s.restoring h)) (Interval.square (b.heightRow s j h))))).Contains
        ((b.metric s).normSquare (b.residual s j)) := by
    rw [← Metric.riesz_norm_square, WithLp.prod_norm_sq_eq_of_L2]
    change Bounds.Contains _
      (‖(b.metric s).dual (b.residual s j).fst‖ ^ 2 + ‖(b.metric s).height (b.residual s j).snd‖ ^ 2)
    rw [show ‖(b.metric s).height (b.residual s j).snd‖ ^ 2 = _ from
      finiteMetric_primal b.massFactor.upper b.massFactor.pivot s.restoring b.massFactor.pivot_pos
        s.restoring_pos (b.residual s j).snd]
    exact Interval.add_contains
      (b.massFactor.dualSquare_contains s.restoring s.restoring_pos (b.residual s j).fst
        (b.momentumRow s j) (b.forward j) (b.momentumRow_contains s j) (checked j))
      (Bounds.sum_contains fun h _ => Interval.mul_contains (Interval.exact_contains _)
        (Interval.square_contains (b.heightRow_contains s j h)))
  have sum := Bounds.sum_contains (is := (Finset.univ : Finset (Fin 2))) fun j _ =>
    Interval.mul_contains (Interval.exact_contains (weight j)) (row j)
  simpa only [residualBounds, Metric.budget, Fin.sum_univ_two, residual] using sum

def energyRadius : ℝ := (Interval.sqrt (Interval.exact ((b.residualBounds s).upper / weight 1))).upper

theorem energyRadius_sound (checked : b.ForwardChecked s) :
    0 ≤ b.energyRadius s ∧ 4 * (b.metric s).budget (rowMap K) (rowMap s.trace.matrix)
      s.duration s.source.decode s.wind b.approximate ≤ (b.energyRadius s) ^ 2 := by
  let q := (b.residualBounds s).upper / weight 1
  have square (j : Fin 2) : 0 ≤ (b.metric s).normSquare (b.residual s j) := by
    rw [← Metric.riesz_norm_square]
    positivity
  have nonnegative : 0 ≤ (b.metric s).budget (rowMap K) (rowMap s.trace.matrix)
      s.duration s.source.decode s.wind b.approximate := by
    unfold Metric.budget
    rw [weight_words.1, weight_words.2]
    exact add_nonneg (mul_nonneg (by norm_num) (square 0)) (mul_nonneg (by norm_num) (square 1))
  have covers := (b.residualBounds_contains s checked).2
  have q_eq : q = 4 * (b.residualBounds s).upper := by
    dsimp only [q]
    rw [weight_words.2]
    ring
  have q_nonnegative : 0 ≤ q := by rw [q_eq]; exact mul_nonneg (by norm_num) (nonnegative.trans covers)
  have root : Real.sqrt q ≤ b.energyRadius s := (Interval.sqrt_contains (Interval.exact_contains q)).2
  refine ⟨(Real.sqrt_nonneg q).trans root, ?_⟩
  have squared := pow_le_pow_left₀ (Real.sqrt_nonneg q) root 2
  rw [Real.sq_sqrt q_nonnegative, q_eq] at squared
  exact (mul_le_mul_of_nonneg_left covers (by norm_num)).trans squared

def exactHeight (stage : Fin 2 → Z) : Heights ι :=
  heightPhases ((b.metric s).height.symm (stage 1).snd)

omit [DecidableEq ι] in
private theorem height_scale (x : H) :
    (b.metric s).height x = heightCoordinates s.parameters s.band (heightPhases x) :=
  heightCoordinates_phase x (b.metric s) s.parameters s.band
    (finiteMetric_height _ _ _ b.massFactor.pivot_pos s.restoring_pos)

omit [DecidableEq ι] in
private theorem exact_measure (stage : Fin 2 → Z) (obs : HeightObserver) :
    inner ℝ (observerDual s.parameters s.band (obs.weights s.band)) (stage 1).snd =
      obs.measure s.parameters s.band (b.exactHeight s stage) := by
  rw [exactHeight, ← obs.observe s.parameters s.band, ← b.height_scale, ContinuousLinearEquiv.apply_symm_apply]

private theorem observer_error (duration : 0 ≤ s.duration) (checked : b.ForwardChecked s)
    (stage : Fin 2 → Z) (solves : b.Solves s stage) (observer : H) :
    |inner ℝ observer ((b.metric s).state (b.approximate 1)).snd - inner ℝ observer (stage 1).snd| ≤
      b.energyRadius s * ‖observer‖ := by
  have error := (b.metric s).observer_error _ b.strainFactor.nonnegative _ _ duration
    s.source.decode s.wind b.approximate stage solves observer
  have radius := b.energyRadius_sound s checked
  rw [inner_sub_right] at error
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg radius.1 (norm_nonneg _))).1
  rw [sq_abs, mul_pow]
  exact error.trans (mul_le_mul_of_nonneg_right radius.2 (sq_nonneg _))

end AuditedBranch

def heightDeltaBounds (weights : PhaseIndex ι → Bounds) (heightDelta : H) (radiusSquare : ℚ) : Bounds :=
  (observerCenter weights heightDelta).inflate (Bounds.sqrtGrid radiusSquare).upper

/-- The same point or square functional sees the signed wet-minus-slab
height. The square-root operand is the exact native rational before its
128-bit outward rounding. Each energy radius comes from its own dense
mass and strain residual, with shared unscaled source and force. -/
theorem wet_minus_slab_height_decision {Mw Kw Ms Ks : Matrix (Fin n) (Fin n) ℝ} (s : StepRows (Fin n) ι)
    (wet : AuditedBranch n ι Mw Kw) (slab : AuditedBranch n ι Ms Ks) (duration : 0 ≤ s.duration)
    (wetForward : wet.ForwardChecked s) (slabForward : slab.ForwardChecked s)
    (obs : HeightObserver) (waves : WaveWords ι)
    (waveMatch : ∀ i j, (waves i j).val = (s.band.frequency i).wavevector j)
    (radiusSquare : ℚ) (lower upper : Std.I64) (answer : GraphHeightToleranceDecision) :
    let weights := obs.weightBounds (Bounds.sqrtGrid 2) waves
    let report := heightDeltaBounds weights ((wet.approximate 1).snd - (slab.approximate 1).snd) radiusSquare
    (radiusSquare : ℝ) = (wet.energyRadius s + slab.energyRadius s) ^ 2 *
      observerDualUpper s.parameters s.band weights →
    lower.val = ⌊report.lower * 1000000000000000⌋ →
    upper.val = ⌈report.upper * 1000000000000000⌉ →
    classify lower upper HEIGHT_TOLERANCE_FM = ok answer →
    ∃ exactWet exactSlab, wet.Solves s exactWet ∧ slab.Solves s exactSlab ∧
      let difference := obs.measure s.parameters s.band (wet.exactHeight s exactWet) -
        obs.measure s.parameters s.band (slab.exactHeight s exactSlab)
      (Bounds.mk (metres lower) (metres upper)).Contains difference ∧ DecisionSound answer difference := by
  intro weights report radiusMatch floor ceil called
  let observer := observerDual s.parameters s.band (obs.weights s.band)
  obtain ⟨exactWet, wetSolves, _⟩ := wet.exactStages_exists_unique s duration
  obtain ⟨exactSlab, slabSolves, _⟩ := slab.exactStages_exists_unique s duration
  have wetError := wet.observer_error s duration wetForward exactWet wetSolves observer
  have slabError := slab.observer_error s duration slabForward exactSlab slabSolves observer
  let centerWet := inner ℝ observer ((wet.metric s).state (wet.approximate 1)).snd
  let centerSlab := inner ℝ observer ((slab.metric s).state (slab.approximate 1)).snd
  let exactW := inner ℝ observer (exactWet 1).snd
  let exactS := inner ℝ observer (exactSlab 1).snd
  have error : |(centerWet - centerSlab) - (exactW - exactS)| ≤
      (wet.energyRadius s + slab.energyRadius s) * ‖observer‖ := by
    rw [show (centerWet - centerSlab) - (exactW - exactS) = (centerWet - exactW) - (centerSlab - exactS) by ring,
      add_mul]
    have triangle := abs_sub_le (centerWet - exactW) (0 : ℝ) (centerSlab - exactS)
    exact (by simpa only [sub_zero, zero_sub, abs_neg] using triangle :
      |(centerWet - exactW) - (centerSlab - exactS)| ≤ |centerWet - exactW| + |centerSlab - exactS|).trans
      (add_le_add wetError slabError)
  have enclosed := obs.weights_enclosed s.band _ (Bounds.sqrtGrid_contains 2 (by norm_num)) waves waveMatch
  have dual : ‖observer‖ ^ 2 ≤ observerDualUpper s.parameters s.band weights :=
    observer_dual_enclosed s.parameters s.band _ _ enclosed
  have q_nonnegative : 0 ≤ radiusSquare := by
    exact_mod_cast (show (0 : ℝ) ≤ (radiusSquare : ℝ) by
      rw [radiusMatch]; exact mul_nonneg (sq_nonneg _) ((sq_nonneg _).trans dual))
  have root := (Bounds.sqrtGrid_contains radiusSquare q_nonnegative).2
  have center : (observerCenter weights ((wet.approximate 1).snd - (slab.approximate 1).snd)).Contains
      (centerWet - centerSlab) := by
    have value := observer_center_encloses s.parameters s.band _ _ enclosed
      ((wet.approximate 1).snd - (slab.approximate 1).snd)
    rw [← wet.height_scale, map_sub, wet.height_scale s (slab.approximate 1).snd,
      ← slab.height_scale, inner_sub_right] at value
    exact value
  have sqError : ((centerWet - centerSlab) - (exactW - exactS)) ^ 2 ≤ (Bounds.sqrtGrid radiusSquare).upper ^ 2 := by
    have rootSquare := pow_le_pow_left₀ (Real.sqrt_nonneg _) root 2
    rw [Real.sq_sqrt (by exact_mod_cast q_nonnegative)] at rootSquare
    rw [← sq_abs ((centerWet - centerSlab) - (exactW - exactS))]
    refine (pow_le_pow_left₀ (abs_nonneg _) error 2).trans (le_trans ?_ rootSquare)
    rw [mul_pow, radiusMatch]
    exact mul_le_mul_of_nonneg_left dual (sq_nonneg _)
  have bounds := Bounds.femtometres_contains (b := report)
    (Bounds.inflate_contains center sqError ((Real.sqrt_nonneg _).trans root)) lower upper floor ceil
  change (Bounds.mk (metres lower) (metres upper)).Contains
    (inner ℝ observer (exactWet 1).snd - inner ℝ observer (exactSlab 1).snd) at bounds
  rw [wet.exact_measure s exactWet obs, slab.exact_measure s exactSlab obs] at bounds
  exact ⟨exactWet, exactSlab, wetSolves, slabSolves, bounds, classify_sound lower upper answer bounds called⟩

/-- Only the full volume forms change. Both physical stage systems use
the original frozen graph for flux and pressure, and the same old state
and wind pairings. The slab control sets the Cartesian volume top to zero. -/
theorem physical_wet_minus_slab_height_decision (p : RationalParameters) (s : StepRows (Fin n) ι)
    (parameters : p.parameters = s.parameters) (graph : ExactSpectrum)
    (graphMatch : ∀ x, value (s.parameters.fundamental • x) graph = (s.frozenGraph x : ℂ))
    (basis : Fin n → SlabVelocity) (smooth : ∀ i, SmoothVelocity (basis i))
    (U : Fin n → VelocityProfiles) (G : Fin n → GradientProfiles)
    (velocityMatch : ∀ i, VelocityMatch s.parameters (U i) (basis i))
    (gradientMatch : ∀ i, GradientMatch s.parameters (G i) (basis i))
    (trace : IsGraphTrace s.parameters s.band s.trace s.frozenGraph (velocity basis))
    (wet : AuditedBranch n ι (massMatrix p (chart p.depth graph) U) (viscousMatrix p (chart p.depth graph) G))
    (slab : AuditedBranch n ι (massMatrix p 1 U) (viscousMatrix p 1 G))
    (duration : 0 ≤ s.duration) (wetForward : wet.ForwardChecked s) (slabForward : slab.ForwardChecked s)
    (obs : HeightObserver) (waves : WaveWords ι)
    (waveMatch : ∀ i j, (waves i j).val = (s.band.frequency i).wavevector j)
    (radiusSquare : ℚ) (lower upper : Std.I64) (answer : GraphHeightToleranceDecision) :
    let weights := obs.weightBounds (Bounds.sqrtGrid 2) waves
    let report := heightDeltaBounds weights ((wet.approximate 1).snd - (slab.approximate 1).snd) radiusSquare
    (radiusSquare : ℝ) = (wet.energyRadius s + slab.energyRadius s) ^ 2 *
      observerDualUpper s.parameters s.band weights →
    lower.val = ⌊report.lower * 1000000000000000⌋ →
    upper.val = ⌈report.upper * 1000000000000000⌉ →
    classify lower upper HEIGHT_TOLERANCE_FM = ok answer →
    ∃ exactWet exactSlab,
      wet.PhysicalStages s s.frozenGraph (velocity basis) exactWet ∧
      slab.PhysicalStages s (fun _ => 0) (velocity basis) exactSlab ∧
      let difference := obs.measure s.parameters s.band (wet.exactHeight s exactWet) -
        obs.measure s.parameters s.band (slab.exactHeight s exactSlab)
      (Bounds.mk (metres lower) (metres upper)).Contains difference ∧ DecisionSound answer difference := by
  intro weights report radiusMatch floor ceil called
  obtain ⟨w, f, wetSolves, slabSolves, enclosed, sound⟩ := wet_minus_slab_height_decision s wet slab duration
    wetForward slabForward obs waves waveMatch radiusSquare lower upper answer radiusMatch floor ceil called
  have top : ContDiff ℝ ∞ s.frozenGraph := frozenGeometry_smooth s.parameters s.band false s.source.decode.snd
  have depth : (p.depth : ℝ) = s.parameters.physical.1.depth := by rw [← parameters]; rfl
  have wetChart (x : Horizontal) :
      value (p.parameters.fundamental • x) (chart p.depth graph) = (depthCoordinate p.parameters (s.frozenGraph x) : ℂ) := by
    rw [parameters]
    exact chart_value s.parameters p.depth depth graph s.frozenGraph graphMatch x
  have slabChart (x : Horizontal) :
      value (p.parameters.fundamental • x) (1 : ExactSpectrum) = (depthCoordinate p.parameters 0 : ℂ) := by
    simp [depthCoordinate, p.parameters.physical.2.depth.ne']
  have ve : ∀ i, VelocityMatch p.parameters (U i) (basis i) := parameters ▸ velocityMatch
  have ge : ∀ i, GradientMatch p.parameters (G i) (basis i) := parameters ▸ gradientMatch
  have wetForms (a v : V) := exactMatrix_pair p _ top.continuous wetChart basis smooth U G ve ge a v
  have slabForms (a v : V) := exactMatrix_pair p _ (@continuous_const _ _ _ _ (0 : ℝ))
    slabChart basis smooth U G ve ge a v
  have wetPhysical := wet.physicalStages_of_solves s s.frozenGraph (velocity basis)
    (velocity_smooth basis smooth) trace
    (fun a v => by simpa only [parameters] using (wetForms a v).1)
    (fun a v => by simpa only [parameters] using (wetForms a v).2) w wetSolves
  have slabPhysical := slab.physicalStages_of_solves s (fun _ => 0) (velocity basis)
    (velocity_smooth basis smooth) trace
    (fun a v => by simpa only [parameters] using (slabForms a v).1)
    (fun a v => by simpa only [parameters] using (slabForms a v).2) f slabSolves
  exact ⟨w, f, wetPhysical, slabPhysical, enclosed, sound⟩

omit [DecidableEq ι] in
/-- A single differing coefficient, including a cross-wave coefficient,
rules out using one mass metric for both residual solves. -/
theorem different_mass_entry_forces_different_metrics {Mw Kw Ms Ks : Matrix (Fin n) (Fin n) ℝ}
    (s : StepRows (Fin n) ι) (wet : AuditedBranch n ι Mw Kw) (slab : AuditedBranch n ι Ms Ks)
    (i j : Fin n) (entry : Mw i j ≠ Ms i j) : wet.metric s ≠ slab.metric s := by
  intro same
  have wetMass : (wet.metric s).mass = rowMap Mw := wet.massFactor.mass_eq _ _
  have slabMass : (slab.metric s).mass = rowMap Ms := slab.massFactor.mass_eq _ _
  have equal : rowMap Mw = rowMap Ms := by rw [← wetMass, ← slabMass, same]
  let probe : V := WithLp.toLp 2 (fun k : Fin n => if k = j then (1 : ℝ) else 0)
  have rows := congrArg (fun M : V →L[ℝ] V => M probe i) equal
  simp only [rowMap_apply] at rows
  have coeff (M : Matrix (Fin n) (Fin n) ℝ) : (∑ k, M i k * probe k) = M i j := by
    change (∑ k, M i k * (if k = j then (1 : ℝ) else 0)) = M i j
    simp [mul_ite]
  exact entry ((coeff Mw).symm.trans (rows.trans (coeff Ms)))

end
end Navier.FreeSurfaceResponseCurl.WetVolume
