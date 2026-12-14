import Navier.FreeSurface.PiecewiseCharge.DriftPortFamily
import Navier.Semantics.DriftDepthMonotoneNative
import Navier.Semantics.DriftMomentRows
import Navier.Semantics.DriftDepthMonotoneImpulse
import Navier.Semantics.DriftAffineFlux

/-! The checked port family for a supplied absorbing-slab moment. -/

namespace Navier.FreeSurface.PiecewiseCharge.DriftMomentRoute

open Set Filter MeasureTheory
open Navier.Semantics.FreeSurfaceVertical Navier.Semantics.FreeSurfaceCellCertificate
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open Navier.Semantics.DriftLoad Navier.Semantics.DriftPort Navier.Semantics.DriftShearNative
open Navier.Semantics.DriftDepthMonotone Navier.Semantics.DriftMomentRows
open Navier.Semantics.DriftShearBound (profileMoment)
open PhysicalModeAdapter DriftEnvelope DriftAllowanceRows DriftSharpKernel DriftPortFamily
open ModalCandidate (frequency)
open Navier.Semantics.DriftSharpMeaning

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Model moment rows use the physical along-wind wavenumber and the fourth-power moment scaling. -/
theorem momentMain_scaled (p : Point) (k0 : ℝ) (hk0 : 0 < k0) (k : Frequency) {e1 M kMain : ℝ} :
    windWave k ^ 2 * (scaledPoint p k0 hk0).1.density * (k0 ^ 4 * M) ≤
      4 * e1 * (scaledPoint p k0 hk0).1.viscosity * kMain ↔
    (k0 * windWave k) ^ 2 * p.1.density * M ≤ 4 * e1 * p.1.viscosity * kMain := by
  have left : windWave k ^ 2 * (scaledPoint p k0 hk0).1.density * (k0 ^ 4 * M) =
      k0 * ((k0 * windWave k) ^ 2 * p.1.density * M) := by
    simp only [scaledPoint]
    field_simp
  have right : 4 * e1 * (scaledPoint p k0 hk0).1.viscosity * kMain =
      k0 * (4 * e1 * p.1.viscosity * kMain) := by
    simp only [scaledPoint]
    ring
  rw [left, right]
  exact mul_le_mul_iff_of_pos_left hk0

private theorem momentWord_on_cell {h a b Qword piLo Mb : ℝ} {Q : ℝ → ℝ} {u U : ℝ → ℝ → ℝ}
    (depth : 0 ≤ h)
    (same : ∀ t ∈ Icc a b, ∀ y ∈ Icc 0 h, u t (1 - y / h) = U t y)
    (moment : ∀ t ∈ Icc a b, profileMoment h (U t) ≤ (Q t) ^ 2 / Real.pi)
    (injected : ∀ t ∈ Icc a b, 0 ≤ Q t ∧ Q t ≤ Qword)
    (piPos : 0 < piLo) (piBound : piLo ≤ Real.pi) (checked : Qword ^ 2 ≤ piLo * Mb) :
    ∀ t ∈ Icc a b, nativeMoment h (u t) ≤ Mb := by
  have shiftClosed : MapsTo (fun s : ℝ => a + s) (Icc 0 (b - a)) (Icc a b) := fun s hs =>
    ⟨le_add_of_nonneg_right hs.1, by linarith [hs.2]⟩
  have moved := nativeMoment_le_moment_word
    (T := b - a) (Q := fun s => Q (a + s)) (u := fun s => u (a + s)) (U := fun s => U (a + s))
    depth (fun _ hs => same _ (shiftClosed hs)) (fun _ hs => moment _ (shiftClosed hs))
    (fun _ hs => injected _ (shiftClosed hs)) piPos piBound checked
  intro t ht
  have hs : t - a ∈ Icc 0 (b - a) := ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 _⟩
  have eq : a + (t - a) = t := by ring
  simpa only [eq] using moved (t - a) hs

/-- A cell inside the physical comparison window reads the actual speed under the depth change. -/
theorem momentCell_of_depth_monotone (p : Point) (k : Frequency)
    {a b T Qword piLo Mb J C s : ℝ} {c : ℝ → DriftCoefficients}
    {Q : ℝ → ℝ} {U u : ℝ → ℝ → ℝ}
    (within : Icc a b ⊆ Icc 0 T)
    (same : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc 0 p.1.depth, u t (1 - y / p.1.depth) = U t y)
    (moment : ∀ t ∈ Icc 0 T, profileMoment p.1.depth (U t) ≤ (Q t) ^ 2 / Real.pi)
    (injected : ∀ t ∈ Icc 0 T, 0 ≤ Q t ∧ Q t ≤ Qword)
    (piPos : 0 < piLo) (piBound : piLo ≤ Real.pi) (checked : Qword ^ 2 ≤ piLo * Mb)
    (speed : ∀ᵐ t ∂timeMeasure a b, SpeedOf p (shear (c t)) (u t))
    (jetWord : ∀ᵐ t ∂timeMeasure a b, ‖jetKernel p k (jet (c t))‖ ≤ J)
    (liftWord : ∀ᵐ t ∂timeMeasure a b, liftNorm p k (lift (c t)) ≤ C)
    (surfaceWord : ∀ᵐ t ∂timeMeasure a b, |surface (c t)| ≤ s) :
    MomentCellPremise p k c u a b Mb J C s where
  speedWord := speed
  momentWord := by
    exact (ae_restrict_mem measurableSet_Icc).mono fun t ht =>
      nativeMoment_le_moment_word p.2.depth.le same moment injected piPos piBound checked t (within ht)
  jetWord := jetWord
  liftWord := liftWord
  surfaceWord := surfaceWord

/-- The physical speed and moment become model premises for coefficients related on the cell. -/
theorem momentPremise_scaled (p : Point) (k0 : ℝ) (hk0 : 0 < k0)
    {a b M : ℝ} {c cf : ℝ → DriftCoefficients} {u : ℝ → ℝ → ℝ}
    (physical : ∀ᵐ t ∂timeMeasure a b,
      SpeedOf p (shear (c t)) (u t) ∧ nativeMoment p.1.depth (u t) ≤ M)
    (aligned : ∀ᵐ t ∂timeMeasure a b, cf t = modelCoefficients k0 (c t)) :
    ∀ᵐ t ∂timeMeasure a b,
      SpeedOf (scaledPoint p k0 hk0) (shear (cf t)) (fun s => k0 * u t s) ∧
      nativeMoment (scaledPoint p k0 hk0).1.depth (fun s => k0 * u t s) ≤ k0 ^ 4 * M := by
  filter_upwards [physical, aligned] with t words hcf
  refine ⟨?_, ?_⟩
  · rw [hcf]
    exact speedOf_scaled p k0 hk0 words.1
  · rw [nativeMoment_scaled p k0 hk0 (u t)]
    exact mul_le_mul_of_nonneg_left words.2 (by positivity)

/-- Keep the actual profile bound when moving the independently checked cell estimates to the model. -/
theorem momentCell_scaled (p : Point) (k0 : ℝ) (hk0 : 0 < k0) (k : Frequency)
    {a b Mb J C s Jmodel Cmodel smodel : ℝ} {c cf : ℝ → DriftCoefficients} {u : ℝ → ℝ → ℝ}
    (premise : MomentCellPremise p k c u a b Mb J C s)
    (aligned : ∀ᵐ t ∂timeMeasure a b, cf t = modelCoefficients k0 (c t))
    (jetWord : ∀ᵐ t ∂timeMeasure a b, ‖jetKernel (scaledPoint p k0 hk0) k (jet (cf t))‖ ≤ Jmodel)
    (liftWord : ∀ᵐ t ∂timeMeasure a b, liftNorm (scaledPoint p k0 hk0) k (lift (cf t)) ≤ Cmodel)
    (surfaceWord : ∀ᵐ t ∂timeMeasure a b, |surface (cf t)| ≤ smodel) :
    MomentCellPremise (scaledPoint p k0 hk0) k cf (fun t s => k0 * u t s)
      a b (k0 ^ 4 * Mb) Jmodel Cmodel smodel where
  speedWord := (momentPremise_scaled p k0 hk0 (premise.speedWord.and premise.momentWord) aligned).mono
    fun _ h => h.1
  momentWord := (momentPremise_scaled p k0 hk0 (premise.speedWord.and premise.momentWord) aligned).mono
    fun _ h => h.2
  jetWord := jetWord
  liftWord := liftWord
  surfaceWord := surfaceWord

/-- The words of one along-wind mode of a certificate cell. -/
structure MomentWords where
  weight : ℝ
  share : ℝ
  ratio : ℝ
  moment : ℝ
  trace : ℝ
  jet : ℝ
  lift : ℝ
  surface : ℝ
  main : ℝ
  curve : ℝ
  jetRate : ℝ
  liftRate : ℝ
  surfaceRate : ℝ
  small : ℝ

abbrev MomentWords.Rows (v : MomentWords) (p : Point) (k : Frequency) (κ : ℝ) : Prop :=
  MomentModeRows p k v.weight v.share v.ratio v.moment v.trace v.jet v.lift v.surface v.main
    v.curve v.jetRate v.liftRate v.surfaceRate v.small κ

/-- The checked history accepts the moment ports using its existing interval and growth checks. -/
theorem portFamily_of_moment {p : Point} {cf : Fin 3 → ℝ → DriftCoefficients} {M : ℕ}
    {w : ℕ → SharpCell} {v : ℕ → Fin 3 → MomentWords} {speed : Fin 3 → ℝ → ℝ → ℝ}
    {reserve X G : ℝ}
    (cells : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → (v c m).Rows p (frequency m) ((w c).rate m))
    (interval : ∀ c, c < M → (w c).start ≤ (w c).stop)
    (history : SharpHistoryRows w M reserve X G)
    (premise : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → MomentCellPremise p (frequency m) (cf m)
      (speed m) (w c).start (w c).stop (v c m).moment (v c m).jet (v c m).lift (v c m).surface) :
    PortFamily p cf M (fun c => (w c).start) (fun c => (w c).stop)
      (fun c m => (v c m).weight * (1 + (v c m).ratio) + (v c m).share)
      (fun c m => (w c).rate m) X G :=
  PortFamily.of_history history interval fun c hc m along =>
    moment_cellPort_exp p (frequency m) (cells c hc m along) (premise c hc m along)


/-- The original affine stress packet supplies the impulse word on every contained port cell. -/
theorem injected_of_affine_base (p : Point) {n M : ℕ} {node : ℕ → ℝ} {Q : ℝ → ℝ}
    {W U : ℝ → ℝ → ℝ} {w : ℕ → SharpCell} {T first last Qhi : ℝ}
    (agreement : SmoothStages.MatchesStress p.1.depth n node Q W U
      (Navier.Semantics.DriftAffineFlux.affineStress T first last) p.1.density)
    (origin : node 0 = 0) (finish : node n = T) (initial : Q (node 0) = 0)
    (duration : 0 < T) (first_nonneg : 0 ≤ first) (last_nonneg : 0 ≤ last)
    (checked : T * (first + last) / (2 * p.1.density) ≤ Qhi)
    (within : ∀ c < M, Icc (w c).start (w c).stop ⊆ Icc 0 T) :
    ∀ c < M, ∀ t ∈ Icc (w c).start (w c).stop, 0 ≤ Q t ∧ Q t ≤ Qhi := by
  have continuous_stress : Continuous (Navier.Semantics.DriftAffineFlux.affineStress T first last) := by
    unfold Navier.Semantics.DriftAffineFlux.affineStress
    fun_prop
  have identified := agreement.impulse_eq initial (continuous_stress.intervalIntegrable _ _)
  rw [origin, finish] at identified
  have budget := Navier.Semantics.DriftAffineFlux.affine_impulse_bounded duration p.2.density
    first_nonneg last_nonneg checked
  intro c hc t ht
  have time := within c hc ht
  simpa only [← identified t time] using budget t time

/-- A family from an actual inherited slab, with separate physical impulse and model rate rows. -/
theorem portFamily_of_depth_monotone {p : Point} {k0 : ℝ} (scale : 0 < k0)
    {n M : ℕ} {node : ℕ → ℝ} {Q : ℝ → ℝ} {W U u : ℝ → ℝ → ℝ}
    {physical cf : Fin 3 → ℝ → DriftCoefficients} {w : ℕ → SharpCell} {v : ℕ → Fin 3 → MomentWords}
    {reserve X G piLo : ℝ} {Qword Mb : ℕ → ℝ}
    (chain : SmoothStages p.1.depth n node Q W U)
    (origin : node 0 = 0) (rest : ∀ y ∈ Icc 0 p.1.depth, U (node 0) y = 0)
    (same : ∀ t ∈ Icc (node 0) (node n), ∀ y ∈ Icc 0 p.1.depth, u t (1 - y / p.1.depth) = U t y)
    (cells : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 →
      (v c m).Rows (scaledPoint p k0 scale) (frequency m) ((w c).rate m))
    (interval : ∀ c, c < M → (w c).start ≤ (w c).stop)
    (history : SharpHistoryRows w M reserve X G)
    (within : ∀ c, c < M → Icc (w c).start (w c).stop ⊆ Icc 0 (node n))
    (injected : ∀ c, c < M → ∀ t ∈ Icc (w c).start (w c).stop, 0 ≤ Q t ∧ Q t ≤ Qword c)
    (piPos : 0 < piLo) (piBound : piLo ≤ Real.pi)
    (checked : ∀ c, c < M → (Qword c) ^ 2 ≤ piLo * Mb c)
    (modelMoment : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → k0 ^ 4 * Mb c ≤ (v c m).moment)
    (speed : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 →
      ∀ᵐ t ∂timeMeasure (w c).start (w c).stop, SpeedOf p (shear (physical m t)) (u t))
    (aligned : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 →
      ∀ᵐ t ∂timeMeasure (w c).start (w c).stop, cf m t = modelCoefficients k0 (physical m t))
    (jetWord : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
      ‖jetKernel (scaledPoint p k0 scale) (frequency m) (jet (cf m t))‖ ≤ (v c m).jet)
    (liftWord : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
      liftNorm (scaledPoint p k0 scale) (frequency m) (lift (cf m t)) ≤ (v c m).lift)
    (surfaceWord : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
      |surface (cf m t)| ≤ (v c m).surface) :
    PortFamily (scaledPoint p k0 scale) cf M (fun c => (w c).start) (fun c => (w c).stop)
      (fun c m => (v c m).weight * (1 + (v c m).ratio) + (v c m).share)
      (fun c m => (w c).rate m) X G := by
  have physicalMoment := chain.profileMoment_le_from_rest p.2.depth rest
  rw [origin] at same physicalMoment
  refine portFamily_of_moment (speed := fun _ t s => k0 * u t s) cells interval history fun c hc m along => ?_
  have moment := momentWord_on_cell p.2.depth.le
    (fun t ht => same t (within c hc ht)) (fun t ht => physicalMoment t (within c hc ht))
    (injected c hc) piPos piBound (checked c hc)
  have physicalWords : ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
      SpeedOf p (shear (physical m t)) (u t) ∧ nativeMoment p.1.depth (u t) ≤ Mb c :=
    (speed c hc m along).and ((ae_restrict_mem measurableSet_Icc).mono fun t ht => moment t ht)
  have model := momentPremise_scaled p k0 scale physicalWords (aligned c hc m along)
  exact ⟨model.mono (fun _ h => h.1), model.mono (fun _ h => h.2.trans (modelMoment c hc m along)),
    jetWord c hc m along, liftWord c hc m along, surfaceWord c hc m along⟩

end Navier.FreeSurface.PiecewiseCharge.DriftMomentRoute

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftMomentRoute.momentMain_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftMomentRoute.momentMain_scaled

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftMomentRoute.momentCell_of_depth_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftMomentRoute.momentCell_of_depth_monotone

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftMomentRoute.momentCell_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftMomentRoute.momentCell_scaled

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftMomentRoute.portFamily_of_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftMomentRoute.portFamily_of_moment

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftMomentRoute.portFamily_of_depth_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftMomentRoute.portFamily_of_depth_monotone

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftMomentRoute.injected_of_affine_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftMomentRoute.injected_of_affine_base
