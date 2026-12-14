import Navier.FreeSurface.PiecewiseCharge.DeclaredDefect

/-! A declared load that is the sum of a drift part and a time defect.

A drift-aware reference solves its poloidal equation with the drift of surrogate coefficients
`c̃` as a load and declares that load, `Λd`; the defect proposer then declares the time defect of
the collocation, `Λe`, on top. The kernel reads the summed words `Λ` and the defect words `Λe`:
the charge is on the sum, the price on the defect, and the drift part is the exact difference
`Λ - Λe` of rational words.

* The declared load is linear in its words (`declaredLoad_add`, `declaredLoad_sub`).
* The mismatch splits: with `λ = λd + λe`, `‖driftChannel c C - P λ‖` is at most the channel of
  `c - c̃`, the projection remainder `‖driftChannel c̃ C - λd‖` of the drift part and `‖λe‖`
  (`split_mismatch_le`); over a cell the first is the reference allowance of `c - c̃`
  (`declaredMismatch_le_split`), and at the rows of the difference, a remainder word for the
  drift part and the price row of the defect, the mismatch is at most `a + ρd + ρe`
  (`cellMismatch_le_of_rows_split`).
* The remainder in slope form: tested on `x`, `driftChannel c̃ C - P u` pairs the density
  `g = α Q(c̃, C) - ℓ(u)` with the slopes of `x`, `Q` the slope density of the drift and
  `ℓ(u) = ρ h Kstar (values u) + ρ / (q ^ 2 h) slopes u` that of the mass pairing
  (`remainder_inner`). Its norm is that of `g` in the inverse of the mass form
  `ρ h Kstar K + ρ / (q ^ 2 h)` on slopes (not formalized); any witness `A` bounds it without
  the inverse, `‖·‖ ^ 2 ≤ ‖A‖ ^ 2 / (ρ h) + (q ^ 2 h / ρ) ‖g - Kstar A‖ ^ 2`
  (`remainder_norm_le_witness`; at `A = ρ h values r`, `r` the remainder, the two sides agree,
  which is not used), and `A = 0` is the slope majorant `‖·‖ ≤ √(q ^ 2 h / ρ) ‖g‖`
  (`remainder_norm_le`). Over a cell, Cauchy-Schwarz in time turns the
  witness bound into one row `D ∫ (‖A‖ ^ 2 / (ρ h) + (q ^ 2 h / ρ) ‖g - Kstar A‖ ^ 2) ≤ ρd ^ 2`
  (`projection_le_of_witness`), a polynomial functional of the words when `c̃`, the reference
  and `A` are polynomial in depth and time.

`sharp_split_height_bound` is the declared history of the combined route: the charge on the
summed words, the price on the defect words, the allowance rows on the layer words of `c - c̃`,
and the projection remainder of the drift part as a premise. -/

namespace Navier.FreeSurface.PiecewiseCharge.DeclaredSplit

open Set Filter MeasureTheory Finset Real
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfacePrimitive
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceModeWeakEnergy
open Navier.Semantics.FreeSurfaceCellCertificate
open Navier.Semantics.FreeSurfaceModeTraction
open Navier.Semantics.FreeSurfaceModeCrosswind
open Navier.Semantics.DriftKernel Navier.Semantics.DriftLoad Navier.Semantics.DriftPort
open Navier.Semantics.DriftTube
open Navier.Semantics.DriftAllowanceBound
open Navier.Semantics.DriftDeclared (poloidalH_norm_le declared_mismatch_le)
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open Navier.Semantics.FreeSurfaceModeKineticStability (intervalIntegrable_of_time)
open Navier.Semantics.DriftSharp Navier.Semantics.DriftSharpPort
open Navier.Semantics.DriftSharpMeaning
open Navier.Semantics.DefiniteCertificate
open TensorCell PhysicalModeAdapter ModalCandidate ModalMoments EnergyHistory
open DriftEnvelope DriftHistory DriftSharpKernel DriftRefinedHistory DriftAllowanceRows
open DriftRadiusMeaning DriftReaders DriftCheckedHeight DriftDeclared DriftDeclaredHistory
open DeclaredCharge DeclaredDefect
open History (semanticStart semanticStart_real_succ errorRoot)

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### The declared load is linear in its words -/

private theorem interpolate_add (a b : Fin 3 → Primal) (i : Fin 3) :
    interpolate ((a + b) 0) ((a + b) 1) ((a + b) 2) i =
      interpolate (a 0) (a 1) (a 2) i + interpolate (b 0) (b 1) (b 2) i := by
  fin_cases i <;> simp only [interpolate, Pi.add_apply] <;> simp <;> module

/-- The curvature of a declared load is additive in the words. -/
theorem declaredCurvature_add (a b : Fin 3 → Primal) (i : Fin 3) :
    declaredCurvature (a + b) i = declaredCurvature a i + declaredCurvature b i := by
  change TrajectoryEndpoints.curvature (interpolate ((a + b) 0) ((a + b) 1) ((a + b) 2) i) =
    TrajectoryEndpoints.curvature (interpolate (a 0) (a 1) (a 2) i) +
      TrajectoryEndpoints.curvature (interpolate (b 0) (b 1) (b 2) i)
  rw [interpolate_add, TrajectoryEndpoints.curvature_add]

/-- **The declared load is additive in its words.** -/
theorem declaredLoad_add (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    (a b : Fin 2 → Fin 3 → Primal) (t : ℝ) :
    declaredLoad c hc m start (a + b) t =
      declaredLoad c hc m start a t + declaredLoad c hc m start b t := by
  unfold declaredLoad
  rw [← map_add]
  congr 1
  unfold testVelocity
  apply PiLp.ext
  intro p
  simp only [PiLp.add_apply, Pi.add_apply]
  rw [← map_add]
  congr 1
  unfold data
  apply PiLp.ext
  intro j
  fin_cases j
  · simp only [PiLp.add_apply, powerValue, declaredCurvature_add]
    simp
    module
  · simp

/-- The declared load of a difference of words is the difference of the declared loads. -/
theorem declaredLoad_sub (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    (a b : Fin 2 → Fin 3 → Primal) (t : ℝ) :
    declaredLoad c hc m start (a - b) t =
      declaredLoad c hc m start a t - declaredLoad c hc m start b t := by
  have split := declaredLoad_add c hc m start (a - b) b t
  rw [sub_add_cancel] at split
  rw [split, add_sub_cancel_right]

/-! ### The mismatch splits -/

section Split

variable (p : Point) (k : Frequency)

/-- **The pointwise split.** With the declared load `zd + ze`, the mismatch is at most the channel
of `c - c̃`, the projection remainder of the drift part and the defect part. -/
theorem split_mismatch_le (c cs : DriftCoefficients) (C : W p k) (zd ze : H p k) :
    ‖driftChannel p k c C - poloidalH p k (zd + ze)‖ ≤
      ‖driftChannel p k (c - cs) C‖ + ‖driftChannel p k cs C - zd‖ + ‖ze‖ := by
  refine (declared_mismatch_le p k c cs C (zd + ze)).trans ?_
  have : ‖driftChannel p k cs C - (zd + ze)‖ ≤ ‖driftChannel p k cs C - zd‖ + ‖ze‖ := by
    rw [← sub_sub]
    exact norm_sub_le _ _
  linarith

/-- **The split over a cell.** For true and surrogate coefficients bounded on the cell and square
integrable parts `λd`, `λe`: the mismatch of `λd + λe` is at most the reference allowance of
`c - c̃`, the integral of the projection remainder of `λd` and the integral of `‖λe‖`. -/
theorem declaredMismatch_le_split {a b Cc Cs : ℝ} (order : a ≤ b)
    {c cs : ℝ → DriftCoefficients} (measurable : AEStronglyMeasurable c (timeMeasure a b))
    (bounded : ∀ᵐ t ∂timeMeasure a b, ‖c t‖ ≤ Cc)
    (measurableS : AEStronglyMeasurable cs (timeMeasure a b))
    (boundedS : ∀ᵐ t ∂timeMeasure a b, ‖cs t‖ ≤ Cs)
    (C : ℝ → W p k) (continuousC : Continuous C) (ld le : ℝ → H p k)
    (hd : MemLp ld 2 (timeMeasure a b)) (he : MemLp le 2 (timeMeasure a b)) :
    declaredMismatch p k a b c C (fun x => ld x + le x) ≤
      referenceAllowance p k a b (fun x => c x - cs x) C +
        (∫ x in a..b, ‖driftChannel p k (cs x) (C x) - ld x‖) + ∫ x in a..b, ‖le x‖ := by
  have ha : a ∈ Icc a b := ⟨le_rfl, order⟩
  have hb : b ∈ Icc a b := ⟨order, le_rfl⟩
  have base := declaredMismatch_le_surrogate p k order measurable bounded measurableS boundedS C
    continuousC (fun x => ld x + le x) (hd.add he)
  have hC : MemLp C 2 (timeMeasure a b) := continuous_time_memLp continuousC
  have channel : MemLp (fun x => driftChannel p k (cs x) (C x)) 2 (timeMeasure a b) :=
    (InnerProductSpace.toDual ℝ (H p k)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      (bilinear_memLp (driftVolume p k) (stateInclusion p k) measurableS boundedS hC)
  have iSum := intervalIntegrable_of_time ((channel.sub (hd.add he)).norm.integrable one_le_two)
    ha hb
  have iDrift := intervalIntegrable_of_time ((channel.sub hd).norm.integrable one_le_two) ha hb
  have iDefect := intervalIntegrable_of_time (he.norm.integrable one_le_two) ha hb
  have pointwise := intervalIntegral.integral_mono_on order iSum (iDrift.add iDefect)
    fun x _ => (show ‖driftChannel p k (cs x) (C x) - (ld x + le x)‖ ≤
      ‖driftChannel p k (cs x) (C x) - ld x‖ + ‖le x‖ by
        rw [← sub_sub]
        exact norm_sub_le _ _)
  rw [intervalIntegral.integral_add iDrift iDefect] at pointwise
  simp only [Pi.sub_apply, Pi.add_apply] at pointwise base
  linarith

end Split

/-! ### The remainder in slope form -/

section SlopeForm

variable (p : Point) (k : Frequency)

/-- The slope density of the mass pairing of a kinetic state:
`ℓ(u) = ρ h Kstar (values u) + ρ / (q ^ 2 h) slopes u`. -/
def loadDensity (u : H p k) : PhasePair :=
  (p.1.density * p.1.depth) • pairMap Kstar (values p k u) +
    (p.1.density / (waveNumber k ^ 2 * p.1.depth)) • slopes p k u

/-- One phase of the mass pairing of a poloidal part, in mass coordinates. -/
private theorem scalar_poloidal_inner (u x : ScalarH p k) :
    inner ℝ (scalarPoloidalH p k u) x =
      (p.1.density * p.1.depth) *
          inner ℝ (K ((massCoordinates p k).symm u 0)) (K ((massCoordinates p k).symm x 0)) +
        (p.1.density / (waveNumber k ^ 2 * p.1.depth)) *
          inner ℝ ((massCoordinates p k).symm u 0) ((massCoordinates p k).symm x 0) := by
  obtain ⟨d, rfl⟩ := (massCoordinates p k).surjective u
  obtain ⟨e, rfl⟩ := (massCoordinates p k).surjective x
  rw [scalarPoloidalH_coordinates, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  change inner ℝ (massMap p k (poloidalData d)) (massMap p k e) = _
  rw [massMap_inner, poloidalData_zero]
  simp only [poloidalData_one, inner_zero_left, mul_zero, add_zero]

/-- **The mass pairing in slope form.** The poloidal part of `u` pairs with a test `x` as its
slope density `ℓ(u)` with the slopes of `x`. -/
theorem inner_poloidalH_slopes (u x : H p k) :
    inner ℝ (poloidalH p k u) x = inner ℝ (loadDensity p k u) (slopes p k x) := by
  rw [loadDensity, inner_add_left, real_inner_smul_left, real_inner_smul_left, ← inner_pairMap_K]
  simp only [PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [poloidalH_apply, scalar_poloidal_inner, values_eq, pairMap_apply, pairMap_apply,
    slopes_apply, slopes_apply]

/-- **The remainder in slope form.** Tested on `x`, the projection remainder of a declared load
`u` against the drift of `c̃` on `C` pairs `g = α Q(c̃, C) - ℓ(u)` with the slopes of `x`. -/
theorem remainder_inner (cs : DriftCoefficients) (C : W p k) (u x : H p k) :
    inner ℝ (driftChannel p k cs C - poloidalH p k u) x =
      inner ℝ (windWave k • slopeDensity p k cs C - loadDensity p k u) (slopes p k x) := by
  rw [inner_sub_left, inner_sub_left, inner_poloidalH_slopes, driftChannel,
    InnerProductSpace.toDual_symm_apply, driftVolume_slope_form, real_inner_smul_left]

/-- Two weighted Cauchy-Schwarz terms. -/
private theorem two_term_le {a b x y α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    a * x + b * y ≤ Real.sqrt (a ^ 2 / α + b ^ 2 / β) * Real.sqrt (α * x ^ 2 + β * y ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  have key : (a ^ 2 / α + b ^ 2 / β) * (α * x ^ 2 + β * y ^ 2) - (a * x + b * y) ^ 2 =
      (a * β * y - b * α * x) ^ 2 / (α * β) := by
    field_simp
    ring
  have : 0 ≤ (a * β * y - b * α * x) ^ 2 / (α * β) := by positivity
  linarith

/-- **The remainder norm with a witness.** For any phase pair `A`, the projection remainder is at
most `√(‖A‖ ^ 2 / (ρ h) + (q ^ 2 h / ρ) ‖g - Kstar A‖ ^ 2)`. No inverse of the mass form is
needed: the witness is proposed outside, and the bound is sharp at `A = ρ h values r`, `r` the
remainder (not proved here). -/
theorem remainder_norm_le_witness (cs : DriftCoefficients) (C : W p k) (u : H p k)
    (A : PhasePair) :
    ‖driftChannel p k cs C - poloidalH p k u‖ ≤
      Real.sqrt (‖A‖ ^ 2 / (p.1.density * p.1.depth) +
        waveNumber k ^ 2 * p.1.depth / p.1.density *
          ‖windWave k • slopeDensity p k cs C - loadDensity p k u - pairMap Kstar A‖ ^ 2) := by
  set z := driftChannel p k cs C - poloidalH p k u
  set g := windWave k • slopeDensity p k cs C - loadDensity p k u
  have hm : 0 < p.1.density * p.1.depth := mul_pos p.2.density p.2.depth
  have hw : 0 < p.1.density / (waveNumber k ^ 2 * p.1.depth) := by
    have := p.2.density; have := p.2.depth; have := waveNumber_pos k; positivity
  have inverse : waveNumber k ^ 2 * p.1.depth / p.1.density =
      1 / (p.1.density / (waveNumber k ^ 2 * p.1.depth)) := by
    have := p.2.density.ne'; have := p.2.depth.ne'; have := (waveNumber_pos k).ne'
    field_simp
  have split : inner ℝ z z =
      inner ℝ A (values p k z) + inner ℝ (g - pairMap Kstar A) (slopes p k z) := by
    rw [values_eq, inner_pairMap_K, ← inner_add_left, add_sub_cancel]
    exact remainder_inner p k cs C u z
  have bound : inner ℝ z z ≤ ‖A‖ * ‖values p k z‖ + ‖g - pairMap Kstar A‖ * ‖slopes p k z‖ := by
    rw [split]
    exact add_le_add (real_inner_le_norm _ _) (real_inner_le_norm _ _)
  have readers := readers_norm_sq_le p k z
  have cs := two_term_le (a := ‖A‖) (b := ‖g - pairMap Kstar A‖) (x := ‖values p k z‖)
    (y := ‖slopes p k z‖) hm hw
  have root : Real.sqrt (p.1.density * p.1.depth * ‖values p k z‖ ^ 2 +
      p.1.density / (waveNumber k ^ 2 * p.1.depth) * ‖slopes p k z‖ ^ 2) ≤ ‖z‖ :=
    (Real.sqrt_le_sqrt readers).trans (Real.sqrt_sq (norm_nonneg z)).le
  set B := Real.sqrt (‖A‖ ^ 2 / (p.1.density * p.1.depth) +
    ‖g - pairMap Kstar A‖ ^ 2 / (p.1.density / (waveNumber k ^ 2 * p.1.depth)))
  have hB : B = Real.sqrt (‖A‖ ^ 2 / (p.1.density * p.1.depth) +
      waveNumber k ^ 2 * p.1.depth / p.1.density * ‖g - pairMap Kstar A‖ ^ 2) := by
    rw [inverse, one_div_mul_eq_div]
  rw [← hB]
  have squared : ‖z‖ ^ 2 ≤ B * ‖z‖ := by
    rw [← real_inner_self_eq_norm_sq]
    exact bound.trans (cs.trans (mul_le_mul_of_nonneg_left root (Real.sqrt_nonneg _)))
  rcases (norm_nonneg z).eq_or_lt with zero | positive
  · rw [← zero]
    exact Real.sqrt_nonneg _
  · nlinarith

/-- **The slope majorant.** `‖driftChannel c̃ C - P u‖ ≤ √(q ^ 2 h / ρ) ‖α Q(c̃, C) - ℓ(u)‖`, the
witness bound at `A = 0`. -/
theorem remainder_norm_le (cs : DriftCoefficients) (C : W p k) (u : H p k) :
    ‖driftChannel p k cs C - poloidalH p k u‖ ≤ Real.sqrt (waveNumber k ^ 2 * p.1.depth / p.1.density) *
      ‖windWave k • slopeDensity p k cs C - loadDensity p k u‖ := by
  have bound := remainder_norm_le_witness p k cs C u 0
  simp only [norm_zero, map_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, zero_add] at bound
  rwa [Real.sqrt_mul (by have := p.2.density; have := p.2.depth; positivity),
    Real.sqrt_sq (norm_nonneg _)] at bound

/-- **The remainder row over a cell.** With continuous witness bounds `M t` of the projection
remainder at every time (for instance the witness bound of `remainder_norm_le_witness` with a
continuous witness), the row `D ∫ M ^ 2 ≤ ρ ^ 2`, `ρ ≥ 0`, bounds its integral by `ρ`. -/
theorem projection_le_of_witness {a b ρ : ℝ} (order : a ≤ b) (R M : ℝ → ℝ)
    (integrable : IntervalIntegrable R volume a b) (continuous : Continuous M)
    (pointwise : ∀ t ∈ Icc a b, R t ≤ M t) (word : 0 ≤ ρ)
    (row : (b - a) * ∫ t in a..b, M t ^ 2 ≤ ρ ^ 2) : ∫ t in a..b, R t ≤ ρ := by
  have mono := intervalIntegral.integral_mono_on order integrable
    (continuous.intervalIntegrable a b) pointwise
  have cs := integral_le_sqrt_duration order continuous
  rw [← Real.sqrt_mul (sub_nonneg.2 order)] at cs
  exact mono.trans (cs.trans ((Real.sqrt_le_sqrt row).trans (Real.sqrt_sq word).le))

end SlopeForm

/-! ### The mismatch rows of the split -/

/-- **The split mismatch rows.** Summed words `Λ` and defect words `Λe`; true and surrogate
coefficients bounded on the cell; the difference `c - c̃` below the layer words `w`, the readers
below the moments `M` and the allowance rows at the words of the difference; the projection
remainder of the drift part `Λ - Λe` below `ρd`; the price row `D · declaredKinetic Λe ≤ ρe ^ 2`,
`ρe ≥ 0`. Then the mismatch of the declared load of `Λ` is at most `a + ρd + ρe`. -/
theorem cellMismatch_le_of_rows_split (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    {Cc Cs : ℝ} (cf cs : ℝ → DriftCoefficients)
    (measurable : AEStronglyMeasurable cf (timeMeasure start (start + (c.duration : ℝ))))
    (bounded : ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)), ‖cf t‖ ≤ Cc)
    (measurableS : AEStronglyMeasurable cs (timeMeasure start (start + (c.duration : ℝ))))
    (boundedS : ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)), ‖cs t‖ ≤ Cs)
    (lam defect : Fin 2 → Fin 3 → Primal) (w : LayerWords) (M : ReaderMoments)
    (r : AllowanceRoots) {allowance remainder ρ : ℝ}
    (layer : ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)),
      LayerAt (point c hc) (frequency m) (cf t - cs t) w)
    (below : ReadersBelow (point c hc) (frequency m) start (start + (c.duration : ℝ)) w.level
      (form c hc m start) M)
    (rows : AllowanceRows (point c hc) (frequency m) (c.duration : ℝ) w M r allowance)
    (projection : ∫ x in start..start + (c.duration : ℝ),
      ‖driftChannel _ _ (cs x) (form c hc m start x) -
        declaredLoad c hc m start (lam - defect) x‖ ≤ remainder)
    (word : 0 ≤ ρ) (price : (c.duration : ℝ) * declaredKinetic c m defect ≤ ρ ^ 2) :
    cellMismatch c hc m start cf (declaredLoad c hc m start lam) ≤ allowance + remainder + ρ := by
  have order : start ≤ start + (c.duration : ℝ) :=
    le_add_of_nonneg_right (by exact_mod_cast hc.2.le)
  have parts : declaredLoad c hc m start lam = fun x =>
      declaredLoad c hc m start (lam - defect) x + declaredLoad c hc m start defect x := by
    funext x
    rw [← declaredLoad_add, sub_add_cancel]
  have split := declaredMismatch_le_split _ _ order measurable bounded measurableS boundedS
    (form c hc m start) (form_continuous c hc m start) _ _
    (continuous_time_memLp (declaredLoad_continuous c hc m start (lam - defect)))
    (continuous_time_memLp (declaredLoad_continuous c hc m start defect))
  have allowed : driftAllowance c hc m start (fun x => cf x - cs x) ≤ allowance :=
    driftAllowance_le_of_rows c hc m start (fun x => cf x - cs x) w M r layer below rows
  have priced := declaredLoad_integral_le c hc m start defect word price
  unfold cellMismatch
  rw [parts]
  unfold driftAllowance at allowed
  linarith

/-- With zero defect words the split rows are `cellMismatch_le_of_rows` at the remainder of the
whole declared load. -/
theorem cellMismatch_le_of_rows_split_zero (c : CellData) (hc : c.Valid) (m : Fin 3)
    (start : ℝ) {Cc Cs : ℝ} (cf cs : ℝ → DriftCoefficients)
    (measurable : AEStronglyMeasurable cf (timeMeasure start (start + (c.duration : ℝ))))
    (bounded : ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)), ‖cf t‖ ≤ Cc)
    (measurableS : AEStronglyMeasurable cs (timeMeasure start (start + (c.duration : ℝ))))
    (boundedS : ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)), ‖cs t‖ ≤ Cs)
    (lam : Fin 2 → Fin 3 → Primal) (w : LayerWords) (M : ReaderMoments)
    (r : AllowanceRoots) {allowance remainder : ℝ}
    (layer : ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)),
      LayerAt (point c hc) (frequency m) (cf t - cs t) w)
    (below : ReadersBelow (point c hc) (frequency m) start (start + (c.duration : ℝ)) w.level
      (form c hc m start) M)
    (rows : AllowanceRows (point c hc) (frequency m) (c.duration : ℝ) w M r allowance)
    (projection : ∫ x in start..start + (c.duration : ℝ),
      ‖driftChannel _ _ (cs x) (form c hc m start x) - declaredLoad c hc m start lam x‖ ≤
        remainder) :
    cellMismatch c hc m start cf (declaredLoad c hc m start lam) ≤ allowance + remainder := by
  have load : ∀ x, declaredLoad c hc m start 0 x = 0 := fun x => by
    have twice := declaredLoad_add c hc m start 0 0 x
    rw [add_zero] at twice
    exact left_eq_add.mp twice
  have zero : (declaredKinetic c m 0 : ℝ) = 0 := by
    rw [← declaredLoad_kinetic c hc m start 0]
    simp [load]
  have bound := cellMismatch_le_of_rows_split c hc m start cf cs measurable bounded measurableS
    boundedS lam 0 w M r layer below rows (by simpa only [sub_zero] using projection) le_rfl
    (by rw [zero, mul_zero]; norm_num)
  linarith

/-! ### The history -/

/-- **The height bound of a sharp drift history whose drift-aware reference declares its drift
and its time defect.** Per radius cell `n` and mode `m` the summed words `Λ n m` and the defect
words `Λe n m`, the drift part being `Λ n m - Λe n m`. Hypotheses by group.

Kernel rows: the basis rows, the rows of every certificate cell `c < M`, the history rows, the
declared radius rows (`DeclaredRadiusRows`) and their time rows (`RadiusTiling`); per radius cell
`n < N` the charge words `Im n m ≥ modeDeclaredI` of the SUMMED words on every mode; per
along-wind mode the price row `ρ n m ≥ 0`, `D n · declaredKinetic (Λe n m) ≤ ρ n m ^ 2` of the
DEFECT words, the allowance kernel rows at the physical layer words `pw n m` of the DIFFERENCE
of the true and surrogate coefficients, the node `node n m` of their level, the roots `r n m`
and the allowance word `a n m`, the traction row `r_T s r_η ≤ T n m` at the model surface word
`s = speed n m ≥ 0`, and the mismatch row `a n m + ρd n m + ρ n m ≤ Z n m`; on the crosswind
mode the price row `ρ n 1 ≥ 0`, `D n · declaredKinetic (Λ n 1) ≤ ρ n 1 ^ 2` of the summed words,
`0 ≤ T n 1` and `ρ n 1 ≤ Z n 1`.

Alignment of the contact: the lane parameters, the history starting at `initial = 0`, the
charge, kinematic and duration words of each radius cell those of the history, exact joins, and
the pi words.

Analytic premises: `StepProfilePremise` on the radius cells.

Layer premises: per radius cell and along-wind mode, almost everywhere on the cell, the model
difference `cf - cs` is `modelCoefficients k0` of physical coefficients obeying `PhysicalLayerAt`
at `pw n m`, and the TRUE model surface speed is at most `speed n m`.

Projection premises: per radius cell and along-wind mode, the surrogate is measurable and
bounded on the cell and the projection remainder of the drift part,
`∫ ‖driftChannel (cs t) C(t) - λ(Λ - Λe)(t)‖`, is at most `ρd n m`. These are not rows: the
remainder has the slope form of `remainder_inner` and the witness row of
`projection_le_of_witness`, polynomial in the words, but no kernel checks it here.

Modelling premises: the slices, the actual solution on each radius cell and the entry premise
`errorRoot ≤ e`.

Then on every radius cell `n < N` the joint height error root is at most `H`. -/
theorem sharp_split_height_bound (h : History.Data) (hv : h.Valid) (initial : ℚ) (N M : ℕ)
    (b : SharpBasis) (w : ℕ → SharpCell) (cert : ℕ → Certificate) {γ : ℝ → ℝ}
    (cf cs physical : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m)) (reserve X G : ℝ)
    {e H : ℝ} {I K D R S Ta A B Za s : ℕ → ℝ} {T Z : ℕ → Fin 3 → ℝ} {cell : ℕ → ℕ}
    (words defect : ℕ → Fin 3 → Fin 2 → Fin 3 → Primal) (Im ρ ρd speed : ℕ → Fin 3 → ℝ)
    (pw : ℕ → Fin 3 → LayerWords) (node : ℕ → Fin 3 → Fin 10) (r : ℕ → Fin 3 → AllowanceRoots)
    (a : ℕ → Fin 3 → ℝ)
    -- kernel rows
    (basis : SharpBasisRows b) (cells : ∀ c, c < M → SharpKernelRows b (w c) (cert c))
    (history : SharpHistoryRows w M reserve X G)
    (radius : DeclaredRadiusRows N e I K D R S Ta A B Za T Z G H)
    (tiling : RadiusTiling N M (fun c => (w c).start) (fun c => (w c).stop) D s cell)
    (charge : ∀ n, n < N → ∀ m, (modeDeclaredI (h.cell n) m (words n m) : ℝ) ≤ Im n m)
    (price : ∀ n, n < N → ∀ m, m ≠ 1 → 0 ≤ ρ n m ∧
      (h.duration n : ℝ) * declaredKinetic (h.cell n) m (defect n m) ≤ ρ n m ^ 2)
    (crosswindPrice : ∀ n, n < N → 0 ≤ ρ n 1 ∧
      (h.duration n : ℝ) * declaredKinetic (h.cell n) 1 (words n 1) ≤ ρ n 1 ^ 2)
    (allowances : ∀ n, n < N → ∀ m, m ≠ 1 →
      AllowanceKernelRows (h.cell n) m (pw n m) (node n m) (r n m) (a n m))
    (traction : ∀ n, n < N → ∀ m, m ≠ 1 →
      0 ≤ speed n m ∧ (r n m).traction * speed n m * (r n m).height ≤ T n m)
    (mismatch : ∀ n, n < N → ∀ m, m ≠ 1 → a n m + ρd n m + ρ n m ≤ Z n m)
    (crosswind : ∀ n, n < N → 0 ≤ T n 1 ∧ ρ n 1 ≤ Z n 1)
    -- alignment
    (parameters : ∀ i, (h.parameters i : ℝ) = b.parameters i) (origin : (initial : ℝ) = 0)
    (sums : ∀ n, n < N → ∑ m, Im n m = I n ∧ ((h.cell n).K : ℝ) = K n ∧
      (h.duration n : ℝ) = D n)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    (pi : b.piLower ≤ π ∧ π ≤ b.piUpper)
    -- analytic premises
    (premise : StepProfilePremise h hv initial N b γ cf)
    -- layer premises
    (layer : ∀ n, n < N → ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)),
        cf m t - cs m t = modelCoefficients (h.parameters 5) (physical m t) ∧
          PhysicalLayerAt (originalPoint (h.cell n) (h.cell_valid hv n)) (h.parameters 5)
            (frequency m) (physical m t) (pw n m))
    (surfaceWord : ∀ n, n < N → ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)), |surface (cf m t)| ≤ speed n m)
    -- projection premises
    (surrogate : ∀ n, n < N → ∀ m, m ≠ 1 → AEStronglyMeasurable (cs m)
      (timeMeasure (semanticStart h initial n) (semanticStart h initial (n + 1))) ∧
        ∃ Cs : ℝ, ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
          (semanticStart h initial (n + 1)), ‖cs m t‖ ≤ Cs)
    (projection : ∀ n, n < N → ∀ m, m ≠ 1 →
      ∫ x in (semanticStart h initial n : ℝ)..(semanticStart h initial (n + 1) : ℝ),
        ‖driftChannel _ _ (cs m x) (form (h.cell n) (h.cell_valid hv n) m
            (semanticStart h initial n) x) -
          declaredLoad (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n)
            (words n m - defect n m) x‖ ≤ ρd n m)
    -- modelling premises
    (slices : ∀ n, n < N → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)),
        SharpSlice (History.point h hv) (shear (cf m t)) γ (layerScale b (w (cell n))) b.shear)
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (start : errorRoot h hv initial U 0 (initial : ℝ) ≤ e) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤ H := by
  have hk0 : (0 : ℝ) < h.parameters 5 := by exact_mod_cast hv.1 5
  have succ (n : ℕ) := semanticStart_real_succ h initial n
  have inside := tiling.history_inside h hv initial history.first history.contact origin
    fun n hn => (sums n hn).2.2
  have tractions (n : ℕ) (hn : n < N) (m : Fin 3) :
      cellTraction (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) (cf m) ≤
        T n m := by
    by_cases along : m = 1
    · subst along
      rw [cellTraction_crosswind]
      exact (crosswind n hn).1
    · have rows := allowances n hn m along
      have below := readersBelow_of_moments (h.cell n) (h.cell_valid hv n) m
        (semanticStart h initial n) (node n m) rows.levelRow
      refine cellTraction_le_of_rows (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n)
        (cf m) (traction n hn m along).1 ?_ below.height rows.tractionRow rows.heightRow ?_
      · have e := surfaceWord n hn m along
        rw [succ] at e
        exact e
      · rw [DriftCheckedHeight.windWave_along along, one_mul]
        exact (traction n hn m along).2
  have mismatches (n : ℕ) (hn : n < N) (m : Fin 3) :
      cellMismatch (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) (cf m)
        (declaredLoad (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) (words n m)) ≤
        Z n m := by
    by_cases along : m = 1
    · subst along
      exact (cellMismatch_crosswind_le (h.cell n) (h.cell_valid hv n) (semanticStart h initial n)
        (cf 1) (words n 1) (crosswindPrice n hn).1 (crosswindPrice n hn).2).trans
        (crosswind n hn).2
    · obtain ⟨Cc, bounded⟩ := (solution n hn).bounded
      have measurable := (solution n hn).measurable m
      have bounded := bounded m
      obtain ⟨measurableS, Cs, boundedS⟩ := surrogate n hn m along
      have remainder := projection n hn m along
      rw [succ] at measurable bounded measurableS boundedS remainder
      have rows := allowances n hn m along
      have below := readersBelow_of_moments (h.cell n) (h.cell_valid hv n) m
        (semanticStart h initial n) (node n m) rows.levelRow
      have layered : ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
          ((semanticStart h initial n : ℝ) + ((h.cell n).duration : ℝ)),
          LayerAt (point (h.cell n) (h.cell_valid hv n)) (frequency m) (cf m t - cs m t)
            (modelWords (h.parameters 5) (pw n m)) := by
        have e := layer n hn m along
        rw [succ] at e
        filter_upwards [e] with t premise
        rw [premise.1]
        exact premise.2.model hk0
      exact (cellMismatch_le_of_rows_split (h.cell n) (h.cell_valid hv n) m
        (semanticStart h initial n) (cf m) (cs m) measurable bounded measurableS boundedS
        (words n m) (defect n m) _ _ (r n m) layered below
        (rows.allowanceRows (h.cell_valid hv n) along) remainder (price n hn m along).1
        (price n hn m along).2).trans (mismatch n hn m along)
  have declared := declaredCells_of_words h hv initial N cf words Im T Z charge tractions
    mismatches
  have outward (n : ℕ) (hn : n < N) : DeclaredStep (R n) (R (n + 1)) (∑ m, Im n m)
      ((h.duration n : ℝ) * ((h.cell n).K : ℝ)) (T n) (Z n) := by
    obtain ⟨hI, hK, hD⟩ := sums n hn
    rw [hI, hK, hD]
    exact radius.step n hn
  have unit : 0 ≤ G := by nlinarith [history.growth, sq_nonneg (X + 1 / 2)]
  intro n hn t ht
  have bound := sharp_refined_declared_height_history h hv initial N M b w cert cf τ u U reserve
    X G basis cells history parameters cell inside pi premise slices solution joined _ Im T Z
    declared R (start.trans radius.entry) outward n hn t ht
  exact (bound.trans (mul_le_mul_of_nonneg_left (declared_radii_monotone N R _ _ T Z
    declared.charge_nonneg outward N le_rfl (n + 1) hn) unit)).trans radius.readout

end

end Navier.FreeSurface.PiecewiseCharge.DeclaredSplit

/-! Axiom pins. -/

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredSplit.declaredCurvature_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredSplit.declaredCurvature_add

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredSplit.declaredLoad_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredSplit.declaredLoad_add

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredSplit.declaredLoad_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredSplit.declaredLoad_sub

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredSplit.split_mismatch_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredSplit.split_mismatch_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredSplit.declaredMismatch_le_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredSplit.declaredMismatch_le_split

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredSplit.loadDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredSplit.loadDensity

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredSplit.inner_poloidalH_slopes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredSplit.inner_poloidalH_slopes

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredSplit.remainder_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredSplit.remainder_inner

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredSplit.remainder_norm_le_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredSplit.remainder_norm_le_witness

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredSplit.remainder_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredSplit.remainder_norm_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredSplit.projection_le_of_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredSplit.projection_le_of_witness

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredSplit.cellMismatch_le_of_rows_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredSplit.cellMismatch_le_of_rows_split

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredSplit.cellMismatch_le_of_rows_split_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredSplit.cellMismatch_le_of_rows_split_zero

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredSplit.sharp_split_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredSplit.sharp_split_height_bound
