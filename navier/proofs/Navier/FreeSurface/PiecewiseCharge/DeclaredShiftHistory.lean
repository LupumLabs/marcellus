import Navier.FreeSurface.PiecewiseCharge.DeclaredShift

/-! A drift history against shifted references.

Per radius cell `n` and mode `m` the error tube is taken about the shifted reference
`U = C + D P θ • ψ n m` (`DeclaredShift.shifted`), against the shifted declared load of any declared
load `λ n m` of the stored quadratic and a rank-one load `μ n m`. The shift keeps both cell ends, so
the joint poloidal root against `U` equals that against `C` at both ends
(`shiftedErrorRoot_start`, `shiftedErrorRoot_stop`) and the cells join on the stored snapshots as
before (`poloidalErrorRoot_join`). Inside a cell the bound is for `U`; consumers read `C`, whose
height root exceeds that of `U` by at most `(4/81) D Y`, `Y ^ 2 ≥ ∑_m R ‖ψ_η‖ ^ 2 / 2`
(`shifted_readout`).

One cell of the chain is `drift_declared_root_bound` with `U` for the reference; the three modes
aggregate as in `drift_declared_root_cell_bound` (`shifted_cell_bound`). The radius steps by
`ShiftedStep`, `√(R ^ 2 + (√(I / 2) + √(∑ T ^ 2) / √2) ^ 2) + √(∑ K ^ 2) / √2 + √(∑ Z ^ 2) / √2 ≤ R'`
with the shifted charge `I`, kinematic `K`, traction `T` and mismatch `Z` words (`ShiftedCells`).
`ShiftedRadiusRows` are the scalar rows of a kernel: the landed declared rows with the charge row
split `S ≥ S₁ + T₁`, `2 S₁ ^ 2 ≥ I₁`, `1890 T₁ ^ 2 ≥ D ^ 3 ∑ L ^ 2`, the kinematic row split
`B ≥ B_l + B_p`, `2 B_l ^ 2 ≥ D ∑ K_h`, `2 (36 B_p) ^ 2 ≥ D ^ 4 ∑ R τ ^ 2`, and the readout
`H ≥ G R_N + (4/81) D_n Y_n` (`shifted_radius_height_bound`). With no wind the traction words are
zero and the mismatch words the prices (`calm_shifted_height_bound`). -/

namespace Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory

open Set Filter MeasureTheory Finset Real
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceModeWeakEnergy
open Navier.Semantics.FreeSurfaceCellCertificate
open Navier.Semantics.FreeSurfaceModeCrosswind
open Navier.Semantics.FreeSurfaceModePortStability (exp_le_quadratic)
open Navier.Semantics.DriftLoad Navier.Semantics.DriftPort Navier.Semantics.DriftRows
open Navier.Semantics.DriftTube
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open Navier.Semantics.FreeSurfaceModeKineticStability (intervalIntegrable_of_time)
open TensorCell PhysicalModeAdapter ModalCandidate ModalBounds ModalMoments EnergyHistory
open DriftEnvelope DriftHistory DriftRefinedHistory DriftRadiusMeaning DriftDeclared DeclaredShift
open History (semanticStart semanticStart_zero semanticStart_real_succ semanticStart_strictMono
  errorRoot)

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### The readout -/

/-- The joint poloidal error root of the three modes against their shifted references. -/
def shiftedErrorRoot (c : CellData) (hc : c.Valid) (start : ℝ)
    (ψ : (m : Fin 3) → W (point c hc) (frequency m))
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m)) (t : ℝ) : ℝ :=
  Real.sqrt (∑ m, ‖poloidalX _ _ (U m t - stateInclusion _ _ (shifted c hc m start (ψ m) t))‖ ^ 2 / 2)

section Readout

variable (c : CellData) (hc : c.Valid) (start : ℝ) (ψ : (m : Fin 3) → W (point c hc) (frequency m))
  (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m))

/-- At the cell start the shifted root is the poloidal root. -/
theorem shiftedErrorRoot_start :
    shiftedErrorRoot c hc start ψ U start = poloidalErrorRoot c hc start U start := by
  simp only [shiftedErrorRoot, poloidalErrorRoot, shifted_start]
  rfl

/-- At the cell end the shifted root is the poloidal root. -/
theorem shiftedErrorRoot_stop :
    shiftedErrorRoot c hc start ψ U (start + (c.duration : ℝ)) =
      poloidalErrorRoot c hc start U (start + (c.duration : ℝ)) := by
  simp only [shiftedErrorRoot, poloidalErrorRoot, shifted_stop]
  rfl

/-- The weighted height of a state is at most its poloidal part. -/
theorem height_le_poloidal (p : Point) (k : Frequency) (x : X p k) :
    restoringWeight p k * ‖physicalHeight p k x‖ ^ 2 ≤ ‖poloidalX p k x‖ ^ 2 := by
  set y := poloidalX p k x
  have height : physicalHeight p k x = physicalHeight p k y := (physicalHeight_poloidalX _ _ _).symm
  have energy : restoringWeight p k * ‖physicalHeight p k y‖ ^ 2 = ‖heightEnergy p k y‖ ^ 2 := by
    rw [← heightEnergy_physicalHeight, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, heightScale_sq]
  have split := state_norm_sq p k y
  rw [height]
  nlinarith [sq_nonneg ‖velocity p k y‖]

/-- **The readout of the stored quadratic.** On the cell the joint height root against the stored
quadratic is at most the shifted root plus `(4/81) D Y`, `Y ≥ 0`, `∑_m R ‖ψ_η‖ ^ 2 / 2 ≤ Y ^ 2`. -/
theorem shifted_readout (t : ℝ) (ht : t ∈ Icc start (start + (c.duration : ℝ))) {Y : ℝ}
    (word : 0 ≤ Y)
    (row : ∑ m, ((parameterScales c.parameters m).R : ℝ) *
      ‖formPhysicalHeight _ _ (ψ m)‖ ^ 2 / 2 ≤ Y ^ 2) :
    heightErrorRoot c hc start U t ≤ shiftedErrorRoot c hc start ψ U t + 4 / 81 * (c.duration : ℝ) * Y := by
  have hD : (0 : ℝ) < c.duration := by exact_mod_cast hc.2
  have included (m' : Fin 3) (C : W (point c hc) (frequency m')) :
      physicalHeight _ _ (stateInclusion _ _ C) = formPhysicalHeight _ _ C := rfl
  have split (m : Fin 3) : physicalHeight _ _ (U m t - state c hc m start t) =
      physicalHeight _ _ (U m t - stateInclusion _ _ (shifted c hc m start (ψ m) t)) +
        shiftWeight (c.duration : ℝ) start t • formPhysicalHeight _ _ (ψ m) := by
    simp only [shifted, state, map_add, map_smul, map_sub, included]
    abel
  set w := shiftWeight (c.duration : ℝ) start t
  have w0 : 0 ≤ w := shiftWeight_nonneg hD ht.1
  have w1 : w ≤ 4 / 81 * (c.duration : ℝ) := shiftWeight_le hD ht.2
  set r : Fin 3 → ℝ := fun m => restoringWeight (point c hc) (frequency m)
  have r0 (m : Fin 3) : 0 ≤ r m / 2 := div_nonneg (restoringWeight_pos _ _).le zero_le_two
  set x : Fin 3 → ℝ := fun m => Real.sqrt (r m / 2) * ‖physicalHeight _ _ (U m t - state c hc m start t)‖
  set a : Fin 3 → ℝ := fun m => Real.sqrt (r m / 2) *
    ‖physicalHeight _ _ (U m t - stateInclusion _ _ (shifted c hc m start (ψ m) t))‖
  set b : Fin 3 → ℝ := fun m => w * (Real.sqrt (r m / 2) * ‖formPhysicalHeight _ _ (ψ m)‖)
  have bound (m : Fin 3) : x m ≤ a m + b m := by
    simp only [x, a, b]
    rw [split, ← mul_left_comm, ← mul_add]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (le_of_eq ?_)) (Real.sqrt_nonneg _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg w0]
  have aggregate := sharp_aggregation x a b (fun _ => by positivity) (fun _ => by positivity)
    (fun _ => by positivity) bound
  have squares {v : Fin 3 → ℝ} (e : Fin 3 → ℝ) (hx : ∀ m, v m = Real.sqrt (r m / 2) * e m) :
      ∑ m, v m ^ 2 = ∑ m, r m * e m ^ 2 / 2 := by
    refine sum_congr rfl fun m _ => ?_
    rw [hx, mul_pow, Real.sq_sqrt (r0 m)]
    ring
  have left : Real.sqrt (∑ m, x m ^ 2) = heightErrorRoot c hc start U t := by
    rw [squares _ fun _ => rfl]
    rfl
  have middle : Real.sqrt (∑ m, a m ^ 2) ≤ shiftedErrorRoot c hc start ψ U t := by
    rw [squares _ fun _ => rfl]
    exact Real.sqrt_le_sqrt (sum_le_sum fun m _ => by
      have := height_le_poloidal (point c hc) (frequency m)
        (U m t - stateInclusion _ _ (shifted c hc m start (ψ m) t))
      exact div_le_div_of_nonneg_right this zero_le_two)
  have right : Real.sqrt (∑ m, b m ^ 2) ≤ 4 / 81 * (c.duration : ℝ) * Y := by
    have factor : ∑ m, b m ^ 2 = w ^ 2 * ∑ m, r m * ‖formPhysicalHeight _ _ (ψ m)‖ ^ 2 / 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun m _ => ?_
      simp only [b]
      rw [mul_pow, mul_pow, Real.sq_sqrt (r0 m)]
      ring
    have weights : ∑ m, r m * ‖formPhysicalHeight _ _ (ψ m)‖ ^ 2 / 2 ≤ Y ^ 2 := by
      simpa only [r, restoring_parameter] using row
    rw [factor, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq w0]
    have root : Real.sqrt (∑ m, r m * ‖formPhysicalHeight _ _ (ψ m)‖ ^ 2 / 2) ≤ Y :=
      (Real.sqrt_le_sqrt weights).trans (Real.sqrt_sq word).le
    calc w * Real.sqrt (∑ m, r m * ‖formPhysicalHeight _ _ (ψ m)‖ ^ 2 / 2) ≤ w * Y :=
          mul_le_mul_of_nonneg_left root w0
      _ ≤ _ := mul_le_mul_of_nonneg_right w1 word
  rw [← left]
  linarith

end Readout

/-! ### One cell -/

/-- **One mode over one cell about a shifted reference.** `drift_declared_root_bound` with the shifted
reference: the residual against the load plus the shifted declared load below `I` over the cell and
its kinematic term below `K`; the entry is the poloidal error against the stored quadratic. -/
theorem shifted_mode_bound (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    {ε κ g Cc : ℝ} (cf : ℝ → DriftCoefficients)
    (cell : CellPort (point c hc) (frequency m) cf start (start + (c.duration : ℝ)) ε κ g)
    (measurable : AEStronglyMeasurable cf (timeMeasure start (start + (c.duration : ℝ))))
    (bounded : ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)), ‖cf t‖ ≤ Cc)
    (τ : ℝ → StrongDual ℝ (V (point c hc) (frequency m)))
    (hτ : MemLp τ 2 (timeMeasure start (start + (c.duration : ℝ))))
    (transverse : ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)),
      (τ t).comp (poloidalV _ _) = 0)
    (u : ℝ → W (point c hc) (frequency m)) (U : ℝ → X (point c hc) (frequency m))
    (hu : MemLp u 2 (timeMeasure start (start + (c.duration : ℝ))))
    (weak : HasWeakTimeDerivative _ _ start (start + (c.duration : ℝ)) u
      (evolutionRhs _ _ (fun t => load c hc m start t + driftLoad _ _ (cf t) (u t) + τ t) u))
    (hU : ContinuousOn U (Icc start (start + (c.duration : ℝ))))
    (aeU : U =ᵐ[timeMeasure start (start + (c.duration : ℝ))] fun t => stateInclusion _ _ (u t))
    (ψ : W (point c hc) (frequency m)) (lam : ℝ → H (point c hc) (frequency m))
    (hlam : MemLp lam 2 (timeMeasure start (start + (c.duration : ℝ))))
    (mu : H (point c hc) (frequency m)) {I K : ℝ}
    (charged : ∫ x in start..start + (c.duration : ℝ), ‖actualResidual _ _
      (load c hc m start x + massDual _ _ (shiftedLoad c hc m start ψ lam mu x))
        (shifted c hc m start ψ x) (shiftedRate c hc m start ψ x)‖ ^ 2 ≤ I)
    (kinematic : ∫ x in start..start + (c.duration : ℝ),
      ‖physicalKinematicInsert (point c hc) (frequency m) (kinematicDiscrepancy (point c hc)
        (frequency m) (shifted c hc m start ψ x) (shiftedRate c hc m start ψ x))‖ ≤ K)
    (t : ℝ) (ht : t ∈ Icc start (start + (c.duration : ℝ))) :
    ‖poloidalX _ _ (U t - stateInclusion _ _ (shifted c hc m start ψ t))‖ ≤ g *
      (Real.sqrt (‖poloidalX _ _ (U start - state c hc m start start)‖ ^ 2 +
          (Real.sqrt I + tractionRoot _ _ start (start + (c.duration : ℝ)) cf
            (shifted c hc m start ψ)) ^ 2) + K +
        declaredMismatch _ _ start (start + (c.duration : ℝ)) cf (shifted c hc m start ψ)
          (shiftedLoad c hc m start ψ lam mu)) := by
  have hD : (0 : ℝ) < c.duration := by exact_mod_cast hc.2
  have hf := continuous_time_memLp (a := start) (b := start + (c.duration : ℝ))
    (load_continuous c hc m start)
  have hL := shiftedLoad_memLp c hc m start ψ lam hlam mu
  have hr := declared_residual_memLp _ _ hf hL (shifted_continuous c hc m start ψ)
    (shiftedRate_continuous c hc m start ψ)
  have hk : Continuous fun x => ‖physicalKinematicInsert (point c hc) (frequency m)
      (kinematicDiscrepancy (point c hc) (frequency m) (shifted c hc m start ψ x)
        (shiftedRate c hc m start ψ x))‖ :=
    ((physicalKinematicInsert _ _).continuous.comp
      (((formPhysicalHeight _ _).continuous.comp (shiftedRate_continuous c hc m start ψ)).sub
        ((normalTrace _ _).continuous.comp
          ((Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _).continuous.comp
            ((formVelocity _ _).continuous.comp (shifted_continuous c hc m start ψ)))))).norm
  have prefixK : ∫ x in start..t, ‖physicalKinematicInsert (point c hc) (frequency m)
      (kinematicDiscrepancy (point c hc) (frequency m) (shifted c hc m start ψ x)
        (shiftedRate c hc m start ψ x))‖ ≤ K :=
    (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (ae_of_all _ fun _ => norm_nonneg _)
      (hk.intervalIntegrable _ _)).trans kinematic
  have bound := drift_declared_root_bound _ _ (lt_add_of_pos_right start hD) cell measurable bounded
    U (shifted c hc m start ψ) (shiftedRate c hc m start ψ) (shiftedLoad c hc m start ψ lam mu) hu hf
    hτ hL weak transverse hU aeU (shifted_derivative c hc m start ψ)
    (shiftedRate_continuous c hc m start ψ) t ht (prefix_of_whole ht hr charged) prefixK
  rwa [shifted_start] at bound

/-- **The three modes over one cell about shifted references.** Under one growth word, with the
shifted charge, kinematic, traction and mismatch words of each mode: the joint shifted root is at
most `g` times the root of the joint entry root squared and `(√(∑ I / 2) + √(∑ T ^ 2) / √2) ^ 2`,
plus `√(∑ K ^ 2) / √2` and `√(∑ Z ^ 2) / √2`. -/
theorem shifted_cell_bound (c : CellData) (hc : c.Valid) (start : ℝ)
    (ε κ : Fin 3 → ℝ) {g Cc : ℝ} (cf : Fin 3 → ℝ → DriftCoefficients)
    (cell : ∀ m, CellPort (point c hc) (frequency m) (cf m) start (start + (c.duration : ℝ))
      (ε m) (κ m) g)
    (measurable : ∀ m, AEStronglyMeasurable (cf m) (timeMeasure start (start + (c.duration : ℝ))))
    (bounded : ∀ m, ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)), ‖cf m t‖ ≤ Cc)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (point c hc) (frequency m)))
    (hτ : ∀ m, MemLp (τ m) 2 (timeMeasure start (start + (c.duration : ℝ))))
    (transverse : ∀ m, ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)),
      (τ m t).comp (poloidalV _ _) = 0)
    (u : (m : Fin 3) → ℝ → W (point c hc) (frequency m))
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m))
    (hu : ∀ m, MemLp (u m) 2 (timeMeasure start (start + (c.duration : ℝ))))
    (weak : ∀ m, HasWeakTimeDerivative _ _ start (start + (c.duration : ℝ)) (u m)
      (evolutionRhs _ _
        (fun t => load c hc m start t + driftLoad _ _ (cf m t) (u m t) + τ m t) (u m)))
    (hU : ∀ m, ContinuousOn (U m) (Icc start (start + (c.duration : ℝ))))
    (aeU : ∀ m, U m =ᵐ[timeMeasure start (start + (c.duration : ℝ))]
      fun t => stateInclusion _ _ (u m t))
    (ψ : (m : Fin 3) → W (point c hc) (frequency m))
    (lam : (m : Fin 3) → ℝ → H (point c hc) (frequency m))
    (hlam : ∀ m, MemLp (lam m) 2 (timeMeasure start (start + (c.duration : ℝ))))
    (mu : (m : Fin 3) → H (point c hc) (frequency m)) (I K T Z : Fin 3 → ℝ)
    (charged : ∀ m, ∫ x in start..start + (c.duration : ℝ), ‖actualResidual _ _
      (load c hc m start x + massDual _ _ (shiftedLoad c hc m start (ψ m) (lam m) (mu m) x))
        (shifted c hc m start (ψ m) x) (shiftedRate c hc m start (ψ m) x)‖ ^ 2 ≤ I m)
    (kinematic : ∀ m, ∫ x in start..start + (c.duration : ℝ),
      ‖physicalKinematicInsert (point c hc) (frequency m) (kinematicDiscrepancy (point c hc)
        (frequency m) (shifted c hc m start (ψ m) x) (shiftedRate c hc m start (ψ m) x))‖ ≤ K m)
    (traction : ∀ m, tractionRoot _ _ start (start + (c.duration : ℝ)) (cf m)
      (shifted c hc m start (ψ m)) ≤ T m)
    (mismatch : ∀ m, declaredMismatch _ _ start (start + (c.duration : ℝ)) (cf m)
      (shifted c hc m start (ψ m)) (shiftedLoad c hc m start (ψ m) (lam m) (mu m)) ≤ Z m)
    (t : ℝ) (ht : t ∈ Icc start (start + (c.duration : ℝ))) :
    shiftedErrorRoot c hc start ψ U t ≤ g *
      (Real.sqrt (poloidalErrorRoot c hc start U start ^ 2 +
          (Real.sqrt ((∑ m, I m) / 2) + Real.sqrt (∑ m, T m ^ 2) / Real.sqrt 2) ^ 2) +
        Real.sqrt (∑ m, K m ^ 2) / Real.sqrt 2 + Real.sqrt (∑ m, Z m ^ 2) / Real.sqrt 2) := by
  have hD : (0 : ℝ) ≤ c.duration := by exact_mod_cast hc.2.le
  have order : start ≤ start + (c.duration : ℝ) := le_add_of_nonneg_right hD
  have hs : start ∈ Icc start (start + (c.duration : ℝ)) := ⟨le_rfl, order⟩
  have unit : 1 ≤ g := by simpa using (cell 0).growth start hs start hs le_rfl
  have chargeWord (m : Fin 3) : 0 ≤ I m :=
    (intervalIntegral.integral_nonneg order fun _ _ => sq_nonneg _).trans (charged m)
  have kinematicWord (m : Fin 3) : 0 ≤ K m :=
    (intervalIntegral.integral_nonneg order fun _ _ => norm_nonneg _).trans (kinematic m)
  have tractionWord (m : Fin 3) : 0 ≤ T m := (Real.sqrt_nonneg _).trans (traction m)
  have mismatchWord (m : Fin 3) : 0 ≤ Z m :=
    (intervalIntegral.integral_nonneg order fun _ _ => norm_nonneg _).trans (mismatch m)
  have mode (m : Fin 3) : ‖poloidalX _ _ (U m t - stateInclusion _ _ (shifted c hc m start (ψ m) t))‖ ≤
      g * (Real.sqrt (‖poloidalX _ _ (U m start - state c hc m start start)‖ ^ 2 +
        (Real.sqrt (I m) + T m) ^ 2) + K m + Z m) := by
    refine (shifted_mode_bound c hc m start (cf m) (cell m) (measurable m) (bounded m) (τ m) (hτ m)
      (transverse m) (u m) (U m) (hu m) (weak m) (hU m) (aeU m) (ψ m) (lam m) (hlam m) (mu m)
      (charged m) (kinematic m) t ht).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    have root : Real.sqrt (‖poloidalX _ _ (U m start - state c hc m start start)‖ ^ 2 +
        (Real.sqrt (I m) + tractionRoot _ _ start (start + (c.duration : ℝ)) (cf m)
          (shifted c hc m start (ψ m))) ^ 2) ≤
        Real.sqrt (‖poloidalX _ _ (U m start - state c hc m start start)‖ ^ 2 +
          (Real.sqrt (I m) + T m) ^ 2) :=
      Real.sqrt_le_sqrt (add_le_add le_rfl (pow_le_pow_left₀
        (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (add_le_add le_rfl (traction m)) 2))
    linarith [mismatch m]
  have h := root_aggregation
    (e := fun m => ‖poloidalX _ _ (U m t - stateInclusion _ _ (shifted c hc m start (ψ m) t))‖)
    (X := fun m => ‖poloidalX _ _ (U m start - state c hc m start start)‖) (I := I) (T := T)
    (K := K) (Z := Z) (by linarith) (fun _ => norm_nonneg _) chargeWord tractionWord kinematicWord
    mismatchWord mode
  have entry : ∑ m, ‖poloidalX _ _ (U m start - state c hc m start start)‖ ^ 2 / 2 =
      poloidalErrorRoot c hc start U start ^ 2 := by
    rw [poloidalErrorRoot, Real.sq_sqrt (sum_nonneg fun _ _ => by positivity)]
  rw [entry] at h
  exact h

/-! ### The step -/

/-- The shifted step of one radius cell from `R` to `R'`: the shifted charge `I` and the traction
words `T` share the root, the kinematic words `K` and the mismatch words `Z` add in quadrature. -/
def ShiftedStep (R R' I : ℝ) (K T Z : Fin 3 → ℝ) : Prop :=
  Real.sqrt (R ^ 2 + (Real.sqrt (I / 2) + Real.sqrt (∑ m, T m ^ 2) / Real.sqrt 2) ^ 2) +
    Real.sqrt (∑ m, K m ^ 2) / Real.sqrt 2 + Real.sqrt (∑ m, Z m ^ 2) / Real.sqrt 2 ≤ R'

/-- A shifted step does not decrease the radius. -/
theorem ShiftedStep.le {R R' I : ℝ} {K T Z : Fin 3 → ℝ} (step : ShiftedStep R R' I K T Z) :
    R ≤ R' := by
  have q {v : Fin 3 → ℝ} : 0 ≤ Real.sqrt (∑ m, v m ^ 2) / Real.sqrt 2 :=
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have lower : R ≤ Real.sqrt (R ^ 2 + (Real.sqrt (I / 2) +
      Real.sqrt (∑ m, T m ^ 2) / Real.sqrt 2) ^ 2) :=
    (le_abs_self _).trans (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Real.sqrt (I / 2) +
        Real.sqrt (∑ m, T m ^ 2) / Real.sqrt 2)]))
  unfold ShiftedStep at step
  linarith [q (v := K), q (v := Z)]

/-- The radius after a shifted step is nonnegative. -/
theorem ShiftedStep.nonneg {R R' I : ℝ} {K T Z : Fin 3 → ℝ} (step : ShiftedStep R R' I K T Z) :
    0 ≤ R' := by
  have q {v : Fin 3 → ℝ} : 0 ≤ Real.sqrt (∑ m, v m ^ 2) / Real.sqrt 2 :=
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  unfold ShiftedStep at step
  linarith [q (v := K), q (v := Z), Real.sqrt_nonneg (R ^ 2 + (Real.sqrt (I / 2) +
    Real.sqrt (∑ m, T m ^ 2) / Real.sqrt 2) ^ 2)]

private theorem root_scale {E R y : ℝ} (unit : 1 ≤ E) (hy : 0 ≤ y) :
    Real.sqrt ((E * R) ^ 2 + y) ≤ E * Real.sqrt (R ^ 2 + y) := by
  have E0 : 0 ≤ E := zero_le_one.trans unit
  have square : 1 ≤ E ^ 2 := one_le_pow₀ unit
  have root : Real.sqrt ((E * R) ^ 2 + y) ≤ Real.sqrt (E ^ 2 * (R ^ 2 + y)) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr square) hy])
  rwa [Real.sqrt_mul (sq_nonneg E), Real.sqrt_sq E0] at root

/-! ### The shifted data of a history -/

/-- The shifted data of the radius cells `n < N`: per mode a direction `ψ n m`, a square integrable
declared load `λ n m` of the stored quadratic and a rank-one load `μ n m`; the residual of the shifted
reference against the cell load plus the shifted declared load below `I n m` over the cell, its
kinematic term below `K n m`, its traction root below `T n m` and its mismatch below `Z n m`. -/
structure ShiftedCells (h : History.Data) (hv : h.Valid) (initial : ℚ) (N : ℕ)
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (ψ : ℕ → (m : Fin 3) → W (History.point h hv) (frequency m))
    (lam : ℕ → (m : Fin 3) → ℝ → H (History.point h hv) (frequency m))
    (mu : ℕ → (m : Fin 3) → H (History.point h hv) (frequency m))
    (I K T Z : ℕ → Fin 3 → ℝ) : Prop where
  memLp : ∀ n, n < N → ∀ m, MemLp (lam n m) 2
    (timeMeasure (semanticStart h initial n) (semanticStart h initial (n + 1)))
  charged : ∀ n, n < N → ∀ m,
    ∫ x in (semanticStart h initial n : ℝ)..(semanticStart h initial (n + 1)),
      ‖actualResidual (History.point h hv) (frequency m) (cellLoad h hv initial n m x +
        massDual (History.point h hv) (frequency m)
          (shiftedLoad (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) (ψ n m) (lam n m)
            (mu n m) x))
        (shifted (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) (ψ n m) x)
        (shiftedRate (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) (ψ n m) x)‖ ^ 2 ≤
      I n m
  kinematic : ∀ n, n < N → ∀ m,
    ∫ x in (semanticStart h initial n : ℝ)..(semanticStart h initial (n + 1)),
      ‖physicalKinematicInsert (History.point h hv) (frequency m)
        (kinematicDiscrepancy (History.point h hv) (frequency m)
          (shifted (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) (ψ n m) x)
          (shiftedRate (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) (ψ n m) x))‖ ≤
      K n m
  traction : ∀ n, n < N → ∀ m,
    tractionRoot _ _ (semanticStart h initial n) (semanticStart h initial (n + 1)) (cf m)
      (shifted (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) (ψ n m)) ≤ T n m
  mismatch : ∀ n, n < N → ∀ m,
    declaredMismatch _ _ (semanticStart h initial n) (semanticStart h initial (n + 1)) (cf m)
      (shifted (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) (ψ n m))
      (shiftedLoad (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) (ψ n m) (lam n m)
        (mu n m)) ≤ Z n m

/-! ### One cell of the chain -/

private theorem shifted_chain_cell (h : History.Data) (hv : h.Valid) (initial : ℚ) (N n : ℕ)
    (hn : n < N) (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    (solution : DriftSolutionOn h hv initial cf τ u U n) (ε κ g : Fin 3 → ℝ) (ρ : ℝ)
    (ports : ∀ m, CellPort (History.point h hv) (frequency m) (cf m) (semanticStart h initial n)
      (semanticStart h initial (n + 1)) (ε m) (κ m) (g m))
    (dominated : ∀ m, κ m ≤ ρ)
    {ψ : ℕ → (m : Fin 3) → W (History.point h hv) (frequency m)}
    {lam : ℕ → (m : Fin 3) → ℝ → H (History.point h hv) (frequency m)}
    {mu : ℕ → (m : Fin 3) → H (History.point h hv) (frequency m)} {I K T Z : ℕ → Fin 3 → ℝ}
    (cells : ShiftedCells h hv initial N cf ψ lam mu I K T Z)
    {E R0 R1 : ℝ} (unit : 1 ≤ E)
    (hX : poloidalErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U
      (semanticStart h initial n) ≤ E * R0)
    (step : ShiftedStep R0 R1 (∑ m, I n m) (K n) (T n) (Z n))
    (t : ℝ) (ht : t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1))) :
    shiftedErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) (ψ n) U t ≤
      Real.exp (ρ * (h.duration n : ℝ)) * E * R1 := by
  have succ := semanticStart_real_succ h initial n
  have duration : (semanticStart h initial (n + 1) : ℝ) - semanticStart h initial n =
      (h.duration n : ℝ) := by rw [succ]; ring
  obtain ⟨Cc, bounded⟩ := solution.bounded
  have cell (m : Fin 3) : CellPort (point (h.cell n) (h.cell_valid hv n)) (frequency m) (cf m)
      (semanticStart h initial n) ((semanticStart h initial n : ℝ) + ((h.cell n).duration : ℝ))
      (ε m) (κ m) (Real.exp (ρ * (h.duration n : ℝ))) := by
    have port := (ports m).joint duration (dominated m)
    rw [succ] at port
    exact port
  have measurable' : ∀ m, AEStronglyMeasurable (cf m) (timeMeasure (semanticStart h initial n)
      ((semanticStart h initial n : ℝ) + ((h.cell n).duration : ℝ))) := by
    intro m; have e := solution.measurable m; rw [succ] at e; exact e
  have bounded' : ∀ m, ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      ((semanticStart h initial n : ℝ) + ((h.cell n).duration : ℝ)), ‖cf m t‖ ≤ Cc := by
    intro m; have e := bounded m; rw [succ] at e; exact e
  have remainder' : ∀ m, MemLp (τ m) 2 (timeMeasure (semanticStart h initial n)
      ((semanticStart h initial n : ℝ) + ((h.cell n).duration : ℝ))) := by
    intro m; have e := solution.remainder m; rw [succ] at e; exact e
  have transverse' : ∀ m, ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      ((semanticStart h initial n : ℝ) + ((h.cell n).duration : ℝ)),
        (τ m t).comp (poloidalV _ _) = 0 := by
    intro m; have e := solution.transverse m; rw [succ] at e; exact e
  have memLp' : ∀ m, MemLp (u m) 2 (timeMeasure (semanticStart h initial n)
      ((semanticStart h initial n : ℝ) + ((h.cell n).duration : ℝ))) := by
    intro m; have e := solution.memLp m; rw [succ] at e; exact e
  have weak' : ∀ m, HasWeakTimeDerivative _ _ (semanticStart h initial n)
      ((semanticStart h initial n : ℝ) + ((h.cell n).duration : ℝ)) (u m)
      (evolutionRhs _ _ (fun t => cellLoad h hv initial n m t + driftLoad _ _ (cf m t) (u m t) +
        τ m t) (u m)) := by
    intro m; have e := solution.weak m; rw [succ] at e; exact e
  have continuous' : ∀ m, ContinuousOn (U m) (Icc (semanticStart h initial n : ℝ)
      ((semanticStart h initial n : ℝ) + ((h.cell n).duration : ℝ))) := by
    intro m; have e := solution.continuous m; rw [succ] at e; exact e
  have representative' : ∀ m, U m =ᵐ[timeMeasure (semanticStart h initial n)
      ((semanticStart h initial n : ℝ) + ((h.cell n).duration : ℝ))]
        fun t => stateInclusion _ _ (u m t) := by
    intro m; have e := solution.representative m; rw [succ] at e; exact e
  have loads' : ∀ m, MemLp (lam n m) 2 (timeMeasure (semanticStart h initial n)
      ((semanticStart h initial n : ℝ) + ((h.cell n).duration : ℝ))) := by
    intro m; have e := cells.memLp n hn m; rw [succ] at e; exact e
  have charged' := fun m => by have e := cells.charged n hn m; rw [succ] at e; exact e
  have kinematic' := fun m => by have e := cells.kinematic n hn m; rw [succ] at e; exact e
  have traction' := fun m => by have e := cells.traction n hn m; rw [succ] at e; exact e
  have mismatch' := fun m => by have e := cells.mismatch n hn m; rw [succ] at e; exact e
  have ht' : t ∈ Icc (semanticStart h initial n : ℝ)
      ((semanticStart h initial n : ℝ) + ((h.cell n).duration : ℝ)) := by
    rw [succ] at ht; exact ht
  have bound := shifted_cell_bound (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) ε κ cf
    cell measurable' bounded' τ remainder' transverse' u U memLp' weak' continuous' representative'
    (ψ n) (lam n) loads' (mu n) (I n) (K n) (T n) (Z n) charged' kinematic' traction' mismatch' t ht'
  have E0 : 0 ≤ E := zero_le_one.trans unit
  have P0 : 0 ≤ poloidalErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U
      (semanticStart h initial n) := Real.sqrt_nonneg _
  set y := (Real.sqrt ((∑ m, I n m) / 2) + Real.sqrt (∑ m, T n m ^ 2) / Real.sqrt 2) ^ 2
  have y0 : 0 ≤ y := sq_nonneg _
  have entry : Real.sqrt (poloidalErrorRoot (h.cell n) (h.cell_valid hv n)
      (semanticStart h initial n) U (semanticStart h initial n) ^ 2 + y) ≤
      E * Real.sqrt (R0 ^ 2 + y) :=
    (Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ P0 hX 2) le_rfl)).trans (root_scale unit y0)
  have q {v : Fin 3 → ℝ} : 0 ≤ Real.sqrt (∑ m, v m ^ 2) / Real.sqrt 2 :=
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have scaled : Real.sqrt (poloidalErrorRoot (h.cell n) (h.cell_valid hv n)
      (semanticStart h initial n) U (semanticStart h initial n) ^ 2 + y) +
      Real.sqrt (∑ m, K n m ^ 2) / Real.sqrt 2 + Real.sqrt (∑ m, Z n m ^ 2) / Real.sqrt 2 ≤ E * R1 := by
    unfold ShiftedStep at step
    have stepE := mul_le_mul_of_nonneg_left step E0
    nlinarith [q (v := K n), q (v := Z n), le_mul_of_one_le_left (q (v := K n)) unit,
      le_mul_of_one_le_left (q (v := Z n)) unit]
  calc _ ≤ _ := bound
    _ ≤ Real.exp (ρ * (h.duration n : ℝ)) * (E * R1) :=
        mul_le_mul_of_nonneg_left scaled (Real.exp_pos _).le
    _ = _ := by ring

/-! ### The history -/

/-- **The poloidal history about shifted references.** As `declared_poloidal_history`, with the
shifted data of the cells and the shifted step: the poloidal roots at the cell starts and the
shifted roots inside the cells are bounded. -/
theorem shifted_poloidal_history (h : History.Data) (hv : h.Valid) (initial : ℚ) (N : ℕ)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (ε κ g : ℕ → Fin 3 → ℝ) (ρ : ℕ → ℝ)
    (ports : ∀ n, n < N → ∀ m, CellPort (History.point h hv) (frequency m) (cf m)
      (semanticStart h initial n) (semanticStart h initial (n + 1)) (ε n m) (κ n m) (g n m))
    (dominated : ∀ n, n < N → ∀ m, κ n m ≤ ρ n)
    (ψ : ℕ → (m : Fin 3) → W (History.point h hv) (frequency m))
    (lam : ℕ → (m : Fin 3) → ℝ → H (History.point h hv) (frequency m))
    (mu : ℕ → (m : Fin 3) → H (History.point h hv) (frequency m)) (I K T Z : ℕ → Fin 3 → ℝ)
    (cells : ShiftedCells h hv initial N cf ψ lam mu I K T Z)
    (R : ℕ → ℝ) (entry : errorRoot h hv initial U 0 (initial : ℝ) ≤ R 0)
    (outward : ∀ n, n < N → ShiftedStep (R n) (R (n + 1)) (∑ m, I n m) (K n) (T n) (Z n)) :
    (∀ n, n ≤ N → poloidalErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U
        (semanticStart h initial n) ≤
          Real.exp (∑ j ∈ range n, ρ j * (h.duration j : ℝ)) * R n) ∧
      ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
        shiftedErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) (ψ n) U t ≤
          Real.exp (∑ j ∈ range (n + 1), ρ j * (h.duration j : ℝ)) * R (n + 1) := by
  have rateNonneg (n : ℕ) (hn : n < N) : 0 ≤ ρ n :=
    (ports n hn 0).rate.trans (dominated n hn 0)
  have unit (n : ℕ) (hn : n ≤ N) : 1 ≤ Real.exp (∑ j ∈ range n, ρ j * (h.duration j : ℝ)) := by
    rw [Real.one_le_exp_iff]
    refine sum_nonneg fun j hj => mul_nonneg (rateNonneg j ?_) (by exact_mod_cast (hv.2 j).le)
    have := mem_range.mp hj
    omega
  have exponent (n : ℕ) : Real.exp (∑ j ∈ range (n + 1), ρ j * (h.duration j : ℝ)) =
      Real.exp (ρ n * (h.duration n : ℝ)) *
        Real.exp (∑ j ∈ range n, ρ j * (h.duration j : ℝ)) := by
    rw [sum_range_succ, Real.exp_add, mul_comm]
  have cellBound (n : ℕ) (hn : n < N)
      (hX : poloidalErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U
        (semanticStart h initial n) ≤ Real.exp (∑ j ∈ range n, ρ j * (h.duration j : ℝ)) * R n)
      (t : ℝ) (ht : t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1))) :
      shiftedErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) (ψ n) U t ≤
        Real.exp (∑ j ∈ range (n + 1), ρ j * (h.duration j : ℝ)) * R (n + 1) := by
    rw [exponent]
    exact shifted_chain_cell h hv initial N n hn cf τ u U (solution n hn) (ε n) (κ n) (g n) (ρ n)
      (ports n hn) (dominated n hn) cells (unit n hn.le) hX (outward n hn) t ht
  have starts (n : ℕ) (hn : n ≤ N) : poloidalErrorRoot (h.cell n) (h.cell_valid hv n)
      (semanticStart h initial n) U (semanticStart h initial n) ≤
        Real.exp (∑ j ∈ range n, ρ j * (h.duration j : ℝ)) * R n := by
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Real.exp_zero, one_mul]
      refine (drift_entry (h.cell 0) (h.cell_valid hv 0) (semanticStart h initial 0) U
        (semanticStart h initial 0)).trans ?_
      simpa only [errorRoot, semanticStart_zero] using entry
    | succ n ih =>
      have hn' : n < N := by omega
      rw [← poloidalErrorRoot_join h hv initial n (joined n hn') U]
      have stop : shiftedErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) (ψ n) U
          (semanticStart h initial (n + 1)) = poloidalErrorRoot (h.cell n) (h.cell_valid hv n)
            (semanticStart h initial n) U (semanticStart h initial (n + 1)) := by
        rw [semanticStart_real_succ]
        exact shiftedErrorRoot_stop (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) (ψ n) U
      rw [← stop]
      exact cellBound n hn' (ih hn'.le) _
        ⟨by exact_mod_cast (semanticStart_strictMono h hv initial).monotone (Nat.le_succ n),
          le_rfl⟩
  exact ⟨starts, fun n hn t ht => cellBound n hn (starts n hn.le) t ht⟩

/-- **The height history about shifted references on finer radius cells.** As
`refined_declared_height_history`, with the shifted data, the shifted step and the readout words
`Y n ≥ 0`, `∑_m R ‖ψ_η‖ ^ 2 / 2 ≤ Y n ^ 2`: on every radius cell the joint height root against the
stored quadratic is at most `G R (n + 1) + (4/81) D n Y n`. -/
theorem shifted_height_history (h : History.Data) (hv : h.Valid) (initial : ℚ) (N M : ℕ)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (cell : ℕ → ℕ) (t0 t1 : ℕ → ℝ)
    (inside : ∀ n, n < N → cell n < M ∧ t0 (cell n) ≤ semanticStart h initial n ∧
      (semanticStart h initial (n + 1) : ℝ) ≤ t1 (cell n))
    (ordered : ∀ c, c < M → t0 c ≤ t1 c)
    (ε κ g : ℕ → Fin 3 → ℝ) (ρ : ℕ → ℝ)
    (ports : ∀ c, c < M → ∀ m, CellPort (History.point h hv) (frequency m) (cf m) (t0 c) (t1 c)
      (ε c m) (κ c m) (g c m))
    (dominated : ∀ c, c < M → ∀ m, κ c m ≤ ρ c)
    (ψ : ℕ → (m : Fin 3) → W (History.point h hv) (frequency m))
    (lam : ℕ → (m : Fin 3) → ℝ → H (History.point h hv) (frequency m))
    (mu : ℕ → (m : Fin 3) → H (History.point h hv) (frequency m)) (I K T Z : ℕ → Fin 3 → ℝ)
    (cells : ShiftedCells h hv initial N cf ψ lam mu I K T Z)
    (R : ℕ → ℝ) (entry : errorRoot h hv initial U 0 (initial : ℝ) ≤ R 0)
    (outward : ∀ n, n < N → ShiftedStep (R n) (R (n + 1)) (∑ m, I n m) (K n) (T n) (Z n))
    (X G : ℝ) (exponent : ∑ c ∈ range M, ρ c * (t1 c - t0 c) ≤ X) (range : X ≤ 1)
    (growth : 1 + X + X ^ 2 ≤ G) (Y : ℕ → ℝ) (readoutWord : ∀ n, n < N → 0 ≤ Y n)
    (readout : ∀ n, n < N → ∑ m, ((parameterScales h.parameters m).R : ℝ) *
      ‖formPhysicalHeight _ _ (ψ n m)‖ ^ 2 / 2 ≤ Y n ^ 2) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤
        G * R (n + 1) + 4 / 81 * (h.duration n : ℝ) * Y n := by
  have rate (c : ℕ) (hc : c < M) : 0 ≤ ρ c := (ports c hc 0).rate.trans (dominated c hc 0)
  have restricted (n : ℕ) (hn : n < N) (m : Fin 3) :
      CellPort (History.point h hv) (frequency m) (cf m) (semanticStart h initial n)
        (semanticStart h initial (n + 1)) (ε (cell n) m) (κ (cell n) m)
        (Real.exp (κ (cell n) m *
          ((semanticStart h initial (n + 1) : ℝ) - semanticStart h initial n))) :=
    (ports (cell n) (inside n hn).1 m).restrict (inside n hn).2.1 (inside n hn).2.2
  have chain := (shifted_poloidal_history h hv initial N joined cf τ u U solution
    (fun n => ε (cell n)) (fun n => κ (cell n))
    (fun n m => Real.exp (κ (cell n) m *
      ((semanticStart h initial (n + 1) : ℝ) - semanticStart h initial n)))
    (fun n => ρ (cell n)) restricted (fun n hn => dominated (cell n) (inside n hn).1) ψ lam mu
    I K T Z cells R entry outward).2
  have total := (refined_exponent_le h hv initial N M cell t0 t1 ρ inside ordered rate).trans exponent
  intro n hn t ht
  have part (j : ℕ) (hj : j < N) : 0 ≤ ρ (cell j) * (h.duration j : ℝ) :=
    mul_nonneg (rate (cell j) (inside j hj).1) (by exact_mod_cast (hv.2 j).le)
  have prefix_le : ∑ j ∈ Finset.range (n + 1), ρ (cell j) * (h.duration j : ℝ) ≤ X :=
    (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hn)
      fun j hj _ => part j (mem_range.mp hj)).trans total
  have nonnegative : 0 ≤ X :=
    ((sum_nonneg fun j hj => part j (by have := mem_range.mp hj; omega) :
      0 ≤ ∑ j ∈ Finset.range (n + 1), ρ (cell j) * (h.duration j : ℝ))).trans prefix_le
  have factor : Real.exp (∑ j ∈ Finset.range (n + 1), ρ (cell j) * (h.duration j : ℝ)) ≤ G :=
    ((Real.exp_le_exp.mpr prefix_le).trans (exp_le_quadratic nonnegative range)).trans growth
  have ht' : t ∈ Icc (semanticStart h initial n : ℝ)
      ((semanticStart h initial n : ℝ) + ((h.cell n).duration : ℝ)) := by
    rw [semanticStart_real_succ] at ht; exact ht
  have read := shifted_readout (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) (ψ n) U t
    ht' (readoutWord n hn) (readout n hn)
  have inner := (chain n hn t ht).trans
    (mul_le_mul_of_nonneg_right factor (outward n hn).nonneg)
  exact read.trans (by
    change _ + 4 / 81 * (h.duration n : ℝ) * Y n ≤ _
    linarith)

/-! ### The rows -/

/-- The rows of a shifted radius kernel on real words over the radius cells `n < N`. Per cell, from
the per-mode words summed over the modes: `I₁` the charges of the stored quadratic against its
declared loads, `L2 = ∑ L ^ 2` the squared functional words, `KH = ∑ shiftedModeK`, `Q = ∑ R τ ^ 2`
and `Hh = ∑ R ‖ψ_η‖ ^ 2`. The rows: the entry `R_0 ≥ e`; the charge `2 S₁ ^ 2 ≥ I₁`, the shift
`1890 T₁ ^ 2 ≥ D ^ 3 L2` and `S ≥ S₁ + T₁`; the traction quadrature `2 Ta ^ 2 ≥ ∑ T ^ 2`; the combined
root `A ^ 2 ≥ R ^ 2 + (S + Ta) ^ 2`; the height part of the kinematic term `2 B_l ^ 2 ≥ D KH`, its
profile part `2 (36 B_p) ^ 2 ≥ D ^ 4 Q` and `B ≥ B_l + B_p`; the mismatch quadrature
`2 Za ^ 2 ≥ ∑ Z ^ 2`; the next radius `R_{n+1} ≥ A + B + Za`; the readout words `2 Y ^ 2 ≥ Hh` and
`H ≥ G R_N + (4/81) D Y`. Words are nonnegative. -/
structure ShiftedRadiusRows (N : ℕ) (e : ℝ) (I₁ L2 KH Q Hh D R S₁ T₁ S Ta A Bl Bp B Za Y : ℕ → ℝ)
    (T Z : ℕ → Fin 3 → ℝ) (G H : ℝ) : Prop where
  entry : e ≤ R 0
  chargeWord : ∀ n, n < N → 0 ≤ S₁ n
  charge : ∀ n, n < N → I₁ n ≤ 2 * S₁ n ^ 2
  shiftWord : ∀ n, n < N → 0 ≤ T₁ n
  shift : ∀ n, n < N → D n ^ 3 * L2 n ≤ 1890 * T₁ n ^ 2
  chargeSum : ∀ n, n < N → S₁ n + T₁ n ≤ S n
  tractionWord : ∀ n, n < N → 0 ≤ Ta n
  traction : ∀ n, n < N → ∑ m, T n m ^ 2 ≤ 2 * Ta n ^ 2
  combinedWord : ∀ n, n < N → 0 ≤ A n
  combined : ∀ n, n < N → R n ^ 2 + (S n + Ta n) ^ 2 ≤ A n ^ 2
  heightWord : ∀ n, n < N → 0 ≤ Bl n
  height : ∀ n, n < N → D n * KH n ≤ 2 * Bl n ^ 2
  profileWord : ∀ n, n < N → 0 ≤ Bp n
  profile : ∀ n, n < N → D n ^ 4 * Q n ≤ 2 * (36 * Bp n) ^ 2
  kinematicSum : ∀ n, n < N → Bl n + Bp n ≤ B n
  mismatchWord : ∀ n, n < N → 0 ≤ Za n
  mismatch : ∀ n, n < N → ∑ m, Z n m ^ 2 ≤ 2 * Za n ^ 2
  next : ∀ n, n < N → A n + B n + Za n ≤ R (n + 1)
  readoutWord : ∀ n, n < N → 0 ≤ Y n
  readoutRow : ∀ n, n < N → Hh n ≤ 2 * Y n ^ 2
  readout : ∀ n, n < N → G * R N + 4 / 81 * D n * Y n ≤ H

section Rows

private theorem split_quadrature {x a b : Fin 3 → ℝ} {Sa Sb : ℝ} (ha : ∀ m, 0 ≤ a m)
    (hb : ∀ m, 0 ≤ b m) (split : ∀ m, x m = a m + b m) (wa : 0 ≤ Sa) (wb : 0 ≤ Sb)
    (rowA : ∑ m, a m ^ 2 ≤ 2 * Sa ^ 2) (rowB : ∑ m, b m ^ 2 ≤ 2 * Sb ^ 2) :
    Real.sqrt (∑ m, x m ^ 2) / Real.sqrt 2 ≤ Sa + Sb := by
  have aggregate := sharp_aggregation x a b (fun m => (split m).symm ▸ add_nonneg (ha m) (hb m)) ha hb
    fun m => (split m).le
  have two := Real.sqrt_pos.2 (two_pos : (0 : ℝ) < 2)
  have qa := quadrature_of_row wa rowA
  have qb := quadrature_of_row wb rowB
  calc Real.sqrt (∑ m, x m ^ 2) / Real.sqrt 2 ≤
      (Real.sqrt (∑ m, a m ^ 2) + Real.sqrt (∑ m, b m ^ 2)) / Real.sqrt 2 :=
        div_le_div_of_nonneg_right aggregate two.le
    _ = Real.sqrt (∑ m, a m ^ 2) / Real.sqrt 2 + Real.sqrt (∑ m, b m ^ 2) / Real.sqrt 2 := add_div _ _ _
    _ ≤ Sa + Sb := add_le_add qa qb

/-- **The shifted readout from rows.** The shifted data of a history on finer radius cells, with the
semantic words of each radius cell and mode and the rows on their sums. Hypotheses by group.

History: the joins, the actual solution, the certificate cells and their ports (as
`declared_radius_height_bound`), the joint exponent and the growth word.

Shifted data per radius cell `n < N` and mode `m`: a direction `ψ n m`, a square integrable declared
load `λ n m` of the stored quadratic and a rank-one load `μ n m`; the charge `I₁ n m` of the stored
quadratic against the load plus `λ` (for words, `modeDeclaredI`: `declared_full_charge`), the
functional word `L n m ≥ ‖actualResidual (massDual μ) ψ 0‖`, the rational height words `hw n m` of
`ψ`, the trace word `τw n m ≥ ‖tr ψ_v‖`, the traction words `T n m` and the mismatch words `Z n m`
above those of the shifted reference (any drift; `shiftedTraction_le`, `shiftedMismatch_le`).

Rows: `ShiftedRadiusRows` on the sums `I₁ = ∑ I₁ n m`, `L2 = ∑ L ^ 2`, `KH = ∑ shiftedModeK`,
`Q = ∑ R τw ^ 2`, `Hh = ∑ R ∑_p hw ^ 2` and `D = h.duration`; the entry premise.

Then on every radius cell the joint height root against the stored quadratic is at most `H`. -/
theorem shifted_radius_height_bound (h : History.Data) (hv : h.Valid) (initial : ℚ) (N M : ℕ)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (cell : ℕ → ℕ) (t0 t1 : ℕ → ℝ)
    (inside : ∀ n, n < N → cell n < M ∧ t0 (cell n) ≤ semanticStart h initial n ∧
      (semanticStart h initial (n + 1) : ℝ) ≤ t1 (cell n))
    (ordered : ∀ c, c < M → t0 c ≤ t1 c)
    (ε κ g : ℕ → Fin 3 → ℝ) (ρ : ℕ → ℝ)
    (ports : ∀ c, c < M → ∀ m, CellPort (History.point h hv) (frequency m) (cf m) (t0 c) (t1 c)
      (ε c m) (κ c m) (g c m))
    (dominated : ∀ c, c < M → ∀ m, κ c m ≤ ρ c)
    (X G : ℝ) (exponent : ∑ c ∈ range M, ρ c * (t1 c - t0 c) ≤ X) (range : X ≤ 1)
    (growth : 1 + X + X ^ 2 ≤ G)
    -- shifted data
    (ψ : ℕ → (m : Fin 3) → W (History.point h hv) (frequency m))
    (lam : ℕ → (m : Fin 3) → ℝ → H (History.point h hv) (frequency m))
    (mu : ℕ → (m : Fin 3) → H (History.point h hv) (frequency m))
    (hw : ℕ → Fin 3 → Fin 2 → ℚ) (I₁w Lw τw T Z : ℕ → Fin 3 → ℝ)
    (loads : ∀ n, n < N → ∀ m, MemLp (lam n m) 2
      (timeMeasure (semanticStart h initial n) (semanticStart h initial (n + 1))))
    (charge : ∀ n, n < N → ∀ m,
      ∫ x in (semanticStart h initial n : ℝ)..(semanticStart h initial (n + 1)),
        ‖actualResidual _ _ (cellLoad h hv initial n m x + massDual _ _ (lam n m x))
          (form (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) x)
          (rate (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) x)‖ ^ 2 ≤ I₁w n m)
    (functional : ∀ n, n < N → ∀ m,
      ‖actualResidual (History.point h hv) (frequency m)
        (massDual (History.point h hv) (frequency m) (mu n m)) (ψ n m) 0‖ ≤ Lw n m)
    (height : ∀ n, n < N → ∀ m,
      formPhysicalHeight _ _ (ψ n m) = WithLp.toLp 2 fun p => (hw n m p : ℝ))
    (trace : ∀ n, n < N → ∀ m, ‖normalTrace (History.point h hv) (frequency m)
      (Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _ (formVelocity _ _ (ψ n m)))‖ ≤ τw n m)
    (traction : ∀ n, n < N → ∀ m,
      tractionRoot _ _ (semanticStart h initial n) (semanticStart h initial (n + 1)) (cf m)
        (shifted (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) (ψ n m)) ≤ T n m)
    (mismatch : ∀ n, n < N → ∀ m,
      declaredMismatch _ _ (semanticStart h initial n) (semanticStart h initial (n + 1)) (cf m)
        (shifted (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) (ψ n m))
        (shiftedLoad (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) (ψ n m)
          (lam n m) (mu n m)) ≤ Z n m)
    -- rows
    {e H : ℝ} {I₁ L2 KH Q Hh D R S₁ T₁ S Ta A Bl Bp B Za Y : ℕ → ℝ}
    (rows : ShiftedRadiusRows N e I₁ L2 KH Q Hh D R S₁ T₁ S Ta A Bl Bp B Za Y T Z G H)
    (sums : ∀ n, n < N → ∑ m, I₁w n m = I₁ n ∧ ∑ m, Lw n m ^ 2 = L2 n ∧
      ∑ m, (shiftedModeK (h.cell n) m (hw n m) : ℝ) = KH n ∧
      ∑ m, ((parameterScales h.parameters m).R : ℝ) * τw n m ^ 2 = Q n ∧
      ∑ m, ((parameterScales h.parameters m).R : ℝ) * ∑ p, (hw n m p : ℝ) ^ 2 = Hh n ∧
      (h.duration n : ℝ) = D n)
    (premise : errorRoot h hv initial U 0 (initial : ℝ) ≤ e) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤ H := by
  have succ (n : ℕ) := semanticStart_real_succ h initial n
  have hD (n : ℕ) : (0 : ℝ) < h.duration n := by exact_mod_cast hv.2 n
  set Is : ℕ → Fin 3 → ℝ := fun n m => (Real.sqrt (I₁w n m) +
    (h.duration n : ℝ) * Real.sqrt ((h.duration n : ℝ) / 945) * Lw n m) ^ 2
  set Ks : ℕ → Fin 3 → ℝ := fun n m =>
    Real.sqrt ((h.duration n : ℝ) * shiftedModeK (h.cell n) m (hw n m)) +
      (h.duration n : ℝ) ^ 2 / 36 * (Real.sqrt ((parameterScales h.parameters m).R : ℝ) * τw n m)
  have cells : ShiftedCells h hv initial N cf ψ lam mu Is Ks T Z := {
    memLp := loads
    charged := fun n hn m => by
      have c0 := charge n hn m
      have hl := loads n hn m
      rw [succ] at c0 hl ⊢
      exact shifted_full_charge (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n)
        (ψ n m) (lam n m) hl (mu n m) c0 (functional n hn m)
    kinematic := fun n hn m => by
      rw [succ]
      exact shifted_kinematic_le (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n)
        (ψ n m) (hw n m) (height n hn m) (trace n hn m)
    traction := traction
    mismatch := mismatch }
  have outward (n : ℕ) (hn : n < N) :
      ShiftedStep (R n) (R (n + 1)) (∑ m, Is n m) (Ks n) (T n) (Z n) := by
    obtain ⟨hI, hL, hK, hQ, -, hDn⟩ := sums n hn
    have Lw0 (m : Fin 3) : 0 ≤ Lw n m := (norm_nonneg _).trans (functional n hn m)
    have τw0 (m : Fin 3) : 0 ≤ τw n m := (norm_nonneg _).trans (trace n hn m)
    have I0 (m : Fin 3) : 0 ≤ I₁w n m := by
      have c0 := charge n hn m
      have order : (semanticStart h initial n : ℝ) ≤ semanticStart h initial (n + 1) := by
        rw [succ]; linarith [hD n]
      exact (intervalIntegral.integral_nonneg order fun _ _ => sq_nonneg _).trans c0
    have scale0 : 0 ≤ (h.duration n : ℝ) * Real.sqrt ((h.duration n : ℝ) / 945) :=
      mul_nonneg (hD n).le (Real.sqrt_nonneg _)
    -- the charge
    have chargeRoot : Real.sqrt ((∑ m, Is n m) / 2) ≤ S n := by
      have e : Real.sqrt ((∑ m, Is n m) / 2) = Real.sqrt (∑ m, (Real.sqrt (I₁w n m) +
          (h.duration n : ℝ) * Real.sqrt ((h.duration n : ℝ) / 945) * Lw n m) ^ 2) / Real.sqrt 2 :=
        Real.sqrt_div' _ zero_le_two
      rw [e]
      refine (split_quadrature (fun _ => Real.sqrt_nonneg _) (fun m => mul_nonneg scale0 (Lw0 m))
        (fun _ => rfl) (rows.chargeWord n hn) (rows.shiftWord n hn) ?_ ?_).trans (rows.chargeSum n hn)
      · rw [show ∑ m, Real.sqrt (I₁w n m) ^ 2 = ∑ m, I₁w n m from
          sum_congr rfl fun m _ => Real.sq_sqrt (I0 m), hI]
        exact rows.charge n hn
      · have squares : ∑ m, ((h.duration n : ℝ) * Real.sqrt ((h.duration n : ℝ) / 945) * Lw n m) ^ 2 =
            D n ^ 3 * L2 n / 945 := by
          simp only [mul_pow, Real.sq_sqrt (div_nonneg (hD n).le (by norm_num : (0 : ℝ) ≤ 945))]
          rw [← hL, ← hDn, mul_sum, sum_div]
          exact sum_congr rfl fun _ _ => by ring
        rw [squares]
        linarith [rows.shift n hn]
    -- the kinematic term
    have kinematicRoot : Real.sqrt (∑ m, Ks n m ^ 2) / Real.sqrt 2 ≤ B n := by
      refine (split_quadrature (fun _ => Real.sqrt_nonneg _)
        (fun m => mul_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (τw0 m))) (fun _ => rfl)
        (rows.heightWord n hn) (rows.profileWord n hn) ?_ ?_).trans (rows.kinematicSum n hn)
      · rw [show ∑ m, Real.sqrt ((h.duration n : ℝ) * shiftedModeK (h.cell n) m (hw n m)) ^ 2 =
            (h.duration n : ℝ) * ∑ m, (shiftedModeK (h.cell n) m (hw n m) : ℝ) by
          rw [mul_sum]
          exact sum_congr rfl fun m _ => Real.sq_sqrt (mul_nonneg (hD n).le
            (by exact_mod_cast shiftedModeK_nonneg (h.cell n) (h.cell_valid hv n) m (hw n m))),
          hK, hDn]
        exact rows.height n hn
      · have squares : ∑ m, ((h.duration n : ℝ) ^ 2 / 36 *
            (Real.sqrt ((parameterScales h.parameters m).R : ℝ) * τw n m)) ^ 2 =
            D n ^ 4 * Q n / 1296 := by
          simp only [mul_pow, Real.sq_sqrt (by exact_mod_cast
            (parameterScales_positive h.parameters hv.1 _).2.2.2.2.le :
              (0 : ℝ) ≤ ((parameterScales h.parameters _).R : ℝ))]
          rw [← hQ, ← hDn, mul_sum, sum_div]
          exact sum_congr rfl fun _ _ => by ring
        rw [squares]
        linarith [rows.profile n hn]
    have tractionRoot' := quadrature_of_row (rows.tractionWord n hn) (rows.traction n hn)
    have mismatchRoot := quadrature_of_row (rows.mismatchWord n hn) (rows.mismatch n hn)
    have combined : Real.sqrt (R n ^ 2 + (Real.sqrt ((∑ m, Is n m) / 2) +
        Real.sqrt (∑ m, T n m ^ 2) / Real.sqrt 2) ^ 2) ≤ A n := by
      refine (Real.sqrt_le_sqrt (add_le_add le_rfl (pow_le_pow_left₀ (add_nonneg
        (Real.sqrt_nonneg _) (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
        (add_le_add chargeRoot tractionRoot') 2))).trans ?_
      exact (Real.sqrt_le_sqrt (rows.combined n hn)).trans (Real.sqrt_sq (rows.combinedWord n hn)).le
    unfold ShiftedStep
    linarith [rows.next n hn]
  have readoutRow (n : ℕ) (hn : n < N) : ∑ m, ((parameterScales h.parameters m).R : ℝ) *
      ‖formPhysicalHeight _ _ (ψ n m)‖ ^ 2 / 2 ≤ Y n ^ 2 := by
    obtain ⟨-, -, -, -, hH, -⟩ := sums n hn
    have e : ∑ m, ((parameterScales h.parameters m).R : ℝ) *
        ‖formPhysicalHeight _ _ (ψ n m)‖ ^ 2 / 2 = Hh n / 2 := by
      rw [← hH, sum_div]
      refine sum_congr rfl fun m _ => ?_
      rw [height n hn m, PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]
    rw [e]
    linarith [rows.readoutRow n hn]
  have bound := shifted_height_history h hv initial N M joined cf τ u U solution cell t0 t1 inside
    ordered ε κ g ρ ports dominated ψ lam mu Is Ks T Z cells R (premise.trans rows.entry) outward X G
    exponent range growth Y rows.readoutWord readoutRow
  have unit : 0 ≤ G := by nlinarith [sq_nonneg (X + 1 / 2)]
  have monotone : ∀ d j, j + d ≤ N → R j ≤ R (j + d) := by
    intro d
    induction d with
    | zero => intro j _; exact le_rfl
    | succ d ih =>
      intro j hj
      exact (ih j (by omega)).trans (by rw [← add_assoc]; exact (outward (j + d) (by omega)).le)
  intro n hn t ht
  have b := bound n hn t ht
  have final : R (n + 1) ≤ R N := by
    have := monotone (N - (n + 1)) (n + 1) (by omega)
    rwa [show n + 1 + (N - (n + 1)) = N by omega] at this
  have lift := mul_le_mul_of_nonneg_left final unit
  obtain ⟨-, -, -, -, -, hDn⟩ := sums n hn
  rw [hDn] at b
  linarith [rows.readout n hn]

end Rows

/-! ### No wind -/

/-- With no drift every cell is a checked port at share and rate zero under growth word one. -/
theorem calm_cellPort (p : Point) (k : Frequency) (a b : ℝ) :
    CellPort p k (fun _ => 0) a b 0 0 1 where
  port e := ae_of_all _ fun t => by simp
  half := by norm_num
  rate := le_rfl
  growth s _ t _ _ := by simp

/-- **No wind, on the stepper's words.** With no drift, declared words `Λ n m` of the stored quadratic
(charge `modeDeclaredI ≤ I₁w`), the shift direction of `Primal` words `β n m` and rational height
words `hw n m` (`shiftDirection`), the rank-one load of constant `Primal` words `μw n m`
(`declaredVelocity`), the functional words `Lw`, the price rows of the words `Λ + (β / 3, 0, 0)`
(`D · declaredKinetic ≤ ρw ^ 2`) and of `μw` (`declaredKinetic ≤ D Nw ^ 2`), the mismatch row
`ρw + (D ^ 2 / 36) Nw ≤ Z`, the rows with traction words zero and growth word one, and their sums,
the trace sum taken over the exact top values `∑_e increments (primalLocal β)` of the words: on every
cell the joint height root against the stored quadratic is at most `H`. -/
theorem calm_shifted_height_bound (h : History.Data) (hv : h.Valid) (initial : ℚ) (N : ℕ)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial (fun _ _ => 0) τ u U n)
    (words : ℕ → Fin 3 → Fin 2 → Fin 3 → Primal) (β μw : ℕ → Fin 3 → Fin 2 → Primal)
    (hw : ℕ → Fin 3 → Fin 2 → ℚ) (I₁w Lw ρw Nw Z : ℕ → Fin 3 → ℝ)
    (charge : ∀ n, n < N → ∀ m, (DeclaredCharge.modeDeclaredI (h.cell n) m (words n m) : ℝ) ≤ I₁w n m)
    (functional : ∀ n, n < N → ∀ m, ‖actualResidual (History.point h hv) (frequency m)
      (massDual (History.point h hv) (frequency m)
        (Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _
          (declaredVelocity (h.cell n) (h.cell_valid hv n) m (μw n m))))
      (shiftDirection (h.cell n) (h.cell_valid hv n) m (β n m) (hw n m)) 0‖ ≤ Lw n m)
    (price : ∀ n, n < N → ∀ m, 0 ≤ ρw n m ∧
      (h.duration n : ℝ) * DeclaredDefect.declaredKinetic (h.cell n) m
        (words n m + shiftWords (β n m)) ≤ ρw n m ^ 2)
    (size : ∀ n, n < N → ∀ m, 0 ≤ Nw n m ∧
      (DeclaredDefect.declaredKinetic (h.cell n) m (fun p _ => μw n m p) : ℝ) ≤
        (h.duration n : ℝ) * Nw n m ^ 2)
    (mismatch : ∀ n, n < N → ∀ m, ρw n m + (h.duration n : ℝ) ^ 2 / 36 * Nw n m ≤ Z n m)
    {e H : ℝ} {I₁ L2 KH Q Hh D R S₁ T₁ S Ta A Bl Bp B Za Y : ℕ → ℝ}
    (rows : ShiftedRadiusRows N e I₁ L2 KH Q Hh D R S₁ T₁ S Ta A Bl Bp B Za Y (fun _ _ => 0) Z 1 H)
    (sums : ∀ n, n < N → ∑ m, I₁w n m = I₁ n ∧ ∑ m, Lw n m ^ 2 = L2 n ∧
      ∑ m, (shiftedModeK (h.cell n) m (hw n m) : ℝ) = KH n ∧
      ∑ m, ((parameterScales h.parameters m).R : ℝ) *
        ∑ p, ((∑ e, increments (primalLocal (β n m p)) e : ℚ) : ℝ) ^ 2 = Q n ∧
      ∑ m, ((parameterScales h.parameters m).R : ℝ) * ∑ p, (hw n m p : ℝ) ^ 2 = Hh n ∧
      (h.duration n : ℝ) = D n)
    (premise : errorRoot h hv initial U 0 (initial : ℝ) ≤ e) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤ H := by
  have succ (n : ℕ) := semanticStart_real_succ h initial n
  have hD (n : ℕ) : (0 : ℝ) < h.duration n := by exact_mod_cast hv.2 n
  have mono (n : ℕ) : (semanticStart h initial n : ℝ) ≤ semanticStart h initial (n + 1) := by
    rw [succ]; linarith [hD n]
  set ψ : ℕ → (m : Fin 3) → W (History.point h hv) (frequency m) := fun n m =>
    shiftDirection (h.cell n) (h.cell_valid hv n) m (β n m) (hw n m)
  set lam : ℕ → (m : Fin 3) → ℝ → Navier.Semantics.FreeSurfaceModeFamily.H (History.point h hv)
      (frequency m) := fun n m =>
    DeclaredCharge.declaredLoad (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n)
      (words n m)
  set mu : ℕ → (m : Fin 3) → Navier.Semantics.FreeSurfaceModeFamily.H (History.point h hv)
      (frequency m) := fun n m =>
    Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _
      (declaredVelocity (h.cell n) (h.cell_valid hv n) m (μw n m))
  have loads (n : ℕ) (m : Fin 3) : MemLp (lam n m) 2
      (timeMeasure (semanticStart h initial n) (semanticStart h initial (n + 1))) :=
    continuous_time_memLp (DeclaredCharge.declaredLoad_continuous _ _ m _ _)
  refine shifted_radius_height_bound h hv initial N N joined (fun _ _ => 0) τ u U solution id
    (fun n => semanticStart h initial n) (fun n => semanticStart h initial (n + 1))
    (fun n hn => ⟨hn, le_rfl, le_rfl⟩) (fun n _ => mono n) (fun _ _ => 0) (fun _ _ => 0)
    (fun _ _ => 1) (fun _ => 0) (fun c _ m => calm_cellPort _ _ _ _) (fun _ _ _ => le_rfl)
    0 1 (by simp) zero_le_one (by norm_num) ψ lam mu hw I₁w Lw
    (fun n m => ‖normalTrace (History.point h hv) (frequency m)
      (Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _ (formVelocity _ _ (ψ n m)))‖)
    (fun _ _ => 0) Z (fun n _ m => loads n m) ?charge functional
    (fun n _ m => shiftDirection_height _ _ m _ _) (fun _ _ _ => le_rfl)
    (fun n _ m => (tractionRoot_calm _ _ _ _ _).le) ?mismatch rows ?sums premise
  case charge =>
    intro n hn m
    rw [succ]
    exact (DeclaredCharge.declared_full_charge (h.cell n) (h.cell_valid hv n) m
      (semanticStart h initial n) (words n m)).trans (charge n hn m)
  case mismatch =>
    intro n hn m
    have hU := shiftedLoad_memLp (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n)
      (ψ n m) (lam n m) (by have e := loads n m; rw [succ] at e; exact e) (mu n m)
    rw [succ]
    refine (declaredMismatch_calm _ _ (le_add_of_nonneg_right (hD n).le) _ _ hU).trans ?_
    refine (shiftedLoad_words_integral_le (h.cell n) (h.cell_valid hv n) m
      (semanticStart h initial n) (words n m) (β n m) (hw n m) (mu n m) (price n hn m).1
      (price n hn m).2 (declaredVelocity_norm_le (h.cell n) (h.cell_valid hv n) m (μw n m)
        (size n hn m).1 (size n hn m).2)).trans (mismatch n hn m)
  case sums =>
    intro n hn
    obtain ⟨hI, hL, hK, hQ, hH, hDn⟩ := sums n hn
    refine ⟨hI, hL, hK, ?_, hH, hDn⟩
    rw [← hQ]
    refine sum_congr rfl fun m _ => ?_
    have trace : normalTrace (History.point h hv) (frequency m)
        (Navier.Semantics.FreeSurfaceModeFamily.inclusion (History.point h hv) (frequency m)
          (formVelocity (History.point h hv) (frequency m) (ψ n m))) =
        WithLp.toLp 2 fun p => ((∑ e, increments (primalLocal (β n m p)) e : ℚ) : ℝ) :=
      shiftDirection_trace (h.cell n) (h.cell_valid hv n) m (β n m) (hw n m)
    rw [trace, PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]

end

end Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory

/-! Axiom pins. -/

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.shiftedErrorRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.shiftedErrorRoot

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.shiftedErrorRoot_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.shiftedErrorRoot_start

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.shiftedErrorRoot_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.shiftedErrorRoot_stop

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.height_le_poloidal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.height_le_poloidal

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.shifted_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.shifted_readout

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.shifted_mode_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.shifted_mode_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.shifted_cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.shifted_cell_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.ShiftedStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.ShiftedStep

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.ShiftedStep.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.ShiftedStep.le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.ShiftedStep.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.ShiftedStep.nonneg

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.ShiftedCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.ShiftedCells

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.shifted_poloidal_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.shifted_poloidal_history

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.shifted_height_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.shifted_height_history

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.ShiftedRadiusRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.ShiftedRadiusRows

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.shifted_radius_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.shifted_radius_height_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.calm_cellPort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.calm_cellPort

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.calm_shifted_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShiftHistory.calm_shifted_height_bound
