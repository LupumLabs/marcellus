import Navier.Endpoint.JointGuard.Overlap
import Mathlib.Algebra.BigOperators.Fin

/-! Compare two finite-volume calculations on one registered route. The nonlinear
flux difference is transported as additive forcing through the shared overlap maps. -/

namespace Navier.Endpoint.JointGuard.NonlinearReplay

open Finset

noncomputable section

/-- An ordered finite-volume mesh with positive physical cell volumes. -/
structure VolumeMesh where
  interiorFaces : ℕ
  volume : Fin (interiorFaces + 1) → ℝ
  volume_pos : ∀ i, 0 < volume i

abbrev VolumeMesh.Cell (mesh : VolumeMesh) := Fin (mesh.interiorFaces + 1)
abbrev VolumeMesh.Face (mesh : VolumeMesh) := Fin (mesh.interiorFaces + 2)

/-- The row for a weight density uses the physical cell volume. -/
def observeDensity {ι : Type*} [Fintype ι] (volume density values : ι → ℝ) : ℝ :=
  ∑ i, volume i * density i * values i

private theorem observeDensity_add {ι : Type*} [Fintype ι]
    (volume density x y : ι → ℝ) :
    observeDensity volume density (x + y) =
      observeDensity volume density x + observeDensity volume density y := by
  simp only [observeDensity, Pi.add_apply, mul_add, sum_add_distrib]

theorem observeDensity_sub {ι : Type*} [Fintype ι]
    (volume density x y : ι → ℝ) :
    observeDensity volume density (x - y) =
      observeDensity volume density x - observeDensity volume density y := by
  simp only [observeDensity, Pi.sub_apply, mul_sub, sum_sub_distrib]

/-- Total variation of the density across interior faces of the mesh. -/
def interiorVariation {n : ℕ} (density : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, |density i.succ - density i.castSucc|

theorem interiorVariation_nonneg {n : ℕ} (density : Fin (n + 1) → ℝ) :
    0 ≤ interiorVariation density :=
  sum_nonneg fun _ _ => abs_nonneg _

/-- The conservative Euler increment from a frozen face flux over elapsed time `dt`. -/
def fluxIncrement (mesh : VolumeMesh) (dt : ℝ) (flux : mesh.Face → ℝ) : mesh.Cell → ℝ :=
  fun i => dt * (flux i.castSucc - flux i.succ) / mesh.volume i

/-- The difference of the two update equations has the same divergence applied to the
actual additional face flux, also when `dt` is a partial-step duration. -/
theorem fluxIncrement_sub (mesh : VolumeMesh) (dt : ℝ) (accepted baseline : mesh.Face → ℝ) :
    fluxIncrement mesh dt accepted - fluxIncrement mesh dt baseline =
      fluxIncrement mesh dt (accepted - baseline) := by
  funext i
  simp only [fluxIncrement, Pi.sub_apply]
  ring

theorem euler_pair_error (mesh : VolumeMesh) (dt : ℝ)
    (nonlinear affine : mesh.Cell → ℝ) (accepted baseline : mesh.Face → ℝ) :
    (nonlinear + fluxIncrement mesh dt accepted) - (affine + fluxIncrement mesh dt baseline) =
      (nonlinear - affine) + fluxIncrement mesh dt (accepted - baseline) := by
  rw [← fluxIncrement_sub]
  abel

/-- The coefficient of every interior face flux is the right density minus the left density. -/
def faceWork {n : ℕ} (density : Fin (n + 1) → ℝ) (flux : Fin (n + 2) → ℝ) : ℝ :=
  ∑ i : Fin n, (density i.succ - density i.castSucc) * flux i.succ.castSucc

/-- Finite-volume summation by parts with zero boundary flux. -/
theorem observe_fluxIncrement (mesh : VolumeMesh) (dt : ℝ) (density : mesh.Cell → ℝ)
    (flux : mesh.Face → ℝ) (left : flux 0 = 0)
    (right : flux (Fin.last (mesh.interiorFaces + 1)) = 0) :
    observeDensity mesh.volume density (fluxIncrement mesh dt flux) = dt * faceWork density flux := by
  have cancel :
      observeDensity mesh.volume density (fluxIncrement mesh dt flux) =
        dt * ∑ i, density i * (flux i.castSucc - flux i.succ) := by
    unfold observeDensity fluxIncrement
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    field_simp [(mesh.volume_pos i).ne']
  rw [cancel]
  congr 1
  simp only [mul_sub, sum_sub_distrib, faceWork]
  rw [Fin.sum_univ_succ (fun i : mesh.Cell => density i * flux i.castSucc),
    Fin.sum_univ_castSucc (fun i : mesh.Cell => density i * flux i.succ)]
  simp only [Fin.castSucc_zero, Fin.succ_last, left, right, mul_zero, zero_add, add_zero,
    Fin.succ_castSucc, ← sum_sub_distrib, ← sub_mul]

theorem abs_faceWork_le {n : ℕ} (density : Fin (n + 1) → ℝ) (flux : Fin (n + 2) → ℝ)
    {bound : ℝ} (fluxBound : ∀ i : Fin n, |flux i.succ.castSucc| ≤ bound) :
    |faceWork density flux| ≤ interiorVariation density * bound := by
  unfold faceWork interiorVariation
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (fluxBound i) (abs_nonneg _)

/-- A duration-weighted variation bound for a single Euler increment. -/
theorem abs_observe_fluxIncrement_le (mesh : VolumeMesh) {dt : ℝ} (dt_nonneg : 0 ≤ dt)
    (density : mesh.Cell → ℝ) (flux : mesh.Face → ℝ) (left : flux 0 = 0)
    (right : flux (Fin.last (mesh.interiorFaces + 1)) = 0)
    {bound : ℝ} (fluxBound : ∀ i : Fin mesh.interiorFaces, |flux i.succ.castSucc| ≤ bound) :
    |observeDensity mesh.volume density (fluxIncrement mesh dt flux)| ≤
      dt * (interiorVariation density * bound) := by
  rw [observe_fluxIncrement mesh dt density flux left right, abs_mul, abs_of_nonneg dt_nonneg]
  exact mul_le_mul_of_nonneg_left (abs_faceWork_le density flux fluxBound) dt_nonneg

/-- One forcing interval uses a frozen flux and a bound on its interior faces. -/
structure ForcingStep (mesh : VolumeMesh) where
  duration : ℝ
  duration_nonneg : 0 ≤ duration
  flux : mesh.Face → ℝ
  left_zero : flux 0 = 0
  right_zero : flux (Fin.last (mesh.interiorFaces + 1)) = 0
  faceBound : ℝ
  faceBound_nonneg : 0 ≤ faceBound
  fluxBound : ∀ i : Fin mesh.interiorFaces, |flux i.succ.castSucc| ≤ faceBound

/-- Stop inside the last interval. The frozen flux is charged only over elapsed time. -/
def ForcingStep.truncate {mesh : VolumeMesh} (step : ForcingStep mesh)
    (elapsed : Set.Icc (0 : ℝ) step.duration) : ForcingStep mesh :=
  { step with duration := elapsed, duration_nonneg := elapsed.property.1 }

/-- A remap registers its physical volumes and the variation estimate for density pullback. -/
structure ForcingRemap (old new : VolumeMesh) where
  overlap : Overlap old.Cell new.Cell
  oldVolume : overlap.oldMass = old.volume
  newVolume : overlap.newMass = new.volume
  variation_le : ∀ density : new.Cell → ℝ,
    interiorVariation (overlap.densityPullback density) ≤ interiorVariation density

theorem ForcingRemap.observe {old new : VolumeMesh} (R : ForcingRemap old new)
    (density : new.Cell → ℝ) (values : old.Cell → ℝ) :
    observeDensity new.volume density (R.overlap.remap values) =
      observeDensity old.volume (R.overlap.densityPullback density) values := by
  simpa only [observeDensity, R.oldVolume, R.newVolume] using
    R.overlap.observe_remap_density density values

theorem ForcingRemap.remap_sub {old new : VolumeMesh} (R : ForcingRemap old new)
    (x y : old.Cell → ℝ) :
    R.overlap.remap x - R.overlap.remap y = R.overlap.remap (x - y) := by
  funext j
  simp only [Overlap.remap, Pi.sub_apply, mul_sub, sum_sub_distrib]

/-- A finite common route starts at equal initial states. Each event adds the flux
difference on the current mesh or applies the common conservative overlap. -/
inductive ForcingRun : VolumeMesh → Type
  | start (mesh : VolumeMesh) : ForcingRun mesh
  | step {mesh : VolumeMesh} (prior : ForcingRun mesh) (data : ForcingStep mesh) : ForcingRun mesh
  | remap {old new : VolumeMesh} (prior : ForcingRun old) (R : ForcingRemap old new) : ForcingRun new

namespace ForcingRun

def error : {mesh : VolumeMesh} → ForcingRun mesh → mesh.Cell → ℝ
  | _, .start _ => 0
  | mesh, .step prior data => prior.error + fluxIncrement mesh data.duration data.flux
  | _, .remap prior R => R.overlap.remap prior.error

/-- The backward terminal row acts on each earlier face flux after density pullback. -/
def work : {mesh : VolumeMesh} → ForcingRun mesh → (mesh.Cell → ℝ) → ℝ
  | _, .start _, _ => 0
  | _, .step prior data, density => prior.work density + data.duration * faceWork density data.flux
  | _, .remap prior R, density => prior.work (R.overlap.densityPullback density)

/-- Sum of the duration-weighted face bounds. Remaps take zero time. -/
def budget : {mesh : VolumeMesh} → ForcingRun mesh → ℝ
  | _, .start _ => 0
  | _, .step prior data => prior.budget + data.duration * data.faceBound
  | _, .remap prior _ => prior.budget

theorem budget_nonneg {mesh : VolumeMesh} (run : ForcingRun mesh) : 0 ≤ run.budget := by
  induction run with
  | start => exact le_refl _
  | step _ data ih => exact add_nonneg ih (mul_nonneg data.duration_nonneg data.faceBound_nonneg)
  | remap _ _ ih => exact ih

theorem error_step_pair {mesh : VolumeMesh} (prior : ForcingRun mesh) (data : ForcingStep mesh)
    (nonlinear affine : mesh.Cell → ℝ) (accepted baseline : mesh.Face → ℝ)
    (matchError : nonlinear - affine = prior.error) (matchFlux : accepted - baseline = data.flux) :
    (nonlinear + fluxIncrement mesh data.duration accepted) -
      (affine + fluxIncrement mesh data.duration baseline) = (.step prior data : ForcingRun mesh).error := by
  rw [euler_pair_error, matchError, matchFlux]
  rfl

theorem error_remap_pair {old new : VolumeMesh} (prior : ForcingRun old) (R : ForcingRemap old new)
    (nonlinear affine : old.Cell → ℝ) (matchError : nonlinear - affine = prior.error) :
    R.overlap.remap nonlinear - R.overlap.remap affine = (.remap prior R : ForcingRun new).error := by
  rw [R.remap_sub, matchError]
  rfl

/-- Chronological equality for the terminal observation of the difference. -/
theorem observe_error_eq_work {mesh : VolumeMesh} (run : ForcingRun mesh)
    (density : mesh.Cell → ℝ) :
    observeDensity mesh.volume density run.error = run.work density := by
  induction run with
  | start => simp [error, work, observeDensity]
  | step prior data ih =>
    simp only [error, work, observeDensity_add, ih,
      observe_fluxIncrement _ _ _ _ data.left_zero data.right_zero]
  | remap prior R ih => simp only [error, work, R.observe, ih]

theorem abs_work_le {mesh : VolumeMesh} (run : ForcingRun mesh) (density : mesh.Cell → ℝ) :
    |run.work density| ≤ interiorVariation density * run.budget := by
  induction run with
  | start => simp [work, budget]
  | step prior data ih =>
    change |prior.work density + data.duration * faceWork density data.flux| ≤
      interiorVariation density * (prior.budget + data.duration * data.faceBound)
    calc
      _ ≤ |prior.work density| + |data.duration * faceWork density data.flux| := abs_add_le _ _
      _ ≤ interiorVariation density * prior.budget +
          data.duration * (interiorVariation density * data.faceBound) := by
        rw [abs_mul, abs_of_nonneg data.duration_nonneg]
        exact add_le_add (ih density)
          (mul_le_mul_of_nonneg_left (abs_faceWork_le density data.flux data.fluxBound)
            data.duration_nonneg)
      _ = _ := by ring
  | remap prior R ih =>
    exact (ih _).trans (mul_le_mul_of_nonneg_right (R.variation_le density) (budget_nonneg prior))

/-- The terminal density controls every earlier increment in the common route. -/
theorem abs_observe_error_le {mesh : VolumeMesh} (run : ForcingRun mesh) (density : mesh.Cell → ℝ) :
    |observeDensity mesh.volume density run.error| ≤ interiorVariation density * run.budget := by
  rw [observe_error_eq_work]
  exact run.abs_work_le density

/-- A true intermediate Euler state pays only the final elapsed duration. Applying a
registered remap at a cut uses the remap case of `abs_observe_error_le`. -/
theorem abs_observe_partial_pair_le {mesh : VolumeMesh} (prior : ForcingRun mesh)
    (data : ForcingStep mesh) (elapsed : Set.Icc (0 : ℝ) data.duration) (density : mesh.Cell → ℝ)
    (nonlinear affine : mesh.Cell → ℝ) (accepted baseline : mesh.Face → ℝ)
    (matchError : nonlinear - affine = prior.error) (matchFlux : accepted - baseline = data.flux) :
    |observeDensity mesh.volume density
      ((nonlinear + fluxIncrement mesh elapsed accepted) -
        (affine + fluxIncrement mesh elapsed baseline))| ≤
      interiorVariation density * (prior.budget + (elapsed : ℝ) * data.faceBound) := by
  have matchPartial := error_step_pair prior (data.truncate elapsed) nonlinear affine accepted
    baseline matchError matchFlux
  change (nonlinear + fluxIncrement mesh elapsed accepted) -
    (affine + fluxIncrement mesh elapsed baseline) =
      (.step prior (data.truncate elapsed) : ForcingRun mesh).error at matchPartial
  rw [matchPartial]
  exact abs_observe_error_le (.step prior (data.truncate elapsed)) density

end ForcingRun

/-- Additional Lax–Friedrichs flux over the affine source, with dissipation `λ / 2`. -/
def laxFriedrichsAdditional (lambda q left right : ℝ) : ℝ :=
  lambda * q / 2 * ((left - 1) ^ 2 + (right - 1) ^ 2) - lambda / 4 * (right - left)

/-- Checked pointwise amplitudes control both the nonlinear part and the numerical viscosity. -/
theorem abs_laxFriedrichsAdditional_le {lambda q left right K : ℝ} (hlambda : 0 ≤ lambda)
    (hq : 0 ≤ q) (hqmax : q ≤ 1 / 8) (hleft : |left - 1| ≤ K) (hright : |right - 1| ≤ K) :
    |laxFriedrichsAdditional lambda q left right| ≤ lambda * (K ^ 2 / 8 + K / 2) := by
  have hK := (abs_nonneg (left - 1)).trans hleft
  have hleftsq : (left - 1) ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs (left - 1)]
    exact (sq_le_sq₀ (abs_nonneg _) hK).mpr hleft
  have hrightsq : (right - 1) ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs (right - 1)]
    exact (sq_le_sq₀ (abs_nonneg _) hK).mpr hright
  have hjump : |right - left| ≤ 2 * K := by
    rw [show right - left = (right - 1) - (left - 1) by ring]
    exact (abs_sub _ _).trans (by linarith only [hleft, hright])
  have hcenter : 0 ≤ lambda * q / 2 * ((left - 1) ^ 2 + (right - 1) ^ 2) := by positivity
  have hscale : lambda * q / 2 ≤ lambda / 16 := by
    linarith only [mul_le_mul_of_nonneg_left hqmax hlambda]
  have hquad : lambda * q / 2 * ((left - 1) ^ 2 + (right - 1) ^ 2) ≤ lambda * (K ^ 2 / 8) := by
    calc
      _ ≤ lambda / 16 * (K ^ 2 + K ^ 2) :=
        mul_le_mul hscale (add_le_add hleftsq hrightsq) (by positivity) (by positivity)
      _ = _ := by ring
  have hvisc : lambda / 4 * |right - left| ≤ lambda * (K / 2) := by
    calc
      _ ≤ lambda / 4 * (2 * K) := mul_le_mul_of_nonneg_left hjump (by positivity)
      _ = _ := by ring
  unfold laxFriedrichsAdditional
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hcenter, abs_mul, abs_of_nonneg (by positivity : 0 ≤ lambda / 4)]
  linarith only [hquad, hvisc]

/-- A checked enclosure of the accepted flux adds one facewise rounding allowance. -/
theorem abs_accepted_laxFriedrichs_difference_le {lambda q left right K accepted epsilon : ℝ}
    (hlambda : 0 ≤ lambda) (hq : 0 ≤ q) (hqmax : q ≤ 1 / 8)
    (hleft : |left - 1| ≤ K) (hright : |right - 1| ≤ K)
    (rounding : |accepted - (q + laxFriedrichsAdditional lambda q left right)| ≤ epsilon) :
    |accepted - q| ≤ lambda * (K ^ 2 / 8 + K / 2) + epsilon := by
  have split : accepted - q = laxFriedrichsAdditional lambda q left right +
      (accepted - (q + laxFriedrichsAdditional lambda q left right)) := by ring
  rw [split]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_laxFriedrichsAdditional_le hlambda hq hqmax hleft hright) rounding)

end

end Navier.Endpoint.JointGuard.NonlinearReplay
