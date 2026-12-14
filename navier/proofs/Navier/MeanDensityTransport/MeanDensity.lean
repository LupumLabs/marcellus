import Navier.PairedSquareBudget.PairedSquare

/-! The paired secant also transports the mean primitive's physical error. -/

namespace Navier.MeanDensityTransport.MeanDensity

open Matrix Navier.PairedSecant Navier.PairedSquareBudget
open PairedHistory Window FluxSecant Transport TransportedSquare PairedSquare
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def meanError {ι : Type*} (h : ℝ) (rounded ideal physical : ι → ℝ) : ι → ℝ :=
  normalized h (fun i => (rounded i + ideal i) / 2) physical

private def centeredSquare (rounded ideal physical : ℝ) : ℝ :=
  ((rounded + ideal) / 2 - physical) ^ 2

private theorem face_mean_step (face : Face) (lam s quantum residual : ℝ) {h : ℝ}
    (h_ne : h ≠ 0) (b a p : Stencil) (after : ℝ) :
    let α := leftWeight face lam s b a
    let β := rightWeight face lam s b a
    let L := leftDensity face
    let R := rightDensity face
    let mean := centeredSquare (L b) (L a) (L p) + centeredSquare (R b) (R a) (R p)
    let paired := (L b - L a) ^ 2 + (R b - R a) ^ 2
    let z := fun b a p => ((b + a) / 2 - p) / h
    let E := Stencil.mk (z b.left a.left p.left) (z b.center a.center p.center)
      (z b.right a.right p.right)
    (((b.center - s * (flux face lam b + quantum * residual)) +
        (a.center - s * flux face lam a)) / 2 - after) / h =
      rowValue α β E + (1 / (2 * h)) * (s * lam * shape face.position * mean) -
        (1 / (8 * h)) * (s * lam * shape face.position * paired) +
        ((p.center - s * flux face lam p - after) / h - s * quantum * residual / (2 * h)) := by
  simp only [rowValue, leftWeight, rightWeight, flux, numericalFlux, leftDensity, rightDensity,
    centeredSquare]
  unfold FluxSecant.meanDeviation
  field_simp [h_ne, face.leftWidth_pos.ne', face.rightWidth_pos.ne']
  ring

variable {cells : ℕ}

private abbrev Field (cells : ℕ) := Node cells → ℝ

/-- Reference values sampled at the stage's physical time on its actual mesh. -/
abbrev PhysicalSamples (cells : ℕ) := ℝ → Mesh → Field cells

structure Sources (cells : ℕ) where
  mean : Field cells
  paired : Field cells
  defect : Field cells

def sources (h lam quantum : ℝ) (step : Step cells) (incoming : Pair cells)
    (before after : Field cells) : Sources cells :=
  match step with
  | .evolution s residual =>
    let mesh := incoming.mesh.faces
    let mean := onInterior mesh fun i face =>
      let L := leftDensity face.geometry
      let R := rightDensity face.geometry
      let b := face.stencil incoming.rounded i
      let a := face.stencil incoming.exact i
      let p := face.stencil before i
      s * lam * shape face.geometry.position *
        (centeredSquare (L b) (L a) (L p) + centeredSquare (R b) (R a) (R p))
    let paired := onInterior mesh fun i face =>
      let L := leftDensity face.geometry
      let R := rightDensity face.geometry
      let b := face.stencil incoming.rounded i
      let a := face.stencil incoming.exact i
      s * lam * shape face.geometry.position * ((L b - L a) ^ 2 + (R b - R a) ^ 2)
    let defect := fun i => normalized h (update before (idealFluxes mesh lam before) s) after i -
      s * quantum * onInterior mesh (fun j _ => residual j) i / (2 * h)
    ⟨mean, paired, defect⟩
  | .remap target =>
    ⟨0, 0, normalized h (interpolate incoming.mesh target before) after⟩

/-- The convexity corrections use the same linear part as the paired comparison. -/
theorem advance_meanError (h lam quantum : ℝ) (h_ne : h ≠ 0) (step : Step cells)
    (incoming : Pair cells) (before after : Field cells) :
    let next := step.advance lam quantum incoming
    let f := sources h lam quantum step incoming before after
    meanError h next.rounded next.exact after =
      (step.stage lam incoming).matrix *ᵥ meanError h incoming.rounded incoming.exact before +
        (1 / (2 * h)) • f.mean - (1 / (8 * h)) • f.paired + f.defect := by
  cases step with
  | evolution s residual =>
    funext i
    simp only [Step.advance, Step.stage, evolution, Stage.matrix, sources,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, secantMatrix_action]
    cases found : incoming.mesh.faces i with
    | none =>
      simp [meanError, normalized, update, roundedFluxes, idealFluxes, onInterior, found]
      ring
    | some face =>
      simpa only [meanError, normalized, update, roundedFluxes, idealFluxes, onInterior, found,
        Option.elim_some, InteriorFace.stencil] using
        (face_mean_step face.geometry lam s quantum (residual i) h_ne
          (face.stencil incoming.rounded i) (face.stencil incoming.exact i) (face.stencil before i)
          (after i))
  | remap target =>
    have expand (b a p : Field cells) :
        meanError h b a p = h⁻¹ • ((1 / 2 : ℝ) • (b + a) - p) := by
      funext i
      simp only [meanError, normalized, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply]
      ring
    simp only [Step.advance, Step.stage, Stage.matrix, sources, smul_zero, add_zero, sub_zero,
      expand, ← remapMatrix_mulVec]
    simp only [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_add]
    funext i
    simp only [normalized, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring

/-- All terms are paired with the same post-stage row. The defect budget is
the sum of the unweighted maximum defect at each step. -/
structure Ledger where
  mean : ℝ
  paired : ℝ
  defect : ℝ
  defectBudget : ℝ

def ledger (h lam quantum : ℝ) (physical : PhysicalSamples cells) (terminal : Field cells) :
    List (Step cells) → Pair cells → ℝ → Ledger
  | [], _, _ => ⟨0, 0, 0, 0⟩
  | step :: later, incoming, time =>
    let next := step.advance lam quantum incoming
    let nextTime := time + duration (step.stage lam incoming)
    let f := sources h lam quantum step incoming (physical time incoming.mesh)
      (physical nextTime next.mesh)
    let back := adjoint (stages lam quantum later next) terminal
    let tail := ledger h lam quantum physical terminal later next nextTime
    ⟨back ⬝ᵥ f.mean + tail.mean, back ⬝ᵥ f.paired + tail.paired, back ⬝ᵥ f.defect + tail.defect,
      Finset.univ.sup' Finset.univ_nonempty (fun i => |f.defect i|) + tail.defectBudget⟩

theorem ledger_pairing (h lam quantum : ℝ) (h_ne : h ≠ 0) (physical : PhysicalSamples cells)
    (terminal : Field cells) (history : List (Step cells)) (initial : Pair cells) (time : ℝ) :
    let reached := run lam quantum history initial
    let trace := stages lam quantum history initial
    let L := ledger h lam quantum physical terminal history initial time
    terminal ⬝ᵥ meanError h reached.rounded reached.exact
        (physical (time + elapsed trace) reached.mesh) =
      adjoint trace terminal ⬝ᵥ meanError h initial.rounded initial.exact
        (physical time initial.mesh) + L.mean / (2 * h) - L.paired / (8 * h) + L.defect := by
  induction history generalizing initial time with
  | nil => simp [run, stages, elapsed, ledger, adjoint]
  | cons step later ih =>
    let next := step.advance lam quantum initial
    let start := time + duration (step.stage lam initial)
    let back := adjoint (stages lam quantum later next) terminal
    have one := congrArg (fun v => back ⬝ᵥ v)
      (advance_meanError h lam quantum h_ne step initial
        (physical time initial.mesh) (physical start next.mesh))
    simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      Matrix.dotProduct_mulVec] at one
    have nextTime : time + elapsed (stages lam quantum (step :: later) initial) =
        start + elapsed (stages lam quantum later next) := by
      simp only [elapsed, stages, List.map_cons, List.sum_cons, start, next, add_assoc]
    dsimp only
    rw [nextTime, run, ih next start]
    simp only [stages, adjoint, ledger]
    rw [one]
    ring

theorem abs_ledger_defect_le (h lam quantum : ℝ) (physical : PhysicalSamples cells)
    (terminal : Field cells) (history : List (Step cells)) (initial : Pair cells) (time : ℝ)
    (stochastic : ∀ st ∈ stages lam quantum history initial, RowStochastic st.matrix) :
    let L := ledger h lam quantum physical terminal history initial time
    |L.defect| ≤ rowL1 terminal * L.defectBudget := by
  induction history generalizing initial time with
  | nil => simp [ledger]
  | cons step later ih =>
    let next := step.advance lam quantum initial
    let start := time + duration (step.stage lam initial)
    let back := adjoint (stages lam quantum later next) terminal
    let f := sources h lam quantum step initial (physical time initial.mesh)
      (physical start next.mesh)
    let cap := Finset.univ.sup' Finset.univ_nonempty (fun i => |f.defect i|)
    have hcap (i : Node cells) : |f.defect i| ≤ cap :=
      Finset.le_sup' (fun j => |f.defect j|) (Finset.mem_univ i)
    have capNonneg : 0 ≤ cap := (abs_nonneg (f.defect 0)).trans (hcap 0)
    have tail : ∀ st ∈ stages lam quantum later next, RowStochastic st.matrix := by
      intro st hm
      exact stochastic st (List.mem_cons_of_mem _ hm)
    have hdot := (abs_dotProduct_le_rowL1_mul back f.defect cap hcap).trans
      (mul_le_mul_of_nonneg_right (rowL1_adjoint_le _ terminal tail) capNonneg)
    have hrest := ih next start tail
    let L := ledger h lam quantum physical terminal later next start
    change |back ⬝ᵥ f.defect + L.defect| ≤ rowL1 terminal * (cap + L.defectBudget)
    rw [mul_add]
    exact (abs_add_le ..).trans (add_le_add hdot hrest)

private theorem sources_paired_le (count : 8 ≤ cells) {h lam s : ℝ} (h_pos : 0 < h)
    (spacing : h = 1 / (cells : ℝ)) (lam_nonneg : 0 ≤ lam) (s_nonneg : 0 ≤ s)
    (quantum : ℝ) (incoming : Pair cells) (before after residual : Field cells) (i : Node cells) :
    (sources h lam quantum (.evolution s residual) incoming before after).paired i ≤
      (3 * lam / 16 * s) * (onInterior incoming.mesh.faces (fun j face =>
        faceDensitySquare h face incoming.rounded incoming.exact j) i) := by
  cases found : incoming.mesh.faces i with
  | none => simp [sources, onInterior, found]
  | some face =>
    let g := face.geometry
    let b := face.stencil incoming.rounded i
    let a := face.stencil incoming.exact i
    let L := (leftDensity g b - leftDensity g a) ^ 2
    let R := (rightDensity g b - rightDensity g a) ^ 2
    have Lnonneg : 0 ≤ L := sq_nonneg _
    have Rnonneg : 0 ≤ R := sq_nonneg _
    obtain ⟨left, right, _⟩ := registered_face_widths count incoming.mesh found
    rw [← spacing] at left right
    have left' : (2 / 3 : ℝ) ≤ g.leftWidth / h :=
      (le_div_iff₀ h_pos).mpr (by linarith only [left])
    have right' : (2 / 3 : ℝ) ≤ g.rightWidth / h :=
      (le_div_iff₀ h_pos).mpr (by linarith only [right])
    simp only [sources, onInterior, found, Option.elim_some, faceDensitySquare]
    change s * lam * shape g.position * (L + R) ≤
      (3 * lam / 16 * s) * (g.leftWidth / h * L + g.rightWidth / h * R)
    calc
      _ ≤ (s * lam * (1 / 8)) * (L + R) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (shape_le g.position) (mul_nonneg s_nonneg lam_nonneg))
          (add_nonneg Lnonneg Rnonneg)
      _ = (3 * lam / 16 * s) * ((2 / 3) * L + (2 / 3) * R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right left' Lnonneg) (mul_le_mul_of_nonneg_right right' Rnonneg))
        (by positivity)

private theorem ledger_paired_le (count : 8 ≤ cells) {h lam : ℝ} (h_pos : 0 < h)
    (spacing : h = 1 / (cells : ℝ)) (lam_nonneg : 0 ≤ lam) (lam_le : lam ≤ 1 / 20)
    (quantum : ℝ) (physical : PhysicalSamples cells) (terminal : Field cells)
    (positive : ∀ i, 0 ≤ terminal i) (history : List (Step cells)) (initial : Pair cells) (time : ℝ)
    (admitted : PrefixAdmitted h lam quantum history initial) :
    (ledger h lam quantum physical terminal history initial time).paired ≤
      (3 * lam / 16) * sumDensitySquares h lam quantum terminal history initial := by
  induction history generalizing initial time with
  | nil => simp [ledger, sumDensitySquares]
  | cons step later ih =>
    let next := step.advance lam quantum initial
    let start := time + duration (step.stage lam initial)
    let back := adjoint (stages lam quantum later next) terminal
    let f := sources h lam quantum step initial (physical time initial.mesh)
      (physical start next.mesh)
    have tail := ih next start admitted.2
    have back_nonneg : ∀ i, 0 ≤ back i := adjoint_nonneg _
      (fun st hm => (stages_admitted count spacing lam_nonneg lam_le later next admitted.2 st hm).1) positive
    cases step with
    | remap target =>
      dsimp only [ledger, sumDensitySquares, sources]
      rw [dotProduct_zero, zero_add, zero_add]
      exact tail
    | evolution s residual =>
      have s_nonneg : 0 ≤ s := admitted.1.1
      let d := onInterior initial.mesh.faces (fun j face =>
        faceDensitySquare h face initial.rounded initial.exact j)
      have contribution : back ⬝ᵥ f.paired ≤ back ⬝ᵥ ((3 * lam / 16 * s) • d) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (sources_paired_le count h_pos spacing lam_nonneg s_nonneg quantum initial
            (physical time initial.mesh) (physical start next.mesh) residual i) (back_nonneg i)
      rw [dotProduct_smul, smul_eq_mul, mul_assoc] at contribution
      change back ⬝ᵥ f.paired + (ledger h lam quantum physical terminal later next start).paired ≤
        (3 * lam / 16) * (s * (back ⬝ᵥ d) + sumDensitySquares h lam quantum terminal later next)
      rw [mul_add]
      exact add_le_add contribution tail

/-- With the common initial primitive and the two physical consistency budgets,
the mean-density square is bounded in the original paired adjoint measure. -/
theorem transported_mean_square_budget (count : 8 ≤ cells) {h lam quantum : ℝ}
    (h_pos : 0 < h) (spacing : h = 1 / (cells : ℝ)) (quantum_nonneg : 0 ≤ quantum)
    (lam_nonneg : 0 ≤ lam) (lam_le : lam ≤ 1 / 20)
    (physical : PhysicalSamples cells) (terminal : Field cells) (positive : ∀ i, 0 ≤ terminal i)
    (history : List (Step cells)) (initial : Pair cells) (time A : ℝ)
    (common : initial.rounded = initial.exact) (referenceInitial : initial.exact = physical time initial.mesh)
    (admitted : PrefixAdmitted h lam quantum history initial)
    (defects : (ledger h lam quantum physical terminal history initial time).defectBudget ≤ A)
    (bounded : let reached := run lam quantum history initial
      let finish := time + elapsed (stages lam quantum history initial)
      ∀ i, |meanError h reached.rounded reached.exact (physical finish reached.mesh) i| ≤ A) :
    let L := ledger h lam quantum physical terminal history initial time
    let T := elapsed (stages lam quantum history initial)
    let m := ∑ i, terminal i
    L.mean ≤ h * (4 * m * A + 3 * m * (quantum / h) ^ 2 * T ^ 2 / (256 * (9919 / 80000))) := by
  dsimp only
  let trace := stages lam quantum history initial
  let reached := run lam quantum history initial
  let E := meanError h reached.rounded reached.exact (physical (time + elapsed trace) reached.mesh)
  let L := ledger h lam quantum physical terminal history initial time
  let m := ∑ i, terminal i
  let κ := (9919 / 80000 : ℝ)
  have κ_pos : 0 < κ := by norm_num [κ]
  have hm : 0 ≤ m := Finset.sum_nonneg fun i _ => positive i
  have mass : rowL1 terminal = m := by simp only [m, rowL1, abs_of_nonneg (positive _)]
  have terminalBound : |terminal ⬝ᵥ E| ≤ m * A := by
    rw [← mass]
    exact abs_dotProduct_le_rowL1_mul terminal E A bounded
  have defectBound : |L.defect| ≤ m * A := by
    have bound := abs_ledger_defect_le h lam quantum physical terminal history initial time
      (fun st hm => (stages_admitted count spacing lam_nonneg lam_le history initial admitted st hm).1)
    rw [← mass]
    exact bound.trans (mul_le_mul_of_nonneg_left defects (mass.symm ▸ hm))
  have pairBound := ledger_paired_le count h_pos spacing lam_nonneg lam_le quantum physical
    terminal positive history initial time admitted
  have raw := paired_density_square_budget count h_pos spacing quantum_nonneg lam_nonneg lam_le
    history initial common terminal positive admitted
  have square_nonneg : 0 ≤ terminal ⬝ᵥ square (normalized h reached.rounded reached.exact) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (positive i) (sq_nonneg _)
  have pairScaled : L.paired ≤ h * (3 * m * (quantum / h) ^ 2 * (elapsed trace) ^ 2 / (64 * κ)) := by
    let D := sumDensitySquares h lam quantum terminal history initial
    have density : κ * lam / h * D ≤ m * (quantum / h) ^ 2 * (elapsed trace) ^ 2 / 4 :=
      (le_add_of_nonneg_right square_nonneg).trans raw
    calc
      _ ≤ (3 * lam / 16) * D := pairBound
      _ = (3 * h / (16 * κ)) * (κ * lam / h * D) := by field_simp
      _ ≤ (3 * h / (16 * κ)) * (m * (quantum / h) ^ 2 * (elapsed trace) ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left density (by positivity)
      _ = _ := by ring
  have zero : meanError h initial.rounded initial.exact (physical time initial.mesh) = 0 := by
    rw [common, referenceInitial]
    funext i
    simp [meanError, normalized, add_self_div_two]
  have exactSum := ledger_pairing h lam quantum h_pos.ne' physical terminal history initial time
  dsimp only at exactSum
  rw [zero, dotProduct_zero, zero_add] at exactSum
  have scaled :
      L.mean = (2 * h) * (terminal ⬝ᵥ E - L.defect) + L.paired / 4 := by
    change terminal ⬝ᵥ E = L.mean / (2 * h) - L.paired / (8 * h) + L.defect at exactSum
    field_simp at exactSum
    linarith only [exactSum]
  have signed : terminal ⬝ᵥ E - L.defect ≤ 2 * (m * A) := by
    linarith only [(abs_le.mp terminalBound).2, (abs_le.mp defectBound).1]
  change L.mean ≤ h * (4 * m * A + 3 * m * (quantum / h) ^ 2 * (elapsed trace) ^ 2 / (256 * κ))
  rw [scaled]
  calc
    _ ≤ 2 * h * (2 * (m * A)) +
        h * (3 * m * (quantum / h) ^ 2 * (elapsed trace) ^ 2 / (64 * κ)) / 4 :=
      add_le_add (mul_le_mul_of_nonneg_left signed (by positivity))
        (div_le_div_of_nonneg_right pairScaled (by norm_num))
    _ = _ := by ring

end

end Navier.MeanDensityTransport.MeanDensity
