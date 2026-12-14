import Navier.HangingFaceFlux.RepairContract.PhysicalRT0
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Representation
import Navier.HangingFaceFlux.RepairContract.OldOptimum.RingBound

/-! The exact RT₀ example with a zero anchor and a horizontal unit target on the lower-left
child. The intact cell contributes zero. The four children use the physical RT₀ basis
and mass on the unit square obtained by translating the right half of the patch. -/

open MeasureTheory InnerProductSpace
open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Control

open PhysicalRT0 (Coeff discreteSpace fluxBasis fluxField fluxPiece fluxPiece_smooth flux_mass
  synthesis_fluxBasis)
open TargetGap (Child Field)
open FiniteComparison (affineMinimizer inner_synthesis minimumError synthesis)
open FiniteComparison.SplitRT0 (G Homogeneous cellDivergence coefficientIndex homogeneous_iff
  horizontalComponent massDiagonal mem_homogeneousSpace_iff realMatrix verticalComponent z zReal)

noncomputable section

/-- In centered RT₀ coordinates on the unit coarse cell, the three prescribed zero traces
and zero divergence force the correction to vanish. -/
theorem coarse_zero {a b c d : ℝ} (west : a - b = 0) (south : c - d = 0) (north : c + d = 0)
    (divergence : 2 * (b + d) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The localized target coefficients represent `(1, 0)` on the lower-left child. -/
def targetCoeff : Coeff := Pi.single 0 1

def target : Field := fluxField targetCoeff

/-- The coefficients of the rotated tensor tent with amplitude `t`. -/
def tentCoeff (t : ℝ) : Coeff := (-t) • zReal

def tentFlux (t : ℝ) : Field := fluxField (tentCoeff t)

theorem tentCoeff_homogeneous (t : ℝ) : Homogeneous (tentCoeff t) :=
  (homogeneous_iff _).mpr ⟨-t, rfl⟩

theorem tentFlux_feasible (t : ℝ) : tentFlux t ∈ discreteSpace :=
  (mem_homogeneousSpace_iff fluxBasis _).mpr
    ⟨tentCoeff t, tentCoeff_homogeneous t, (synthesis_fluxBasis _).symm⟩

private theorem fluxField_sub (u v : Coeff) : fluxField (u - v) = fluxField u - fluxField v := by
  simp only [← synthesis_fluxBasis]
  exact (Fintype.linearCombination ℝ fluxBasis).map_sub u v

private theorem flux_energy (u : Coeff) :
    ‖fluxField u‖ ^ 2 = ∑ j, (massDiagonal j : ℝ) * (u j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← synthesis_fluxBasis,
    inner_synthesis fluxBasis fluxBasis _ _ (realMatrix G) flux_mass]
  have hm : realMatrix G = Matrix.diagonal (fun j => (massDiagonal j : ℝ)) := by
    ext i j
    by_cases h : i = j <;> simp [h, realMatrix, G, Matrix.diagonal]
  simp only [hm, dotProduct, Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro j _
  ring

private def keepLowerLeft (u : Coeff) : Coeff := fun j => if j.val < 4 then u j else 0

private theorem keepLowerLeft_fluxPiece (u : Coeff) (c : Child) (p : ℂ) :
    fluxPiece (keepLowerLeft u) c p = if c = (0, 0) then fluxPiece u c p else 0 := by
  obtain ⟨i, j⟩ := c
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [fluxPiece, keepLowerLeft, coefficientIndex, horizontalComponent, verticalComponent]

private theorem keepLowerLeft_fluxField (u : Coeff) (c : Child) :
    fluxField (keepLowerLeft u) c = if c = (0, 0) then fluxField u c else 0 := by
  have hl : ((fluxField (keepLowerLeft u) c) : ℂ → ℂ)
      =ᵐ[volume.restrict (TargetGap.box c).cell] fluxPiece (keepLowerLeft u) c :=
    TargetGap.field_ae _ (fun d => (fluxPiece_smooth _ d).continuous) c
  have hr : ((fluxField u c) : ℂ → ℂ)
      =ᵐ[volume.restrict (TargetGap.box c).cell] fluxPiece u c :=
    TargetGap.field_ae _ (fun d => (fluxPiece_smooth _ d).continuous) c
  by_cases hc : c = (0, 0)
  · rw [if_pos hc]
    apply Lp.ext
    filter_upwards [hl, hr] with p hp hq
    rw [hp, hq, keepLowerLeft_fluxPiece, if_pos hc]
  · rw [if_neg hc]
    apply Lp.ext
    filter_upwards [hl, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume.restrict (TargetGap.box c).cell)]
      with p hp hq
    rw [hp, hq, keepLowerLeft_fluxPiece, if_neg hc, Pi.zero_apply]

private theorem lowerLeft_energy (u : Coeff) :
    ‖fluxField u ((0, 0) : Child)‖ ^ 2 =
      (u 0) ^ 2 / 4 + (u 1) ^ 2 / 12 + (u 2) ^ 2 / 4 + (u 3) ^ 2 / 12 := by
  have hmask : ‖fluxField (keepLowerLeft u)‖ ^ 2 = ‖fluxField u ((0, 0) : Child)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single (0, 0)]
    · simp [keepLowerLeft_fluxField]
    · intro c _ hc
      simp [keepLowerLeft_fluxField, hc]
    · simp
  rw [← hmask, flux_energy]
  norm_num [Fin.sum_univ_succ, keepLowerLeft, massDiagonal]
  rw [show (Fin.succ (2 : Fin 15) : Fin 16) = 3 from rfl]
  ring

/-- The global physical mismatch for every admissible tent amplitude. -/
theorem global_mismatch_sq (t : ℝ) :
    ‖target - tentFlux t‖ ^ 2 = (8 / 3) * (t - 3 / 32) ^ 2 + 29 / 128 := by
  rw [target, tentFlux, ← fluxField_sub, flux_energy]
  norm_num [Fin.sum_univ_succ, massDiagonal, targetCoeff, tentCoeff, zReal, z,
    Pi.sub_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The lower-left physical mismatch for the one free scalar parameter. -/
theorem lowerLeft_mismatch_sq (t : ℝ) :
    ‖(target - tentFlux t) ((0, 0) : Child)‖ ^ 2 = (2 / 3) * (t - 3 / 8) ^ 2 + 5 / 32 := by
  rw [target, tentFlux, ← fluxField_sub, lowerLeft_energy]
  have h₂ : (2 : Fin 16) ≠ 0 := by decide
  have h₃ : (3 : Fin 16) ≠ 0 := by decide
  have hz₂ : zReal 2 = 1 := Rat.cast_one
  have hz₃ : zReal 3 = 1 := Rat.cast_one
  simp only [Pi.sub_apply, tentCoeff, Pi.smul_apply, smul_eq_mul, hz₂, hz₃]
  norm_num [targetCoeff, Pi.single_apply, zReal, z, h₂, h₃]
  ring

/-- The stage-two minimizer among all lower-left choices with homogeneous divergence and
the inherited west and south traces. The coefficients of the other cells are unrestricted. -/
theorem lowerLeft_minimizes (u : Coeff) (divergence : cellDivergence u 0 0 = 0)
    (west : horizontalComponent u 0 0 (-1) = 0) (south : verticalComponent u 0 0 (-1) = 0) :
    ‖(target - tentFlux (3 / 8)) ((0, 0) : Child)‖ ^ 2 ≤
      ‖(target - fluxField u) ((0, 0) : Child)‖ ^ 2 := by
  have params : u 1 = u 0 ∧ u 2 = -u 0 ∧ u 3 = -u 0 := by
    change 4 * (u 1 + u 3) = 0 at divergence
    change u 0 + (-1) * u 1 = 0 at west
    change u 2 + (-1) * u 3 = 0 at south
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  rw [lowerLeft_mismatch_sq]
  have h :
      ‖(target - fluxField u) ((0, 0) : Child)‖ ^ 2 =
        (2 / 3) * (u 0 - 3 / 8) ^ 2 + 5 / 32 := by
    rw [target, ← fluxField_sub, lowerLeft_energy]
    have h₂ : (2 : Fin 16) ≠ 0 := by decide
    have h₃ : (3 : Fin 16) ≠ 0 := by decide
    norm_num [targetCoeff, Pi.sub_apply, Pi.single_apply, h₂, h₃,
      params.1, params.2.1, params.2.2]
    ring
  rw [h]
  nlinarith only [sq_nonneg (u 0 - 3 / 8)]

/-- The lower-left optimum fixes the unique feasible completion over all four children. -/
theorem completion_of_lowerLeft_minimum {u : Coeff} (hu : Homogeneous u)
    (hmin : ‖(target - fluxField u) ((0, 0) : Child)‖ ^ 2 ≤
      ‖(target - tentFlux (3 / 8)) ((0, 0) : Child)‖ ^ 2) :
    u = tentCoeff (3 / 8) := by
  obtain ⟨t, ht⟩ := (homogeneous_iff u).mp hu
  have he : u = tentCoeff (-t) := by simpa [tentCoeff] using ht
  rw [he] at hmin ⊢
  change ‖(target - tentFlux (-t)) ((0, 0) : Child)‖ ^ 2 ≤
    ‖(target - tentFlux (3 / 8)) ((0, 0) : Child)‖ ^ 2 at hmin
  rw [lowerLeft_mismatch_sq, lowerLeft_mismatch_sq] at hmin
  have hz : (-t - 3 / 8) ^ 2 = 0 := by nlinarith only [hmin, sq_nonneg (-t - 3 / 8)]
  rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hz)]

/-- The exact native optimum and the sequential residual in the physical norm. -/
theorem exact_errors :
    minimumError discreteSpace 0 target ^ 2 = 29 / 128 ∧
      ‖target - tentFlux (3 / 8)‖ ^ 2 = 7 / 16 := by
  have hfeas := FiniteComparison.affineMinimizer_feasible discreteSpace 0 target
  rw [sub_zero] at hfeas
  obtain ⟨u, hu, hfield⟩ := (mem_homogeneousSpace_iff fluxBasis _).mp hfeas
  obtain ⟨t, ht⟩ := (homogeneous_iff u).mp hu
  have he : u = tentCoeff (-t) := by simpa [tentCoeff] using ht
  have hmin : 29 / 128 ≤ minimumError discreteSpace 0 target ^ 2 := by
    rw [minimumError, hfield, synthesis_fluxBasis, he, ← tentFlux, global_mismatch_sq]
    nlinarith only [sq_nonneg (-t - 3 / 32)]
  have hopt := FiniteComparison.minimumError_le discreteSpace
    (q := target) (a := 0) (t := tentFlux (3 / 32)) (by simpa using tentFlux_feasible (3 / 32))
  have hup : minimumError discreteSpace 0 target ^ 2 ≤ ‖target - tentFlux (3 / 32)‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hopt
  rw [global_mismatch_sq] at hup
  constructor
  · exact le_antisymm (by linarith only [hup]) hmin
  · rw [global_mismatch_sq]
    norm_num

/-- The sequential field is feasible and has exact squared excess `27/128`. -/
theorem feasible_sequential_gap :
    tentFlux (3 / 8) ∈ discreteSpace ∧
      ‖target - tentFlux (3 / 8)‖ ^ 2 - minimumError discreteSpace 0 target ^ 2 = 27 / 128 := by
  refine ⟨tentFlux_feasible _, ?_⟩
  rw [exact_errors.1, exact_errors.2]
  norm_num

open RT0Schedule (PatchData Target Solution PhysicalAdmits cellCost facesOf run run_admits
  run_physical_admits)
open OldOptimum (Faces)

/-- The objective used by the driver integrates the actual physical lower-left residual. -/
theorem lowerLeft_cost_physical (q u : Coeff) :
    cellCost (facesOf q 0 0) (facesOf u 0 0) =
      ‖(fluxField q - fluxField u) ((0, 0) : Child)‖ ^ 2 := by
  rw [← fluxField_sub, lowerLeft_energy]
  simp only [cellCost, facesOf, horizontalComponent, verticalComponent, Pi.sub_apply,
    show coefficientIndex 0 0 0 = 0 from rfl, show coefficientIndex 0 0 1 = 1 from rfl,
    show coefficientIndex 0 0 2 = 2 from rfl, show coefficientIndex 0 0 3 = 3 from rfl]
  ring

/-- For every represented target, the driver's second solve minimizes the physical
cell mismatch subject to the lower-left source and its two prescribed traces. -/
theorem driver_lowerLeft_minimizes (d : PatchData) (ha : d.Admissible) (q : Target) (u : Coeff)
    (hsource : cellDivergence u 0 0 = d.fineSource (0, 0))
    (hwest : horizontalComponent u 0 0 (-1) = (run d ha q).coarse.east)
    (hsouth : verticalComponent u 0 0 (-1) = d.fineSouth 0) :
    ‖(fluxField q.fine - fluxField (run d ha q).coeff) ((0, 0) : Child)‖ ^ 2 ≤
      ‖(fluxField q.fine - fluxField u) ((0, 0) : Child)‖ ^ 2 := by
  rw [← lowerLeft_cost_physical, ← lowerLeft_cost_physical, Solution.facesOf_coeff]
  have hb : (facesOf u 0 0).net = d.fineSource (0, 0) / 2 := by
    dsimp [facesOf, Faces.net, horizontalComponent, verticalComponent, cellDivergence] at *
    linarith only [hsource]
  have h := RT0Schedule.lowerLeft_cost (facesOf q.fine 0 0) (facesOf u 0 0)
    (d.fineSource (0, 0)) (run d ha q).coarse.east (d.fineSouth 0) hb hwest hsouth
  change _ = cellCost (facesOf q.fine 0 0) ((run d ha q).child 0 0) + _ at h
  rw [h]
  exact le_add_of_nonneg_right (by positivity)

def zeroData : PatchData := ⟨0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩

def localized : Target := ⟨⟨0, 0, 0, 0⟩, targetCoeff⟩

private theorem zeroData_homogeneous_iff (u : Coeff) :
    PhysicalRT0.Admits zeroData.childData u ↔ Homogeneous u := by
  constructor
  · intro h
    refine ⟨h.source, h.internalX, h.internalY, ?_, h.east, h.south, h.north⟩
    intro j
    simpa [zeroData, PatchData.childData, PatchData.coarse] using h.west j
  · intro h
    refine ⟨h.divergence, h.internalX, h.internalY, ?_, h.east, h.south, h.north⟩
    intro j
    simpa [zeroData, PatchData.childData, PatchData.coarse] using h.west j

theorem zeroData_admissible : zeroData.Admissible :=
  ⟨tentCoeff 0, (zeroData_homogeneous_iff _).mpr (tentCoeff_homogeneous 0)⟩

/-- The sequential driver's localized output is the tent chosen at stage two. -/
theorem localized_run_coeff :
    (run zeroData zeroData_admissible localized).coeff = tentCoeff (3 / 8) := by
  apply completion_of_lowerLeft_minimum
    ((zeroData_homogeneous_iff _).mp (run_admits zeroData_admissible localized))
  have h := tentCoeff_homogeneous (3 / 8)
  apply driver_lowerLeft_minimizes zeroData zeroData_admissible localized (tentCoeff (3 / 8)) (h.divergence 0 0)
  · simpa [run, zeroData, PatchData.coarse] using h.west 0
  · exact h.south 0

theorem localized_run_coarse (z : ℂ) : (run zeroData zeroData_admissible localized).coarseAt z = 0 := by
  apply Complex.ext <;> simp [Solution.coarseAt, run, zeroData, PatchData.coarse, Faces.onSquare,
    Faces.parent, PhysicalRT0.ParentRT0.eval]

/-- The four-child reference calculation for the exact localized control. -/
theorem localized_run_reference_errors :
    PhysicalAdmits zeroData (run zeroData zeroData_admissible localized) ∧
      ‖target - fluxField (run zeroData zeroData_admissible localized).coeff‖ ^ 2 = 7 / 16 ∧
      minimumError discreteSpace 0 target ^ 2 = 29 / 128 := by
  rw [localized_run_coeff]
  exact ⟨run_physical_admits zeroData_admissible localized, exact_errors.2, exact_errors.1⟩

open RT0Representation (anchorField faceField faceField_ae localStreams mem_native_iff runField
  runField_eq_anchorField targetField)

private theorem face_difference_mass (i : Cell) (p r : Faces) :
    ‖faceField i p - faceField i r‖^2 =
      (Reflection.square i).side^2 * (p.difference r).meanSq := by
  rw [← Faces.difference_integral, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [faceField_ae i p, faceField_ae i r,
    Lp.coeFn_sub (faceField i p) (faceField i r)] with z hp hr hs
  rw [hs, Pi.sub_apply, hp, hr, real_inner_self_eq_norm_sq]

/-- The four translated half-squares have the reference areas and face data.
The intact square has identical target and anchor polynomials. -/
theorem localized_physical_norm_sq (u : Coeff) :
    ‖targetField localized - anchorField zeroData u‖^2 = ‖target - fluxField u‖^2 := by
  have five (g : Cell → ℝ) : ∑ i, g i = g 0 + (g 1 + (g 2 + (g 3 + g 4))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    rfl
  have hc : localized.coarse = zeroData.coarse := by
    ext <;> norm_num [localized, zeroData, PatchData.coarse]
  have hz : (localized.coarse.difference zeroData.coarse).meanSq = 0 := by
    rw [hc]
    simp [Faces.difference, Faces.meanSq]
  let m (c : Child) : ℝ :=
    ((OldOptimum.childFaces targetCoeff c).difference (OldOptimum.childFaces u c)).meanSq
  rw [target, PiLp.norm_sq_eq_of_L2, OldOptimum.patch_difference_mass, five, Fintype.sum_prod_type]
  simp only [PiLp.sub_apply, targetField, anchorField, face_difference_mass,
    Fin.sum_univ_two]
  change 1^2*(localized.coarse.difference zeroData.coarse).meanSq +
      ((1/2)^2*m (0,0) + ((1/2)^2*m (1,0) + ((1/2)^2*m (1,1) + (1/2)^2*m (0,1)))) =
    (1/4*m (0,0) + 1/4*m (0,1)) + (1/4*m (1,0) + 1/4*m (1,1))
  rw [hz]
  ring

theorem localized_physical_minimum_sq :
    minimumError (PhysicalComparison.native localStreams) (anchorField zeroData (0 : Coeff))
      (targetField localized) ^ 2 = minimumError discreteSpace 0 target ^ 2 := by
  let N := PhysicalComparison.native localStreams
  let a := anchorField zeroData (0 : Coeff)
  let q := targetField localized
  have ha : PhysicalRT0.Admits zeroData.childData (0 : Coeff) :=
    (zeroData_homogeneous_iff _).mpr (by simpa [tentCoeff] using tentCoeff_homogeneous 0)
  have hN := FiniteComparison.affineMinimizer_feasible N a q
  obtain ⟨u, hu, hu_eq⟩ := (mem_native_iff ha _).mp hN
  have hu_ref : fluxField u - (0 : Field) ∈ discreteSpace := by
    rw [sub_zero]
    exact (mem_homogeneousSpace_iff fluxBasis _).mpr
      ⟨u, (zeroData_homogeneous_iff _).mp hu, (synthesis_fluxBasis _).symm⟩
  have hlow : minimumError discreteSpace 0 target ^ 2 ≤ minimumError N a q ^ 2 := by
    change _ ≤ ‖q - affineMinimizer N a q‖ ^ 2
    rw [hu_eq]
    change _ ≤ ‖targetField localized - anchorField zeroData u‖ ^ 2
    rw [localized_physical_norm_sq]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (FiniteComparison.minimumError_le discreteSpace (q := target) hu_ref)
  have hR := FiniteComparison.affineMinimizer_feasible discreteSpace 0 target
  rw [sub_zero] at hR
  obtain ⟨v, hv, hv_eq⟩ := (mem_homogeneousSpace_iff fluxBasis _).mp hR
  have hv_phys : anchorField zeroData v - a ∈ N :=
    (mem_native_iff ha _).mpr ⟨v, (zeroData_homogeneous_iff _).mpr hv, rfl⟩
  have hup : minimumError N a q ^ 2 ≤ minimumError discreteSpace 0 target ^ 2 := by
    change _ ≤ ‖target - affineMinimizer discreteSpace 0 target‖ ^ 2
    rw [hv_eq, synthesis_fluxBasis, ← localized_physical_norm_sq]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (FiniteComparison.minimumError_le N (q := q) hv_phys)
  exact le_antisymm hup hlow

/-- The checked driver has squared physical error 7/16 on the five-cell patch.
The minimum over the affine physical native space is 29/128 in squared norm. -/
theorem localized_run_errors :
    PhysicalAdmits zeroData (run zeroData zeroData_admissible localized) ∧
      ‖targetField localized - runField zeroData zeroData_admissible localized‖^2 = 7/16 ∧
      minimumError (PhysicalComparison.native localStreams) (anchorField zeroData (0 : Coeff))
        (targetField localized) ^ 2 = 29/128 := by
  refine ⟨run_physical_admits zeroData_admissible localized, ?_, ?_⟩
  · rw [runField_eq_anchorField, localized_physical_norm_sq, localized_run_coeff]
    exact exact_errors.2
  · rw [localized_physical_minimum_sq, exact_errors.1]

end

end Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Control
