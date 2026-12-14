import Max.Whitney.WhitneyWriteHaloControlsGeometry
import Max.Whitney.WhitneyWriteHaloControlsMatrix
import Max.Remeshing.RemeshingLocalRowObstruction

/-!
# A globally infeasible connected bisection

This pair is the split right triangle and the unchanged quarter-turned
neighbor. Its unchanged edge 04 has the isolated row obstruction in
`RemeshingLocalRowObstruction`. The native circulation rows already force
energy increase with all write rows available.
-/

namespace Max.WhitneyWriteHaloControlsNegative

open Matrix
open RemeshingWhitneyControls (Mat pullback realMat realVec realMat_mul realMat_mulVec squaredEnergy)
open RemeshingWhitneyNoDwellGeometry (PointQ)
open WhitneyWriteHaloControlsGeometry WhitneyWriteHaloControlsMatrix

set_option autoImplicit false

def vertices : Fin 5 → PointQ := ![(0, 0), (1, 0), (0, 1), (1 / 2, 1 / 2), (0, -1)]

def coarse : Mesh 5 5 2 :=
  ⟨vertices, ![(0, 1), (0, 2), (1, 2), (0, 4), (1, 4)], ![![0, 1, 2], ![0, 4, 1]],
    fun _ => 18 • (1 : Tensor)⟩

def fine : Mesh 5 7 3 :=
  ⟨vertices, ![(0, 1), (0, 2), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4)],
    ![![0, 1, 3], ![0, 3, 2], ![0, 4, 1]], fun _ => 18 • (1 : Tensor)⟩

def parents : Fin 3 → Fin 2 := ![0, 0, 1]

def coarseMass : Mat 5 5 := electricMass coarse
def fineMass : Mat 7 7 := electricMass fine
def coarseCurl : Mat 2 5 := curl coarse
def fineCurl : Mat 3 7 := curl fine
def coarseMagnetic : Mat 2 2 := magneticMass coarse (1 / 2)
def fineMagnetic : Mat 3 3 := magneticMass fine (1 / 2)
def injectFlux : Mat 3 2 := magneticInjection coarse fine parents
def sumFlux : Mat 2 3 := fluxSum coarse fine parents
def inject : Mat 7 5 := electricInjection coarse fine ![0, 0, 0, 0, 0, 1, 1]

def detail : Mat 7 2 := !![0, 0; 0, 0; 1, 0; 0, 1; 0, 1; 0, 0; 0, 0]

def projected : Mat 5 2 := !![1/3, 1/6; 5/6, 5/12; 0, 0; -1/6, -1/12; 0, 0]

theorem midpoint_and_areas :
    vertices 3 = (1 / 2 : ℚ) • (vertices 1 + vertices 2) ∧
      (∀ i, triangleDet (facePoints coarse i) = 1) ∧
      (∀ i, triangleDet (facePoints fine i) = if i < 2 then 1 / 2 else 1) ∧
      fine.face 2 = coarse.face 1 := by decide +kernel

theorem coarse_mass_entries :
    coarseMass = !![12, 3, 0, 3, 0; 3, 6, 0, 0, 0; 0, 0, 3, 0, 0;
      3, 0, 0, 6, 0; 0, 0, 0, 0, 3] := by decide +kernel

theorem fine_mass_entries :
    fineMass = !![9, 0, 0, 0, 0, 3, 0; 0, 3, 0, 0, 0, 0, 0; 0, 0, 12, 3, 3, 0, 0;
      0, 0, 3, 6, 0, 0, 0; 0, 0, 3, 0, 6, 0, 0; 3, 0, 0, 0, 0, 6, 0; 0, 0, 0, 0, 0, 0, 3] :=
  by decide +kernel

private theorem inject_entries :
    inject = !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 1/2, 1/2, 0, 0, 0;
      0, 0, 1/2, 0, 0; 0, 0, -1/2, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1] :=
  by decide +kernel

theorem inject_gram : pullback inject fineMass = coarseMass := by
  rw [inject_entries, coarse_mass_entries, fine_mass_entries]
  decide +kernel

theorem magnetic_assembly :
    coarseMagnetic = 1 ∧ fineMagnetic = diagonal ![2, 2, 1] ∧
      injectFluxᵀ * fineMagnetic * injectFlux = coarseMagnetic ∧
      coarseMagnetic * sumFlux = injectFluxᵀ * fineMagnetic := by decide +kernel

theorem projected_residual : coarseMass * projected = injectᵀ * fineMass * detail := by
  rw [inject_entries, coarse_mass_entries, fine_mass_entries]
  decide +kernel

theorem projected_curl : coarseCurl * projected = !![-1/2, -1/4; -1/2, -1/4] :=
  by decide +kernel

private theorem coarse_positive : (realMat coarseMass).PosDef := by
  apply realPosDef_of_unit_upper_factor
    (U := !![1, 1/4, 0, 1/4, 0; 0, 1, 0, -1/7, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1])
    (d := ![12, 21/4, 3, 36/7, 3])
  · rw [coarse_mass_entries]
    decide +kernel
  all_goals decide +kernel

private theorem fine_positive : (realMat fineMass).PosDef := by
  apply realPosDef_of_unit_upper_factor
    (U := !![1, 0, 0, 0, 0, 1/3, 0; 0, 1, 0, 0, 0, 0, 0; 0, 0, 1, 1/4, 1/4, 0, 0;
      0, 0, 0, 1, -1/7, 0, 0; 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 1])
    (d := ![9, 3, 12, 21/4, 36/7, 5, 3])
  · rw [fine_mass_entries]
    decide +kernel
  all_goals decide +kernel

/-- The two physically observed coarse circulation Riesz columns. -/
def coarseRiesz : Mat 5 2 := !![1/6, -1/6; -1/4, 1/12; 1/3, 0; -1/12, 1/4; 0, -1/3]

/-- The two fine Riesz columns of the sums of child circulations. -/
def fineRiesz : Mat 7 2 :=
  !![2/15, -1/5; -1/3, 0; 0, 0; 1/6, 0; -1/6, 0; -1/15, 4/15; 0, -1/3]

theorem circulation_riesz_residuals :
    coarseMass * coarseRiesz = coarseCurlᵀ ∧
      fineMass * fineRiesz = (sumFlux * fineCurl)ᵀ := by
  rw [coarse_mass_entries, fine_mass_entries]
  decide +kernel

theorem circulation_gram_gap :
    (sumFlux * fineCurl) * fineRiesz - coarseCurl * coarseRiesz =
      !![1/20, 1/20; 1/20, 1/20] := by decide +kernel

private theorem nested_circulation : (sumFlux * fineCurl) * inject = coarseCurl := by
  rw [inject_entries]
  decide +kernel

private def orthogonalDetail : Fin 7 → ℚ := (detail - inject * projected) *ᵥ ![1, 0]

private theorem detail_orthogonal : (injectᵀ * fineMass) *ᵥ orthogonalDetail = 0 := by
  unfold orthogonalDetail
  rw [inject_entries, fine_mass_entries]
  decide +kernel

private theorem detail_circulation : ((sumFlux * fineCurl) *ᵥ orthogonalDetail) 0 = 1 / 2 := by
  unfold orthogonalDetail
  rw [inject_entries]
  decide +kernel

/-- The assembled energy is the energy of the established 36/35 row control. -/
theorem energies_agree (x : Fin 5 → ℝ) (y : Fin 7 → ℝ) :
    squaredEnergy (realMat coarseMass) x = RemeshingLocalRowObstruction.coarseEnergy x ∧
      squaredEnergy (realMat fineMass) y = RemeshingLocalRowObstruction.fineEnergy y := by
  constructor
  · unfold RemeshingLocalRowObstruction.coarseEnergy
    apply congrArg fun H : Mat 5 5 => squaredEnergy (realMat H) x
    decide +kernel
  · unfold RemeshingLocalRowObstruction.fineEnergy
    apply congrArg fun H : Mat 7 7 => squaredEnergy (realMat H) y
    decide +kernel

/-- Preserving even the parent source circulation forces energy increase in the row control. -/
theorem circulation_forces_energy_increase (R : (Fin 7 → ℝ) → Fin 5 → ℝ)
    (preserves : ∀ x, (realMat coarseCurl *ᵥ R x) 0 =
      (realMat sumFlux *ᵥ (realMat fineCurl *ᵥ x)) 0) :
    ∃ x, RemeshingLocalRowObstruction.fineEnergy x <
      RemeshingLocalRowObstruction.coarseEnergy (R x) := by
  let lc : (Fin 5 → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj 0).comp (realMat coarseCurl).mulVecLin
  let lf : (Fin 7 → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj 0).comp (realMat (sumFlux * fineCurl)).mulVecLin
  have gram : (realMat inject)ᵀ * realMat fineMass * realMat inject = realMat coarseMass := by
    simpa only [realMat_pullback, pullback, realMat_mul, realMat_transpose] using
      congrArg realMat inject_gram
  have mass := RemeshingWriteHalo.nestedMass_of_matrix coarse_positive fine_positive gram
  have nested : lf.comp (realMat inject).mulVecLin = lc := LinearMap.ext fun x => by
    change (realMat (sumFlux * fineCurl) *ᵥ (realMat inject *ᵥ x)) 0 = (realMat coarseCurl *ᵥ x) 0
    rw [mulVec_mulVec, ← realMat_mul, nested_circulation]
  have residual : ((realMat inject)ᵀ * realMat fineMass) *ᵥ realVec orthogonalDetail = 0 := by
    rw [← realMat_transpose, ← realMat_mul, realMat_mulVec, detail_orthogonal]
    ext i
    simp [realVec]
  have nonzero : lf (realVec orthogonalDetail) ≠ 0 := by
    change (realMat (sumFlux * fineCurl) *ᵥ realVec orthogonalDetail) 0 ≠ 0
    rw [realMat_mulVec]
    change (((sumFlux * fineCurl) *ᵥ orthogonalDetail) 0 : ℝ) ≠ 0
    rw [detail_circulation]
    norm_num
  by_contra! noIncrease
  have energy (x : Fin 7 → ℝ) :
      squaredEnergy (realMat coarseMass) (R x) ≤ squaredEnergy (realMat fineMass) x := by
    rw [(energies_agree (R x) x).1, (energies_agree (R x) x).2]
    exact noIncrease x
  apply mass.not_copies_of_orthogonal nested
    (RemeshingWriteHalo.orthogonal_of_matrix_residual residual) nonzero (by
      intro x
      simpa only [Matrix.toBilin'_apply', squaredEnergy] using energy x)
  intro x
  change (realMat coarseCurl *ᵥ R x) 0 = (realMat (sumFlux * fineCurl) *ᵥ x) 0
  rw [realMat_mul, ← mulVec_mulVec]
  exact preserves x

end Max.WhitneyWriteHaloControlsNegative

/-- info: 'Max.WhitneyWriteHaloControlsNegative.circulation_forces_energy_increase' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyWriteHaloControlsNegative.circulation_forces_energy_increase

/-- info: 'Max.WhitneyWriteHaloControlsNegative.circulation_gram_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyWriteHaloControlsNegative.circulation_gram_gap
