import Max.Whitney.WhitneyWriteHaloControlsGeometry
import Max.Whitney.WhitneyWriteHaloControlsMatrix

/-!
# A connected proper Whitney write halo

The four triangles around vertex 0 admit radius-two coarsening after one
boundary bisection. Cell 4 is attached across edge 34 and is at dual distance
three. The physical coarsening copies its seam and both of its outer edges.
-/

namespace Max.WhitneyWriteHaloControls

open Matrix
open RemeshingWhitneyControls (Mat pullback realMat realVec realMat_mul realMat_mulVec squaredEnergy)
open RemeshingWhitneyNoDwellGeometry (PointQ)
open WhitneyWriteHaloControlsGeometry WhitneyWriteHaloControlsMatrix

set_option autoImplicit false

def vertex : Fin 7 → PointQ :=
  ![(0, 0), (1, 0), (0, 1), (-1, 0), (0, -1), (1 / 2, 1 / 2), (-1, -1)]

def materials : Fin 5 → Tensor :=
  ![1, !![3, -2; -2, 3 / 2], 1, !![3 / 2, -2; -2, 3], 1]

def coarse : Mesh 7 10 5 :=
  ⟨vertex,
    ![(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 4), (2, 3), (3, 4), (3, 6), (4, 6)],
    ![![0, 1, 2], ![0, 2, 3], ![0, 3, 4], ![0, 4, 1], ![3, 6, 4]], materials⟩

def parent : Fin 6 → Fin 5 := ![0, 0, 1, 2, 3, 4]

def fine : Mesh 7 12 6 :=
  ⟨vertex,
    ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (2, 3), (2, 5), (3, 4), (3, 6), (4, 6)],
    ![![0, 1, 5], ![0, 5, 2], ![0, 2, 3], ![0, 3, 4], ![0, 4, 1], ![3, 6, 4]], materials ∘ parent⟩

def edgeOwner : Fin 12 → Fin 5 := ![0, 0, 1, 2, 0, 3, 0, 1, 0, 2, 4, 4]

def coarseMass : Mat 10 10 := electricMass coarse
def fineMass : Mat 12 12 := electricMass fine
def coarseCurl : Mat 5 10 := curl coarse
def fineCurl : Mat 6 12 := curl fine
def coarseMagnetic : Mat 5 5 := magneticMass coarse (1 / 2)
def fineMagnetic : Mat 6 6 := magneticMass fine (1 / 2)
def inject : Mat 12 10 := electricInjection coarse fine edgeOwner
def injectFlux : Mat 6 5 := magneticInjection coarse fine parent
def sumFlux : Mat 5 6 := fluxSum coarse fine parent
def agglomerate : Mat 10 12 := electricAgglomeration coarse fine

def detail : Mat 12 2 :=
  !![0, 0; 0, 0; 0, 0; 0, 0; 1, 0; 0, 0; 0, 1; 0, 0; 0, 1; 0, 0; 0, 0; 0, 0]

def extract : Mat 2 12 :=
  !![-1 / 2, -1 / 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 1 / 2, 0, 1 / 2, 0, 0, 0]

/-- The assigned value at vertex 5 does not enter the coarse gradient. -/
def potential : Fin 7 → ℚ := ![0, 2 / 3, 2 / 3, -1 / 3, -1 / 3, 0, -1 / 3]

def gradientCoefficients : Mat 10 1 :=
  of fun i _ => potential (coarse.edge i).2 - potential (coarse.edge i).1

def projected : Mat 10 2 := gradientCoefficients * (!![2 / 3, 1 / 3] : Mat 1 2)

def coarsen : Mat 10 12 := agglomerate + projected * extract

def schur : Mat 2 2 := !![10 / 27, 5 / 27; 5 / 27, 16 / 27]

theorem midpoint_and_areas :
    vertex 5 = (1 / 2 : ℚ) • (vertex 1 + vertex 2) ∧
      (∀ i, triangleDet (facePoints coarse i) = 1) ∧
      (∀ i, triangleDet (facePoints fine i) = if i < 2 then 1 / 2 else 1) ∧
      (∀ i, 2 ≤ i → fine.face i = coarse.face (parent i)) := by decide +kernel

theorem materials_positive (i : Fin 5) : (realMat (materials i)).PosDef := by
  have upper : (realMat (!![3, -2; -2, 3 / 2] : Tensor)).PosDef :=
    realPosDef_of_unit_upper_factor (U := !![1, -2 / 3; 0, 1]) (d := ![3, 1 / 6])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have lower : (realMat (!![3 / 2, -2; -2, 3] : Tensor)).PosDef :=
    realPosDef_of_unit_upper_factor (U := !![1, -4 / 3; 0, 1]) (d := ![3 / 2, 1 / 3])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  fin_cases i
  · exact RemeshingWhitneyControls.realMat_one ▸ PosDef.one
  · exact upper
  · exact RemeshingWhitneyControls.realMat_one ▸ PosDef.one
  · exact lower
  · exact RemeshingWhitneyControls.realMat_one ▸ PosDef.one

private theorem coarse_mass_entries :
    coarseMass =
      !![35/24, 1/6, 0, 7/8, 0, 7/24, 0, 0, 0, 0;
         1/6, 35/24, 7/8, 0, 0, 0, 7/24, 0, 0, 0;
         0, 7/8, 41/24, 1/6, 0, 0, -1/24, 0, 0, 0;
         7/8, 0, 1/6, 41/24, 0, -1/24, 0, 0, 0, 0;
         0, 0, 0, 0, 1/6, 0, 0, 0, 0, 0;
         7/24, 0, 0, -1/24, 0, 5/24, 0, 0, 0, 0;
         0, 7/24, -1/24, 0, 0, 0, 5/24, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 1/3, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0, 1/3, 1/6;
         0, 0, 0, 0, 0, 0, 0, 0, 1/6, 1/3] := by decide +kernel

private theorem fine_mass_entries :
    fineMass =
      !![31/24, 0, 0, 7/8, 0, 7/24, 0, 0, 0, 0, 0, 0;
         0, 31/24, 7/8, 0, 0, 0, 0, 7/24, 0, 0, 0, 0;
         0, 7/8, 41/24, 1/6, 0, 0, 0, -1/24, 0, 0, 0, 0;
         7/8, 0, 1/6, 41/24, 0, -1/24, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 2/3, 0, 1/6, 0, 1/6, 0, 0, 0;
         7/24, 0, 0, -1/24, 0, 5/24, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 1/6, 0, 1/3, 0, 0, 0, 0, 0;
         0, 7/24, -1/24, 0, 0, 0, 0, 5/24, 0, 0, 0, 0;
         0, 0, 0, 0, 1/6, 0, 0, 0, 1/3, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0, 0, 1/3, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/3, 1/6;
         0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/6, 1/3] := by decide +kernel

private theorem inject_entries :
    inject =
      !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
         1/2, 1/2, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
         0, 0, 0, 0, 1/2, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
         0, 0, 0, 0, -1/2, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  by decide +kernel

private theorem agglomerate_entries :
    agglomerate =
      !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  by decide +kernel

theorem projected_entries :
    projected =
      !![4/9, 2/9; 4/9, 2/9; -2/9, -1/9; -2/9, -1/9; 0, 0;
         -2/3, -1/3; -2/3, -1/3; 0, 0; 0, 0; 0, 0] := by decide +kernel

theorem inject_gram : pullback inject fineMass = coarseMass := by
  rw [coarse_mass_entries, fine_mass_entries, inject_entries]
  decide +kernel

theorem detail_coordinates :
    agglomerate * inject = 1 ∧ agglomerate * detail = 0 ∧
      extract * inject = 0 ∧ extract * detail = 1 ∧
      inject * agglomerate + detail * extract = 1 := by
  rw [inject_entries, agglomerate_entries]
  decide +kernel

theorem projected_residual : coarseMass * projected = injectᵀ * fineMass * detail := by
  rw [inject_entries, projected_entries, coarse_mass_entries, fine_mass_entries]
  decide +kernel

theorem projected_curl : coarseCurl * projected = 0 := by
  rw [projected_entries]
  decide +kernel

theorem coarsen_adjoint : coarseMass * coarsen = injectᵀ * fineMass := by
  rw [coarsen, inject_entries, agglomerate_entries, projected_entries, coarse_mass_entries,
    fine_mass_entries]
  decide +kernel

theorem coarsen_inject : coarsen * inject = 1 := by
  rw [coarsen, Matrix.add_mul, Matrix.mul_assoc projected, detail_coordinates.2.2.1,
    Matrix.mul_zero, add_zero, detail_coordinates.1]

theorem coarsen_curl : coarseCurl * coarsen = sumFlux * fineCurl := by
  rw [coarsen, Matrix.mul_add, ← Matrix.mul_assoc coarseCurl projected, projected_curl,
    Matrix.zero_mul, add_zero, agglomerate_entries]
  decide +kernel

theorem coarsen_energy_factor : fineMass - pullback coarsen coarseMass = pullback extract schur := by
  rw [coarsen, agglomerate_entries, projected_entries, coarse_mass_entries, fine_mass_entries]
  decide +kernel

theorem magnetic_assembly :
    coarseMagnetic = 1 ∧ fineMagnetic = diagonal ![2, 2, 1, 1, 1, 1] ∧
      injectFluxᵀ * fineMagnetic * injectFlux = coarseMagnetic ∧
      coarseMagnetic * sumFlux = injectFluxᵀ * fineMagnetic := by decide +kernel

theorem magnetic_defect_factor :
    fineMagnetic - pullback sumFlux coarseMagnetic =
      pullback (!![1, -1, 0, 0, 0, 0] : Mat 1 6) 1 := by
  rw [magnetic_assembly.1, magnetic_assembly.2.1]
  decide +kernel

noncomputable section

theorem electric_energy_defect (x : Fin 12 → ℝ) :
    squaredEnergy (realMat fineMass) x -
      squaredEnergy (realMat coarseMass) (realMat coarsen *ᵥ x) =
        (10 / 27 : ℝ) * ((realMat extract *ᵥ x) 0 + (realMat extract *ᵥ x) 1 / 2) ^ 2 +
          (1 / 2 : ℝ) * (realMat extract *ᵥ x) 1 ^ 2 := by
  rw [factor_energy_defect coarsen_energy_factor]
  set η := realMat extract *ᵥ x
  norm_num [schur, realMat, squaredEnergy, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem magnetic_energy_defect (x : Fin 6 → ℝ) :
    squaredEnergy (realMat fineMagnetic) x -
      squaredEnergy (realMat coarseMagnetic) (realMat sumFlux *ᵥ x) = (x 0 - x 1)^2 := by
  rw [factor_energy_defect magnetic_defect_factor, RemeshingWhitneyControls.realMat_one]
  norm_num [realMat, squaredEnergy, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

end

/-- The graph joins different coarse faces across a common full edge. -/
def adjacent (i j : Fin 5) : Bool :=
  decide (i ≠ j ∧ ∃ e, coarseCurl i e ≠ 0 ∧ coarseCurl j e ≠ 0)

/-- Reachability in at most the given number of coarse dual edges from the only split parent. -/
def reachable : ℕ → Fin 5 → Bool
  | 0, i => decide (i = 0)
  | r + 1, i => reachable r i ||
    decide (∃ j : Fin 5, adjacent i j = true ∧ reachable r j = true)

def distance : Fin 5 → ℕ := ![0, 1, 2, 1, 3]

theorem exact_distances :
    ∀ i, (reachable 0 i = decide (distance i ≤ 0)) ∧
      (reachable 1 i = decide (distance i ≤ 1)) ∧
      (reachable 2 i = decide (distance i ≤ 2)) ∧
      (reachable 3 i = decide (distance i ≤ 3)) := by decide +kernel

def writable (r : ℕ) (e : Fin 10) : Prop :=
  ∀ i, coarseCurl i e ≠ 0 → reachable r i = true

instance (r : ℕ) (e : Fin 10) : Decidable (writable r e) :=
  inferInstanceAs (Decidable (∀ i, coarseCurl i e ≠ 0 → reachable r i = true))

theorem exterior_at_two : ∀ e, ¬ writable 2 e ↔ e = 7 ∨ e = 8 ∨ e = 9 := by decide +kernel

private theorem electric_exterior_rows :
    ∀ i j, coarse.edge i = fine.edge j → ¬ writable 2 i →
      ∀ k, coarsen i k = if k = j then 1 else 0 := by
  rw [coarsen, agglomerate_entries, projected_entries]
  decide +kernel

private theorem magnetic_exterior_rows :
    ∀ i j, coarse.face i = fine.face j → reachable 2 i = false →
      ∀ k, sumFlux i k = if k = j then 1 else 0 := by decide +kernel

noncomputable section

def ElectricAdmissible (R : (Fin 12 → ℝ) → Fin 10 → ℝ) : Prop :=
  (∀ x, squaredEnergy (realMat coarseMass) (R x) ≤ squaredEnergy (realMat fineMass) x) ∧
    ∀ x, realMat coarseCurl *ᵥ R x = realMat sumFlux *ᵥ (realMat fineCurl *ᵥ x)

def MagneticAdmissible (R : (Fin 6 → ℝ) → Fin 5 → ℝ) : Prop :=
  (∀ x, squaredEnergy (realMat coarseMagnetic) (R x) ≤ squaredEnergy (realMat fineMagnetic) x) ∧
    ∀ x, R x = realMat sumFlux *ᵥ x

def CopiesExteriorElectric (r : ℕ) (R : (Fin 12 → ℝ) → Fin 10 → ℝ) : Prop :=
  ∀ i j, coarse.edge i = fine.edge j → ¬ writable r i → ∀ x, R x i = x j

def CopiesExteriorMagnetic (r : ℕ) (R : (Fin 6 → ℝ) → Fin 5 → ℝ) : Prop :=
  ∀ i j, coarse.face i = fine.face j → reachable r i = false → ∀ x, R x i = x j

def AdmissibleRadius (r : ℕ) : Prop :=
  ∃ (E : (Fin 12 → ℝ) →ₗ[ℝ] (Fin 10 → ℝ)) (B : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)),
    ElectricAdmissible E ∧ MagneticAdmissible B ∧
      CopiesExteriorElectric r E ∧ CopiesExteriorMagnetic r B

theorem radius_two_admissible : AdmissibleRadius 2 := by
  refine ⟨(realMat coarsen).mulVecLin, (realMat sumFlux).mulVecLin, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x
    change squaredEnergy (realMat coarseMass) (realMat coarsen *ᵥ x) ≤ _
    rw [← sub_nonneg, electric_energy_defect]
    positivity
  · intro x
    simp only [Matrix.mulVecLin_apply, mulVec_mulVec, ← realMat_mul, coarsen_curl]
  · intro x
    change squaredEnergy (realMat coarseMagnetic) (realMat sumFlux *ᵥ x) ≤ _
    rw [← sub_nonneg, magnetic_energy_defect]
    positivity
  · intro x
    rfl
  · intro i j hE hR x
    exact copy_real_row (electric_exterior_rows i j hE hR) x
  · intro i j hF hR x
    exact copy_real_row (magnetic_exterior_rows i j hF hR) x

private def coarseUpper : Mat 10 10 :=
  !![1, 4/35, 0, 3/5, 0, 1/5, 0, 0, 0, 0;
     0, 1, 245/403, -28/403, 0, -28/1209, 245/1209, 0, 0, 0;
     0, 0, 1, 1100/5689, 0, 98/5689, -1059/5689, 0, 0, 0;
     0, 0, 0, 1, 0, -15217/77307, 4274/77307, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 3533/16235, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 1/2;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

private def fineUpper : Mat 12 12 :=
  !![1, 0, 0, 21/31, 0, 7/31, 0, 0, 0, 0, 0, 0;
     0, 1, 21/31, 0, 0, 0, 0, 7/31, 0, 0, 0, 0;
     0, 0, 1, 62/415, 0, 0, 0, -89/415, 0, 0, 0, 0;
     0, 0, 0, 1, 0, -36935/168381, 0, 5518/168381, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 1/4, 0, 1/4, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 7921/90919, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, -1/7, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1/2;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

theorem coarse_positive : (realMat coarseMass).PosDef := by
  apply realPosDef_of_unit_upper_factor (U := coarseUpper)
    (d := ![35/24, 403/280, 5689/4836, 25769/22756, 1/6, 16235/154614, 1624/16235, 1/3, 1/3, 1/4])
  · rw [coarse_mass_entries]
    decide +kernel
  all_goals decide +kernel

theorem fine_positive : (realMat fineMass).PosDef := by
  apply realPosDef_of_unit_upper_factor (U := fineUpper)
    (d := ![31/24, 31/24, 415/372, 56127/51460, 2/3, 90919/1010286, 7/24, 8120/90919, 2/7, 1/3, 1/3, 1/4])
  · rw [fine_mass_entries]
    decide +kernel
  all_goals decide +kernel

private def edge03Residual : Fin 12 → ℚ := (detail - inject * projected) *ᵥ ![1, 0]

private theorem edge03Residual_orthogonal : (injectᵀ * fineMass) *ᵥ edge03Residual = 0 := by
  unfold edge03Residual
  rw [inject_entries, projected_entries, fine_mass_entries]
  decide +kernel

private theorem edge03Residual_value : edge03Residual 2 = 2 / 9 := by
  unfold edge03Residual
  rw [inject_entries, projected_entries]
  decide +kernel

/-- Independently of circulation and coarse reproduction, edge 03 cannot be copied at gain one. -/
theorem cannot_copy_edge03 (R : (Fin 12 → ℝ) → Fin 10 → ℝ)
    (energy : ∀ x, squaredEnergy (realMat coarseMass) (R x) ≤ squaredEnergy (realMat fineMass) x) :
    ¬ ∀ x, R x 2 = x 2 := by
  let lc : (Fin 10 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 2
  let lf : (Fin 12 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 2
  have gram : (realMat inject)ᵀ * realMat fineMass * realMat inject = realMat coarseMass := by
    simpa only [realMat_pullback, pullback, realMat_mul, realMat_transpose] using
      congrArg realMat inject_gram
  have mass := RemeshingWriteHalo.nestedMass_of_matrix coarse_positive fine_positive gram
  have nested : lf.comp (realMat inject).mulVecLin = lc := LinearMap.ext fun x => by
    change (realMat inject *ᵥ x) 2 = x 2
    refine copy_real_row ?_ x
    rw [inject_entries]
    decide +kernel
  have residual : ((realMat inject)ᵀ * realMat fineMass) *ᵥ realVec edge03Residual = 0 := by
    rw [← realMat_transpose, ← realMat_mul, realMat_mulVec, edge03Residual_orthogonal]
    ext i
    simp [realVec]
  have nonzero : lf (realVec edge03Residual) ≠ 0 := by
    change (edge03Residual 2 : ℝ) ≠ 0
    rw [edge03Residual_value]
    norm_num
  exact mass.not_copies_of_orthogonal nested
    (RemeshingWriteHalo.orthogonal_of_matrix_residual residual) nonzero (by
      intro x
      simpa only [Matrix.toBilin'_apply', squaredEnergy] using energy x)

/-- Radius two is admissible, and every smaller radius would force an impossible copy of edge 03. -/
theorem exact_write_radius : AdmissibleRadius 2 ∧ ∀ r < 2, ¬ AdmissibleRadius r := by
  refine ⟨radius_two_admissible, ?_⟩
  intro r hr
  rintro ⟨E, _, hE, _, hCopy, _⟩
  have hEx : ¬ writable r 2 := by
    have h0 : ¬ writable 0 2 := by decide +kernel
    have h1 : ¬ writable 1 2 := by decide +kernel
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · exact h0
    · exact h1
  exact cannot_copy_edge03 E hE.1 (hCopy 2 2 (by decide +kernel) hEx)

end

end Max.WhitneyWriteHaloControls

/-- info: 'Max.WhitneyWriteHaloControls.exact_write_radius' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyWriteHaloControls.exact_write_radius
