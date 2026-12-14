import Max.Whitney.WhitneyWriteHaloControlsGeometry
import Max.Whitney.WhitneyWriteHaloControlsMatrix

/-!
# The scalar Whitney fan

The integer grid is eight times the report's coordinates. The four coarse
triangles carry scalar electric weights 1, 1, 16, and 1. The writer splits
only edge 12 and appends the second child in the native magnetic order.
-/

namespace Max.RemeshingWhitneyScalarFan

open Matrix
open RemeshingWhitneyControls (Mat pullback realMat realVec realMat_mul realMat_mulVec
  realMat_one squaredEnergy)
open RemeshingWhitneyNoDwellGeometry (PointQ dot)
open WhitneyWriteHaloControlsGeometry WhitneyWriteHaloControlsMatrix

set_option autoImplicit false

def vertex : Fin 6 → PointQ :=
  ![(0, 0), (8, -8), (8, 8), (-2, 1), (-2, -1), (8, 0)]

def scalar : Fin 4 → ℚ := ![1, 1, 16, 1]

def coarse : Mesh 5 8 4 :=
  ⟨vertex ∘ Fin.castSucc,
    ![(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 4), (2, 3), (3, 4)],
    ![![0, 1, 2], ![0, 2, 3], ![0, 3, 4], ![0, 4, 1]], fun i => scalar i • (1 : Tensor)⟩

def parent : Fin 5 → Fin 4 := ![0, 1, 2, 3, 0]

def fine : Mesh 6 10 5 :=
  ⟨vertex,
    ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (2, 3), (2, 5), (3, 4)],
    ![![1, 5, 0], ![0, 2, 3], ![0, 3, 4], ![0, 4, 1], ![5, 2, 0]], coarse.tensor ∘ parent⟩

def edgeOwner : Fin 10 → Fin 4 := ![0, 0, 1, 2, 0, 3, 0, 1, 0, 2]

def coarseMass : Mat 8 8 := electricMass coarse
def fineMass : Mat 10 10 := electricMass fine
def coarseCurl : Mat 4 8 := curl coarse
def fineCurl : Mat 5 10 := curl fine
def coarseMagnetic : Mat 4 4 := magneticMass coarse (1 / 2)
def fineMagnetic : Mat 5 5 := magneticMass fine (1 / 2)

def inject : Mat 10 8 := electricInjection coarse fine edgeOwner
def agglomerate : Mat 8 10 := electricAgglomeration coarse fine
def injectFlux : Mat 5 4 := magneticInjection coarse fine parent
def sumFlux : Mat 4 5 := fluxSum coarse fine parent

/-- The median and the paired subedges all point toward the midpoint. -/
def detail : Mat 10 2 :=
  !![0, 0; 0, 0; 0, 0; 0, 0; 1, 0; 0, 0; 0, 1; 0, 0; 0, 1; 0, 0]

def extract : Mat 2 10 :=
  !![-1/2, -1/2, 0, 0, 1, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 1/2, 0, 1/2, 0]

def potential : Fin 5 → ℚ := ![0, 5/9, 5/9, -1/72, -1/72]

def gradientCoefficients : Mat 8 1 :=
  of fun e _ => potential (coarse.edge e).2 - potential (coarse.edge e).1

private def alpha : Mat 1 2 := !![1, 1/2]

def projected : Mat 8 2 := gradientCoefficients * alpha

def coarsen : Mat 8 10 := agglomerate + projected * extract

theorem midpoint_and_areas :
    vertex 5 = (1 / 2 : ℚ) • (vertex 1 + vertex 2) ∧
      (∀ i, triangleDet (facePoints coarse i) = ![128, 24, 4, 24] i) ∧
      (∀ i, triangleDet (facePoints fine i) = ![64, 24, 4, 24, 64] i) ∧
      (∀ i, parent i ≠ 0 → fine.face i = Fin.castSucc ∘ coarse.face (parent i)) := by
  decide +kernel

theorem scalar_bounds : ∀ i, 1 ≤ scalar i ∧ scalar i ≤ 16 := by decide +kernel

private def cornerSquaredSine (p : Fin 3 → PointQ) (i : Fin 3) : ℚ :=
  let a := p (i + 1) - p i
  let b := p (i + 2) - p i
  det a b ^ 2 / (dot a a * dot b b)

theorem shape_control :
    (∀ t i, 9/298 ≤ cornerSquaredSine (facePoints coarse t) i) ∧
      (∀ t i, 9/298 ≤ cornerSquaredSine (facePoints fine t) i) ∧
      cornerSquaredSine (facePoints coarse 1) 1 = 9/298 := by decide +kernel

private theorem coarse_mass_entries :
    coarseMass =
      !![263/288, 1/6, 0, 157/288, 0, 131/288, 0, 0;
         1/6, 263/288, 157/288, 0, 0, 0, 131/288, 0;
         0, 157/288, 1469/288, 1/3, 0, 0, 115/288, -1;
         157/288, 0, 1/3, 1469/288, 0, 115/288, 0, 1;
         0, 0, 0, 0, 1/6, 0, 0, 0;
         131/288, 0, 0, 115/288, 0, 125/288, 0, 0;
         0, 131/288, 115/288, 0, 0, 0, 125/288, 0;
         0, 0, -1, 1, 0, 0, 0, 13/3] := by decide +kernel

private theorem fine_mass_entries :
    fineMass =
      !![215/288, 0, 0, 157/288, 0, 131/288, 0, 0, 0, 0;
         0, 215/288, 157/288, 0, 0, 0, 0, 131/288, 0, 0;
         0, 157/288, 1469/288, 1/3, 0, 0, 0, 115/288, 0, -1;
         157/288, 0, 1/3, 1469/288, 0, 115/288, 0, 0, 0, 1;
         0, 0, 0, 0, 2/3, 0, 1/6, 0, 1/6, 0;
         131/288, 0, 0, 115/288, 0, 125/288, 0, 0, 0, 0;
         0, 0, 0, 0, 1/6, 0, 1/3, 0, 0, 0;
         0, 131/288, 115/288, 0, 0, 0, 0, 125/288, 0, 0;
         0, 0, 0, 0, 1/6, 0, 0, 0, 1/3, 0;
         0, 0, -1, 1, 0, 0, 0, 0, 0, 13/3] := by decide +kernel

private theorem inject_entries :
    inject =
      !![1, 0, 0, 0, 0, 0, 0, 0;
         0, 1, 0, 0, 0, 0, 0, 0;
         0, 0, 1, 0, 0, 0, 0, 0;
         0, 0, 0, 1, 0, 0, 0, 0;
         1/2, 1/2, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 1, 0, 0;
         0, 0, 0, 0, 1/2, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 1, 0;
         0, 0, 0, 0, -1/2, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 1] := by decide +kernel

private theorem agglomerate_entries :
    agglomerate =
      !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
         0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 1, 0, -1, 0;
         0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by decide +kernel

theorem projected_rows :
    projected =
      !![5/9, 5/18; 5/9, 5/18; -1/72, -1/144; -1/72, -1/144; 0, 0;
         -41/72, -41/144; -41/72, -41/144; 0, 0] := by decide +kernel

theorem inject_gram : pullback inject fineMass = coarseMass := by
  rw [inject_entries, fine_mass_entries, coarse_mass_entries]
  decide +kernel

theorem detail_coordinates :
    agglomerate * inject = 1 ∧ agglomerate * detail = 0 ∧
      extract * inject = 0 ∧ extract * detail = 1 ∧
      inject * agglomerate + detail * extract = 1 := by
  rw [inject_entries, agglomerate_entries]
  decide +kernel

/-- The median detail's broken constant field in the integer grid coordinates. -/
def sourceMean : PointQ := (1/12, 0)

theorem isosceles_source :
    let a := vertex 1 - vertex 0
    let b := vertex 2 - vertex 0
    let m := vertex 5 - vertex 0
    dot a a = dot b b ∧ sourceMean = (2 / (3 * dot m m)) • m := by decide +kernel

private def sourceLoad : Mat 8 1 :=
  of fun e _ => constantMoment coarse.vertex (coarse.face 0) (coarse.tensor 0)
    (coarse.edge e) sourceMean

theorem source_load :
    coarseMass * gradientCoefficients = sourceLoad ∧
      injectᵀ * fineMass * detail = sourceLoad * alpha := by
  rw [coarse_mass_entries, fine_mass_entries, inject_entries]
  decide +kernel

theorem projected_residual : coarseMass * projected = injectᵀ * fineMass * detail := by
  rw [projected, ← Matrix.mul_assoc, source_load.1, source_load.2]

theorem projected_curl : coarseCurl * projected = 0 := by
  rw [projected_rows]
  decide +kernel

theorem coarsen_adjoint : coarseMass * coarsen = injectᵀ * fineMass := by
  calc
    coarseMass * coarsen = coarseMass * agglomerate + (coarseMass * projected) * extract := by
      simp only [coarsen, Matrix.mul_add, Matrix.mul_assoc]
    _ = (injectᵀ * fineMass) * (inject * agglomerate + detail * extract) := by
      rw [projected_residual, ← inject_gram]
      simp only [pullback, Matrix.mul_add, Matrix.mul_assoc]
    _ = _ := by rw [detail_coordinates.2.2.2.2, Matrix.mul_one]

theorem coarsen_inject : coarsen * inject = 1 := by
  rw [coarsen, Matrix.add_mul, Matrix.mul_assoc projected, detail_coordinates.2.2.1,
    Matrix.mul_zero, add_zero, detail_coordinates.1]

theorem electric_incidence :
    coarseCurl * agglomerate = sumFlux * fineCurl ∧ fineCurl * inject = injectFlux * coarseCurl := by
  rw [agglomerate_entries, inject_entries]
  decide +kernel

theorem coarsen_curl : coarseCurl * coarsen = sumFlux * fineCurl := by
  rw [coarsen, Matrix.mul_add, ← Matrix.mul_assoc coarseCurl projected, projected_curl,
    Matrix.zero_mul, add_zero, electric_incidence.1]

def schur : Mat 2 2 := !![8/27, 4/27; 4/27, 31/54]

theorem schur_entries : pullback detail fineMass - pullback projected coarseMass = schur := by
  rw [coarse_mass_entries, fine_mass_entries, projected_rows]
  decide +kernel

private theorem electric_defect_factor :
    fineMass - pullback coarsen coarseMass = pullback extract schur := by
  rw [coarsen, agglomerate_entries, projected_rows, coarse_mass_entries, fine_mass_entries]
  decide +kernel

theorem magnetic_assembly :
    coarseMagnetic = diagonal ![1/128, 1/24, 1/4, 1/24] ∧
      fineMagnetic = diagonal ![1/64, 1/24, 1/4, 1/24, 1/64] ∧
      sumFlux * injectFlux = 1 ∧ pullback injectFlux fineMagnetic = coarseMagnetic ∧
      coarseMagnetic * sumFlux = injectFluxᵀ * fineMagnetic := by decide +kernel

private theorem magnetic_defect_factor :
    fineMagnetic - pullback sumFlux coarseMagnetic =
      pullback (!![1, 0, 0, 0, -1] : Mat 1 5) !![1/128] := by
  rw [magnetic_assembly.1, magnetic_assembly.2.1]
  decide +kernel

private def adjacent (i j : Fin 4) : Bool :=
  decide (i ≠ j ∧ ∃ e, coarseCurl i e ≠ 0 ∧ coarseCurl j e ≠ 0)

private def reachable : ℕ → Fin 4 → Bool
  | 0, i => decide (i = 0)
  | r + 1, i => reachable r i ||
    decide (∃ j : Fin 4, adjacent i j = true ∧ reachable r j = true)

def distance : Fin 4 → ℕ := ![0, 1, 2, 1]

theorem exact_distances : ∀ i, reachable 0 i = decide (distance i ≤ 0) ∧
    reachable 1 i = decide (distance i ≤ 1) ∧ reachable 2 i = decide (distance i ≤ 2) := by
  decide +kernel

/-- A seam is released only when its farther incident face is reached. -/
def release (e : Fin 8) : ℕ :=
  Finset.univ.sup fun i : Fin 4 => if coarseCurl i e ≠ 0 then distance i else 0

theorem release_radii : ∀ e, release e = ![1, 1, 2, 2, 0, 1, 1, 2] e := by
  decide +kernel

theorem spoke03 :
    coarse.edge 2 = (0, 3) ∧ fine.edge 2 = (0, 3) ∧ release 2 = 2 ∧
      projected 2 0 = -1/72 ∧ projected 2 1 = -1/144 := by decide +kernel

private def crBasisGradient (t e : Fin 4) : PointQ :=
  ∑ i : Fin 3,
    (-2 * |edgeSign (coarse.edge (e.castAdd 4))
      (coarse.face t (i + 1)) (coarse.face t (i + 2))|) • gradient (facePoints coarse t) i

private def rotate (p : PointQ) : PointQ := (-p.2, p.1)

private def crStiffness (a : Fin 4 → ℚ) : Mat 4 4 := of fun e j =>
  ∑ t, area (facePoints coarse t) / a t * dot (crBasisGradient t e) (crBasisGradient t j)

private def crLoad : Mat 4 1 :=
  of fun e _ => area (facePoints coarse 0) * dot (rotate sourceMean) (crBasisGradient 0 e)

private def crMeans : Mat 4 4 := of fun t e => |coarseCurl t (e.castAdd 4)| / 3

private def crSolution : Mat 4 1 := !![-1/18; 1/18; -1/18; 1/18]
private def homogeneousSolution : Mat 4 1 := !![-53/999; 53/999; -8/999; 8/999]

/-- The same stiffness solve test gives different cell means when the scalar 16 is changed to 1. -/
theorem cr_controls :
    crStiffness scalar * crSolution = crLoad ∧ crMeans * crSolution = 0 ∧
      crStiffness (fun _ => 1) * homogeneousSolution = crLoad ∧
      crMeans * homogeneousSolution = !![0; 5/333; 0; -5/333] := by decide +kernel

private def crField (t : Fin 4) : PointQ :=
  (if t = 0 then sourceMean else 0) +
    (scalar t)⁻¹ • rotate (∑ e, crSolution e 0 • crBasisGradient t e)

theorem cr_reconstructs : ∀ t e, coarseCurl t e ≠ 0 →
    dot (crField t) (coarse.vertex (coarse.edge e).2 - coarse.vertex (coarse.edge e).1) =
      gradientCoefficients e 0 := by decide +kernel

noncomputable section

theorem electric_energy_defect (x : Fin 10 → ℝ) :
    squaredEnergy (realMat fineMass) x -
      squaredEnergy (realMat coarseMass) (realMat coarsen *ᵥ x) =
        (8 / 27 : ℝ) * ((realMat extract *ᵥ x) 0 + (realMat extract *ᵥ x) 1 / 2) ^ 2 +
          (1 / 2 : ℝ) * (realMat extract *ᵥ x) 1 ^ 2 := by
  rw [factor_energy_defect electric_defect_factor]
  set η := realMat extract *ᵥ x
  norm_num [schur, realMat, squaredEnergy, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem magnetic_energy_defect (x : Fin 5 → ℝ) :
    squaredEnergy (realMat fineMagnetic) x -
      squaredEnergy (realMat coarseMagnetic) (realMat sumFlux *ᵥ x) =
        (1 / 128 : ℝ) * (x 0 - x 4) ^ 2 := by
  rw [factor_energy_defect magnetic_defect_factor]
  norm_num [realMat, squaredEnergy, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    show (2 : Fin 3).succ.succ = (4 : Fin 5) by decide]
  ring

private theorem coarse_positive : (realMat coarseMass).PosDef := by
  apply realPosDef_of_unit_upper_factor
    (U := !![1, 48/263, 0, 157/263, 0, 131/263, 0, 0;
             0, 1, 41291/66865, -7536/66865, 0, -6288/66865, 34453/66865, 0;
             0, 0, 1, 1267032/15290333, 0, 164536/15290333, 380059/15290333, -3209520/15290333;
             0, 0, 0, 1, 0, 83792063/3472503001, 30423440/3472503001, 10320/45091;
             0, 0, 0, 0, 1, 0, 0, 0;
             0, 0, 0, 0, 0, 1, 421916809/2045462711, -160105869/2045462711;
             0, 0, 0, 0, 0, 0, 1, 2079/21082;
             0, 0, 0, 0, 0, 0, 0, 1])
    (d := ![263/288, 66865/75744, 15290333/3209520, 3472503001/733935984,
      1/6, 2045462711/10417509003, 384535680/2045462711, 122462/31623])
  · rw [coarse_mass_entries]
    decide +kernel
  all_goals decide +kernel

private theorem fine_positive : (realMat fineMass).PosDef := by
  apply realPosDef_of_unit_upper_factor
    (U := !![1, 0, 0, 157/215, 0, 131/215, 0, 0, 0, 0;
             0, 1, 157/215, 0, 0, 0, 0, 131/215, 0, 0;
             0, 0, 1, 3440/48531, 0, 0, 0, 33/2311, 0, -3440/16177;
             0, 0, 0, 1, 0, 33631983/2343424361, 0, -2383920/2343424361, 0, 10320/45091;
             0, 0, 0, 0, 1, 0, 1/4, 0, 1/4, 0;
             0, 0, 0, 0, 0, 1, 0, 480249/1096132871, 0, -108047709/1096132871;
             0, 0, 0, 0, 0, 0, 1, 0, -1/7, 0;
             0, 0, 0, 0, 0, 0, 0, 1, 0, 2079/21082;
             0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
             0, 0, 0, 0, 0, 0, 0, 0, 0, 1])
    (d := ![215/288, 215/288, 16177/3440, 2343424361/500839920, 2/3,
      1096132871/7030273083, 7/24, 512714240/3288398613, 2/7, 122462/31623])
  · rw [fine_mass_entries]
    decide +kernel
  all_goals decide +kernel

private def spokeResidual : Fin 10 → ℚ := (detail - inject * projected) *ᵥ ![1, 0]

private theorem spoke_residual :
    (injectᵀ * fineMass) *ᵥ spokeResidual = 0 ∧ spokeResidual 2 = 1/72 := by
  unfold spokeResidual
  rw [inject_entries, fine_mass_entries, projected_rows]
  decide +kernel

/-- Any energy-nonincreasing electric map must change the old 03 coefficient on some input. -/
theorem cannot_copy_spoke03 (R : (Fin 10 → ℝ) → Fin 8 → ℝ)
    (energy : ∀ x, squaredEnergy (realMat coarseMass) (R x) ≤ squaredEnergy (realMat fineMass) x) :
    ¬ ∀ x, R x 2 = x 2 := by
  let lc : (Fin 8 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 2
  let lf : (Fin 10 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 2
  have gram : (realMat inject)ᵀ * realMat fineMass * realMat inject = realMat coarseMass := by
    simpa only [realMat_pullback, pullback, realMat_mul, realMat_transpose] using
      congrArg realMat inject_gram
  have mass := RemeshingWriteHalo.nestedMass_of_matrix coarse_positive fine_positive gram
  have nested : lf.comp (realMat inject).mulVecLin = lc := LinearMap.ext fun x => by
    change (realMat inject *ᵥ x) 2 = x 2
    refine copy_real_row ?_ x
    rw [inject_entries]
    decide +kernel
  have orthogonal : ((realMat inject)ᵀ * realMat fineMass) *ᵥ realVec spokeResidual = 0 := by
    rw [← realMat_transpose, ← realMat_mul, realMat_mulVec, spoke_residual.1]
    ext i
    simp [realVec]
  have observed : lf (realVec spokeResidual) ≠ 0 := by
    change (spokeResidual 2 : ℝ) ≠ 0
    rw [spoke_residual.2]
    norm_num
  exact mass.not_copies_of_orthogonal nested
    (RemeshingWriteHalo.orthogonal_of_matrix_residual orthogonal) observed
    (by intro x; simpa only [Matrix.toBilin'_apply', squaredEnergy] using energy x)

private def coarseEnergy (x : (Fin 8 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
  squaredEnergy (realMat coarseMass) x.1 + squaredEnergy (realMat coarseMagnetic) x.2

private def fineEnergy (x : (Fin 10 → ℝ) × (Fin 5 → ℝ)) : ℝ :=
  squaredEnergy (realMat fineMass) x.1 + squaredEnergy (realMat fineMagnetic) x.2

/-- Unit gain, coarse reproduction, conserved curl and flux sums, and exterior electric copying. -/
def AdmissibleRadius (r : ℕ) : Prop :=
  ∃ R : (Fin 10 → ℝ) × (Fin 5 → ℝ) → (Fin 8 → ℝ) × (Fin 4 → ℝ),
    (∀ x, coarseEnergy (R x) ≤ fineEnergy x) ∧
      (∀ x, R (realMat inject *ᵥ x.1, realMat injectFlux *ᵥ x.2) = x) ∧
      (∀ x, realMat coarseCurl *ᵥ (R x).1 = realMat sumFlux *ᵥ (realMat fineCurl *ᵥ x.1)) ∧
      (∀ x, (R x).2 = realMat sumFlux *ᵥ x.2) ∧
      ∀ i j, Prod.map Fin.castSucc Fin.castSucc (coarse.edge i) = fine.edge j → r < release i →
        ∀ x, (R x).1 i = x.1 j

theorem exact_write_radius : AdmissibleRadius 2 ∧ ∀ r < 2, ¬ AdmissibleRadius r := by
  constructor
  · refine ⟨fun x => (realMat coarsen *ᵥ x.1, realMat sumFlux *ᵥ x.2), ?_, ?_, ?_, fun _ => rfl, ?_⟩
    · intro x
      apply add_le_add
      · rw [← sub_nonneg, electric_energy_defect]
        positivity
      · rw [← sub_nonneg, magnetic_energy_defect]
        positivity
    · rintro ⟨e, b⟩
      simp only [mulVec_mulVec, ← realMat_mul, coarsen_inject, magnetic_assembly.2.2.1,
        realMat_one, one_mulVec]
    · intro x
      simp only [mulVec_mulVec, ← realMat_mul, coarsen_curl]
    · intro i _ _ exterior
      have released : ∀ e, release e ≤ 2 := by decide +kernel
      exact (Nat.not_lt_of_ge (released i) exterior).elim
  · intro r small
    rintro ⟨R, energy, _, _, flux, copies⟩
    refine cannot_copy_spoke03 (fun x => (R (x, 0)).1) ?_ ?_
    · intro x
      simpa [coarseEnergy, fineEnergy, flux (x, 0), squaredEnergy] using energy (x, 0)
    · intro x
      apply copies 2 2 (by decide +kernel) _ (x, 0)
      rwa [spoke03.2.2.1]

end
end Max.RemeshingWhitneyScalarFan


/-- info: 'Max.RemeshingWhitneyScalarFan.projected_residual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyScalarFan.projected_residual
/-- info: 'Max.RemeshingWhitneyScalarFan.cr_controls' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyScalarFan.cr_controls
/-- info: 'Max.RemeshingWhitneyScalarFan.cr_reconstructs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyScalarFan.cr_reconstructs
/-- info: 'Max.RemeshingWhitneyScalarFan.exact_write_radius' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyScalarFan.exact_write_radius
