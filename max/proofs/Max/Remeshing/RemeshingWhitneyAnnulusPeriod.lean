import Max.Whitney.WhitneyWriteHaloControlsGeometry
import Max.Whitney.WhitneyWriteHaloControlsMatrix

/-!
# A Whitney midpoint gradient acquires a period

The annulus between a square and a diamond has one outer boundary split.
The original-mass adjoint preserves every face circulation. Its projection
of the new nodal gradient has nonzero circulation around the hole.
-/

namespace Max.RemeshingWhitneyAnnulusPeriod

open Matrix
open RemeshingWhitneyControls (Mat pullback realMat squaredEnergy squaredEnergy_pullback)
open RemeshingWhitneyNoDwellGeometry (PointQ)
open WhitneyWriteHaloControlsGeometry WhitneyWriteHaloControlsMatrix

set_option autoImplicit false

def vertex : Fin 9 → PointQ :=
  ![(-2, -2), (2, -2), (2, 2), (-2, 2), (0, -1), (1, 0), (0, 1), (-1, 0), (0, -2)]

def materials : Fin 8 → Tensor :=
  ![!![1, 0; 0, 2], !![28, -29; -29, 121 / 4], !![73 / 4, 3 / 2; 3 / 2, 1],
    !![49, 97 / 2; 97 / 2, 193 / 4], !![1, 1 / 2; 1 / 2, 65 / 4],
    !![217 / 4, -53; -53, 52], !![89 / 4, -5 / 2; -5 / 2, 1],
    !![73, 151 / 2; 151 / 2, 313 / 4]]

def coarse : Mesh 9 16 8 :=
  ⟨vertex,
    ![(0, 1), (0, 3), (0, 4), (0, 7), (1, 2), (1, 4), (1, 5), (2, 3),
      (2, 5), (2, 6), (3, 6), (3, 7), (4, 5), (4, 7), (5, 6), (6, 7)],
    ![![0, 1, 4], ![1, 5, 4], ![1, 2, 5], ![2, 6, 5],
      ![2, 3, 6], ![3, 7, 6], ![3, 0, 7], ![0, 4, 7]], materials⟩

def parent : Fin 9 → Fin 8 := ![0, 1, 2, 3, 4, 5, 6, 7, 0]

def fine : Mesh 9 18 9 :=
  ⟨vertex,
    ![(0, 3), (0, 4), (0, 7), (0, 8), (1, 2), (1, 4), (1, 5), (1, 8),
      (2, 3), (2, 5), (2, 6), (3, 6), (3, 7), (4, 5), (4, 7), (4, 8), (5, 6), (6, 7)],
    ![![0, 8, 4], ![1, 5, 4], ![1, 2, 5], ![2, 6, 5], ![2, 3, 6],
      ![3, 7, 6], ![3, 0, 7], ![0, 4, 7], ![8, 1, 4]], materials ∘ parent⟩

def edgeOwner : Fin 18 → Fin 8 := ![6, 0, 6, 0, 2, 0, 1, 0, 4, 2, 3, 4, 5, 1, 7, 0, 3, 5]

def coarseMass : Mat 16 16 := electricMass coarse
def fineMass : Mat 18 18 := electricMass fine
def coarseCurl : Mat 8 16 := curl coarse
def fineCurl : Mat 9 18 := curl fine
def coarseMagnetic : Mat 8 8 := magneticMass coarse 1
def fineMagnetic : Mat 9 9 := magneticMass fine 1

def inject : Mat 18 16 := electricInjection coarse fine edgeOwner
def injectFlux : Mat 9 8 := magneticInjection coarse fine parent
def sumFlux : Mat 8 9 := fluxSum coarse fine parent
def agglomerate : Mat 16 18 := electricAgglomeration coarse fine

private abbrev Incident {V : Type*} [DecidableEq V] (t : Face V) (e : Edge V) : Prop :=
  ∃ k : Fin 3, edgeSign e (t (localBoundary k).1) (t (localBoundary k).2) ≠ 0

private theorem whitney_eq_zero {V : Type*} [DecidableEq V] (v : V → PointQ) (t : Face V)
    (e : Edge V) (outside : ¬ Incident t e) (x : PointQ) : whitneyQ v t e x = 0 := by
  have zero (k : Fin 3) : edgeSign e (t (localBoundary k).1) (t (localBoundary k).2) = 0 := by
    by_contra nonzero
    exact outside ⟨k, nonzero⟩
  simp only [whitneyQ, zero, zero_smul, Finset.sum_const_zero]

private theorem cell_mass_eq_sparse {V : Type*} [DecidableEq V] (v : V → PointQ)
    (t : Face V) (A : Tensor) (e f : Edge V) :
    cellMass v t A e f = if Incident t e ∧ Incident t f then cellMass v t A e f else 0 := by
  by_cases he : Incident t e
  · by_cases hf : Incident t f
    · simp [he, hf]
    · simp [he, hf, cellMass, whitney_eq_zero v t f hf, applyTensor, affineMass,
        RemeshingWhitneyNoDwellGeometry.affineMass, RemeshingWhitneyNoDwellGeometry.dot]
  · simp [he, cellMass, whitney_eq_zero v t e he, affineMass,
      RemeshingWhitneyNoDwellGeometry.affineMass, RemeshingWhitneyNoDwellGeometry.dot]

private def sparseMass {v e f : ℕ} (m : Mesh v e f) : Mat e e := of fun i j =>
  ∑ k : Fin f, if Incident (m.face k) (m.edge i) ∧ Incident (m.face k) (m.edge j) then
    cellMass m.vertex (m.face k) (m.tensor k) (m.edge i) (m.edge j) else 0

private theorem electric_mass_eq_sparse {v e f : ℕ} (m : Mesh v e f) :
    electricMass m = sparseMass m := by
  ext i j
  simp only [electricMass, sparseMass, of_apply]
  exact Finset.sum_congr rfl fun k _ =>
    cell_mass_eq_sparse m.vertex (m.face k) (m.tensor k) (m.edge i) (m.edge j)

private def sparseInjection : Mat 18 16 := of fun i j =>
  let t := coarse.face (edgeOwner i)
  let e := coarse.edge j
  if Incident t e then inject i j else 0

private theorem inject_eq_sparse : inject = sparseInjection := by
  ext i j
  change inject i j = if Incident (coarse.face (edgeOwner i)) (coarse.edge j) then inject i j else 0
  split
  next => rfl
  next outside => simp [inject, electricInjection, segmentIntegral,
    whitney_eq_zero coarse.vertex _ _ outside, RemeshingWhitneyNoDwellGeometry.dot]

private def injectEntries : Mat 18 16 := of fun i j =>
  let f := fine.edge i
  let e := coarse.edge j
  if f = e then 1
  else if f = (0, 8) then edgeSign e 0 1 / 2
  else if f = (1, 8) then edgeSign e 1 0 / 2
  else if f = (4, 8) then (edgeSign e 4 0 + edgeSign e 4 1) / 2
  else 0

private def agglomerateEntries : Mat 16 18 := of fun i j =>
  let e := coarse.edge i
  let f := fine.edge j
  if e = f then 1
  else if e = (0, 1) then edgeSign f 0 8 - edgeSign f 1 8
  else 0

private theorem inject_entries : inject = injectEntries := by
  rw [inject_eq_sparse]
  ext i j
  suffices ∀ j, sparseInjection i j = injectEntries i j from this j
  fin_cases i <;> decide +kernel

private theorem agglomerate_entries : agglomerate = agglomerateEntries := by
  ext i j
  suffices ∀ j, agglomerate i j = agglomerateEntries i j from this j
  fin_cases i <;> decide +kernel

private def coarseMassEntries : Mat 16 16 :=
  !![11/48, 0, -7/48, 0, 0, 7/48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      0, 23/12, 0, -9/4, 0, 0, 0, 0, 0, 0, 0, 17/12, 0, 0, 0, 0;
      -7/48, 0, 371/24, 503/48, 0, 13/16, 0, 0, 0, 0, 0, 0, 0, 121/48, 0, 0;
      0, -9/4, 503/48, 1331/48, 0, 0, 0, 0, 0, 0, 0, 37/4, 0, -79/48, 0, 0;
      0, 0, 0, 0, 19/12, 0, -7/4, 0, 5/4, 0, 0, 0, 0, 0, 0, 0;
      7/48, 0, 13/16, 0, 0, 20/3, 193/48, 0, 0, 0, 0, 0, 47/48, 0, 0, 0;
      0, 0, 0, 0, -7/4, 193/48, 781/48, 0, 91/12, 0, 0, 0, -29/48, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 17/12, 0, -5/4, 17/12, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 5/4, 0, 91/12, 0, 325/16, 323/48, 0, 0, 0, 0, 67/48, 0;
      0, 0, 0, 0, 0, 0, 0, -5/4, 323/48, 917/48, 27/4, 0, 0, 0, -61/48, 0;
      0, 0, 0, 0, 0, 0, 0, 17/12, 0, 27/4, 319/16, 353/48, 0, 0, 0, 61/48;
      0, 17/12, 0, 37/4, 0, 0, 0, 0, 0, 0, 353/48, 377/16, 0, 0, 0, -79/48;
      0, 0, 0, 0, 0, 47/48, -29/48, 0, 0, 0, 0, 0, 41/48, 0, 0, 0;
      0, 0, 121/48, -79/48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 103/48, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 67/48, -61/48, 0, 0, 0, 0, 67/48, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 61/48, -79/48, 0, 0, 0, 73/48]

private def fineMassEntries : Mat 18 18 :=
  !![23/12, 0, -9/4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17/12, 0, 0, 0, 0, 0;
      0, 703/48, 503/48, -7/24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 121/48, -7/24, 0, 0;
      -9/4, 503/48, 1331/48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37/4, 0, -79/48, 0, 0, 0;
      0, -7/24, 0, 11/24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3/8, 0, 0;
      0, 0, 0, 0, 19/12, 0, -7/4, 0, 0, 5/4, 0, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 281/48, 193/48, -7/24, 0, 0, 0, 0, 0, 47/48, 0, -7/24, 0, 0;
      0, 0, 0, 0, -7/4, 193/48, 781/48, 0, 0, 91/12, 0, 0, 0, -29/48, 0, 0, 0, 0;
      0, 0, 0, 0, 0, -7/24, 0, 11/24, 0, 0, 0, 0, 0, 0, 0, 3/8, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 17/12, 0, -5/4, 17/12, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 5/4, 0, 91/12, 0, 0, 325/16, 323/48, 0, 0, 0, 0, 0, 67/48, 0;
      0, 0, 0, 0, 0, 0, 0, 0, -5/4, 323/48, 917/48, 27/4, 0, 0, 0, 0, -61/48, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 17/12, 0, 27/4, 319/16, 353/48, 0, 0, 0, 0, 61/48;
      17/12, 0, 37/4, 0, 0, 0, 0, 0, 0, 0, 0, 353/48, 377/16, 0, 0, 0, 0, -79/48;
      0, 0, 0, 0, 0, 47/48, -29/48, 0, 0, 0, 0, 0, 0, 41/48, 0, 0, 0, 0;
      0, 121/48, -79/48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 103/48, 0, 0, 0;
      0, -7/24, 0, 3/8, 0, -7/24, 0, 3/8, 0, 0, 0, 0, 0, 0, 0, 25/12, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 67/48, -61/48, 0, 0, 0, 0, 0, 67/48, 0;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 61/48, -79/48, 0, 0, 0, 0, 73/48]

theorem coarse_mass_entries : coarseMass = coarseMassEntries := by
  rw [coarseMass, electric_mass_eq_sparse]
  ext i j
  suffices ∀ j, sparseMass coarse i j = coarseMassEntries i j from this j
  fin_cases i <;> decide +kernel

theorem fine_mass_entries : fineMass = fineMassEntries := by
  rw [fineMass, electric_mass_eq_sparse]
  ext i j
  suffices ∀ j, sparseMass fine i j = fineMassEntries i j from this j
  fin_cases i <;> decide +kernel

/-- Preserve the product while avoiding evaluation of known-zero terms in the replay. -/
private def sparseMul {m n k : ℕ} (A : Mat m n) (B : Mat n k) : Mat m k :=
  of fun i j => ∑ l, if A i l = 0 then 0 else if B l j = 0 then 0 else A i l * B l j

private theorem mul_eq_sparse {m n k : ℕ} (A : Mat m n) (B : Mat n k) :
    A * B = sparseMul A B := by
  ext i j
  simp only [mul_apply, sparseMul, of_apply]
  apply Finset.sum_congr rfl
  intro l _
  by_cases a : A i l = 0 <;> by_cases b : B l j = 0 <;> simp [a, b]

/-- The median and the two boundary subedges are directed toward vertex 8. -/
def detail : Mat 18 2 := of fun e i =>
  if i = 0 then edgeSign (fine.edge e) 4 8
  else edgeSign (fine.edge e) 0 8 + edgeSign (fine.edge e) 1 8

def extract : Mat 2 18 := of fun i e =>
  if i = 0 then detail e 0 + (edgeSign (fine.edge e) 0 4 + edgeSign (fine.edge e) 1 4) / 2
  else detail e 1 / 2

/-- The common projected field of the two details, taken together. -/
def projectedMidpoint : Fin 16 → ℚ :=
  ![0, 5 / 8, -1 / 2, 3 / 8, 3 / 8, -1 / 2, 1 / 4, -1 / 8,
    -1 / 8, 0, 1 / 8, -1 / 4, 3 / 4, 7 / 8, 1 / 8, -3 / 8]

def projected : Mat 16 2 := of fun e i => projectedMidpoint e * if i = 0 then 2 / 3 else 1 / 3

def coarsen : Mat 16 18 := agglomerate + projected * extract

/-- The inner boundary, oriented counterclockwise around the hole. -/
def period : Mat 1 16 := of fun _ e =>
  edgeSign (coarse.edge e) 4 5 + edgeSign (coarse.edge e) 5 6 +
    edgeSign (coarse.edge e) 6 7 + edgeSign (coarse.edge e) 7 4

def midpointGradient : Mat 18 1 := of fun e _ =>
  (if (fine.edge e).2 = 8 then 1 else 0) - (if (fine.edge e).1 = 8 then 1 else 0)

def coarseGradient : Mat 16 9 := of fun e v =>
  (if (coarse.edge e).2 = v then 1 else 0) - (if (coarse.edge e).1 = v then 1 else 0)

theorem midpoint_and_areas :
    vertex 8 = (1 / 2 : ℚ) • (vertex 0 + vertex 1) ∧
      (∀ i, 0 < triangleDet (facePoints coarse i)) ∧
      (∀ i, triangleDet (facePoints fine i) =
        (if parent i = 0 then 1 / 2 else 1) * triangleDet (facePoints coarse (parent i))) ∧
      (∀ i, parent i ≠ 0 → fine.face i = coarse.face (parent i)) := by decide +kernel

theorem materials_positive (i : Fin 8) : (realMat (materials i)).PosDef := by
  let upper (j : Fin 8) : Mat 2 2 := !![1, materials j 0 1 / materials j 0 0; 0, 1]
  let diag (j : Fin 8) : Fin 2 → ℚ :=
    ![materials j 0 0, materials j 1 1 - materials j 0 1 ^ 2 / materials j 0 0]
  have factor : ∀ j, materials j = (upper j)ᵀ * diagonal (diag j) * upper j := by
    decide +kernel
  have lower : ∀ j i k, k < i → upper j i k = 0 := by decide +kernel
  have ones : ∀ j i, upper j i i = 1 := by decide +kernel
  have positive : ∀ j k, 0 < diag j k := by decide +kernel
  exact realPosDef_of_unit_upper_factor (factor i) (lower i) (ones i) (positive i)

theorem detail_coordinates :
    agglomerate * inject = 1 ∧ agglomerate * detail = 0 ∧
      extract * inject = 0 ∧ extract * detail = 1 ∧
      inject * agglomerate + detail * extract = 1 := by
  rw [inject_entries, agglomerate_entries]
  decide +kernel

theorem electric_incidence :
    coarseCurl * agglomerate = sumFlux * fineCurl ∧ fineCurl * inject = injectFlux * coarseCurl := by
  rw [inject_entries, agglomerate_entries]
  decide +kernel

theorem projected_curl : coarseCurl * projected = 0 := by decide +kernel

theorem projected_period : period * projected = !![-1 / 4, -1 / 8] := by decide +kernel

theorem midpoint_period :
    agglomerate * midpointGradient = 0 ∧ fineCurl * midpointGradient = 0 ∧
      period * (coarsen * midpointGradient) = !![-3 / 8] := by
  rw [coarsen, agglomerate_entries]
  decide +kernel

theorem midpoint_coarsening_not_exact :
    ¬ ∃ u : Mat 9 1, coarsen * midpointGradient = coarseGradient * u := by
  rintro ⟨u, gradient⟩
  have telescopes : period * coarseGradient = 0 := by decide +kernel
  have observed := midpoint_period.2.2
  rw [gradient, ← Matrix.mul_assoc period coarseGradient u, telescopes, Matrix.zero_mul] at observed
  have contradiction : (0 : ℚ) = -3 / 8 := congrArg (fun m : Mat 1 1 => m 0 0) observed
  norm_num at contradiction

theorem magnetic_assembly :
    pullback injectFlux fineMagnetic = coarseMagnetic ∧
      sumFlux * injectFlux = 1 ∧ coarseMagnetic * sumFlux = injectFluxᵀ * fineMagnetic := by
  decide +kernel

theorem projected_residual : coarseMass * projected = injectᵀ * fineMass * detail := by
  rw [coarse_mass_entries, fine_mass_entries, inject_entries]
  decide +kernel

theorem injection_isometry : pullback inject fineMass = coarseMass := by
  rw [coarse_mass_entries, fine_mass_entries, inject_entries, pullback, Matrix.mul_assoc,
    mul_eq_sparse injectEntriesᵀ, mul_eq_sparse fineMassEntries injectEntries]
  ext i j
  suffices ∀ j, sparseMul injectEntriesᵀ (sparseMul fineMassEntries injectEntries) i j =
    coarseMassEntries i j from this j
  fin_cases i <;> decide +kernel

theorem coarsen_reproduces : coarsen * inject = 1 := by
  rw [coarsen, Matrix.add_mul, Matrix.mul_assoc projected, detail_coordinates.2.2.1,
    Matrix.mul_zero, add_zero, detail_coordinates.1]

theorem coarsen_curl : coarseCurl * coarsen = sumFlux * fineCurl := by
  rw [coarsen, Matrix.mul_add, ← Matrix.mul_assoc coarseCurl projected, projected_curl,
    Matrix.zero_mul, add_zero, electric_incidence.1]

def detailMetric : Mat 2 2 := !![43 / 36, 11 / 36; 11 / 36, 25 / 36]

private def residual : Mat 18 2 := detail - inject * projected

private theorem split : inject * coarsen + residual * extract = 1 := by
  calc
    _ = inject * agglomerate + detail * extract := by
      simp only [coarsen, residual, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    _ = 1 := detail_coordinates.2.2.2.2

private theorem inject_residual : injectᵀ * fineMass * residual = 0 := by
  have isometry : injectᵀ * fineMass * inject = coarseMass := injection_isometry
  rw [residual, Matrix.mul_sub, ← Matrix.mul_assoc (injectᵀ * fineMass) inject projected,
    isometry, projected_residual, sub_self]

theorem coarsen_adjoint : coarseMass * coarsen = injectᵀ * fineMass := by
  have isometry : injectᵀ * fineMass * inject = coarseMass := injection_isometry
  calc
    _ = (injectᵀ * fineMass * inject) * coarsen := by rw [isometry]
    _ = injectᵀ * fineMass * (inject * coarsen + residual * extract) := by
      rw [Matrix.mul_add, ← Matrix.mul_assoc (injectᵀ * fineMass),
        ← Matrix.mul_assoc (injectᵀ * fineMass), inject_residual, Matrix.zero_mul, add_zero]
    _ = _ := by rw [split, Matrix.mul_one]

private theorem residual_inject : residualᵀ * fineMass * inject = 0 := by
  have symmetry : fineMassᵀ = fineMass := by rw [fine_mass_entries]; decide +kernel
  simpa only [transpose_mul, transpose_transpose, transpose_zero, symmetry, Matrix.mul_assoc]
    using congrArg Matrix.transpose inject_residual

private theorem residual_gram : residualᵀ * fineMass * residual = detailMetric := by
  have term : (projectedᵀ * injectᵀ) * fineMass * detail = projectedᵀ * coarseMass * projected := by
    calc
      _ = projectedᵀ * (injectᵀ * fineMass * detail) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← projected_residual, Matrix.mul_assoc]
  calc
    _ = residualᵀ * fineMass * (detail - inject * projected) := rfl
    _ = residualᵀ * fineMass * detail := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc (residualᵀ * fineMass) inject projected,
        residual_inject, Matrix.zero_mul, sub_zero]
    _ = detailᵀ * fineMass * detail - projectedᵀ * coarseMass * projected := by
      rw [residual, transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.sub_mul, term]
    _ = detailMetric := by
      rw [fine_mass_entries, coarse_mass_entries]
      decide +kernel

private theorem sandwich {m n k r : ℕ} (A : Mat m n) (B : Mat n r)
    (H : Mat m m) (C : Mat m k) (D : Mat k r) :
    (A * B)ᵀ * H * (C * D) = Bᵀ * (Aᵀ * H * C) * D := by
  simp only [transpose_mul, Matrix.mul_assoc]

theorem electric_defect_factor :
    fineMass - pullback coarsen coarseMass = pullback extract detailMetric := by
  have isometry : injectᵀ * fineMass * inject = coarseMass := injection_isometry
  have expansion : fineMass = pullback coarsen coarseMass + pullback extract detailMetric := by
    calc
      fineMass = pullback (inject * coarsen + residual * extract) fineMass := by
        rw [split]
        simp [pullback]
      _ = _ := by
        simp only [pullback, transpose_add, Matrix.add_mul, Matrix.mul_add, sandwich, isometry,
          inject_residual, residual_inject, residual_gram, Matrix.mul_zero, Matrix.zero_mul,
          add_zero, zero_add]
  rw [expansion]
  abel

def fluxDifference : Mat 1 9 := of fun _ k => if k = 0 then 1 else if k = 8 then -1 else 0

theorem magnetic_defect_factor :
    fineMagnetic - pullback sumFlux coarseMagnetic = pullback fluxDifference !![1 / 2] := by
  decide +kernel

theorem electric_unit_gain (x : Fin 18 → ℝ) :
    squaredEnergy (realMat coarseMass) (realMat coarsen *ᵥ x) ≤
      squaredEnergy (realMat fineMass) x := by
  have metric : (realMat detailMetric).PosDef :=
    realPosDef_of_unit_upper_factor (U := !![1, 11 / 43; 0, 1]) (d := ![43 / 36, 53 / 86])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply sub_nonneg.mp
  rw [factor_energy_defect electric_defect_factor]
  simpa only [squaredEnergy, star_trivial] using
    metric.posSemidef.dotProduct_mulVec_nonneg (realMat extract *ᵥ x)

theorem magnetic_unit_gain (x : Fin 9 → ℝ) :
    squaredEnergy (realMat coarseMagnetic) (realMat sumFlux *ᵥ x) ≤
      squaredEnergy (realMat fineMagnetic) x := by
  have metric : (realMat (!![1 / 2] : Mat 1 1)).PosDef :=
    realPosDef_of_unit_upper_factor (U := 1) (d := ![1 / 2])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply sub_nonneg.mp
  rw [factor_energy_defect magnetic_defect_factor]
  simpa only [squaredEnergy, star_trivial] using
    metric.posSemidef.dotProduct_mulVec_nonneg (realMat fluxDifference *ᵥ x)

/-- The fine cycle uses the same directed inner edge segments as the coarse cycle. -/
def finePeriod : Mat 1 18 := of fun _ e =>
  edgeSign (fine.edge e) 4 5 + edgeSign (fine.edge e) 5 6 +
    edgeSign (fine.edge e) 6 7 + edgeSign (fine.edge e) 7 4

theorem period_nested : finePeriod = period * agglomerate := by
  rw [agglomerate_entries]
  decide +kernel

private def writable : Finset (Fin 16) := {0, 2, 5, 12, 13}

/-- The diagonal keeps the unchanged edges incident to a face outside radius one. -/
def radiusOneCopies : Mat 16 16 := diagonal fun e => if e ∈ writable then 0 else 1

theorem radius_one_mask : radiusOneCopies = diagonal (fun e =>
    if ∃ i : Fin 8, coarseCurl i e ≠ 0 ∧ i ≠ 0 ∧
      ¬ (∃ side : Fin 16, coarseCurl 0 side ≠ 0 ∧ coarseCurl i side ≠ 0) then 1 else 0) := by
  funext e
  fin_cases e <;> decide +kernel

def radiusOneCopyBudget : ℚ := 99924 / 230603

private def copyLift : Mat 16 2 := of fun e i =>
  let write : Fin 16 → ℚ := ![896, 0, -592, 0, 0, -1488, 0, 0, 0, 0, 0, 0, 1488, 592, 0, 0]
  (write e / 4351 - projectedMidpoint e) * if i = 0 then 2 / 3 else 1 / 3

private def slackRow : Mat 1 2 := !![7, -13]
private def slackMetric : Mat 1 1 := !![4542 / (4351 * 954)]

private theorem copy_slack :
    radiusOneCopyBudget • detailMetric - pullback copyLift coarseMass = pullback slackRow slackMetric := by
  rw [coarse_mass_entries]
  decide +kernel

private theorem copy_energy (d : Fin 2 → ℚ) :
    squaredEnergy coarseMass (copyLift *ᵥ d) ≤ radiusOneCopyBudget * squaredEnergy detailMetric d := by
  have equality := congrArg (squaredEnergy · d) copy_slack
  have expansion : squaredEnergy (radiusOneCopyBudget • detailMetric - pullback copyLift coarseMass) d =
      radiusOneCopyBudget * squaredEnergy detailMetric d - squaredEnergy (pullback copyLift coarseMass) d := by
    simp only [squaredEnergy, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
  rw [expansion, squaredEnergy_pullback, squaredEnergy_pullback] at equality
  have positive : 0 ≤ squaredEnergy slackMetric (slackRow *ᵥ d) := by
    let y := (slackRow *ᵥ d) 0
    have square : 0 ≤ (4542 / (4351 * 954) : ℚ) * (y * y) :=
      mul_nonneg (by norm_num) (mul_self_nonneg y)
    simpa [squaredEnergy, slackMetric, Matrix.mulVec, dotProduct, y,
      mul_assoc, mul_comm, mul_left_comm] using square
  apply sub_nonneg.mp
  rw [equality]
  exact positive

/-- The closed writable direction of zero period at radius one. -/
private def periodPreservingDirection : Fin 16 → ℚ :=
  ![0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0]

private theorem radius_one_zero_period_variation (v : Fin 16 → ℚ)
    (closed : coarseCurl *ᵥ v = 0) (copies : radiusOneCopies *ᵥ v = 0)
    (zeroPeriod : period *ᵥ v = 0) : v = v 2 • periodPreservingDirection := by
  have protected_eq (e : Fin 16) (h : e ∉ writable) : v e = 0 := by
    simpa [radiusOneCopies, mulVec_diagonal, h] using congrFun copies e
  have row0 : (fun e => coarseCurl 0 e) = ![1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :=
    by decide +kernel
  have row1 : (fun e => coarseCurl 1 e) = ![0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0] :=
    by decide +kernel
  have row7 : (fun e => coarseCurl 7 e) = ![0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] :=
    by decide +kernel
  have cycle : (fun e => period 0 e) = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1] :=
    by decide +kernel
  have face0 : (fun e => coarseCurl 0 e) ⬝ᵥ v = 0 := congrFun closed 0
  have face1 : (fun e => coarseCurl 1 e) ⬝ᵥ v = 0 := congrFun closed 1
  have face7 : (fun e => coarseCurl 7 e) ⬝ᵥ v = 0 := congrFun closed 7
  have around : (fun e => period 0 e) ⬝ᵥ v = 0 := congrFun zeroPeriod 0
  simp only [row0, row1, row7, cycle, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, zero_mul, one_mul, neg_mul, add_zero, zero_add]
    at face0 face1 face7 around
  change v 0 + (-v 2 + v 5) = 0 at face0
  change -v 5 + (v 6 + -v 12) = 0 at face1
  change v 2 + (-v 3 + v 13) = 0 at face7
  change v 12 + (-v 13 + (v 14 + v 15)) = 0 at around
  have v3 := protected_eq 3 (by decide +kernel)
  have v6 := protected_eq 6 (by decide +kernel)
  have v14 := protected_eq 14 (by decide +kernel)
  have v15 := protected_eq 15 (by decide +kernel)
  have v0 : v 0 = 0 := by linarith
  have v5 : v 5 = v 2 := by linarith
  have v12 : v 12 = -v 2 := by linarith
  have v13 : v 13 = -v 2 := by linarith
  funext e
  by_cases inside : e ∈ writable
  · simp only [writable, Finset.mem_insert, Finset.mem_singleton] at inside
    rcases inside with h | h | h | h | h <;> subst e <;>
      simp [periodPreservingDirection, Pi.smul_apply, smul_eq_mul, v0, v5, v12, v13]
  · have direction : periodPreservingDirection e = 0 := by
      have checked : ∀ e, e ∉ writable → periodPreservingDirection e = 0 := by decide +kernel
      exact checked e inside
    simp [protected_eq e inside, Pi.smul_apply, direction]

private def separatingDetail : Fin 2 → ℚ := ![13, 7]

private theorem preserving_energy (t : ℚ) :
    squaredEnergy coarseMass (t • periodPreservingDirection - (11 : ℚ) • projectedMidpoint) =
      79 / 4 * t ^ 2 + 88 * t + 242 := by
  have hh : periodPreservingDirection ⬝ᵥ (coarseMass *ᵥ periodPreservingDirection) = 79 / 4 := by
    rw [coarse_mass_entries]
    decide +kernel
  have hp : periodPreservingDirection ⬝ᵥ (coarseMass *ᵥ projectedMidpoint) = -4 := by
    rw [coarse_mass_entries]
    decide +kernel
  have ph : projectedMidpoint ⬝ᵥ (coarseMass *ᵥ periodPreservingDirection) = -4 := by
    rw [coarse_mass_entries]
    decide +kernel
  have pp : projectedMidpoint ⬝ᵥ (coarseMass *ᵥ projectedMidpoint) = 2 := by
    rw [coarse_mass_entries]
    decide +kernel
  simp only [squaredEnergy, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct,
    dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hh, hp, ph, pp]
  ring

/-- The radius-one detail budget, with exactly the original closedness and copy rows. -/
def radiusOneAdmits (L : Mat 16 2) : Prop :=
  coarseCurl * L = 0 ∧ radiusOneCopies * (L + projected) = 0 ∧
    ∀ d, squaredEnergy coarseMass (L *ᵥ d) ≤ radiusOneCopyBudget * squaredEnergy detailMetric d

/-- The same budget admits exterior copies and excludes adding the signed period equation. -/
theorem radius_one_period_budget_separates :
    (∃ L, radiusOneAdmits L) ∧
      ¬ ∃ L, radiusOneAdmits L ∧ period * L = finePeriod * detail - period * projected := by
  refine ⟨⟨copyLift, ?_, ?_, copy_energy⟩, ?_⟩
  · decide +kernel
  · decide +kernel
  · rintro ⟨L, ⟨closed, copies, bounded⟩, signed⟩
    have zero : finePeriod * detail = 0 := by decide +kernel
    have projectedValue : projected *ᵥ separatingDetail = (11 : ℚ) • projectedMidpoint := by
      decide +kernel
    have detailCost : squaredEnergy detailMetric separatingDetail = 583 / 2 := by decide +kernel
    let correction := (L + projected) *ᵥ separatingDetail
    have circle : coarseCurl *ᵥ correction = 0 := by
      simp [correction, mulVec_mulVec, Matrix.mul_add, closed, projected_curl]
    have copy : radiusOneCopies *ᵥ correction = 0 := by
      simp [correction, mulVec_mulVec, copies]
    have periodZero : period *ᵥ correction = 0 := by
      simp [correction, mulVec_mulVec, Matrix.mul_add, signed, zero]
    have variation := radius_one_zero_period_variation correction circle copy periodZero
    have lifted : L *ᵥ separatingDetail =
        correction 2 • periodPreservingDirection - (11 : ℚ) • projectedMidpoint :=
      eq_sub_iff_add_eq.mpr (by simpa only [correction, add_mulVec, projectedValue] using variation)
    have bound := bounded separatingDetail
    rw [lifted, preserving_energy, detailCost] at bound
    norm_num [radiusOneCopyBudget] at bound
    nlinarith only [bound, sq_nonneg (correction 2 + 176 / 79)]

private theorem fine_energy_split (x : Fin 18 → ℚ) : squaredEnergy fineMass x =
    squaredEnergy coarseMass (coarsen *ᵥ x) + squaredEnergy detailMetric (extract *ᵥ x) := by
  have factor := congrArg (squaredEnergy · x) electric_defect_factor
  have expansion : squaredEnergy (fineMass - pullback coarsen coarseMass) x =
      squaredEnergy fineMass x - squaredEnergy (pullback coarsen coarseMass) x := by
    simp only [squaredEnergy, Matrix.sub_mulVec, dotProduct_sub]
  rw [expansion, squaredEnergy_pullback, squaredEnergy_pullback] at factor
  linarith

private theorem energy_smul {n : ℕ} (H : Mat n n) (t : ℚ) (x : Fin n → ℚ) :
    squaredEnergy H (t • x) = t ^ 2 * squaredEnergy H x := by
  simp only [squaredEnergy, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

private theorem necessary_detail_budget (R : Mat 16 18) (reproduces : R * inject = 1)
    (gain : ∀ x, squaredEnergy coarseMass (R *ᵥ x) ≤
      (1 + radiusOneCopyBudget) * squaredEnergy fineMass x) (d : Fin 2 → ℚ) :
    squaredEnergy coarseMass ((R * detail - projected) *ᵥ d) ≤
      radiusOneCopyBudget * squaredEnergy detailMetric d := by
  let L := R * detail - projected
  let v := L *ᵥ d
  let t := radiusOneCopyBudget⁻¹
  let x := inject *ᵥ (t • v) + residual *ᵥ d
  have projects : coarsen * detail = projected := by
    rw [coarsen, Matrix.add_mul, Matrix.mul_assoc projected, detail_coordinates.2.1,
      detail_coordinates.2.2.2.1, Matrix.mul_one, zero_add]
  have projection : coarsen * residual = 0 := by
    change coarsen * (detail - inject * projected) = 0
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, coarsen_reproduces, Matrix.one_mul,
      projects, sub_self]
  have extracts : extract * residual = 1 := by
    change extract * (detail - inject * projected) = 1
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, detail_coordinates.2.2.1,
      Matrix.zero_mul, sub_zero, detail_coordinates.2.2.2.1]
  have writerResidual : R * residual = L := by
    change R * (detail - inject * projected) = L
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, reproduces, Matrix.one_mul]
  have base : coarsen *ᵥ x = t • v := by
    simp only [x, mulVec_add, mulVec_mulVec, coarsen_reproduces, one_mulVec, projection,
      zero_mulVec, add_zero]
  have extracted : extract *ᵥ x = d := by
    simp only [x, mulVec_add, mulVec_mulVec, detail_coordinates.2.2.1, zero_mulVec, extracts,
      one_mulVec, zero_add]
  have applied : R *ᵥ x = (t + 1) • v := by
    simp only [x, mulVec_add, mulVec_mulVec, reproduces, one_mulVec, writerResidual, add_smul,
      one_smul, v]
  have bound := gain x
  rw [applied, fine_energy_split, base, extracted, energy_smul, energy_smul] at bound
  change squaredEnergy coarseMass v ≤ radiusOneCopyBudget * squaredEnergy detailMetric d
  norm_num [t, radiusOneCopyBudget] at bound ⊢
  linarith only [bound]

/-- The radius-one copy budget rules out every signed period-preserving linear writer. -/
theorem radius_one_signed_writer_refused (R : Mat 16 18) (reproduces : R * inject = 1)
    (circulates : coarseCurl * R = sumFlux * fineCurl)
    (copies : radiusOneCopies * R = radiusOneCopies * agglomerate)
    (preserves : period * R = finePeriod)
    (gain : ∀ x, squaredEnergy coarseMass (R *ᵥ x) ≤
      (1 + radiusOneCopyBudget) * squaredEnergy fineMass x) : False := by
  refine radius_one_period_budget_separates.2 ⟨R * detail - projected, ⟨?_, ?_,
    necessary_detail_budget R reproduces gain⟩, ?_⟩
  · rw [Matrix.mul_sub, ← Matrix.mul_assoc, circulates, ← electric_incidence.1,
      Matrix.mul_assoc, detail_coordinates.2.1, Matrix.mul_zero, projected_curl, sub_self]
  · rw [sub_add_cancel, ← Matrix.mul_assoc, copies, Matrix.mul_assoc, detail_coordinates.2.1,
      Matrix.mul_zero]
  · rw [Matrix.mul_sub, ← Matrix.mul_assoc, preserves]

#print axioms Max.RemeshingWhitneyAnnulusPeriod.projected_residual
#print axioms Max.RemeshingWhitneyAnnulusPeriod.midpoint_period
#print axioms Max.RemeshingWhitneyAnnulusPeriod.midpoint_coarsening_not_exact
#print axioms Max.RemeshingWhitneyAnnulusPeriod.electric_unit_gain
#print axioms Max.RemeshingWhitneyAnnulusPeriod.magnetic_unit_gain
#print axioms Max.RemeshingWhitneyAnnulusPeriod.radius_one_period_budget_separates
#print axioms Max.RemeshingWhitneyAnnulusPeriod.radius_one_signed_writer_refused

end Max.RemeshingWhitneyAnnulusPeriod
