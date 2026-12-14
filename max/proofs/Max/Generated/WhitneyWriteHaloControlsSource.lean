import Max.Whitney.WhitneyWriteHaloControlsGeometry

/-!
# The elementary source of the Whitney write-halo tensor strip

The apex is at the origin, and the old boundary edge lies at x = -1.
Parent edge coordinates are apex to upper, apex to lower, and lower to upper.
Fine edge coordinates keep the two apex edges, followed by the apex, upper,
and lower edges directed toward the midpoint. Children inherit material 2I.
-/

namespace Max.WhitneyWriteHaloControlsSource

open Matrix MeasureTheory
open RemeshingWhitneyControls (Mat realMat squaredEnergy)
open RemeshingWhitneyNoDwellGeometry (Point PointQ point dot affineInterpolation)
open WhitneyWriteHaloControlsGeometry

set_option autoImplicit false

def vertices : Fin 4 → PointQ := ![(0, 0), (-1, -1 / 2), (-1, 1 / 2), (-1, 0)]

def coarse : Mesh 4 3 1 :=
  ⟨vertices, ![(0, 2), (0, 1), (1, 2)], ![![0, 2, 1]], fun _ => 2 • (1 : Tensor)⟩

def fine : Mesh 4 5 2 :=
  ⟨vertices, ![(0, 2), (0, 1), (0, 3), (2, 3), (1, 3)], ![![0, 2, 3], ![0, 3, 1]],
    fun _ => 2 • (1 : Tensor)⟩

def coarseMass : Mat 3 3 := electricMass coarse
def fineMass : Mat 5 5 := electricMass fine
def coarseCurl : Mat 1 3 := curl coarse
def fineCurl : Mat 2 5 := curl fine
def coarseMagnetic : Mat 1 1 := magneticMass coarse (1 / 2)
def fineMagnetic : Mat 2 2 := magneticMass fine (1 / 2)
def inject : Mat 5 3 := electricInjection coarse fine (fun _ => 0)
def injectFlux : Mat 2 1 := magneticInjection coarse fine (fun _ => 0)
def sumFlux : Mat 1 2 := fluxSum coarse fine (fun _ => 0)
def agglomerate : Mat 3 5 := electricAgglomeration coarse fine

/-- The two modes are the median and the equal pair of inward boundary subedges. -/
def detail : Mat 5 2 := !![0, 0; 0, 0; 1, 0; 0, 1; 0, 1]

def extract : Mat 2 5 := !![-1 / 2, -1 / 2, 1, 0, 0; 0, 0, 0, 1 / 2, 1 / 2]

def brokenField : PointQ := (-1, 0)
def load : Mat 3 1 :=
  of fun i _ => constantMoment vertices (coarse.face 0) (coarse.tensor 0) (coarse.edge i) brokenField

def alpha : Mat 1 2 := !![2 / 3, 1 / 3]

theorem oriented_areas :
    triangleDet (facePoints coarse 0) = 1 ∧
      ∀ i, triangleDet (facePoints fine i) = 1 / 2 := by decide +kernel

theorem brokenField_is_negative_apex_gradient :
    brokenField = -gradient (facePoints coarse 0) 0 := by decide +kernel

theorem coarse_mass_entries :
    coarseMass = !![11 / 24, 1 / 24, 1 / 8; 1 / 24, 11 / 24, -1 / 8; 1 / 8, -1 / 8, 13 / 24] :=
  by decide +kernel

theorem fine_mass_entries :
    fineMass = !![5 / 12, 0, -1 / 4, -1 / 4, 0; 0, 5 / 12, -1 / 4, 0, -1 / 4;
      -1 / 4, -1 / 4, 7 / 6, 5 / 12, 5 / 12; -1 / 4, 0, 5 / 12, 13 / 12, 0;
      0, -1 / 4, 5 / 12, 0, 13 / 12] := by decide +kernel

theorem inject_entries :
    inject = !![1, 0, 0; 0, 1, 0; 1 / 2, 1 / 2, 0; 0, 0, -1 / 2; 0, 0, 1 / 2] :=
  by decide +kernel

theorem agglomerate_entries : agglomerate = !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, -1, 1] :=
  by decide +kernel

theorem curl_entries :
    coarseCurl = !![1, -1, -1] ∧ fineCurl = !![1, 0, -1, 1, 0; 0, -1, 1, 0, -1] :=
  by decide +kernel

theorem load_entries : load = !![1 / 2; 1 / 2; 0] := by decide +kernel

theorem integral_load (i : Fin 3) :
    (∫ x in carrier (facePoints coarse 0), dot (whitney vertices (coarse.face 0) (coarse.edge i) x)
      (applyTensor (realMat (coarse.tensor 0)) (point brokenField))) = (load i 0 : ℝ) :=
  integral_constantMoment vertices (coarse.face 0) (coarse.tensor 0) (coarse.edge i) brokenField
    (by change triangleDet (facePoints coarse 0) ≠ 0; rw [oriented_areas.1]; norm_num)

theorem magnetic_entries :
    coarseMagnetic = !![1] ∧ fineMagnetic = !![2, 0; 0, 2] ∧
      injectFlux = !![1 / 2; 1 / 2] ∧ sumFlux = !![1, 1] := by decide +kernel

theorem inject_gram : injectᵀ * fineMass * inject = coarseMass := by
  rw [inject_entries, fine_mass_entries, coarse_mass_entries]
  decide +kernel

theorem detail_load : injectᵀ * fineMass * detail = load * alpha := by
  rw [inject_entries, fine_mass_entries, load_entries]
  decide +kernel

theorem detail_gram : detailᵀ * fineMass * detail = !![7 / 6, 5 / 6; 5 / 6, 13 / 6] := by
  rw [fine_mass_entries]
  decide +kernel

theorem detail_coordinates :
    agglomerate * inject = 1 ∧ agglomerate * detail = 0 ∧
      extract * inject = 0 ∧ extract * detail = 1 ∧
      inject * agglomerate + detail * extract = 1 := by
  rw [inject_entries, agglomerate_entries]
  decide +kernel

theorem curl_agglomerate : coarseCurl * agglomerate = sumFlux * fineCurl := by
  rw [curl_entries.1, curl_entries.2, agglomerate_entries, magnetic_entries.2.2.2]
  decide +kernel

theorem curl_inject : fineCurl * inject = injectFlux * coarseCurl := by
  rw [curl_entries.1, curl_entries.2, inject_entries, magnetic_entries.2.2.1]
  decide +kernel

theorem magnetic_gram : injectFluxᵀ * fineMagnetic * injectFlux = coarseMagnetic := by
  rw [magnetic_entries.1, magnetic_entries.2.1, magnetic_entries.2.2.1]
  decide +kernel

theorem magnetic_adjoint : coarseMagnetic * sumFlux = injectFluxᵀ * fineMagnetic := by
  rw [magnetic_entries.1, magnetic_entries.2.1, magnetic_entries.2.2.1, magnetic_entries.2.2.2]
  decide +kernel

theorem magnetic_defect (x : Fin 2 → ℝ) :
    squaredEnergy (realMat fineMagnetic) x -
      squaredEnergy (realMat coarseMagnetic) (realMat sumFlux *ᵥ x) = (x 0 - x 1) ^ 2 := by
  rw [magnetic_entries.1, magnetic_entries.2.1, magnetic_entries.2.2.2]
  norm_num [realMat, squaredEnergy, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem restriction_samples (k : Fin 2) (j : Fin 3) (v : Fin 3) :
    whitneyQ vertices (coarse.face 0) (coarse.edge j) (facePoints fine k v) =
      ∑ i : Fin 5, inject i j • whitneyQ vertices (fine.face k) (fine.edge i) (facePoints fine k v) := by
  rw [inject_entries]
  revert k j v
  decide +kernel

/-- Injection is equality of the parent field and its child Whitney reconstruction. -/
theorem restriction_on_child (k : Fin 2) (j : Fin 3) (x : Point) :
    whitney vertices (coarse.face 0) (coarse.edge j) (chart (facePoints fine k) x) =
      ∑ i : Fin 5, (inject i j : ℝ) •
        whitney vertices (fine.face k) (fine.edge i) (chart (facePoints fine k) x) := by
  have sample (v : Fin 3) :
      point (whitneyQ vertices (coarse.face 0) (coarse.edge j) (facePoints fine k v)) =
        ∑ i : Fin 5, (inject i j : ℝ) •
          point (whitneyQ vertices (fine.face k) (fine.edge i) (facePoints fine k v)) := by
    rw [restriction_samples]
    ext <;> simp [point, Prod.fst_sum, Prod.snd_sum]
  simp only [whitney_interpolation, affineInterpolation, sample, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

private def relabeledFine : Mesh 4 5 2 :=
  ⟨![vertices 2, vertices 1, vertices 0, vertices 3],
    ![(2, 0), (2, 1), (2, 3), (0, 3), (1, 3)], ![![2, 0, 3], ![2, 3, 1]], fine.tensor⟩

/-- Swapping the apex and upper vertex labels leaves all physical edges and both electric maps intact. -/
theorem independent_vertex_relabeling :
    relabeledFine.edge 0 = (fine.edge 0).swap ∧
      (∀ i, (relabeledFine.vertex (relabeledFine.edge i).1, relabeledFine.vertex (relabeledFine.edge i).2) =
        (fine.vertex (fine.edge i).1, fine.vertex (fine.edge i).2)) ∧
      electricInjection coarse relabeledFine (fun _ => 0) = inject ∧
      electricAgglomeration coarse relabeledFine = agglomerate := by decide +kernel

private def reversedFine : Mesh 4 5 2 := { fine with face := ![![0, 3, 2], ![0, 3, 1]] }

/-- Flipping the upper child reverses its magnetic coordinate and keeps both curl diagrams commuting. -/
theorem reversed_child_flux_transfer :
    let I := electricInjection coarse reversedFine (fun _ => 0)
    let A := electricAgglomeration coarse reversedFine
    let J := magneticInjection coarse reversedFine (fun _ => 0)
    let O := fluxSum coarse reversedFine (fun _ => 0)
    reversedFine.edge = fine.edge ∧ I = inject ∧ A = agglomerate ∧
      J = !![-1 / 2; 1 / 2] ∧ O = !![-1, 1] ∧
      curl reversedFine * I = J * coarseCurl ∧ coarseCurl * A = O * curl reversedFine :=
  by decide +kernel

end Max.WhitneyWriteHaloControlsSource

/-- info: 'Max.WhitneyWriteHaloControlsSource.integral_load' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyWriteHaloControlsSource.integral_load

/-- info: 'Max.WhitneyWriteHaloControlsSource.restriction_on_child' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyWriteHaloControlsSource.restriction_on_child

/-- info: 'Max.WhitneyWriteHaloControlsSource.detail_load' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyWriteHaloControlsSource.detail_load
