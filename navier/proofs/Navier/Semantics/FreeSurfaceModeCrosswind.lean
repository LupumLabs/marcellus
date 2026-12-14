import Navier.Semantics.FreeSurfaceModeWeakUniqueness
import Navier.Semantics.FreeSurfaceModeTraction

/-! Crosswind invariance at one nonzero horizontal mode.

Each phase carries a poloidal coordinate `d 0` (normal and longitudinal motion)
and a transverse coordinate `d 1` (toroidal motion across the wavevector). The
kinetic and strain weights have no mixed term, the normal trace reads only
`d 0`, and the pivot and coupled form are block diagonal. A load annihilating
every poloidal test therefore leaves the height and the poloidal velocity of the
continuous energy trace unchanged. -/

namespace Navier.Semantics.FreeSurfaceModeCrosswind

open Set Filter MeasureTheory FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceCellCertificate
open FreeSurfaceModeFamily FreeSurfaceModeStateSpace FreeSurfaceModeTraction
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative formPivot formPivot_apply)
open FreeSurfaceModeWeakSolution (evolutionRhs)
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-! ### Coordinate projections on one phase -/

/-- Keeps the poloidal coordinate `d 0`, drops `d 1`. -/
def poloidalData : Data →L[ℝ] Data :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => L2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi
      (![PiLp.proj 2 (fun _ : Fin 2 => L2) 0, 0] : Fin 2 → Data →L[ℝ] L2))

/-- Keeps the transverse coordinate `d 1`, drops `d 0`. -/
def transverseData : Data →L[ℝ] Data :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => L2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi
      (![0, PiLp.proj 2 (fun _ : Fin 2 => L2) 1] : Fin 2 → Data →L[ℝ] L2))

theorem poloidalData_zero (d : Data) : poloidalData d 0 = d 0 := rfl
theorem poloidalData_one (d : Data) : poloidalData d 1 = 0 := rfl
theorem transverseData_zero (d : Data) : transverseData d 0 = 0 := rfl
theorem transverseData_one (d : Data) : transverseData d 1 = d 1 := rfl

private theorem data_ext {d e : Data} (first : d 0 = e 0) (second : d 1 = e 1) : d = e := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact first
  · exact second

theorem poloidalData_add_transverseData (d : Data) : poloidalData d + transverseData d = d :=
  data_ext (add_zero (d 0)) (zero_add (d 1))

theorem poloidalData_poloidalData (d : Data) : poloidalData (poloidalData d) = poloidalData d :=
  data_ext rfl rfl
theorem transverseData_transverseData (d : Data) :
    transverseData (transverseData d) = transverseData d := data_ext rfl rfl
theorem transverseData_poloidalData (d : Data) : transverseData (poloidalData d) = 0 :=
  data_ext rfl rfl
theorem poloidalData_transverseData (d : Data) : poloidalData (transverseData d) = 0 :=
  data_ext rfl rfl

/-- The vertical primitive acts coordinatewise, so it preserves both sectors. -/
theorem primitiveData_poloidalData (d : Data) :
    FreeSurfaceHilbert.primitiveData (poloidalData d) =
      poloidalData (FreeSurfaceHilbert.primitiveData d) :=
  data_ext rfl (map_zero K)

theorem primitiveData_transverseData (d : Data) :
    FreeSurfaceHilbert.primitiveData (transverseData d) =
      transverseData (FreeSurfaceHilbert.primitiveData d) :=
  data_ext (map_zero K) rfl

/-- The kinetic weight has no mixed poloidal-transverse term. -/
theorem massMap_inner_split (p : Point) (k : Frequency) (a b : Data) :
    inner ℝ (massMap p k a) (massMap p k b) =
      inner ℝ (massMap p k (poloidalData a)) (massMap p k (poloidalData b)) +
        inner ℝ (massMap p k (transverseData a)) (massMap p k (transverseData b)) := by
  simp only [massMap_inner, poloidalData_zero, poloidalData_one, transverseData_zero,
    transverseData_one, map_zero, inner_zero_left, mul_zero, add_zero, zero_add]

/-- The strain weight has no mixed term: the rows of `strainMap` read either
`d 0` alone or `d 1` alone. -/
theorem strainMap_inner_split (p : Point) (k : Frequency) (a b : Data) :
    inner ℝ (strainMap p k a) (strainMap p k b) =
      inner ℝ (strainMap p k (poloidalData a)) (strainMap p k (poloidalData b)) +
        inner ℝ (strainMap p k (transverseData a)) (strainMap p k (transverseData b)) := by
  simp only [strainMap_inner, poloidalData_zero, poloidalData_one, transverseData_zero,
    transverseData_one, map_zero, smul_zero, add_zero, inner_zero_left, mul_zero, zero_add]
  ring

/-! ### Two-sector algebra -/

private theorem sector_orthogonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P T : E →L[ℝ] E) (split : ∀ u v, inner ℝ u v = inner ℝ (P u) (P v) + inner ℝ (T u) (T v))
    (PP : ∀ u, P (P u) = P u) (TT : ∀ u, T (T u) = T u)
    (TP : ∀ u, T (P u) = 0) (PT : ∀ u, P (T u) = 0) (u v : E) :
    inner ℝ (P u) (T v) = 0 := by
  rw [split, PP, PT, TP, TT, inner_zero_right, inner_zero_left, add_zero]

private theorem sector_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P T : E →L[ℝ] E) (split : ∀ u v, inner ℝ u v = inner ℝ (P u) (P v) + inner ℝ (T u) (T v))
    (PP : ∀ u, P (P u) = P u) (TP : ∀ u, T (P u) = 0) (u v : E) :
    inner ℝ (P u) v = inner ℝ u (P v) := by
  rw [split (P u) v, split u (P v), PP, PP, TP, TP, inner_zero_left, inner_zero_right]

/-! ### One kinetic or strain phase -/

/-- Poloidal projection of one kinetic phase, read in mass coordinates. -/
def scalarPoloidalH (p : Point) (k : Frequency) : ScalarH p k →L[ℝ] ScalarH p k :=
  (massCoordinates p k).toContinuousLinearMap.comp
    (poloidalData.comp (massCoordinates p k).symm.toContinuousLinearMap)

def scalarTransverseH (p : Point) (k : Frequency) : ScalarH p k →L[ℝ] ScalarH p k :=
  (massCoordinates p k).toContinuousLinearMap.comp
    (transverseData.comp (massCoordinates p k).symm.toContinuousLinearMap)

/-- Poloidal projection of one strain phase, read in strain coordinates. -/
def scalarPoloidalV (p : Point) (k : Frequency) : ScalarV p k →L[ℝ] ScalarV p k :=
  (strainCoordinates p k).toContinuousLinearMap.comp
    (poloidalData.comp (strainCoordinates p k).symm.toContinuousLinearMap)

def scalarTransverseV (p : Point) (k : Frequency) : ScalarV p k →L[ℝ] ScalarV p k :=
  (strainCoordinates p k).toContinuousLinearMap.comp
    (transverseData.comp (strainCoordinates p k).symm.toContinuousLinearMap)

section Scalar

variable (p : Point) (k : Frequency)

theorem scalarPoloidalH_coordinates (d : Data) :
    scalarPoloidalH p k (massCoordinates p k d) = massCoordinates p k (poloidalData d) := by
  simp only [scalarPoloidalH, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

theorem scalarTransverseH_coordinates (d : Data) :
    scalarTransverseH p k (massCoordinates p k d) = massCoordinates p k (transverseData d) := by
  simp only [scalarTransverseH, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

theorem scalarPoloidalV_coordinates (d : Data) :
    scalarPoloidalV p k (strainCoordinates p k d) = strainCoordinates p k (poloidalData d) := by
  simp only [scalarPoloidalV, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

theorem scalarTransverseV_coordinates (d : Data) :
    scalarTransverseV p k (strainCoordinates p k d) = strainCoordinates p k (transverseData d) := by
  simp only [scalarTransverseV, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

theorem scalarPoloidalV_symm (v : ScalarV p k) :
    (strainCoordinates p k).symm (scalarPoloidalV p k v) =
      poloidalData ((strainCoordinates p k).symm v) := by
  simp only [scalarPoloidalV, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

theorem scalarTransverseV_symm (v : ScalarV p k) :
    (strainCoordinates p k).symm (scalarTransverseV p k v) =
      transverseData ((strainCoordinates p k).symm v) := by
  simp only [scalarTransverseV, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

private theorem massCoordinates_inner (d e : Data) :
    inner ℝ (massCoordinates p k d) (massCoordinates p k e) =
      inner ℝ (massMap p k d) (massMap p k e) := rfl

private theorem strainCoordinates_inner (d e : Data) :
    inner ℝ (strainCoordinates p k d) (strainCoordinates p k e) =
      inner ℝ (strainMap p k d) (strainMap p k e) := rfl

theorem scalarH_add (u : ScalarH p k) : scalarPoloidalH p k u + scalarTransverseH p k u = u := by
  obtain ⟨d, rfl⟩ := (massCoordinates p k).surjective u
  rw [scalarPoloidalH_coordinates, scalarTransverseH_coordinates, ← map_add,
    poloidalData_add_transverseData]

theorem scalarV_add (v : ScalarV p k) : scalarPoloidalV p k v + scalarTransverseV p k v = v := by
  obtain ⟨d, rfl⟩ := (strainCoordinates p k).surjective v
  rw [scalarPoloidalV_coordinates, scalarTransverseV_coordinates, ← map_add,
    poloidalData_add_transverseData]

theorem scalarH_inner_split (u w : ScalarH p k) :
    inner ℝ u w = inner ℝ (scalarPoloidalH p k u) (scalarPoloidalH p k w) +
      inner ℝ (scalarTransverseH p k u) (scalarTransverseH p k w) := by
  obtain ⟨d, rfl⟩ := (massCoordinates p k).surjective u
  obtain ⟨e, rfl⟩ := (massCoordinates p k).surjective w
  rw [scalarPoloidalH_coordinates, scalarPoloidalH_coordinates, scalarTransverseH_coordinates,
    scalarTransverseH_coordinates, massCoordinates_inner, massCoordinates_inner,
    massCoordinates_inner]
  exact massMap_inner_split p k d e

theorem scalarV_inner_split (v w : ScalarV p k) :
    inner ℝ v w = inner ℝ (scalarPoloidalV p k v) (scalarPoloidalV p k w) +
      inner ℝ (scalarTransverseV p k v) (scalarTransverseV p k w) := by
  obtain ⟨d, rfl⟩ := (strainCoordinates p k).surjective v
  obtain ⟨e, rfl⟩ := (strainCoordinates p k).surjective w
  rw [scalarPoloidalV_coordinates, scalarPoloidalV_coordinates, scalarTransverseV_coordinates,
    scalarTransverseV_coordinates, strainCoordinates_inner, strainCoordinates_inner,
    strainCoordinates_inner]
  exact strainMap_inner_split p k d e

theorem scalarH_PP (u : ScalarH p k) :
    scalarPoloidalH p k (scalarPoloidalH p k u) = scalarPoloidalH p k u := by
  obtain ⟨d, rfl⟩ := (massCoordinates p k).surjective u
  rw [scalarPoloidalH_coordinates, scalarPoloidalH_coordinates, poloidalData_poloidalData]

theorem scalarH_TT (u : ScalarH p k) :
    scalarTransverseH p k (scalarTransverseH p k u) = scalarTransverseH p k u := by
  obtain ⟨d, rfl⟩ := (massCoordinates p k).surjective u
  rw [scalarTransverseH_coordinates, scalarTransverseH_coordinates, transverseData_transverseData]

theorem scalarH_TP (u : ScalarH p k) : scalarTransverseH p k (scalarPoloidalH p k u) = 0 := by
  obtain ⟨d, rfl⟩ := (massCoordinates p k).surjective u
  rw [scalarPoloidalH_coordinates, scalarTransverseH_coordinates, transverseData_poloidalData,
    map_zero]

theorem scalarH_PT (u : ScalarH p k) : scalarPoloidalH p k (scalarTransverseH p k u) = 0 := by
  obtain ⟨d, rfl⟩ := (massCoordinates p k).surjective u
  rw [scalarTransverseH_coordinates, scalarPoloidalH_coordinates, poloidalData_transverseData,
    map_zero]

theorem scalarV_PP (v : ScalarV p k) :
    scalarPoloidalV p k (scalarPoloidalV p k v) = scalarPoloidalV p k v := by
  obtain ⟨d, rfl⟩ := (strainCoordinates p k).surjective v
  rw [scalarPoloidalV_coordinates, scalarPoloidalV_coordinates, poloidalData_poloidalData]

theorem scalarV_TT (v : ScalarV p k) :
    scalarTransverseV p k (scalarTransverseV p k v) = scalarTransverseV p k v := by
  obtain ⟨d, rfl⟩ := (strainCoordinates p k).surjective v
  rw [scalarTransverseV_coordinates, scalarTransverseV_coordinates, transverseData_transverseData]

theorem scalarV_TP (v : ScalarV p k) : scalarTransverseV p k (scalarPoloidalV p k v) = 0 := by
  obtain ⟨d, rfl⟩ := (strainCoordinates p k).surjective v
  rw [scalarPoloidalV_coordinates, scalarTransverseV_coordinates, transverseData_poloidalData,
    map_zero]

theorem scalarV_PT (v : ScalarV p k) : scalarPoloidalV p k (scalarTransverseV p k v) = 0 := by
  obtain ⟨d, rfl⟩ := (strainCoordinates p k).surjective v
  rw [scalarTransverseV_coordinates, scalarPoloidalV_coordinates, poloidalData_transverseData,
    map_zero]

theorem scalarInclusion_poloidal (v : ScalarV p k) :
    scalarInclusion p k (scalarPoloidalV p k v) = scalarPoloidalH p k (scalarInclusion p k v) := by
  obtain ⟨d, rfl⟩ := (strainCoordinates p k).surjective v
  rw [scalarPoloidalV_coordinates, scalarInclusion_coordinates, scalarInclusion_coordinates,
    scalarPoloidalH_coordinates, primitiveData_poloidalData]

theorem scalarInclusion_transverse (v : ScalarV p k) :
    scalarInclusion p k (scalarTransverseV p k v) =
      scalarTransverseH p k (scalarInclusion p k v) := by
  obtain ⟨d, rfl⟩ := (strainCoordinates p k).surjective v
  rw [scalarTransverseV_coordinates, scalarInclusion_coordinates, scalarInclusion_coordinates,
    scalarTransverseH_coordinates, primitiveData_transverseData]

theorem scalarTrace_poloidal (u : ScalarH p k) :
    scalarTrace p k (scalarPoloidalH p k u) = scalarTrace p k u := by
  obtain ⟨d, rfl⟩ := (massCoordinates p k).surjective u
  rw [scalarPoloidalH_coordinates, scalarTrace_coordinates, scalarTrace_coordinates,
    poloidalData_zero]

theorem scalarTrace_transverse (u : ScalarH p k) : scalarTrace p k (scalarTransverseH p k u) = 0 := by
  obtain ⟨d, rfl⟩ := (massCoordinates p k).surjective u
  rw [scalarTransverseH_coordinates, scalarTrace_coordinates, transverseData_zero, map_zero]

end Scalar

/-! ### Kinetic and strain spaces -/

private def phaseMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →L[ℝ] F) :
    PiLp 2 (fun _ : Fin 2 => E) →L[ℝ] PiLp 2 (fun _ : Fin 2 => F) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => F)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => f.comp (PiLp.proj 2 (fun _ : Fin 2 => E) i))

/-- Poloidal projection of the kinetic space, phase by phase. -/
def poloidalH (p : Point) (k : Frequency) : H p k →L[ℝ] H p k := phaseMap (scalarPoloidalH p k)
/-- Transverse projection of the kinetic space, phase by phase. -/
def transverseH (p : Point) (k : Frequency) : H p k →L[ℝ] H p k := phaseMap (scalarTransverseH p k)
/-- Poloidal projection of the strain space, phase by phase. -/
def poloidalV (p : Point) (k : Frequency) : V p k →L[ℝ] V p k := phaseMap (scalarPoloidalV p k)
/-- Transverse projection of the strain space, phase by phase. -/
def transverseV (p : Point) (k : Frequency) : V p k →L[ℝ] V p k := phaseMap (scalarTransverseV p k)

section Phase

variable (p : Point) (k : Frequency)

theorem poloidalH_apply (u : H p k) (i : Fin 2) : poloidalH p k u i = scalarPoloidalH p k (u i) := rfl
theorem transverseH_apply (u : H p k) (i : Fin 2) :
    transverseH p k u i = scalarTransverseH p k (u i) := rfl
theorem poloidalV_apply (v : V p k) (i : Fin 2) : poloidalV p k v i = scalarPoloidalV p k (v i) := rfl
theorem transverseV_apply (v : V p k) (i : Fin 2) :
    transverseV p k v i = scalarTransverseV p k (v i) := rfl

theorem poloidalH_add_transverseH (u : H p k) : poloidalH p k u + transverseH p k u = u :=
  PiLp.ext fun i => scalarH_add p k (u i)
theorem poloidalV_add_transverseV (v : V p k) : poloidalV p k v + transverseV p k v = v :=
  PiLp.ext fun i => scalarV_add p k (v i)

theorem poloidalH_poloidalH (u : H p k) : poloidalH p k (poloidalH p k u) = poloidalH p k u :=
  PiLp.ext fun i => scalarH_PP p k (u i)
theorem transverseH_transverseH (u : H p k) :
    transverseH p k (transverseH p k u) = transverseH p k u :=
  PiLp.ext fun i => scalarH_TT p k (u i)
theorem transverseH_poloidalH (u : H p k) : transverseH p k (poloidalH p k u) = 0 :=
  PiLp.ext fun i => scalarH_TP p k (u i)
theorem poloidalH_transverseH (u : H p k) : poloidalH p k (transverseH p k u) = 0 :=
  PiLp.ext fun i => scalarH_PT p k (u i)

theorem poloidalV_poloidalV (v : V p k) : poloidalV p k (poloidalV p k v) = poloidalV p k v :=
  PiLp.ext fun i => scalarV_PP p k (v i)
theorem transverseV_transverseV (v : V p k) :
    transverseV p k (transverseV p k v) = transverseV p k v :=
  PiLp.ext fun i => scalarV_TT p k (v i)
theorem transverseV_poloidalV (v : V p k) : transverseV p k (poloidalV p k v) = 0 :=
  PiLp.ext fun i => scalarV_TP p k (v i)
theorem poloidalV_transverseV (v : V p k) : poloidalV p k (transverseV p k v) = 0 :=
  PiLp.ext fun i => scalarV_PT p k (v i)

/-- The kinetic inner product is the orthogonal sum of its two sectors. -/
theorem H_inner_split (u w : H p k) :
    inner ℝ u w = inner ℝ (poloidalH p k u) (poloidalH p k w) +
      inner ℝ (transverseH p k u) (transverseH p k w) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => scalarH_inner_split p k (u i) (w i)

/-- The strain inner product is the orthogonal sum of its two sectors. -/
theorem V_inner_split (v w : V p k) :
    inner ℝ v w = inner ℝ (poloidalV p k v) (poloidalV p k w) +
      inner ℝ (transverseV p k v) (transverseV p k w) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => scalarV_inner_split p k (v i) (w i)

theorem inner_poloidalH_transverseH (u w : H p k) :
    inner ℝ (poloidalH p k u) (transverseH p k w) = 0 :=
  sector_orthogonal _ _ (H_inner_split p k) (poloidalH_poloidalH p k) (transverseH_transverseH p k)
    (transverseH_poloidalH p k) (poloidalH_transverseH p k) u w

theorem inner_poloidalV_transverseV (v w : V p k) :
    inner ℝ (poloidalV p k v) (transverseV p k w) = 0 :=
  sector_orthogonal _ _ (V_inner_split p k) (poloidalV_poloidalV p k) (transverseV_transverseV p k)
    (transverseV_poloidalV p k) (poloidalV_transverseV p k) v w

theorem poloidalH_inner_symm (u w : H p k) :
    inner ℝ (poloidalH p k u) w = inner ℝ u (poloidalH p k w) :=
  sector_symm _ _ (H_inner_split p k) (poloidalH_poloidalH p k) (transverseH_poloidalH p k) u w

theorem poloidalV_inner_symm (v w : V p k) :
    inner ℝ (poloidalV p k v) w = inner ℝ v (poloidalV p k w) :=
  sector_symm _ _ (V_inner_split p k) (poloidalV_poloidalV p k) (transverseV_poloidalV p k) v w

/-- `poloidalH` is the orthogonal projection onto the poloidal kinetic sector. -/
theorem poloidalH_adjoint : (poloidalH p k).adjoint = poloidalH p k :=
  ((ContinuousLinearMap.eq_adjoint_iff (poloidalH p k) (poloidalH p k)).mpr
    (poloidalH_inner_symm p k)).symm

/-- `poloidalV` is the orthogonal projection onto the poloidal strain sector. -/
theorem poloidalV_adjoint : (poloidalV p k).adjoint = poloidalV p k :=
  ((ContinuousLinearMap.eq_adjoint_iff (poloidalV p k) (poloidalV p k)).mpr
    (poloidalV_inner_symm p k)).symm

theorem inclusion_poloidalV (v : V p k) :
    inclusion p k (poloidalV p k v) = poloidalH p k (inclusion p k v) :=
  PiLp.ext fun i => scalarInclusion_poloidal p k (v i)

theorem inclusion_transverseV (v : V p k) :
    inclusion p k (transverseV p k v) = transverseH p k (inclusion p k v) :=
  PiLp.ext fun i => scalarInclusion_transverse p k (v i)

/-- The normal trace reads only the poloidal sector. -/
theorem normalTrace_poloidalH (u : H p k) : normalTrace p k (poloidalH p k u) = normalTrace p k u :=
  PiLp.ext fun i => scalarTrace_poloidal p k (u i)

theorem normalTrace_transverseH (u : H p k) : normalTrace p k (transverseH p k u) = 0 :=
  PiLp.ext fun i => scalarTrace_transverse p k (u i)

theorem energyNormalTrace_poloidalH (u : H p k) :
    energyNormalTrace p k (poloidalH p k u) = energyNormalTrace p k u := by
  rw [energyNormalTrace_apply, energyNormalTrace_apply, normalTrace_poloidalH]

theorem energyNormalTrace_transverseH (u : H p k) :
    energyNormalTrace p k (transverseH p k u) = 0 := by
  rw [energyNormalTrace_apply, normalTrace_transverseH, smul_zero]

end Phase

/-! ### Form and state spaces -/

private def formBundle (p : Point) (k : Frequency) (v : W p k →L[ℝ] V p k)
    (z : W p k →L[ℝ] PhaseVector) : W p k →L[ℝ] W p k :=
  (PiLp.continuousLinearEquiv 2 ℝ (FormComponent p k)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun | false => v | true => z))

private def stateBundle (p : Point) (k : Frequency) (u : X p k →L[ℝ] H p k)
    (z : X p k →L[ℝ] PhaseVector) : X p k →L[ℝ] X p k :=
  (PiLp.continuousLinearEquiv 2 ℝ (StateComponent p k)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun | false => u | true => z))

/-- Poloidal part of a form: poloidal velocity, full height. -/
def poloidalW (p : Point) (k : Frequency) : W p k →L[ℝ] W p k :=
  formBundle p k ((poloidalV p k).comp (formVelocity p k)) (formHeightEnergy p k)

/-- Transverse part of a form: transverse velocity, no height. -/
def transverseW (p : Point) (k : Frequency) : W p k →L[ℝ] W p k :=
  formBundle p k ((transverseV p k).comp (formVelocity p k)) 0

/-- Poloidal part of a state: poloidal velocity, full height. -/
def poloidalX (p : Point) (k : Frequency) : X p k →L[ℝ] X p k :=
  stateBundle p k ((poloidalH p k).comp (velocity p k)) (heightEnergy p k)

/-- Transverse part of a state: transverse velocity, no height. -/
def transverseX (p : Point) (k : Frequency) : X p k →L[ℝ] X p k :=
  stateBundle p k ((transverseH p k).comp (velocity p k)) 0

section Bundled

variable (p : Point) (k : Frequency)

theorem formVelocity_poloidalW (w : W p k) :
    formVelocity p k (poloidalW p k w) = poloidalV p k (formVelocity p k w) := rfl
theorem formHeightEnergy_poloidalW (w : W p k) :
    formHeightEnergy p k (poloidalW p k w) = formHeightEnergy p k w := rfl
theorem formVelocity_transverseW (w : W p k) :
    formVelocity p k (transverseW p k w) = transverseV p k (formVelocity p k w) := rfl
theorem formHeightEnergy_transverseW (w : W p k) : formHeightEnergy p k (transverseW p k w) = 0 :=
  rfl
theorem velocity_poloidalX (x : X p k) :
    velocity p k (poloidalX p k x) = poloidalH p k (velocity p k x) := rfl
theorem heightEnergy_poloidalX (x : X p k) :
    heightEnergy p k (poloidalX p k x) = heightEnergy p k x := rfl
theorem velocity_transverseX (x : X p k) :
    velocity p k (transverseX p k x) = transverseH p k (velocity p k x) := rfl
theorem heightEnergy_transverseX (x : X p k) : heightEnergy p k (transverseX p k x) = 0 := rfl

/-- The height sees only the poloidal part of a state. -/
theorem physicalHeight_poloidalX (x : X p k) :
    physicalHeight p k (poloidalX p k x) = physicalHeight p k x := rfl

theorem physicalHeight_transverseX (x : X p k) : physicalHeight p k (transverseX p k x) = 0 := by
  change (heightScale p k)⁻¹ • heightEnergy p k (transverseX p k x) = 0
  rw [heightEnergy_transverseX, smul_zero]

theorem poloidalW_add_transverseW (w : W p k) : poloidalW p k w + transverseW p k w = w := by
  apply form_ext p k
  · rw [map_add, formVelocity_poloidalW, formVelocity_transverseW, poloidalV_add_transverseV]
  · rw [map_add, formHeightEnergy_poloidalW, formHeightEnergy_transverseW, add_zero]

theorem poloidalX_add_transverseX (x : X p k) : poloidalX p k x + transverseX p k x = x := by
  apply state_ext p k
  · rw [map_add, velocity_poloidalX, velocity_transverseX, poloidalH_add_transverseH]
  · rw [map_add, heightEnergy_poloidalX, heightEnergy_transverseX, add_zero]

theorem poloidalX_poloidalX (x : X p k) : poloidalX p k (poloidalX p k x) = poloidalX p k x :=
  state_ext p k (poloidalH_poloidalH p k _) rfl
theorem transverseX_transverseX (x : X p k) :
    transverseX p k (transverseX p k x) = transverseX p k x :=
  state_ext p k (transverseH_transverseH p k _) rfl
theorem transverseX_poloidalX (x : X p k) : transverseX p k (poloidalX p k x) = 0 :=
  state_ext p k (transverseH_poloidalH p k _) rfl
theorem poloidalX_transverseX (x : X p k) : poloidalX p k (transverseX p k x) = 0 :=
  state_ext p k (poloidalH_transverseH p k _) rfl

theorem poloidalW_poloidalW (w : W p k) : poloidalW p k (poloidalW p k w) = poloidalW p k w :=
  form_ext p k (poloidalV_poloidalV p k _) rfl
theorem transverseW_transverseW (w : W p k) :
    transverseW p k (transverseW p k w) = transverseW p k w :=
  form_ext p k (transverseV_transverseV p k _) rfl
theorem transverseW_poloidalW (w : W p k) : transverseW p k (poloidalW p k w) = 0 :=
  form_ext p k (transverseV_poloidalV p k _) rfl
theorem poloidalW_transverseW (w : W p k) : poloidalW p k (transverseW p k w) = 0 :=
  form_ext p k (poloidalV_transverseV p k _) rfl

/-- The energy inner product of states is the orthogonal sum of the two sectors. -/
theorem X_inner_split (x y : X p k) :
    inner ℝ x y = inner ℝ (poloidalX p k x) (poloidalX p k y) +
      inner ℝ (transverseX p k x) (transverseX p k y) := by
  rw [state_inner p k x y, state_inner p k (poloidalX p k x), state_inner p k (transverseX p k x)]
  simp only [velocity_poloidalX, heightEnergy_poloidalX, velocity_transverseX,
    heightEnergy_transverseX, inner_zero_left, add_zero]
  rw [H_inner_split p k (velocity p k x) (velocity p k y)]
  ring

/-- The form inner product is the orthogonal sum of the two sectors. -/
theorem W_inner_split (w q : W p k) :
    inner ℝ w q = inner ℝ (poloidalW p k w) (poloidalW p k q) +
      inner ℝ (transverseW p k w) (transverseW p k q) := by
  rw [form_inner p k w q, form_inner p k (poloidalW p k w), form_inner p k (transverseW p k w)]
  simp only [formVelocity_poloidalW, formHeightEnergy_poloidalW, formVelocity_transverseW,
    formHeightEnergy_transverseW, inner_zero_left, add_zero]
  rw [V_inner_split p k (formVelocity p k w) (formVelocity p k q)]
  ring

theorem inner_poloidalX_transverseX (x y : X p k) :
    inner ℝ (poloidalX p k x) (transverseX p k y) = 0 :=
  sector_orthogonal _ _ (X_inner_split p k) (poloidalX_poloidalX p k) (transverseX_transverseX p k)
    (transverseX_poloidalX p k) (poloidalX_transverseX p k) x y

theorem poloidalX_inner_symm (x y : X p k) :
    inner ℝ (poloidalX p k x) y = inner ℝ x (poloidalX p k y) :=
  sector_symm _ _ (X_inner_split p k) (poloidalX_poloidalX p k) (transverseX_poloidalX p k) x y

theorem inner_poloidalW_transverseW (w q : W p k) :
    inner ℝ (poloidalW p k w) (transverseW p k q) = 0 :=
  sector_orthogonal _ _ (W_inner_split p k) (poloidalW_poloidalW p k) (transverseW_transverseW p k)
    (transverseW_poloidalW p k) (poloidalW_transverseW p k) w q

theorem poloidalW_inner_symm (w q : W p k) :
    inner ℝ (poloidalW p k w) q = inner ℝ w (poloidalW p k q) :=
  sector_symm _ _ (W_inner_split p k) (poloidalW_poloidalW p k) (transverseW_poloidalW p k) w q

theorem stateInclusion_poloidalW (w : W p k) :
    stateInclusion p k (poloidalW p k w) = poloidalX p k (stateInclusion p k w) :=
  state_ext p k (inclusion_poloidalV p k (formVelocity p k w)) rfl

theorem stateInclusion_transverseW (w : W p k) :
    stateInclusion p k (transverseW p k w) = transverseX p k (stateInclusion p k w) :=
  state_ext p k (inclusion_transverseV p k (formVelocity p k w)) rfl

/-! Block diagonality of the pivot. -/

theorem pivot_poloidalW_right (x : X p k) (w : W p k) :
    pivot p k x (poloidalW p k w) = pivot p k (poloidalX p k x) w := by
  rw [pivot_apply, pivot_apply, stateInclusion_poloidalW, poloidalX_inner_symm]

theorem pivot_poloidal_transverse (x : X p k) (w : W p k) :
    pivot p k (poloidalX p k x) (transverseW p k w) = 0 := by
  rw [pivot_apply, stateInclusion_transverseW, inner_poloidalX_transverseX]

theorem pivot_transverse_poloidal (x : X p k) (w : W p k) :
    pivot p k (transverseX p k x) (poloidalW p k w) = 0 := by
  rw [pivot_apply, stateInclusion_poloidalW, real_inner_comm, inner_poloidalX_transverseX]

theorem formPivot_poloidalW (v : W p k) :
    formPivot p k (poloidalW p k v) = (formPivot p k v).comp (poloidalW p k) := by
  ext w
  rw [ContinuousLinearMap.comp_apply, formPivot_apply, formPivot_apply, stateInclusion_poloidalW,
    stateInclusion_poloidalW, poloidalX_inner_symm]

/-! Block diagonality of the coupled form. -/

theorem coupledForm_poloidalW_right (z q : W p k) :
    coupledForm p k z (poloidalW p k q) = coupledForm p k (poloidalW p k z) q := by
  simp only [coupledForm_apply, formVelocity_poloidalW, formHeightEnergy_poloidalW,
    inclusion_poloidalV, energyNormalTrace_poloidalH, poloidalV_inner_symm]

theorem coupledForm_poloidal_transverse (z q : W p k) :
    coupledForm p k (poloidalW p k z) (transverseW p k q) = 0 := by
  simp only [coupledForm_apply, formVelocity_poloidalW, formHeightEnergy_poloidalW,
    formVelocity_transverseW, formHeightEnergy_transverseW, inclusion_transverseV,
    energyNormalTrace_transverseH, inner_poloidalV_transverseV, inner_zero_right, sub_zero,
    add_zero]

theorem coupledForm_transverse_poloidal (z q : W p k) :
    coupledForm p k (transverseW p k z) (poloidalW p k q) = 0 := by
  simp only [coupledForm_apply, formVelocity_poloidalW, formHeightEnergy_poloidalW,
    formVelocity_transverseW, formHeightEnergy_transverseW, inclusion_transverseV,
    energyNormalTrace_transverseH, inner_zero_left, sub_zero, add_zero]
  rw [real_inner_comm, inner_poloidalV_transverseV]

/-- The transverse block is purely viscous: no restoring coupling. -/
theorem coupledForm_transverse_transverse (z q : W p k) :
    coupledForm p k (transverseW p k z) (transverseW p k q) =
      inner ℝ (transverseV p k (formVelocity p k z)) (transverseV p k (formVelocity p k q)) := by
  simp only [coupledForm_apply, formVelocity_transverseW, formHeightEnergy_transverseW,
    inclusion_transverseV, energyNormalTrace_transverseH, inner_zero_right, sub_zero, add_zero]

theorem coupledForm_split (z q : W p k) :
    coupledForm p k z q = coupledForm p k (poloidalW p k z) (poloidalW p k q) +
      coupledForm p k (transverseW p k z) (transverseW p k q) := by
  conv_lhs => rw [← poloidalW_add_transverseW p k z, ← poloidalW_add_transverseW p k q]
  simp only [map_add, add_apply, coupledForm_poloidal_transverse,
    coupledForm_transverse_poloidal, add_zero, zero_add]

end Bundled

/-! ### Traces and loads by sector -/

section Loads

variable (p : Point) (k : Frequency)

theorem normalVelocityTrace_poloidalV (v : V p k) :
    normalVelocityTrace p k (poloidalV p k v) = normalVelocityTrace p k v := by
  rw [normalVelocityTrace_inclusion, normalVelocityTrace_inclusion, inclusion_poloidalV,
    normalTrace_poloidalH]

theorem normalVelocityTrace_transverseV (v : V p k) :
    normalVelocityTrace p k (transverseV p k v) = 0 := by
  rw [normalVelocityTrace_inclusion, inclusion_transverseV, normalTrace_transverseH]

theorem longitudinalPotentialTrace_poloidalV (v : V p k) :
    longitudinalPotentialTrace p k (poloidalV p k v) = longitudinalPotentialTrace p k v := by
  apply PiLp.ext
  intro i
  rw [longitudinalPotentialTrace_apply, longitudinalPotentialTrace_apply, poloidalV_apply,
    scalarPoloidalV_symm, poloidalData_zero]

theorem longitudinalPotentialTrace_transverseV (v : V p k) :
    longitudinalPotentialTrace p k (transverseV p k v) = 0 := by
  apply PiLp.ext
  intro i
  rw [longitudinalPotentialTrace_apply, transverseV_apply, scalarTransverseV_symm,
    transverseData_zero, map_zero, zero_div, PiLp.zero_apply]

theorem longitudinalVelocityTrace_poloidalV (v : V p k) :
    longitudinalVelocityTrace p k (poloidalV p k v) = longitudinalVelocityTrace p k v := by
  rw [longitudinalVelocityTrace_apply, longitudinalVelocityTrace_apply,
    longitudinalPotentialTrace_poloidalV]

theorem longitudinalVelocityTrace_transverseV (v : V p k) :
    longitudinalVelocityTrace p k (transverseV p k v) = 0 := by
  rw [longitudinalVelocityTrace_apply, longitudinalPotentialTrace_transverseV, map_zero]

theorem transverseVelocityTrace_poloidalV (v : V p k) :
    transverseVelocityTrace p k (poloidalV p k v) = 0 := by
  apply PiLp.ext
  intro i
  rw [transverseVelocityTrace_apply, poloidalV_apply, scalarPoloidalV_symm, poloidalData_one,
    map_zero, PiLp.zero_apply]

theorem transverseVelocityTrace_transverseV (v : V p k) :
    transverseVelocityTrace p k (transverseV p k v) = transverseVelocityTrace p k v := by
  apply PiLp.ext
  intro i
  rw [transverseVelocityTrace_apply, transverseVelocityTrace_apply, transverseV_apply,
    scalarTransverseV_symm, transverseData_one]

/-- Normal loads act on the poloidal sector only. -/
theorem normalLoad_transverseV (n : PhaseVector) : (normalLoad p k n).comp (transverseV p k) = 0 := by
  ext v
  rw [ContinuousLinearMap.comp_apply, normalLoad_apply, normalVelocityTrace_transverseV,
    inner_zero_right, zero_apply]

/-- Longitudinal loads act on the poloidal sector only. -/
theorem longitudinalLoad_transverseV (l : PhaseVector) :
    (longitudinalLoad p k l).comp (transverseV p k) = 0 := by
  ext v
  rw [ContinuousLinearMap.comp_apply, longitudinalLoad_apply, longitudinalVelocityTrace_transverseV,
    inner_zero_right, zero_apply]

/-- A transverse surface shear annihilates every poloidal test. -/
theorem transverseLoad_poloidalV (τ : PhaseVector) :
    (transverseLoad p k τ).comp (poloidalV p k) = 0 := by
  ext v
  rw [ContinuousLinearMap.comp_apply, transverseLoad_apply, transverseVelocityTrace_poloidalV,
    inner_zero_right, zero_apply]

/-- On poloidal tests a traction forgets its transverse component. -/
theorem tractionLoad_poloidalV (n l τ : PhaseVector) :
    (tractionLoad p k n l τ).comp (poloidalV p k) = normalLoad p k n + longitudinalLoad p k l := by
  ext v
  rw [ContinuousLinearMap.comp_apply, tractionLoad_apply, add_apply,
    normalLoad_apply, longitudinalLoad_apply, normalVelocityTrace_poloidalV,
    longitudinalVelocityTrace_poloidalV, transverseVelocityTrace_poloidalV, inner_zero_right,
    add_zero]

/-- A load annihilates the poloidal sector iff it factors through the transverse one. -/
theorem poloidal_annihilator_iff (r : StrongDual ℝ (V p k)) :
    r.comp (poloidalV p k) = 0 ↔ r.comp (transverseV p k) = r := by
  constructor
  · intro zero
    ext v
    have tested := congrArg (fun ℓ : StrongDual ℝ (V p k) => ℓ v) zero
    simp only [ContinuousLinearMap.comp_apply, zero_apply] at tested
    have whole := congrArg r (poloidalV_add_transverseV p k v)
    rw [map_add, tested, zero_add] at whole
    rw [ContinuousLinearMap.comp_apply, whole]
  · intro same
    ext v
    rw [← same, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      transverseV_poloidalV, map_zero, zero_apply]

theorem momentumInsert_poloidalW (r : StrongDual ℝ (V p k)) (w : W p k) :
    momentumInsert p k r (poloidalW p k w) = r.comp (poloidalV p k) (formVelocity p k w) := rfl

end Loads

/-! ### Projected weak equation -/

private theorem continuousOn_memL2 {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    MemLp f 2 (timeMeasure a b) := by
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine (memLp_const C).mono' (hf.aestronglyMeasurable measurableSet_Icc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact bound t ht

private theorem weighted_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} {f : ℝ → E} (hf : MemLp f 2 μ)
    {θ : ℝ → ℝ} (hθ : MemLp θ 2 μ) : Integrable (fun t => θ t • f t) μ :=
  memLp_one_iff_integrable.mp (show MemLp (fun t => θ t • f t) 1 μ from hf.smul hθ)

/-- Restriction of a form-dual functional to poloidal tests. -/
def poloidalRestrict (p : Point) (k : Frequency) :
    StrongDual ℝ (W p k) →L[ℝ] StrongDual ℝ (W p k) :=
  (ContinuousLinearMap.compL ℝ (W p k) (W p k) ℝ).flip (poloidalW p k)

theorem poloidalRestrict_apply (p : Point) (k : Frequency) (ℓ : StrongDual ℝ (W p k)) :
    poloidalRestrict p k ℓ = ℓ.comp (poloidalW p k) := rfl

/-- The weak equation is insensitive to a null set of right-hand sides. -/
theorem weak_derivative_congr_ae (p : Point) (k : Frequency) {a b : ℝ}
    {u : ℝ → W p k} {g h : ℝ → StrongDual ℝ (W p k)}
    (weak : HasWeakTimeDerivative p k a b u g) (same : g =ᵐ[timeMeasure a b] h) :
    HasWeakTimeDerivative p k a b u h := by
  apply (FreeSurfaceModeWeakEnergy.hasWeakTimeDerivative_iff p k a b u h).mpr
  intro θ smooth compact support
  rw [(FreeSurfaceModeWeakEnergy.hasWeakTimeDerivative_iff p k a b u g).mp weak θ smooth compact
    support]
  congr 1
  apply integral_congr_ae
  filter_upwards [same] with t ht
  rw [ht]

/-- The poloidal part of a weak history solves the equation tested on poloidal forms.
Uses only that the pivot commutes with `poloidalW`. -/
theorem weak_derivative_poloidal (p : Point) (k : Frequency) {a b : ℝ}
    {u : ℝ → W p k} {G : ℝ → StrongDual ℝ (W p k)}
    (hu : MemLp u 2 (timeMeasure a b)) (hG : MemLp G 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u G) :
    HasWeakTimeDerivative p k a b (fun t => poloidalW p k (u t))
      (fun t => poloidalRestrict p k (G t)) := by
  apply (FreeSurfaceModeWeakEnergy.hasWeakTimeDerivative_iff p k a b _ _).mpr
  intro θ smooth compact support
  have hθ : MemLp θ 2 (timeMeasure a b) := continuousOn_memL2 smooth.continuous.continuousOn
  have hdθ : MemLp (deriv θ) 2 (timeMeasure a b) :=
    continuousOn_memL2 (smooth.continuous_deriv (by norm_num)).continuousOn
  have hm : MemLp (fun t => formPivot p k (u t)) 2 (timeMeasure a b) :=
    (formPivot p k).comp_memLp' hu
  have mass : (∫ t, deriv θ t • formPivot p k (poloidalW p k (u t)) ∂timeMeasure a b) =
      poloidalRestrict p k (∫ t, deriv θ t • formPivot p k (u t) ∂timeMeasure a b) := by
    rw [← (poloidalRestrict p k).integral_comp_comm (weighted_integrable hm hdθ)]
    simp only [map_smul, poloidalRestrict_apply, formPivot_poloidalW]
  have load : (∫ t, θ t • poloidalRestrict p k (G t) ∂timeMeasure a b) =
      poloidalRestrict p k (∫ t, θ t • G t ∂timeMeasure a b) := by
    rw [← (poloidalRestrict p k).integral_comp_comm (weighted_integrable hG hθ)]
    simp only [map_smul]
  rw [mass, load, (FreeSurfaceModeWeakEnergy.hasWeakTimeDerivative_iff p k a b u G).mp weak θ
    smooth compact support, map_neg]

/-- On poloidal tests a load annihilating the poloidal sector disappears and the
coupled form acts on the poloidal part only. -/
theorem evolutionRhs_poloidal (p : Point) (k : Frequency) (g : ℝ → StrongDual ℝ (V p k))
    (d : ℝ → W p k) (t : ℝ) (crosswind : (g t).comp (poloidalV p k) = 0) :
    poloidalRestrict p k (evolutionRhs p k g d t) =
      evolutionRhs p k (fun _ => 0) (fun s => poloidalW p k (d s)) t := by
  ext w
  have tested := congrArg (fun ℓ : StrongDual ℝ (V p k) => ℓ (formVelocity p k w)) crosswind
  simp only [ContinuousLinearMap.comp_apply, zero_apply] at tested
  simp only [poloidalRestrict_apply, ContinuousLinearMap.comp_apply, evolutionRhs,
    sub_apply, momentumInsert_apply, formVelocity_poloidalW,
    coupledForm_poloidalW_right, tested, zero_apply]

/-- A homogeneous weak history with vanishing initial trace vanishes. -/
theorem homogeneous_zero_trace (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b)
    {v : ℝ → W p k} (Z : ℝ → X p k) (hv : MemLp v 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b v (evolutionRhs p k (fun _ => 0) v))
    (continuousZ : ContinuousOn Z (Icc a b))
    (aeZ : Z =ᵐ[timeMeasure a b] fun t => stateInclusion p k (v t)) (start : Z a = 0) :
    ∀ t ∈ Icc a b, Z t = 0 := by
  intro t ht
  have bound := FreeSurfaceModeWeakUniqueness.energy_dissipation_bound p k ordered Z
    (memLp_const (0 : StrongDual ℝ (V p k))) hv weak continuousZ aeZ a ⟨le_rfl, ordered.le⟩
    t ht ht.1
  have dissipation : 0 ≤ ∫ x in a..t, ‖formVelocity p k (v x)‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall ht.1 (fun x => sq_nonneg _)
  simp only [start, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    intervalIntegral.integral_zero, add_zero] at bound
  have square : ‖Z t‖ ^ 2 ≤ 0 := by linarith
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (le_antisymm square (sq_nonneg _)))

/-! ### Crosswind invariance -/

/-- Crosswind invariance of the poloidal state. `u` solves the admitted mode equation
with load `f + g`, `u₀` with load `f`, and `g t` annihilates every poloidal test for
almost every `t`. If the poloidal parts of the continuous traces agree at `a`, they
agree on `[a, b]`. The load `g` is an arbitrary L2 history of strain-dual functionals,
so it may be built from the solution itself: a drift current fed one way by the
poloidal motion into the transverse sector is covered. -/
theorem transverse_forcing_poloidal (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b)
    {f g : ℝ → StrongDual ℝ (V p k)} {u u₀ : ℝ → W p k} (U U₀ : ℝ → X p k)
    (hf : MemLp f 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hu₀ : MemLp u₀ 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p k a b u (evolutionRhs p k (f + g) u))
    (weakU₀ : HasWeakTimeDerivative p k a b u₀ (evolutionRhs p k f u₀))
    (continuousU : ContinuousOn U (Icc a b)) (continuousU₀ : ContinuousOn U₀ (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (aeU₀ : U₀ =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u₀ t))
    (crosswind : ∀ᵐ t ∂timeMeasure a b, (g t).comp (poloidalV p k) = 0)
    (initial : poloidalX p k (U a) = poloidalX p k (U₀ a)) :
    ∀ t ∈ Icc a b, poloidalX p k (U t) = poloidalX p k (U₀ t) := by
  have difference := FreeSurfaceModeWeakUniqueness.different_forcing_difference p k a b
    (hf.add hg) hf hu hu₀ weakU weakU₀
  rw [add_sub_cancel_left] at difference
  have hd : MemLp (u - u₀) 2 (timeMeasure a b) := hu.sub hu₀
  have projected := weak_derivative_poloidal p k hd
    (FreeSurfaceModeWeakSolution.evolutionRhs_memL2 p k hg hd) difference
  have reduced : (fun t => poloidalRestrict p k (evolutionRhs p k g (u - u₀) t))
      =ᵐ[timeMeasure a b]
        evolutionRhs p k (fun _ => 0) (fun t => poloidalW p k ((u - u₀) t)) := by
    filter_upwards [crosswind] with t ht
    exact evolutionRhs_poloidal p k g (u - u₀) t ht
  have homogeneous := weak_derivative_congr_ae p k projected reduced
  have continuousZ :
      ContinuousOn (fun t => poloidalX p k (U t) - poloidalX p k (U₀ t)) (Icc a b) :=
    ((poloidalX p k).continuous.comp_continuousOn continuousU).sub
      ((poloidalX p k).continuous.comp_continuousOn continuousU₀)
  have aeZ : (fun t => poloidalX p k (U t) - poloidalX p k (U₀ t)) =ᵐ[timeMeasure a b]
      fun t => stateInclusion p k (poloidalW p k ((u - u₀) t)) := by
    filter_upwards [aeU, aeU₀] with t htU htU₀
    simp only [htU, htU₀, stateInclusion_poloidalW, Pi.sub_apply, map_sub]
  have vanish := homogeneous_zero_trace p k ordered
    (v := fun t => poloidalW p k ((u - u₀) t)) _ ((poloidalW p k).comp_memLp' hd)
    homogeneous continuousZ aeZ (sub_eq_zero.mpr initial)
  intro t ht
  exact sub_eq_zero.mp (vanish t ht)

/-- Crosswind invariance of the height. Under the hypotheses of
`transverse_forcing_poloidal` with equal initial traces, the physical height and the
poloidal velocity are unchanged on `[a, b]`. `g` may depend on the solution (one-way
coupling from the poloidal motion into the transverse sector); only its L2 regularity
in time and its annihilation of poloidal tests are used. -/
theorem transverse_forcing_height (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b)
    {f g : ℝ → StrongDual ℝ (V p k)} {u u₀ : ℝ → W p k} (U U₀ : ℝ → X p k)
    (hf : MemLp f 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hu₀ : MemLp u₀ 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p k a b u (evolutionRhs p k (f + g) u))
    (weakU₀ : HasWeakTimeDerivative p k a b u₀ (evolutionRhs p k f u₀))
    (continuousU : ContinuousOn U (Icc a b)) (continuousU₀ : ContinuousOn U₀ (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (aeU₀ : U₀ =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u₀ t))
    (crosswind : ∀ᵐ t ∂timeMeasure a b, (g t).comp (poloidalV p k) = 0)
    (initial : U a = U₀ a) :
    ∀ t ∈ Icc a b, physicalHeight p k (U t) = physicalHeight p k (U₀ t) ∧
      poloidalH p k (velocity p k (U t)) = poloidalH p k (velocity p k (U₀ t)) := by
  intro t ht
  have same := transverse_forcing_poloidal p k ordered U U₀ hf hg hu hu₀ weakU weakU₀
    continuousU continuousU₀ aeU aeU₀ crosswind (congrArg (poloidalX p k) initial) t ht
  refine ⟨?_, congrArg (velocity p k) same⟩
  rw [← physicalHeight_poloidalX p k (U t), same, physicalHeight_poloidalX]

/-- Error-tube transfer: a height bound for the drift-free trace `U₀` against any
reference holds verbatim for the drifted trace `U`. -/
theorem transverse_forcing_height_error (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b)
    {f g : ℝ → StrongDual ℝ (V p k)} {u u₀ : ℝ → W p k} (U U₀ : ℝ → X p k)
    (hf : MemLp f 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hu₀ : MemLp u₀ 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p k a b u (evolutionRhs p k (f + g) u))
    (weakU₀ : HasWeakTimeDerivative p k a b u₀ (evolutionRhs p k f u₀))
    (continuousU : ContinuousOn U (Icc a b)) (continuousU₀ : ContinuousOn U₀ (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (aeU₀ : U₀ =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u₀ t))
    (crosswind : ∀ᵐ t ∂timeMeasure a b, (g t).comp (poloidalV p k) = 0)
    (initial : U a = U₀ a) (reference : ℝ → PhaseVector) (bound : ℝ → ℝ)
    (rest : ∀ t ∈ Icc a b, ‖physicalHeight p k (U₀ t) - reference t‖ ≤ bound t) :
    ∀ t ∈ Icc a b, ‖physicalHeight p k (U t) - reference t‖ ≤ bound t := fun t ht => by
  rw [(transverse_forcing_height p k ordered U U₀ hf hg hu hu₀ weakU weakU₀ continuousU
    continuousU₀ aeU aeU₀ crosswind initial t ht).1]
  exact rest t ht

/-- A crosswind surface shear `transverseLoad τ`, with `τ` possibly built from the
poloidal motion, leaves the height and the poloidal velocity unchanged. -/
theorem transverse_traction_height (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b)
    {f : ℝ → StrongDual ℝ (V p k)} {τ : ℝ → PhaseVector} {u u₀ : ℝ → W p k}
    (U U₀ : ℝ → X p k)
    (hf : MemLp f 2 (timeMeasure a b)) (hτ : MemLp τ 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hu₀ : MemLp u₀ 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p k a b u
      (evolutionRhs p k (f + fun t => transverseLoad p k (τ t)) u))
    (weakU₀ : HasWeakTimeDerivative p k a b u₀ (evolutionRhs p k f u₀))
    (continuousU : ContinuousOn U (Icc a b)) (continuousU₀ : ContinuousOn U₀ (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (aeU₀ : U₀ =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u₀ t))
    (initial : U a = U₀ a) :
    ∀ t ∈ Icc a b, physicalHeight p k (U t) = physicalHeight p k (U₀ t) ∧
      poloidalH p k (velocity p k (U t)) = poloidalH p k (velocity p k (U₀ t)) :=
  transverse_forcing_height p k ordered U U₀ hf ((transverseLoad p k).comp_memLp' hτ) hu hu₀
    weakU weakU₀ continuousU continuousU₀ aeU aeU₀
    (Eventually.of_forall fun t => transverseLoad_poloidalV p k (τ t)) initial

section ExactAxiomGuards

/-- info: 'Navier.Semantics.FreeSurfaceModeCrosswind.strainMap_inner_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeCrosswind.strainMap_inner_split

/-- info: 'Navier.Semantics.FreeSurfaceModeCrosswind.poloidalH_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeCrosswind.poloidalH_adjoint

/-- info: 'Navier.Semantics.FreeSurfaceModeCrosswind.poloidalV_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeCrosswind.poloidalV_adjoint

/-- info: 'Navier.Semantics.FreeSurfaceModeCrosswind.coupledForm_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeCrosswind.coupledForm_split

/-- info: 'Navier.Semantics.FreeSurfaceModeCrosswind.pivot_poloidal_transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeCrosswind.pivot_poloidal_transverse

/-- info: 'Navier.Semantics.FreeSurfaceModeCrosswind.weak_derivative_poloidal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeCrosswind.weak_derivative_poloidal

/-- info: 'Navier.Semantics.FreeSurfaceModeCrosswind.transverse_forcing_poloidal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeCrosswind.transverse_forcing_poloidal

/-- info: 'Navier.Semantics.FreeSurfaceModeCrosswind.transverse_forcing_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeCrosswind.transverse_forcing_height

/-- info: 'Navier.Semantics.FreeSurfaceModeCrosswind.transverse_forcing_height_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeCrosswind.transverse_forcing_height_error

/-- info: 'Navier.Semantics.FreeSurfaceModeCrosswind.transverse_traction_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeCrosswind.transverse_traction_height

end ExactAxiomGuards

end
end Navier.Semantics.FreeSurfaceModeCrosswind
