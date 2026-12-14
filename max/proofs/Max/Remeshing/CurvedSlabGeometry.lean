import Max.Remeshing.RetainedBoxPhysical
import Mathlib.LinearAlgebra.CrossProduct

/-! The two slabs and their port-driven current share a volume-preserving
curved chart. Fields and cochains use the corresponding Piola transforms. -/

namespace Max.CurvedSlabGeometry

open MeasureTheory Set Matrix
open Max.BoxTransferEntities
open Max.MaskedGradientPatch (partialX partialY partialZ gradient divergence)
open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

abbrev Point := Max.RetainedBoxPhysical.Point
abbrev Vector3 := Max.RetainedBoxPhysical.Vector3

/-- The polynomial shear is a bijection of the ambient Cartesian space. -/
def chart : Point ≃ᵐ Point where
  toFun p := (p.1, p.2.1, p.2.2 + p.1 * p.2.1)
  invFun p := (p.1, p.2.1, p.2.2 - p.1 * p.2.1)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := (continuous_fst.prodMk (continuous_snd.fst.prodMk
    (continuous_snd.snd.add (continuous_fst.mul continuous_snd.fst)))).measurable
  measurable_invFun := (continuous_fst.prodMk (continuous_snd.fst.prodMk
    (continuous_snd.snd.sub (continuous_fst.mul continuous_snd.fst)))).measurable

@[simp] theorem chart_apply (p : Point) : chart p = (p.1, p.2.1, p.2.2 + p.1 * p.2.1) := rfl

@[simp] theorem chart_symm_apply (p : Point) :
    chart.symm p = (p.1, p.2.1, p.2.2 - p.1 * p.2.1) := rfl

/-- On the shared face, the height of the mapped midpoint differs from the
midpoint of the two mapped heights. -/
theorem chart_curves_shared_face :
    (chart (1 / 2, 1 / 2, 1)).2.2 ≠
      ((chart (1 / 4, 1 / 4, 1)).2.2 + (chart (3 / 4, 3 / 4, 1)).2.2) / 2 := by
  norm_num

/-- Reassociating the product exposes a translation on each vertical fiber. -/
theorem chart_measure_preserving : MeasurePreserving chart (volume : Measure Point) volume := by
  let assoc : (ℝ × ℝ) × ℝ ≃ᵐ Point := MeasurableEquiv.prodAssoc
  have assoc_preserving : MeasurePreserving assoc := volume_preserving_prodAssoc
  have shear_preserving : MeasurePreserving
      (fun p : (ℝ × ℝ) × ℝ => (p.1, p.2 + p.1.1 * p.1.2)) volume volume := by
    exact (MeasurePreserving.id (volume : Measure (ℝ × ℝ))).skew_product
      (g := fun xy z => z + xy.1 * xy.2)
      (continuous_snd.add (continuous_fst.fst.mul continuous_fst.snd)).measurable
      (ae_of_all _ fun xy => (measurePreserving_add_right (volume : Measure ℝ) (xy.1 * xy.2)).map_eq)
  exact assoc_preserving.comp (shear_preserving.comp (MeasurePreserving.symm assoc assoc_preserving))

def physicalDomain : Set Point := chart '' Max.RetainedBoxPhysical.domain
def physicalRetained : Set Point := chart '' Max.RetainedBoxPhysical.retained
def physicalOmitted : Set Point := chart '' Max.RetainedBoxPhysical.omitted

private theorem image_cell_measurable (c d : ℝ) :
    MeasurableSet (chart '' Max.RetainedBoxPhysical.cell c d) :=
  chart.measurableSet_image.mpr (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))

theorem physicalDomain_measurable : MeasurableSet physicalDomain := image_cell_measurable 0 2
theorem physicalRetained_measurable : MeasurableSet physicalRetained := image_cell_measurable 0 1
theorem physicalOmitted_measurable : MeasurableSet physicalOmitted := image_cell_measurable 1 2

theorem cell_partition : physicalDomain = physicalRetained ∪ physicalOmitted ∧
    Disjoint physicalRetained physicalOmitted := by
  obtain ⟨covered, disjoint⟩ := Max.RetainedBoxPhysical.cell_partition
  constructor
  · rw [physicalDomain, covered, Set.image_union]
    rfl
  · exact Set.disjoint_image_of_injective chart.injective disjoint

/-- The measures on both sides are restrictions of ambient Lebesgue volume. -/
theorem integral_chart (s : Set Point) (f : Point → ℝ) :
    (∫ p in chart '' s, f p) = ∫ p in s, f (chart p) :=
  chart_measure_preserving.setIntegral_image_emb chart.measurableEmbedding f s

/-- Coordinate Jacobian of `chart` at a reference point. -/
def jacobian (p : Point) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1, 0; p.2.1, p.1, 1]

/-- Inverse Jacobian at the image of the same reference point. -/
def inverseJacobian (p : Point) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1, 0; -p.2.1, -p.1, 1]

theorem chart_partials (p : Point) (row column : Fin 3) :
    ![partialX, partialY, partialZ] column
      (fun q => ![(chart q).1, (chart q).2.1, (chart q).2.2] row) p = jacobian p row column := by
  fin_cases row <;> fin_cases column <;> simp [jacobian, partialX, partialY, partialZ]

theorem jacobian_det (p : Point) : (jacobian p).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [jacobian]

theorem jacobian_inverse (p : Point) :
    jacobian p * inverseJacobian p = 1 ∧ inverseJacobian p * jacobian p = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [jacobian, inverseJacobian, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

/-- The contravariant Piola transform has determinant factor one here. -/
def piolaFlux (p : Point) (v : Vector3) : Vector3 :=
  WithLp.toLp 2 (jacobian p *ᵥ WithLp.ofLp v)

/-- The covariant Piola transform uses the inverse transpose. -/
def piolaField (p : Point) (v : Vector3) : Vector3 :=
  WithLp.toLp 2 ((inverseJacobian p)ᵀ *ᵥ WithLp.ofLp v)

private theorem piolaFlux_coordinates (p : Point) (v : Vector3) :
    piolaFlux p v = !₂[v 0, v 1, v 2 + p.2.1 * v 0 + p.1 * v 1] := by
  ext k
  fin_cases k <;> simp [piolaFlux, jacobian, dotProduct, Fin.sum_univ_three]
  ring

private theorem piolaField_coordinates (p : Point) (v : Vector3) :
    piolaField p v = !₂[v 0 - p.2.1 * v 2, v 1 - p.1 * v 2, v 2] := by
  ext k
  fin_cases k <;> simp [piolaField, inverseJacobian, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

def pushFlux (v : Point → Vector3) (p : Point) : Vector3 :=
  piolaFlux (chart.symm p) (v (chart.symm p))

def pushField (v : Point → Vector3) (p : Point) : Vector3 :=
  piolaField (chart.symm p) (v (chart.symm p))

@[simp] theorem pushFlux_chart (v : Point → Vector3) (p : Point) :
    pushFlux v (chart p) = piolaFlux p (v p) := by
  rw [pushFlux, chart.symm_apply_apply]

@[simp] theorem pushField_chart (v : Point → Vector3) (p : Point) :
    pushField v (chart p) = piolaField p (v p) := by
  rw [pushField, chart.symm_apply_apply]

private theorem coordinate_inner (u v : Vector3) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Real.inner_apply]

theorem piola_pairing (p : Point) (u v : Vector3) :
    ⟪piolaFlux p u, piolaField p v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [piolaFlux_coordinates, piolaField_coordinates]
  simp [coordinate_inner, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  ring

/-- The current is driven by the two x ports. -/
def current (i : Fin 1 → ℝ) : Point → Vector3 :=
  pushFlux (Max.RetainedBoxPhysical.currentReconstruction i)

def field (e : Fin 2 → ℝ) : Point → Vector3 :=
  pushField (Max.RetainedBoxPhysical.fieldReconstruction e)

def curl (e : Fin 2 → ℝ) : Point → Vector3 :=
  pushFlux (Max.RetainedBoxPhysical.curlReconstruction e)

theorem current_coordinates (i : Fin 1 → ℝ) (p : Point) :
    current i p = !₂[i 0, 0, p.2.1 * i 0] := by
  simp [current, pushFlux, piolaFlux_coordinates, Max.RetainedBoxPhysical.currentReconstruction]

theorem field_coordinates (e : Fin 2 → ℝ) (p : Point) :
    field e p = !₂[e 0 * (p.2.2 - 1) + e 1 * p.2.1 - 2 * e 0 * p.1 * p.2.1,
      -e 0 * p.1 ^ 2, e 0 * p.1] := by
  ext k
  fin_cases k <;>
    simp [field, pushField, piolaField_coordinates, Max.RetainedBoxPhysical.fieldReconstruction] <;> ring

theorem curl_coordinates (e : Fin 2 → ℝ) (p : Point) : curl e p = !₂[0, 0, -e 1] := by
  simp [curl, pushFlux, piolaFlux_coordinates, Max.RetainedBoxPhysical.curlReconstruction]

theorem current_chart (i : Fin 1 → ℝ) (p : Point) :
    current i (chart p) = !₂[i 0, 0, p.2.1 * i 0] := by
  rw [current_coordinates, chart_apply]

theorem field_chart (e : Fin 2 → ℝ) (p : Point) :
    field e (chart p) = !₂[e 0 * (p.2.2 - 1) + e 1 * p.2.1 - e 0 * p.1 * p.2.1,
      -e 0 * p.1 ^ 2, e 0 * p.1] := by
  rw [field, pushField_chart, piolaField_coordinates]
  ext k
  fin_cases k <;> simp [Max.RetainedBoxPhysical.fieldReconstruction] <;> ring

theorem curl_chart (e : Fin 2 → ℝ) (p : Point) : curl e (chart p) = !₂[0, 0, -e 1] :=
  curl_coordinates e (chart p)

theorem pairing_chart (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (p : Point) :
    ⟪current i (chart p), field e (chart p)⟫_ℝ =
      ⟪Max.RetainedBoxPhysical.currentReconstruction i p, Max.RetainedBoxPhysical.fieldReconstruction e p⟫_ℝ := by
  rw [current, field, pushFlux_chart, pushField_chart, piola_pairing]

private theorem continuous_vector {a b c : Point → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun p => !₂[a p, b p, c p]) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  rw [continuous_pi_iff]
  intro k
  fin_cases k
  · exact ha
  · exact hb
  · exact hc

theorem current_continuous (i : Fin 1 → ℝ) : Continuous (current i) := by
  rw [funext (current_coordinates i)]
  apply continuous_vector <;> fun_prop

theorem field_continuous (e : Fin 2 → ℝ) : Continuous (field e) := by
  rw [funext (field_coordinates e)]
  apply continuous_vector <;> fun_prop

theorem curl_continuous (e : Fin 2 → ℝ) : Continuous (curl e) := by
  rw [funext (curl_coordinates e)]
  exact continuous_const

theorem current_divergence_free (i : Fin 1 → ℝ) (p : Point) : divergence (current i) p = 0 := by
  simp [divergence, current_coordinates, partialX, partialY, partialZ]

theorem field_curl (e : Fin 2 → ℝ) (p : Point) :
    Max.MaskedGradientPatch.curl (field e) p = curl e p := by
  have hy : HasDerivAt (fun y : ℝ => e 0 * (p.2.2 - 1) + e 1 * y - 2 * e 0 * p.1 * y)
      (e 1 - 2 * e 0 * p.1) p.2.1 := by
    simpa [Pi.sub_def] using
      (((hasDerivAt_id p.2.1).const_mul (e 1)).const_add (e 0 * (p.2.2 - 1))).sub
      ((hasDerivAt_id p.2.1).const_mul (2 * e 0 * p.1))
  ext k
  fin_cases k <;>
    simp [Max.MaskedGradientPatch.curl, curl_coordinates, field_coordinates, partialX, partialY,
      partialZ, hy.deriv]
  ring

/-- The admitted scalar potential in physical coordinates. -/
def potential (a : ℝ) (p : Point) : ℝ :=
  Max.RetainedBoxPhysical.potential a (chart.symm p)

theorem field_gradient (a : ℝ) (p : Point) :
    field ![a, 0] p = gradient (potential a) p := by
  have dx : HasDerivAt (fun x : ℝ => a * x * (p.2.2 - x * p.2.1 - 1))
      (a * (p.2.2 - 1) - 2 * a * p.1 * p.2.1) p.1 := by
    have x := hasDerivAt_id p.1
    apply ((x.const_mul a).mul (((x.mul_const p.2.1).const_sub p.2.2).sub_const 1)).congr_deriv
    simp only [id_eq]
    ring
  have dy : HasDerivAt (fun y : ℝ => a * p.1 * (p.2.2 - p.1 * y - 1))
      (-a * p.1 ^ 2) p.2.1 := by
    have y := hasDerivAt_id p.2.1
    apply ((((y.const_mul p.1).const_sub p.2.2).sub_const 1).const_mul (a * p.1)).congr_deriv
    ring
  have dz : HasDerivAt (fun z : ℝ => a * p.1 * (z - p.1 * p.2.1 - 1)) (a * p.1) p.2.2 := by
    simpa using (((hasDerivAt_id p.2.2).sub_const (p.1 * p.2.1)).sub_const (1 : ℝ)).const_mul (a * p.1)
  change field ![a, 0] p = !₂[deriv (fun x => a * x * (p.2.2 - x * p.2.1 - 1)) p.1,
    deriv (fun y => a * p.1 * (p.2.2 - p.1 * y - 1)) p.2.1,
    deriv (fun z => a * p.1 * (z - p.1 * p.2.1 - 1)) p.2.2]
  rw [dx.deriv, dy.deriv, dz.deriv]
  simp [field_coordinates]

/-- The oriented area vector is the cross product of the two mapped
parametric tangents. -/
private def orientedArea (p : Point) (u v : Vector3) : Vector3 :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp (piolaFlux p u)) (WithLp.ofLp (piolaFlux p v)))

private theorem orientedArea_piola (p : Point) (u v : Vector3) :
    orientedArea p u v = piolaField p (WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v))) := by
  rw [orientedArea, piolaFlux_coordinates, piolaFlux_coordinates, piolaField_coordinates]
  ext k
  fin_cases k <;> simp [cross_apply, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- Positive-coordinate flux through a mapped face, using its chart area
vector. The two tangents are ordered cyclically. -/
def faceFlux (depth : ℝ) (j : Point → Vector3) (f : EntityIndex) : ℝ :=
  match f.axis with
  | .X => ∫ q in Ioc (0 : ℝ) 1 ×ˢ Ioc 0 depth,
      ⟪j (chart (f.x, q)), orientedArea (f.x, q) !₂[0, 1, 0] !₂[0, 0, 1]⟫_ℝ
  | .Y => ∫ q in Ioc (0 : ℝ) 1 ×ˢ Ioc 0 depth,
      ⟪j (chart (q.1, f.y, q.2)), orientedArea (q.1, f.y, q.2) !₂[0, 0, 1] !₂[1, 0, 0]⟫_ℝ
  | .Z => ∫ q in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
      ⟪j (chart (q.1, q.2, f.z * depth)),
        orientedArea (q.1, q.2, f.z * depth) !₂[1, 0, 0] !₂[0, 1, 0]⟫_ℝ

/-- Positive-direction circulation along the image of the indexed unit edge. -/
def edgeCirculation (E : Point → Vector3) (e : EntityIndex) : ℝ :=
  match e.axis with
  | .X => ∫ x in (e.x : ℝ)..(e.x : ℝ) + 1,
      ⟪piolaFlux (x, e.y, e.z) !₂[1, 0, 0], E (chart (x, e.y, e.z))⟫_ℝ
  | .Y => ∫ y in (e.y : ℝ)..(e.y : ℝ) + 1,
      ⟪piolaFlux (e.x, y, e.z) !₂[0, 1, 0], E (chart (e.x, y, e.z))⟫_ℝ
  | .Z => ∫ z in (e.z : ℝ)..(e.z : ℝ) + 1,
      ⟪piolaFlux (e.x, e.y, z) !₂[0, 0, 1], E (chart (e.x, e.y, z))⟫_ℝ

theorem face_flux_chart (depth : ℝ) (j : Point → Vector3) (f : EntityIndex) :
    faceFlux depth (pushFlux j) f = Max.RetainedBoxPhysical.faceFlux depth j f := by
  cases direction : f.axis <;>
    simp only [faceFlux, Max.RetainedBoxPhysical.faceFlux, direction, pushFlux_chart, orientedArea_piola,
      piola_pairing]
  all_goals
    apply setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc)
    intro q _
    norm_num [coordinate_inner, cross_apply, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem edge_circulation_chart (E : Point → Vector3) (e : EntityIndex) :
    edgeCirculation (pushField E) e = Max.RetainedBoxPhysical.edgeCirculation E e := by
  cases direction : e.axis <;>
    simp only [edgeCirculation, Max.RetainedBoxPhysical.edgeCirculation, direction, pushField_chart,
      piola_pairing]
  all_goals
    apply intervalIntegral.integral_congr
    intro t _
    norm_num [coordinate_inner, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

open Max.RetainedBoxPhysical (currentEmbedding fieldEmbedding faceEntity edgeEntity fullEdgeEntity
  fullCurrentCochain fullFieldCochain)

theorem current_embedding_flux (i : Fin 1 → ℝ) (k : Fin 6) :
    (currentEmbedding *ᵥ i) k = faceFlux 1 (current i) (faceEntity k) := by
  rw [current, face_flux_chart]
  exact Max.RetainedBoxPhysical.current_embedding_flux i k

theorem field_embedding_circulation (e : Fin 2 → ℝ) (k : Fin 12) :
    (fieldEmbedding *ᵥ e) k = edgeCirculation (field e) (edgeEntity k) := by
  rw [field, edge_circulation_chart]
  exact Max.RetainedBoxPhysical.field_embedding_circulation e k

theorem full_current_cochain (i : ℤ) (k : Fin 6) :
    (fullCurrentCochain i k : ℝ) = faceFlux 2 (current ![(i : ℝ)]) (faceEntity k) := by
  rw [current, face_flux_chart]
  exact Max.RetainedBoxPhysical.full_current_cochain i k

theorem full_field_cochain (a b : ℤ) (k : Fin 20) :
    (fullFieldCochain a b k : ℝ) = edgeCirculation (field ![(a : ℝ), (b : ℝ)]) (fullEdgeEntity k) := by
  rw [field, edge_circulation_chart]
  exact Max.RetainedBoxPhysical.full_field_cochain a b k

/-- The outward fluxes at the two ports balance and the lateral fluxes vanish. -/
theorem parent_current_flux_balance (i : Fin 1 → ℝ) :
    -faceFlux 2 (current i) (faceEntity 0) + faceFlux 2 (current i) (faceEntity 1) = 0 ∧
      ∀ k : Fin 6, (faceEntity k).axis ≠ .X → faceFlux 2 (current i) (faceEntity k) = 0 := by
  simpa only [current, face_flux_chart] using Max.RetainedBoxPhysical.parent_current_flux_balance i

end

end Max.CurvedSlabGeometry

/-- info: 'Max.CurvedSlabGeometry.chart_measure_preserving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSlabGeometry.chart_measure_preserving

/-- info: 'Max.CurvedSlabGeometry.integral_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSlabGeometry.integral_chart

/-- info: 'Max.CurvedSlabGeometry.pairing_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSlabGeometry.pairing_chart

/-- info: 'Max.CurvedSlabGeometry.field_curl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSlabGeometry.field_curl

/-- info: 'Max.CurvedSlabGeometry.face_flux_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSlabGeometry.face_flux_chart

/-- info: 'Max.CurvedSlabGeometry.edge_circulation_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSlabGeometry.edge_circulation_chart

/-- info: 'Max.CurvedSlabGeometry.field_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSlabGeometry.field_gradient
