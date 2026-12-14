import Max.Whitney.MaskedGradientPatch
import Max.Frontiers.MixedPairingFixtureBox
import Max.Whitney.ProjectedResidual
import Mathlib.LinearAlgebra.Matrix.Notation

/-! A coarse conducting box and two unit field cells share the same domain.
The retained overlap is the lower field cell, where both reconstructions
restrict to the registered unit-box spaces. -/

namespace Max.RetainedBoxPhysical

open MeasureTheory Set Matrix Max.BoxTransferConstructor Max.BoxTransferEntities
open Max.MaskedPairing Max.MixedPairing Max.MixedPairingFixtureBox Max.ProjectedResidual
open Aeneas Aeneas.Std
open scoped BigOperators InnerProductSpace

set_option autoImplicit false

noncomputable section

abbrev Point := Max.MaskedGradientPatch.Point
abbrev Vector3 := Max.MaskedGradientPatch.Vector3

/-- A unit x/y section with the given z endpoints. -/
def cell (c d : ℝ) : Set Point := Ioc 0 1 ×ˢ (Ioc 0 1 ×ˢ Ioc c d)

def domain : Set Point := cell 0 2

def retained : Set Point := cell 0 1

def omitted : Set Point := cell 1 2

private theorem cell_measurable (c d : ℝ) : MeasurableSet (cell c d) :=
  measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)

private theorem cell_integrable {f : Point → ℝ} (hf : Continuous f) (c d : ℝ) :
    IntegrableOn f (cell c d) := by
  apply (hf.continuousOn.integrableOn_compact
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
  exact Set.prod_mono Ioc_subset_Icc_self (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private theorem cell_integral_add {f g : Point → ℝ} {c d : ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ p in cell c d, f p + g p) = (∫ p in cell c d, f p) + (∫ p in cell c d, g p) :=
  integral_add (cell_integrable hf c d) (cell_integrable hg c d)

theorem cell_volume {c d : ℝ} (hz : c ≤ d) : (volume : Measure Point).real (cell c d) = d - c := by
  rw [cell, Measure.volume_eq_prod, measureReal_prod_prod, Measure.volume_eq_prod,
    measureReal_prod_prod]
  norm_num [Real.volume_real_Ioc_of_le hz, Real.volume_real_Ioc]

theorem cell_partition : domain = retained ∪ omitted ∧ Disjoint retained omitted := by
  constructor
  · rw [domain, retained, omitted, cell, cell, cell, ← Set.prod_union, ← Set.prod_union,
      Set.Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2)]
  · rw [Set.disjoint_left]
    intro p hp hq
    exact (not_lt_of_ge hp.2.2.2) hq.2.2.1

private def tensor (f g h : ℝ → ℝ) (p : Point) : ℝ :=
  f p.1 * (g p.2.1 * h p.2.2)

private theorem tensor_continuous {f g h : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) : Continuous (tensor f g h) :=
  (hf.comp continuous_fst).mul ((hg.comp continuous_snd.fst).mul (hh.comp continuous_snd.snd))

private theorem tensor_integral {c d : ℝ} (hz : c ≤ d) (f g h : ℝ → ℝ) :
    (∫ p in cell c d, tensor f g h p) =
      (∫ x in (0 : ℝ)..1, f x) * ((∫ y in (0 : ℝ)..1, g y) * (∫ z in c..d, h z)) := by
  change (∫ p in Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc c d),
    f p.1 * (g p.2.1 * h p.2.2) ∂(volume.prod volume)) = _
  rw [setIntegral_prod_mul f (fun p : ℝ × ℝ => g p.1 * h p.2),
    Measure.volume_eq_prod, setIntegral_prod_mul g h]
  simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le hz]

/-- Face indices in the registered X, Y, Z blocks. -/
def faceEntity (k : Fin 6) : EntityIndex :=
  ![⟨.X, 0, 0, 0⟩, ⟨.X, 1, 0, 0⟩, ⟨.Y, 0, 0, 0⟩,
    ⟨.Y, 0, 1, 0⟩, ⟨.Z, 0, 0, 0⟩, ⟨.Z, 0, 0, 1⟩] k

/-- Edge indices in the registered X, Y, Z blocks with z varying fastest. -/
def edgeEntity (k : Fin 12) : EntityIndex :=
  ![⟨.X, 0, 0, 0⟩, ⟨.X, 0, 0, 1⟩, ⟨.X, 0, 1, 0⟩, ⟨.X, 0, 1, 1⟩,
    ⟨.Y, 0, 0, 0⟩, ⟨.Y, 0, 0, 1⟩, ⟨.Y, 1, 0, 0⟩, ⟨.Y, 1, 0, 1⟩,
    ⟨.Z, 0, 0, 0⟩, ⟨.Z, 0, 1, 0⟩, ⟨.Z, 1, 0, 0⟩, ⟨.Z, 1, 1, 0⟩] k

theorem face_entity_order (k : Fin 6) :
    (boxOrder (conductorSizes unitAxis unitAxis unitAxis) true)[k.val]? = some (faceEntity k) := by
  fin_cases k <;> rfl

theorem edge_entity_order (k : Fin 12) :
    (boxOrder (fieldSizes unitAxis unitAxis unitAxis) false)[k.val]? = some (edgeEntity k) := by
  fin_cases k <;> rfl

private def hat (endPoint : Nat) (t : ℝ) : ℝ := if endPoint = 0 then 1 - t else t

/-- The RT0 face shape with positive-coordinate unit flux at its face. -/
def faceBasis (k : Fin 6) (p : Point) : Vector3 :=
  let f := faceEntity k
  match f.axis with
  | .X => !₂[hat f.x p.1, 0, 0]
  | .Y => !₂[0, hat f.y p.2.1, 0]
  | .Z => !₂[0, 0, hat f.z p.2.2]

/-- The lowest order tensor edge shape with unit circulation at its edge. -/
def edgeBasis (k : Fin 12) (p : Point) : Vector3 :=
  let e := edgeEntity k
  match e.axis with
  | .X => !₂[hat e.y p.2.1 * hat e.z p.2.2, 0, 0]
  | .Y => !₂[0, hat e.x p.1 * hat e.z p.2.2, 0]
  | .Z => !₂[0, 0, hat e.x p.1 * hat e.y p.2.1]

def faceReconstruction (i : Fin 6 → ℝ) (p : Point) : Vector3 := ∑ k, i k • faceBasis k p

def edgeReconstruction (e : Fin 12 → ℝ) (p : Point) : Vector3 := ∑ k, e k • edgeBasis k p

/-- A constant port current, with the same positive-coordinate density at both x faces. -/
def currentReconstruction (i : Fin 1 → ℝ) (_ : Point) : Vector3 := !₂[i 0, 0, 0]

/-- The gradient of `x * (z - 1)` and the complementary field `y eₓ`. -/
def fieldReconstruction (e : Fin 2 → ℝ) (p : Point) : Vector3 :=
  !₂[e 0 * (p.2.2 - 1) + e 1 * p.2.1, 0, e 0 * p.1]

/-- The unit-cell face fluxes of the retained current. -/
def currentEmbedding : Matrix (Fin 6) (Fin 1) ℝ := !![1; 1; 0; 0; 0; 0]

/-- The oriented unit-edge circulations of the two admitted fields. -/
def fieldEmbedding : Matrix (Fin 12) (Fin 2) ℝ :=
  !![-1, 0; 0, 0; -1, 1; 0, 1; 0, 0; 0, 0; 0, 0; 0, 0; 0, 0; 0, 0; 1, 0; 1, 0]

def currentMetric : Matrix (Fin 1) (Fin 1) ℝ := !![2]

def volumeMetric : Matrix (Fin 2) (Fin 2) ℝ := !![4 / 3, 0; 0, 2 / 3]

/-- The unit-length graph Gram on the full two-cell field mesh. -/
def fieldMetric : Matrix (Fin 2) (Fin 2) ℝ := !![4 / 3, 0; 0, 8 / 3]

def reference : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]

def mask : Matrix (Fin 1) (Fin 2) ℝ := !![-1 / 2, -1 / 2]

def raw : Matrix (Fin 1) (Fin 2) ℝ := reference + mask

def projector : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

def ideal : Matrix (Fin 1) (Fin 2) ℝ := raw * (1 - projector)

theorem current_restriction (i : Fin 1 → ℝ) (p : Point) :
    faceReconstruction (currentEmbedding *ᵥ i) p = currentReconstruction i p := by
  ext k
  fin_cases k <;> simp [faceReconstruction, currentEmbedding, currentReconstruction, faceBasis,
    faceEntity, hat, mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem field_restriction (e : Fin 2 → ℝ) (p : Point) :
    edgeReconstruction (fieldEmbedding *ᵥ e) p = fieldReconstruction e p := by
  ext k
  fin_cases k <;> simp [edgeReconstruction, fieldEmbedding, fieldReconstruction, edgeBasis,
    edgeEntity, hat, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- The positive-coordinate flux through the physical face. The normal z
coordinate of a top face uses the box depth, as do the x and y face areas. -/
def faceFlux (depth : ℝ) (j : Point → Vector3) (f : EntityIndex) : ℝ :=
  match f.axis with
  | .X => ∫ q in Ioc (0 : ℝ) 1 ×ˢ Ioc 0 depth, j (f.x, q) 0
  | .Y => ∫ q in Ioc (0 : ℝ) 1 ×ˢ Ioc 0 depth, j (q.1, f.y, q.2) 1
  | .Z => ∫ q in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, j (q.1, q.2, f.z * depth) 2

/-- The line integral in the positive direction along the indexed unit edge. -/
def edgeCirculation (E : Point → Vector3) (e : EntityIndex) : ℝ :=
  match e.axis with
  | .X => ∫ x in (e.x : ℝ)..(e.x : ℝ) + 1, E (x, e.y, e.z) 0
  | .Y => ∫ y in (e.y : ℝ)..(e.y : ℝ) + 1, E (e.x, y, e.z) 1
  | .Z => ∫ z in (e.z : ℝ)..(e.z : ℝ) + 1, E (e.x, e.y, z) 2

/-- The circulation cochain can be evaluated over integers before decoding. -/
def fieldEdgeCount {K : Type*} [Ring K] (a b : K) (e : EntityIndex) : K :=
  match e.axis with
  | .X => a * ((e.z : K) - 1) + b * (e.y : K)
  | .Y => 0
  | .Z => a * (e.x : K)

private theorem flux_formula (depth : ℝ) (hd : 0 ≤ depth) (i : Fin 1 → ℝ) (f : EntityIndex) :
    faceFlux depth (currentReconstruction i) f =
      match f.axis with
      | .X => depth * i 0
      | .Y => 0
      | .Z => 0 := by
  cases direction : f.axis <;> simp [faceFlux, direction, currentReconstruction,
    Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Ioc, hd,
    smul_eq_mul]

theorem field_edge_circulation (e : Fin 2 → ℝ) (k : EntityIndex) :
    edgeCirculation (fieldReconstruction e) k = fieldEdgeCount (e 0) (e 1) k := by
  cases direction : k.axis <;> simp [edgeCirculation, fieldReconstruction, fieldEdgeCount,
    direction, intervalIntegral.integral_const, smul_eq_mul]

theorem current_embedding_flux (i : Fin 1 → ℝ) (k : Fin 6) :
    (currentEmbedding *ᵥ i) k = faceFlux 1 (currentReconstruction i) (faceEntity k) := by
  rw [flux_formula 1 (by norm_num)]
  fin_cases k <;> simp [currentEmbedding, mulVec, dotProduct, faceEntity]

theorem field_embedding_circulation (e : Fin 2 → ℝ) (k : Fin 12) :
    (fieldEmbedding *ᵥ e) k = edgeCirculation (fieldReconstruction e) (edgeEntity k) := by
  rw [field_edge_circulation]
  fin_cases k <;> simp [fieldEmbedding, mulVec, dotProduct, Fin.sum_univ_two, fieldEdgeCount, edgeEntity]

private theorem fullGrid_fits : 3 ≤ Usize.max := by
  rcases Usize.bounds_eq with bound | bound
  · rw [bound, U32.max_eq]
    decide
  · rw [bound, U64.max_eq]
    decide

/-- The full z grids have one conductor interval and two unit field intervals. -/
def fullZAxis : AxisInput :=
  ⟨⟨[0#u16, 2#u16], le_trans (by decide : 2 ≤ 3) fullGrid_fits⟩,
    ⟨[0#u16, 1#u16, 2#u16], fullGrid_fits⟩⟩

theorem parent_face_entity_order (k : Fin 6) :
    (boxOrder (conductorSizes unitAxis unitAxis fullZAxis) true)[k.val]? = some (faceEntity k) := by
  fin_cases k <;> rfl

def fullFieldEntities : List EntityIndex := boxOrder (fieldSizes unitAxis unitAxis fullZAxis) false

theorem full_field_count : fullFieldEntities.length = 20 := by decide

def fullEdgeEntity (k : Fin 20) : EntityIndex :=
  fullFieldEntities.get ⟨k.val, full_field_count.symm ▸ k.isLt⟩

def fullFieldCochain (a b : ℤ) (k : Fin 20) : ℤ := fieldEdgeCount a b (fullEdgeEntity k)

def fullCurrentCochain (i : ℤ) (k : Fin 6) : ℤ := ![2 * i, 2 * i, 0, 0, 0, 0] k

theorem full_current_cochain (i : ℤ) (k : Fin 6) :
    (fullCurrentCochain i k : ℝ) = faceFlux 2 (currentReconstruction ![(i : ℝ)]) (faceEntity k) := by
  rw [flux_formula 2 (by norm_num)]
  fin_cases k <;> simp [fullCurrentCochain, faceEntity]

theorem full_field_cochain (a b : ℤ) (k : Fin 20) :
    (fullFieldCochain a b k : ℝ) = edgeCirculation (fieldReconstruction ![(a : ℝ), (b : ℝ)])
      (fullEdgeEntity k) := by
  rw [field_edge_circulation]
  cases direction : (fullEdgeEntity k).axis <;> simp [fullFieldCochain, fieldEdgeCount, direction]

/-- The retained edges occur at these same oriented indices in the full field mesh. -/
def retainedEdgeParent (k : Fin 12) : Fin 20 := ![0, 1, 3, 4, 6, 7, 9, 10, 12, 14, 16, 18] k

theorem retained_edge_in_full (k : Fin 12) : fullEdgeEntity (retainedEdgeParent k) = edgeEntity k := by
  fin_cases k <;> rfl

theorem retained_cochain (a b : ℤ) (k : Fin 12) :
    (fieldEmbedding *ᵥ ![(a : ℝ), (b : ℝ)]) k = (fullFieldCochain a b (retainedEdgeParent k) : ℝ) := by
  rw [full_field_cochain, retained_edge_in_full, field_embedding_circulation]

def upperEdgeParent (k : Fin 12) : Fin 20 := ![1, 2, 4, 5, 7, 8, 10, 11, 13, 15, 17, 19] k

theorem upper_edge_in_full (k : Fin 12) :
    fullEdgeEntity (upperEdgeParent k) = { edgeEntity k with z := (edgeEntity k).z + 1 } := by
  fin_cases k <;> rfl

/-- The upper cell reconstructs the same polynomial from its own full-mesh
edge values and the translated unit-cell coordinates. -/
theorem upper_field_restriction (e : Fin 2 → ℝ) (p : Point) :
    edgeReconstruction (fun k => fieldEdgeCount (e 0) (e 1) (fullEdgeEntity (upperEdgeParent k)))
      (p.1, p.2.1, p.2.2 - 1) = fieldReconstruction e p := by
  simp_rw [upper_edge_in_full]
  ext k
  fin_cases k <;> simp [edgeReconstruction, fieldReconstruction, edgeBasis, fieldEdgeCount,
    edgeEntity, hat, Fin.sum_univ_succ] <;> ring

def potential (a : ℝ) (p : Point) : ℝ := a * p.1 * (p.2.2 - 1)

def curlReconstruction (e : Fin 2 → ℝ) (_ : Point) : Vector3 := !₂[0, 0, -e 1]

open Max.MaskedGradientPatch (gradient curl divergence partialX partialY partialZ)

theorem field_gradient (a : ℝ) (p : Point) :
    fieldReconstruction ![a, 0] p = gradient (potential a) p := by
  have hx : partialX (potential a) p = a * (p.2.2 - 1) := by
    simp [partialX, potential]
  have hz : partialZ (potential a) p = a * p.1 := by
    simp [partialZ, potential]
  ext k
  fin_cases k <;> simp [fieldReconstruction, gradient, hx, hz, partialY, potential]

theorem field_curl (e : Fin 2 → ℝ) (p : Point) :
    curl (fieldReconstruction e) p = curlReconstruction e p := by
  have hz : deriv (fun z : ℝ => e 0 * (z - 1) + e 1 * p.2.1) p.2.2 = e 0 := by
    simp
  have hx : deriv (fun x : ℝ => e 0 * x) p.1 = e 0 := by
    simp
  have hy : deriv (fun y : ℝ => e 0 * (p.2.2 - 1) + e 1 * y) p.2.1 = e 1 := by
    simp
  ext k
  fin_cases k <;> simp [curl, curlReconstruction, fieldReconstruction, partialX, partialY, partialZ,
    hx, hy, hz]

theorem current_divergence_free (i : Fin 1 → ℝ) (p : Point) :
    divergence (currentReconstruction i) p = 0 := by
  simp [divergence, currentReconstruction, partialX, partialY, partialZ]

/-- The two x ports carry opposite outward flux, and every lateral face is insulated. -/
theorem parent_current_flux_balance (i : Fin 1 → ℝ) :
    -faceFlux 2 (currentReconstruction i) (faceEntity 0) +
      faceFlux 2 (currentReconstruction i) (faceEntity 1) = 0 ∧
    ∀ k : Fin 6, (faceEntity k).axis ≠ .X → faceFlux 2 (currentReconstruction i) (faceEntity k) = 0 := by
  simp only [flux_formula 2 (by norm_num)]
  refine ⟨by simp [faceEntity], ?_⟩
  intro k transverse
  cases direction : (faceEntity k).axis <;> simp_all

private theorem row_action (a b : ℝ) (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    mixed (!![a, b] : Matrix (Fin 1) (Fin 2) ℝ) i e = i 0 * (a * e 0 + b * e 1) := by
  simp [mixed, dotProduct, mulVec, Fin.sum_univ_two]

theorem current_metric_eq (i : Fin 1 → ℝ) : energy currentMetric i = 2 * (i 0) ^ 2 := by
  simp [currentMetric, mixed, dotProduct, mulVec]
  ring

theorem volume_metric_eq (e : Fin 2 → ℝ) :
    energy volumeMetric e = (4 / 3) * (e 0) ^ 2 + (2 / 3) * (e 1) ^ 2 := by
  simp [volumeMetric, mixed, dotProduct, mulVec, Fin.sum_univ_two]
  ring

theorem field_metric_eq (e : Fin 2 → ℝ) :
    energy fieldMetric e = (4 / 3) * (e 0) ^ 2 + (8 / 3) * (e 1) ^ 2 := by
  simp [fieldMetric, mixed, dotProduct, mulVec, Fin.sum_univ_two]
  ring

theorem current_metric_nonnegative : QuadraticNonnegative currentMetric := by
  intro i
  rw [current_metric_eq]
  positivity

theorem volume_metric_nonnegative : QuadraticNonnegative volumeMetric := by
  intro e
  rw [volume_metric_eq]
  positivity

theorem field_metric_nonnegative : QuadraticNonnegative fieldMetric := by
  intro e
  rw [field_metric_eq]
  positivity

/-- The projector selects the admitted gradient of the single scalar basis. -/
theorem projector_coordinates (e : Fin 2 → ℝ) :
    projector *ᵥ e = ![e 0, 0] ∧ (1 - projector) *ᵥ e = ![0, e 1] := by
  have projected : projector *ᵥ e = ![e 0, 0] := by
    funext k
    fin_cases k <;> simp [projector, dotProduct, mulVec, Fin.sum_univ_two]
  refine ⟨projected, ?_⟩
  rw [sub_mulVec, one_mulVec, projected]
  funext k
  fin_cases k <;> simp

theorem projected_gradient (e : Fin 2 → ℝ) (p : Point) :
    fieldReconstruction (projector *ᵥ e) p = gradient (potential (e 0)) p := by
  rw [(projector_coordinates e).1, field_gradient]

theorem projector_idempotent : projector * projector = projector := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [projector, Matrix.mul_apply, Fin.sum_univ_two]

theorem projector_volume_adjoint : projectorᵀ * volumeMetric = volumeMetric * projector := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [projector, volumeMetric, Matrix.mul_apply, Fin.sum_univ_two]

theorem projector_graph_adjoint : projectorᵀ * fieldMetric = fieldMetric * projector := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [projector, fieldMetric, Matrix.mul_apply, Fin.sum_univ_two]

theorem reference_compatible : reference * projector = 0 := by
  ext i j
  fin_cases i
  fin_cases j <;> norm_num [reference, projector, Matrix.mul_apply, Fin.sum_univ_two]

theorem raw_eq : raw = !![-1 / 2, 1 / 2] := by
  ext i j
  fin_cases i
  fin_cases j <;> norm_num [raw, reference, mask]

theorem ideal_eq : ideal = !![0, 1 / 2] := by
  rw [ideal, raw_eq]
  ext i j
  fin_cases i
  fin_cases j <;> norm_num [projector, Matrix.mul_apply, Fin.sum_univ_two]

theorem ideal_residual : ideal - reference = !![0, -1 / 2] := by
  rw [ideal_eq]
  ext i j
  fin_cases i
  fin_cases j <;> norm_num [reference]

theorem volume_mask_bound : ComponentBound mask currentMetric volumeMetric (1 - projector) (3 / 16) := by
  apply (component_bound_iff _ _ _ _ _).mpr
  intro i e
  rw [(projector_coordinates e).2, mask, row_action, current_metric_eq, volume_metric_eq]
  norm_num
  ring_nf
  exact le_rfl

theorem graph_mask_bound : ComponentBound mask currentMetric fieldMetric (1 - projector) (3 / 64) := by
  apply (component_bound_iff _ _ _ _ _).mpr
  intro i e
  rw [(projector_coordinates e).2, mask, row_action, current_metric_eq, field_metric_eq]
  norm_num
  ring_nf
  exact le_rfl

private theorem vector_norm_sq (x y z : ℝ) : ‖!₂[x, y, z]‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rfl

private theorem vector_inner (x y z u v w : ℝ) :
    ⟪!₂[x, y, z], !₂[u, v, w]⟫_ℝ = x * u + y * v + z * w := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Real.inner_apply]
  rfl

private theorem integral_centered (c d : ℝ) :
    (∫ z in c..d, z - 1) = (d ^ 2 - c ^ 2) / 2 - (d - c) := by
  have line : IntervalIntegrable (fun z : ℝ => z) volume c d := continuous_id.intervalIntegrable c d
  have one : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume c d :=
    continuous_const.intervalIntegrable c d
  rw [intervalIntegral.integral_sub line one, integral_id, intervalIntegral.integral_const,
    smul_eq_mul, mul_one]

private theorem integral_centered_sq (c d : ℝ) :
    (∫ z in c..d, (z - 1) ^ 2) = ((d - 1) ^ 3 - (c - 1) ^ 3) / 3 := by
  have primitive (z : ℝ) : HasDerivAt (fun t : ℝ => (t - 1) ^ 3 / 3) ((z - 1) ^ 2) z := by
    simpa using (((hasDerivAt_id z).sub_const (1 : ℝ)).pow 3).div_const 3
  have continuous_square : Continuous (fun z : ℝ => (z - 1) ^ 2) :=
    (continuous_id.sub continuous_const).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => primitive z)
    (continuous_square.intervalIntegrable c d)]
  ring

private theorem pairing_cell (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) {c d : ℝ} (hz : c ≤ d) :
    (∫ p in cell c d, ⟪currentReconstruction i p, fieldReconstruction e p⟫_ℝ) =
      i 0 * (e 0 * ((d ^ 2 - c ^ 2) / 2 - (d - c)) + e 1 * ((d - c) / 2)) := by
  let one : ℝ → ℝ := fun _ => 1
  let fg := tensor one one (fun z => z - 1)
  let fq := tensor one id one
  have hg : Continuous fg :=
    tensor_continuous continuous_const continuous_const (continuous_id.sub continuous_const)
  have hq : Continuous fq := tensor_continuous continuous_const continuous_id continuous_const
  have hg' : Continuous (fun p => (i 0 * e 0) * fg p) := continuous_const.mul hg
  have hq' : Continuous (fun p => (i 0 * e 1) * fq p) := continuous_const.mul hq
  have expanded : (fun p => ⟪currentReconstruction i p, fieldReconstruction e p⟫_ℝ) =
      fun p => (i 0 * e 0) * fg p + (i 0 * e 1) * fq p := by
    funext p
    simp [currentReconstruction, fieldReconstruction, vector_inner, fg, fq, tensor, one]
    ring
  rw [expanded, cell_integral_add hg' hq', integral_const_mul, integral_const_mul]
  dsimp only [fg, fq]
  rw [tensor_integral hz, tensor_integral hz]
  norm_num [one, integral_centered, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The full reference pairs the reconstructed fields on their common physical domain. -/
theorem reference_action (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    mixed reference i e = ∫ p in domain, ⟪currentReconstruction i p, fieldReconstruction e p⟫_ℝ := by
  rw [reference, row_action, domain, pairing_cell i e (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The raw rule integrates the same fields over the retained unit cell. -/
theorem raw_action (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    mixed raw i e = ∫ p in retained, ⟪currentReconstruction i p, fieldReconstruction e p⟫_ℝ := by
  rw [raw_eq, row_action, retained, pairing_cell i e (by norm_num : (0 : ℝ) ≤ 1)]
  ring

def multiplicity : Point → ℝ := omitted.indicator (fun _ => -1)

theorem multiplicity_supported {p : Point} (outside : p ∉ omitted) : multiplicity p = 0 :=
  indicator_of_notMem outside _

theorem mask_action (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    mixed mask i e = masked volume omitted multiplicity (currentReconstruction i) (fieldReconstruction e) := by
  have signed : masked volume omitted multiplicity (currentReconstruction i) (fieldReconstruction e) =
      -(∫ p in omitted, ⟪currentReconstruction i p, fieldReconstruction e p⟫_ℝ) := by
    rw [masked, ← integral_neg]
    apply setIntegral_congr_fun (cell_measurable 1 2)
    intro p hp
    simp [multiplicity, show p ∈ omitted from hp]
  rw [mask, row_action, signed, omitted, pairing_cell i e (by norm_num : (1 : ℝ) ≤ 2)]
  ring

theorem ambient_mask_action (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    mixed mask i e = ∫ p, multiplicity p * ⟪currentReconstruction i p, fieldReconstruction e p⟫_ℝ := by
  rw [mask_action]
  exact masked_eq_integral _ _ (Filter.Eventually.of_forall fun _ => multiplicity_supported)

theorem current_metric_physical (i : Fin 1 → ℝ) :
    energy currentMetric i = volumeEnergy (volume.restrict domain) (currentReconstruction i) := by
  rw [current_metric_eq, volumeEnergy]
  simp only [currentReconstruction, vector_norm_sq, zero_pow (by decide : 2 ≠ 0), add_zero]
  rw [setIntegral_const, smul_eq_mul, domain, cell_volume (by norm_num)]
  norm_num

theorem volume_metric_physical (e : Fin 2 → ℝ) :
    energy volumeMetric e = volumeEnergy (volume.restrict domain) (fieldReconstruction e) := by
  let one : ℝ → ℝ := fun _ => 1
  let centered : ℝ → ℝ := fun z => z - 1
  let fg := tensor one one (fun z => centered z ^ 2)
  let fc := tensor one id centered
  let fq := tensor one (fun y => y ^ 2) one
  let fx := tensor (fun x => x ^ 2) one one
  have hcentered : Continuous centered := continuous_id.sub continuous_const
  have hg : Continuous fg := tensor_continuous continuous_const continuous_const (hcentered.pow 2)
  have hc : Continuous fc := tensor_continuous continuous_const continuous_id hcentered
  have hq : Continuous fq := tensor_continuous continuous_const (continuous_id.pow 2) continuous_const
  have hx : Continuous fx := tensor_continuous (continuous_id.pow 2) continuous_const continuous_const
  have h1 : Continuous (fun p => (e 0) ^ 2 * fg p) := continuous_const.mul hg
  have h2 : Continuous (fun p => (2 * e 0 * e 1) * fc p) := continuous_const.mul hc
  have h3 : Continuous (fun p => (e 1) ^ 2 * fq p) := continuous_const.mul hq
  have h4 : Continuous (fun p => (e 0) ^ 2 * fx p) := continuous_const.mul hx
  have h12 : Continuous (fun p => (e 0) ^ 2 * fg p + (2 * e 0 * e 1) * fc p) := h1.add h2
  have h34 : Continuous (fun p => (e 1) ^ 2 * fq p + (e 0) ^ 2 * fx p) := h3.add h4
  have expanded : (fun p => ‖fieldReconstruction e p‖ ^ 2) = fun p =>
      ((e 0) ^ 2 * fg p + (2 * e 0 * e 1) * fc p) + ((e 1) ^ 2 * fq p + (e 0) ^ 2 * fx p) := by
    funext p
    simp [fieldReconstruction, vector_norm_sq, fg, fc, fq, fx, tensor, centered, one]
    ring
  rw [volume_metric_eq, volumeEnergy, domain, expanded, cell_integral_add h12 h34,
    cell_integral_add h1 h2, cell_integral_add h3 h4]
  simp only [integral_const_mul]
  have ordered : (0 : ℝ) ≤ 2 := by norm_num
  dsimp only [fg, fc, fq, fx]
  rw [tensor_integral ordered, tensor_integral ordered, tensor_integral ordered, tensor_integral ordered]
  norm_num [one, centered, integral_centered, integral_centered_sq, integral_id, integral_pow,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem field_metric_physical (e : Fin 2 → ℝ) :
    energy fieldMetric e = graphEnergy (volume.restrict domain) 1 (fieldReconstruction e)
      (curlReconstruction e) := by
  have curl_energy : volumeEnergy (volume.restrict domain) (curlReconstruction e) = 2 * (e 1) ^ 2 := by
    rw [volumeEnergy]
    simp only [curlReconstruction, vector_norm_sq, zero_pow (by decide : 2 ≠ 0), zero_add, neg_sq]
    rw [setIntegral_const, smul_eq_mul, domain, cell_volume (by norm_num)]
    norm_num
  rw [field_metric_eq, graphEnergy, ← volume_metric_physical, volume_metric_eq, curl_energy]
  ring

private theorem memLp_on_domain {f : Point → Vector3} (hf : Continuous f) :
    MemLp f 2 (volume.restrict domain) :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    (cell_integrable (hf.norm.pow 2) 0 2)

theorem reconstructions_memLp (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    MemLp (currentReconstruction i) 2 (volume.restrict domain) ∧
      MemLp (fieldReconstruction e) 2 (volume.restrict domain) ∧
      MemLp (curlReconstruction e) 2 (volume.restrict domain) := by
  have continuous_field : Continuous (fieldReconstruction e) := by
    unfold fieldReconstruction
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro k
    fin_cases k
    · change Continuous (fun p : Point => e 0 * (p.2.2 - 1) + e 1 * p.2.1)
      fun_prop
    · exact continuous_const
    · change Continuous (fun p : Point => e 0 * p.1)
      fun_prop
  exact ⟨memLp_on_domain continuous_const, memLp_on_domain continuous_field,
    memLp_on_domain continuous_const⟩

theorem physical_orthogonality :
    (∫ p in domain, ⟪fieldReconstruction ![1, 0] p, fieldReconstruction ![0, 1] p⟫_ℝ) = 0 := by
  have integrand : (fun p => ⟪fieldReconstruction ![1, 0] p, fieldReconstruction ![0, 1] p⟫_ℝ) =
      tensor (fun _ => 1) id (fun z => z - 1) := by
    funext p
    simp [fieldReconstruction, vector_inner, tensor, mul_comm]
  rw [domain, integrand, tensor_integral (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [integral_centered]

/-- The same pure complementary probe attains the strong and graph budgets. -/
theorem ideal_complement_probe :
    mixed (ideal - reference) ![1] ![0, 1] = -(1 / 2) ∧
      (mixed (ideal - reference) ![1] ![0, 1]) ^ 2 /
        (energy currentMetric ![1] * energy volumeMetric ![0, 1]) = 3 / 16 ∧
      (mixed (ideal - reference) ![1] ![0, 1]) ^ 2 /
        (energy currentMetric ![1] * energy fieldMetric ![0, 1]) = 3 / 64 := by
  norm_num [ideal_residual, row_action, current_metric_eq, volume_metric_eq, field_metric_eq]

end

end Max.RetainedBoxPhysical

/-- info: 'Max.RetainedBoxPhysical.current_embedding_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RetainedBoxPhysical.current_embedding_flux

/-- info: 'Max.RetainedBoxPhysical.field_embedding_circulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RetainedBoxPhysical.field_embedding_circulation

/-- info: 'Max.RetainedBoxPhysical.ambient_mask_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RetainedBoxPhysical.ambient_mask_action

/-- info: 'Max.RetainedBoxPhysical.field_metric_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RetainedBoxPhysical.field_metric_physical
