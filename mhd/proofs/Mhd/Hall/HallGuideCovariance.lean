import Mhd.Hall.HallMidpointBranchBounds
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Translation and coefficient identities for the native Hall guide form

All three density components use the same lower-vertex relabeling. The curl,
adjoint current, normal gather and both transverse gathers keep their native
staggering. The cell-volume pairing is invariant under this relabeling.
-/

namespace Mhd.HallGuideCovariance

open Mhd.HallAdjoint (Triple dot hallCross)
open Mhd.HallAdjoint.Periodic (Field)
open Mhd.NativeHallGuide
open Mhd.HallTerminalObservation

noncomputable section

variable {Site : Type*}

/-- A relabeling compatible with the three forward periodic wraps. -/
structure CommutesWithWraps (m : Grid Site) (s : Equiv.Perm Site) : Prop where
  x : Commute s m.wraps.x
  y : Commute s m.wraps.y
  z : Commute s m.wraps.z

theorem CommutesWithWraps.symm {m : Grid Site} {s : Equiv.Perm Site}
    (h : CommutesWithWraps m s) : CommutesWithWraps m s.symm :=
  ⟨h.x.inv_left, h.y.inv_left, h.z.inv_left⟩

theorem CommutesWithWraps.wrapX (m : Grid Site) : CommutesWithWraps m m.wraps.x :=
  ⟨Commute.refl _, m.wraps.xy, m.wraps.xz⟩

theorem CommutesWithWraps.wrapY (m : Grid Site) : CommutesWithWraps m m.wraps.y :=
  ⟨m.wraps.xy.symm, Commute.refl _, m.wraps.yz⟩

theorem CommutesWithWraps.wrapZ (m : Grid Site) : CommutesWithWraps m m.wraps.z :=
  ⟨m.wraps.xz.symm, m.wraps.yz.symm, Commute.refl _⟩

private theorem commute_apply {s t : Equiv.Perm Site} (h : Commute s t) (q : Site) :
    s (t q) = t (s q) := DFunLike.congr_fun h.eq q

private theorem commute_symm_apply {s t : Equiv.Perm Site} (h : Commute s t) (q : Site) :
    s (t.symm q) = t.symm (s q) := commute_apply h.inv_right q

variable {m : Grid Site} {s : Equiv.Perm Site}

theorem curl_translate (h : CommutesWithWraps m s) (u : Density Site) :
    curl m (u ∘ s) = curl m u ∘ s := by
  funext q
  simp [curl, Field.ofComponents, Field.x, Field.y, Field.z, Function.comp_def,
    commute_apply h.x, commute_apply h.y, commute_apply h.z]

theorem current_translate (h : CommutesWithWraps m s) (u : Density Site) :
    current m (u ∘ s) = current m u ∘ s := by
  funext q
  simp [current, Field.ofComponents, Field.x, Field.y, Field.z, Function.comp_def,
    commute_symm_apply h.x, commute_symm_apply h.y, commute_symm_apply h.z]

private theorem gatherFaces_translate (h : CommutesWithWraps m s) (u : Density Site) :
    gatherFaces m (u ∘ s) = gatherFaces m u ∘ s := by
  funext q
  simp [gatherFaces, Field.ofComponents, Field.x, Field.y, Field.z, Function.comp_def,
    commute_apply h.x, commute_apply h.y, commute_apply h.z]

theorem gatherEdges_translate (h : CommutesWithWraps m s) (u : Density Site) :
    gatherEdges m (u ∘ s) = gatherEdges m u ∘ s := by
  funext q
  simp [gatherEdges, Module.End.mul_apply, Field.ofComponents, Field.x, Field.y, Field.z,
    Function.comp_def, commute_apply h.x, commute_apply h.y, commute_apply h.z]

theorem scatter_translate (h : CommutesWithWraps m s) (u : Density Site) :
    scatter m (u ∘ s) = scatter m u ∘ s := by
  funext q
  simp [scatter, Module.End.mul_apply, Field.ofComponents, Field.x, Field.y, Field.z,
    Function.comp_def, commute_symm_apply h.x, commute_symm_apply h.y,
    commute_symm_apply h.z]

theorem pairing_translate (h : CommutesWithWraps m s) (u : Density Site) :
    pairing m (u ∘ s) = pairing m u ∘ s := by
  simp only [pairing, LinearMap.comp_apply, gatherFaces_translate h, scatter_translate h]

/-- Translation in either direction preserves exactly the range of native curl. -/
theorem translate_mem_curl_range_iff (h : CommutesWithWraps m s) (u : Density Site) :
    u ∘ s ∈ LinearMap.range (curl m) ↔ u ∈ LinearMap.range (curl m) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a ∘ s.symm, ?_⟩
    rw [curl_translate h.symm, ha]
    funext q
    simp
  · rintro ⟨a, rfl⟩
    exact ⟨a ∘ s, curl_translate h a⟩

variable [Fintype Site]

/-- Unitarity for the physical volume pairing of the native densities. -/
theorem metricPair_translate (m : Grid Site) (s : Equiv.Perm Site) (u v : Density Site) :
    metricPair m (u ∘ s) (v ∘ s) = metricPair m u v :=
  congrArg (m.volume * ·) (Equiv.sum_comp s (fun q ↦ dot (u q) (v q)))

theorem nativeSize_translate (m : Grid Site) (s : Equiv.Perm Site) (u : Density Site) :
    nativeSize m (u ∘ s) = nativeSize m u :=
  congrArg Real.sqrt (metricPair_translate m s u u)

theorem nativeSize_add_le (m : Grid Site) (u v : Density Site) :
    nativeSize m (u + v) ≤ nativeSize m u + nativeSize m v := by
  have hu := HallMidpoint.nativeSize_nonneg m u
  have hv := HallMidpoint.nativeSize_nonneg m v
  apply le_of_sq_le_sq _ (add_nonneg hu hv)
  have huv := (le_abs_self (metricPair m u v)).trans (HallMidpoint.abs_metricPair_le m u v)
  rw [HallMidpoint.nativeSize_sq, metricPair_add_left, metricPair_add_right,
    metricPair_add_right, metricPair_comm m v u]
  rw [← HallMidpoint.nativeSize_sq m u, ← HallMidpoint.nativeSize_sq m v]
  nlinarith only [huv]

/-- Translating the sampled coefficient and both inputs leaves signed guide
exchange unchanged, for any fixed constant guide. -/
theorem nativeGuideForm_translate (h : CommutesWithWraps m s) (k : Site → ℝ)
    (guide : Triple) (u v : Density Site) :
    nativeGuideForm m (k ∘ s) guide (u ∘ s) (v ∘ s) = nativeGuideForm m k guide u v := by
  simp only [nativeGuideForm_apply, current_translate h, pairing_translate h, gatherEdges_translate h,
    Function.comp_apply]
  have reindex (a b : Density Site) := Equiv.sum_comp s (fun q ↦
    dot (hallCross (k q) (gatherEdges m (current m a) q) (gatherEdges m (pairing m b) q)) guide)
  exact congrArg (m.volume * ·) (congrArg₂ (· + ·) (reindex u v) (reindex v u))

private theorem cell_add (a b : ℝ) (x y guide : Triple) :
    dot (hallCross (a + b) x y) guide =
      dot (hallCross a x y) guide + dot (hallCross b x y) guide := by
  simp only [dot, hallCross]
  ring

private theorem cell_mul (a b : ℝ) (x y guide : Triple) :
    dot (hallCross (a * b) x y) guide = a * dot (hallCross b x y) guide := by
  simp only [dot, hallCross]
  ring

/-- The full symmetric native bilinear form is linear in the real array of cell
coefficients, including signed forward differences. -/
def nativeGuideFormCoefficient (m : Grid Site) (guide : Triple) :
    (Site → ℝ) →ₗ[ℝ] Density Site →ₗ[ℝ] Density Site →ₗ[ℝ] ℝ where
  toFun k := nativeGuideForm m k guide
  map_add' k l := by
    ext u v
    simp only [LinearMap.add_apply, nativeGuideForm_apply, Pi.add_apply, cell_add,
      Finset.sum_add_distrib]
    ring
  map_smul' a k := by
    ext u v
    simp only [LinearMap.smul_apply, nativeGuideForm_apply, Pi.smul_apply, smul_eq_mul,
      cell_mul, ← Finset.mul_sum, RingHom.id_apply]
    ring

/-- Test the forward difference of the represented output against a field
`u`. The backward translate on the test field is the adjoint of forward
translation. This includes the term from the translated coefficient. -/
theorem nativeGuideForm_forwardDifference (h : CommutesWithWraps m s) (k : Site → ℝ)
    (guide : Triple) (spacing : ℝ) (u v : Density Site) :
    spacing⁻¹ * (nativeGuideForm m k guide (u ∘ s.symm) v - nativeGuideForm m k guide u v) =
      nativeGuideForm m (k ∘ s) guide u (spacing⁻¹ • (v ∘ s - v)) +
        nativeGuideForm m (forwardDifference s spacing k) guide u v := by
  have hcoef : forwardDifference s spacing k = spacing⁻¹ • (k ∘ s - k) := rfl
  have hshift : nativeGuideForm m (k ∘ s) guide u (v ∘ s) =
      nativeGuideForm m k guide (u ∘ s.symm) v := by
    simpa [Function.comp_def] using nativeGuideForm_translate h k guide (u ∘ s.symm) v
  have hd : nativeGuideForm m (forwardDifference s spacing k) guide =
      spacing⁻¹ • (nativeGuideForm m (k ∘ s) guide - nativeGuideForm m k guide) := by
    change nativeGuideFormCoefficient m guide (forwardDifference s spacing k) = _
    rw [hcoef, map_smul, map_sub]
    rfl
  rw [hd]
  simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, hshift]
  ring

/-- Exact face densities, with the native curl as incidence map. -/
abbrev exactSector (m : Grid Site) := LinearMap.range (curl m)

/-- Pullback by a commuting permutation restricts to a linear automorphism of
the exact sector. Its inverse is pullback by the inverse permutation. -/
def translateExact (h : CommutesWithWraps m s) : exactSector m ≃ₗ[ℝ] exactSector m where
  toFun u := ⟨u.val ∘ s, (translate_mem_curl_range_iff h _).2 u.property⟩
  invFun u := ⟨u.val ∘ s.symm, (translate_mem_curl_range_iff h.symm _).2 u.property⟩
  left_inv u := Subtype.ext (funext fun q ↦ by simp)
  right_inv u := Subtype.ext (funext fun q ↦ by simp)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def exactMetric (m : Grid Site) : LinearMap.BilinForm ℝ (exactSector m) :=
  LinearMap.mk₂ ℝ (fun u v : exactSector m ↦ metricPair m u v)
    (fun _ _ _ ↦ metricPair_add_left m _ _ _) (fun _ _ _ ↦ metricPair_smul_left m _ _ _)
    (fun _ _ _ ↦ metricPair_add_right m _ _ _) (fun _ _ _ ↦ metricPair_smul_right m _ _ _)

private theorem exactMetric_nondegenerate (m : Grid Site) : (exactMetric m).Nondegenerate := by
  have definite (x : exactSector m) (hx : exactMetric m x x = 0) : x = 0 := by
    apply Subtype.ext
    apply (HallMidpoint.nativeSize_eq_zero_iff m _).mp
    rw [nativeSize, show metricPair m x x = 0 from hx, Real.sqrt_zero]
  exact ⟨fun x hx ↦ definite x (hx x), fun x hx ↦ definite x (hx x)⟩

private theorem exact_ext_metric {u v : exactSector m}
    (h : ∀ w : exactSector m, metricPair m w u = metricPair m w v) : u = v := by
  apply sub_eq_zero.mp
  apply (exactMetric_nondegenerate m).2
  intro w
  change metricPair m w (↑u - ↑v) = 0
  exact (metricPair_sub_right m _ _ _).trans (sub_eq_zero.mpr (h w))

private def exactGuideForm (m : Grid Site) (k : Site → ℝ) (guide : Triple) :
    LinearMap.BilinForm ℝ (exactSector m) :=
  (nativeGuideForm m k guide).flip.compl₁₂ (exactSector m).subtype (exactSector m).subtype

/-- Riesz representative of the native guide form restricted in both arguments
to exact curls. The output lives in the exact sector and uses the volume metric. -/
def nativeGuideOperator (m : Grid Site) (k : Site → ℝ) (guide : Triple) :
    Module.End ℝ (exactSector m) :=
  (exactGuideForm m k guide).symmCompOfNondegenerate (exactMetric m) (exactMetric_nondegenerate m)

theorem metricPair_nativeGuideOperator (m : Grid Site) (k : Site → ℝ) (guide : Triple)
    (u v : exactSector m) :
    metricPair m u (nativeGuideOperator m k guide v) = nativeGuideForm m k guide u v := by
  rw [metricPair_comm]
  exact (exactGuideForm m k guide).symmCompOfNondegenerate_left_apply (exactMetric_nondegenerate m) u v

/-- The compressed native Riesz operator intertwines translation of the
coefficient and simultaneous translation on the exact sector. -/
theorem nativeGuideOperator_translate (h : CommutesWithWraps m s) (k : Site → ℝ)
    (guide : Triple) (v : exactSector m) :
    nativeGuideOperator m (k ∘ s) guide (translateExact h v) =
      translateExact h (nativeGuideOperator m k guide v) := by
  apply exact_ext_metric
  intro w
  obtain ⟨u, rfl⟩ := (translateExact h).surjective w
  rw [metricPair_nativeGuideOperator]
  change nativeGuideForm m (k ∘ s) guide (u.val ∘ s) (v.val ∘ s) =
    metricPair m (u.val ∘ s) ((nativeGuideOperator m k guide v).val ∘ s)
  rw [nativeGuideForm_translate h, metricPair_translate, metricPair_nativeGuideOperator]

/-- The directional difference on exact curls is the scaled difference of the
two anchors, in every component. -/
def exactForwardDifference (h : CommutesWithWraps m s) (spacing : ℝ) :
    Module.End ℝ (exactSector m) :=
  spacing⁻¹ • ((translateExact h).toLinearMap - 1)

/-- The exact forward difference of the compressed native Riesz operator
splits into the action on the differentiated field and the differentiated
real coefficient array. -/
theorem nativeGuideOperator_forwardDifference (h : CommutesWithWraps m s) (k : Site → ℝ)
    (guide : Triple) (spacing : ℝ) (v : exactSector m) :
    exactForwardDifference h spacing (nativeGuideOperator m k guide v) =
      nativeGuideOperator m (k ∘ s) guide (exactForwardDifference h spacing v) +
        nativeGuideOperator m (forwardDifference s spacing k) guide v := by
  apply exact_ext_metric
  intro u
  have move (x : exactSector m) : metricPair m u (translateExact h x) =
      metricPair m (translateExact h.symm u) x := by
    simpa [translateExact, Function.comp_def] using metricPair_translate m s (u.val ∘ s.symm) x.val
  change metricPair m u (spacing⁻¹ • (↑(translateExact h (nativeGuideOperator m k guide v)) -
      ↑(nativeGuideOperator m k guide v))) =
    metricPair m u (↑(nativeGuideOperator m (k ∘ s) guide (exactForwardDifference h spacing v)) +
      ↑(nativeGuideOperator m (forwardDifference s spacing k) guide v))
  rw [metricPair_smul_right, metricPair_sub_right, metricPair_add_right, move]
  simp only [metricPair_nativeGuideOperator]
  exact nativeGuideForm_forwardDifference h k guide spacing u.val v.val

end

/-- info: 'Mhd.HallGuideCovariance.translate_mem_curl_range_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms translate_mem_curl_range_iff

/-- info: 'Mhd.HallGuideCovariance.metricPair_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms metricPair_translate

/-- info: 'Mhd.HallGuideCovariance.nativeGuideForm_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nativeGuideForm_translate

/-- info: 'Mhd.HallGuideCovariance.nativeGuideFormCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nativeGuideFormCoefficient

/-- info: 'Mhd.HallGuideCovariance.nativeGuideForm_forwardDifference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nativeGuideForm_forwardDifference

/-- info: 'Mhd.HallGuideCovariance.metricPair_nativeGuideOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms metricPair_nativeGuideOperator

/-- info: 'Mhd.HallGuideCovariance.nativeGuideOperator_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nativeGuideOperator_translate

/-- info: 'Mhd.HallGuideCovariance.nativeGuideOperator_forwardDifference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nativeGuideOperator_forwardDifference

end Mhd.HallGuideCovariance
