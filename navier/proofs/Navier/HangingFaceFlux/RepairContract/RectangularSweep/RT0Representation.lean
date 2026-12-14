import Navier.HangingFaceFlux.RepairContract.RectangularSweep.PhysicalComparison
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Schedule

/-! Physical L² realization of the degree-zero driver and its homogeneous stream. -/

open MeasureTheory
namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Representation

open Reflection (V State Stream field square rot fieldCell Glued)
open RT0Schedule (Target PatchData Solution run facesOf)
open OldOptimum (Faces)
open PhysicalRT0 (Admits Coeff ParentRT0)
open FiniteComparison.SplitRT0 (z zReal homogeneous_iff coefficientIndex horizontalComponent
  verticalComponent)
open FrozenTrace (Square)

noncomputable section

def faceSub (p q : Faces) : Faces :=
  ⟨p.west - q.west, p.east - q.east, p.south - q.south, p.north - q.north⟩

def faceSmul (a : ℝ) (p : Faces) : Faces :=
  ⟨a * p.west, a * p.east, a * p.south, a * p.north⟩

theorem face_continuous (i : Cell) (p : Faces) : Continuous (p.onSquare (square i)) := by
  change Continuous (fun z => Complex.equivRealProdCLM.symm (_, _))
  have hx : Continuous Complex.re := Complex.continuous_re
  have hy : Continuous Complex.im := Complex.continuous_im
  simp only [Faces.parent]
  fun_prop

private theorem face_mem (i : Cell) (p : Faces) :
    MemLp (p.onSquare (square i)) 2 (volume.restrict (square i).cell) :=
  (memLp_two_iff_integrable_sq_norm (face_continuous i p).aestronglyMeasurable).2
    ((square i).integrable_cell ((face_continuous i p).norm.pow 2).continuousOn)

/-- The actual flux in the cell L² space. -/
def faceField (i : Cell) (p : Faces) : V i := (face_mem i p).toLp _

theorem faceField_ae (i : Cell) (p : Faces) :
    (faceField i p : ℂ → ℂ) =ᵐ[volume.restrict (square i).cell] p.onSquare (square i) :=
  (face_mem i p).coeFn_toLp

theorem faceField_sub (i : Cell) (p q : Faces) :
    faceField i (faceSub p q) = faceField i p - faceField i q := by
  apply Lp.ext
  filter_upwards [faceField_ae i (faceSub p q), faceField_ae i p, faceField_ae i q,
    Lp.coeFn_sub (faceField i p) (faceField i q)] with z h hp hq hs
  rw [h, hs, Pi.sub_apply, hp, hq]
  apply Complex.ext <;> simp [faceSub, Faces.onSquare, Faces.parent, ParentRT0.eval, Complex.sub_re,
    Complex.sub_im] <;> ring

theorem faceField_smul (i : Cell) (a : ℝ) (p : Faces) :
    faceField i (faceSmul a p) = a • faceField i p := by
  apply Lp.ext
  filter_upwards [faceField_ae i (faceSmul a p), faceField_ae i p,
    Lp.coeFn_smul a (faceField i p)] with z h hp hs
  rw [h, hs, Pi.smul_apply, hp]
  apply Complex.ext <;> simp [faceSmul, Faces.onSquare, Faces.parent, ParentRT0.eval,
    Complex.real_smul] <;> ring

theorem facesOf_sub (u v : Coeff) (i j : Fin 2) :
    facesOf (u - v) i j = faceSub (facesOf u i j) (facesOf v i j) := by
  ext <;> simp [facesOf, faceSub, horizontalComponent, verticalComponent, Pi.sub_apply] <;> ring

theorem facesOf_smul (a : ℝ) (u : Coeff) (i j : Fin 2) :
    facesOf (a • u) i j = faceSmul a (facesOf u i j) := by
  ext <;> simp [facesOf, faceSmul, horizontalComponent, verticalComponent, Pi.smul_apply,
    smul_eq_mul] <;> ring

def targetFaces (q : Target) : Cell → Faces :=
  ![q.coarse, facesOf q.fine 0 0, facesOf q.fine 1 0, facesOf q.fine 1 1, facesOf q.fine 0 1]

/-- Broken represented RT₀ input in the five physical cells. -/
def targetField (q : Target) : Broken V :=
  WithLp.toLp 2 (fun i => faceField i (targetFaces q i))

def anchorField (d : PatchData) (a : Coeff) : Broken V :=
  targetField ⟨d.coarse, a⟩

def runFaces (d : PatchData) (valid : d.Admissible) (q : Target) : Cell → Faces :=
  let s := run d valid q
  ![s.coarse, s.lowerLeft, s.lowerRight, s.upperRight, s.upperLeft]

def runField (d : PatchData) (valid : d.Admissible) (q : Target) : Broken V :=
  WithLp.toLp 2 (fun i => faceField i (runFaces d valid q i))

/-- The polynomial on each named cell of the actual driver. -/
def runValue (d : PatchData) (valid : d.Admissible) (q : Target) : Cell → ℂ → ℂ :=
  let s := run d valid q
  ![s.coarseAt, s.childAt 0 0, s.childAt 1 0, s.childAt 1 1, s.childAt 0 1]

theorem runField_ae (d : PatchData) (valid : d.Admissible) (q : Target) (i : Cell) :
    (runField d valid q i : ℂ → ℂ) =ᵐ[volume.restrict (square i).cell] runValue d valid q i := by
  have h : (runFaces d valid q i).onSquare (square i) = runValue d valid q i := by
    fin_cases i <;> norm_num [runValue, runFaces, square, Solution.coarseAt, Solution.childAt,
      Solution.child, RT0Schedule.fineSquare, TargetGap.unitSquare, TargetGap.lo]
  exact (faceField_ae i (runFaces d valid q i)).trans (Filter.EventuallyEq.of_eq h)

theorem runField_eq_anchorField (d : PatchData) (valid : d.Admissible) (q : Target) :
    runField d valid q = anchorField d (run d valid q).coeff := by
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp only [runField, anchorField, targetField, PiLp.toLp_apply, runFaces, targetFaces,
      Solution.facesOf_coeff] <;> rfl

def residualFaces (d : PatchData) (valid : d.Admissible) (q : Target) (i : Cell) : Faces :=
  faceSub (targetFaces q i) (runFaces d valid q i)

theorem run_residual (d : PatchData) (valid : d.Admissible) (q : Target) (i : Cell) :
    (targetField q - runField d valid q) i = faceField i (residualFaces d valid q i) := by
  rw [PiLp.sub_apply, residualFaces, faceField_sub]
  rfl

/-- The lower-left residual is stationary in its sole free local direction. -/
theorem residual_stationary (d : PatchData) (valid : d.Admissible) (q : Target) :
    let r := residualFaces d valid q 1
    2 * r.east + r.west = 2 * r.north + r.south := by
  dsimp [residualFaces, faceSub, targetFaces, runFaces, run, RT0Schedule.lowerLeft]
  ring

private def bilinear (a b c d : ℝ) : Stream :=
  ⟨fun z => (a * z.re + b) * (c * z.im + d), by
    change ContDiff ℝ 1 (fun z : ℂ => (a * z.re + b) * (c * z.im + d))
    have hx : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
    have hy : ContDiff ℝ 1 Complex.im := Complex.imCLM.contDiff
    fun_prop⟩

private theorem bilinear_rot (a b c d : ℝ) (z : ℂ) :
    rot (bilinear a b c d) z = ⟨c * (a * z.re + b), -a * (c * z.im + d)⟩ := by
  have hx := ((Complex.reCLM.hasFDerivAt (x := z)).const_mul a).add_const b
  have hy := ((Complex.imCLM.hasFDerivAt (x := z)).const_mul c).add_const d
  have h := hx.mul hy
  change HasFDerivAt (bilinear a b c d).val _ z at h
  apply Complex.ext <;> simp [rot, h.fderiv, add_apply, smul_apply, smul_eq_mul] <;> ring

/-- Unit tensor tent on the right square, extended by zero to the coarse square.
Each cell has a globally smooth polynomial representative. -/
def tent : State :=
  ![bilinear 0 0 0 0, bilinear 2 (-2) 2 0, bilinear (-2) 4 2 0,
    bilinear (-2) 4 (-2) 2, bilinear 2 (-2) (-2) 2]

theorem tent_glued : tent ∈ Glued := by
  have ht : tent = Reflection.extend 1 (bilinear 2 (-2) 2 0) := by
    funext i
    apply Subtype.ext
    funext z
    fin_cases i <;> simp [tent, bilinear, Reflection.extend, Reflection.reflect, Reflection.chart,
      Reflection.axis] <;> ring_nf <;> simp
  rw [ht]
  apply Reflection.extend_mem
  intro t _
  change (2 * 1 + -2) * (2 * (t / 2) + 0) = 0 ∧
    (2 * (1 + t / 2) + -2) * (2 * 0 + 0) = 0
  norm_num

def localStreams : Submodule ℝ State := ℝ ∙ tent

instance : FiniteDimensional ℝ localStreams :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_singleton tent)

theorem localStreams_le_glued : localStreams ≤ Glued :=
  Submodule.span_le.mpr (Set.singleton_subset_iff.mpr tent_glued)

private def zeroFaces : Faces := ⟨0, 0, 0, 0⟩

private theorem tent_rot (i : Cell) (x : ℂ) :
    rot (tent i) x = (targetFaces ⟨zeroFaces, -zReal⟩ i).onSquare (square i) x := by
  fin_cases i <;> apply Complex.ext <;>
    norm_num [tent, bilinear_rot, targetFaces, square, zeroFaces, facesOf, horizontalComponent,
      verticalComponent, coefficientIndex, zReal, z, Faces.onSquare, Faces.parent, ParentRT0.eval] <;>
    ring

theorem field_tent : field tent = targetField ⟨zeroFaces, -zReal⟩ := by
  apply PiLp.ext
  intro i
  apply Lp.ext
  have hc := Reflection.rot_continuous (tent i)
  have hm : MemLp (rot (tent i)) 2 (volume.restrict (square i).cell) :=
    (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
      ((square i).integrable_cell (hc.norm.pow 2).continuousOn)
  have h : (field tent i : ℂ → ℂ) =ᵐ[volume.restrict (square i).cell] rot (tent i) :=
    hm.coeFn_toLp
  filter_upwards [h, faceField_ae i (targetFaces ⟨zeroFaces, -zReal⟩ i)] with x ht hq
  change field tent i x = faceField i (targetFaces ⟨zeroFaces, -zReal⟩ i) x
  rw [ht, hq, tent_rot]

private theorem targetField_smul (t : ℝ) (u : Coeff) :
    targetField ⟨zeroFaces, t • u⟩ = t • targetField ⟨zeroFaces, u⟩ := by
  apply PiLp.ext
  intro i
  have h : faceSmul t zeroFaces = zeroFaces := by ext <;> simp [faceSmul, zeroFaces]
  simp only [PiLp.smul_apply, targetField, PiLp.toLp_apply]
  rw [← faceField_smul]
  congr 1
  fin_cases i <;> simp [targetFaces, facesOf_smul, h]

private theorem anchorField_sub (d : PatchData) (u a : Coeff) :
    anchorField d u - anchorField d a = targetField ⟨zeroFaces, u - a⟩ := by
  apply PiLp.ext
  intro i
  have h : faceSub d.coarse d.coarse = zeroFaces := by ext <;> simp [faceSub, zeroFaces]
  simp only [PiLp.sub_apply, anchorField, targetField, PiLp.toLp_apply, ← faceField_sub]
  congr 1
  fin_cases i <;> simp [targetFaces, facesOf_sub, h]

/-- A coefficient difference along the homogeneous line is the curl of the tent
with the corresponding physical amplitude. -/
theorem anchor_difference (d : PatchData) (u a : Coeff) {t : ℝ}
    (h : u - a = t • zReal) :
    anchorField d u - anchorField d a = field ((-t) • tent) := by
  rw [anchorField_sub, map_smul, field_tent, ← targetField_smul, smul_neg, neg_smul, neg_neg, h]

/-- The fixed physical stream of the actual driver relative to an anchor. -/
def repairState (d : PatchData) (valid : d.Admissible) (q : Target) (a : Coeff) : State :=
  (a 15 - (run d valid q).coeff 15) • tent

theorem repairState_mem (d : PatchData) (valid : d.Admissible) (q : Target) (a : Coeff) :
    repairState d valid q a ∈ Glued ⊓ localStreams := by
  have hm : repairState d valid q a ∈ localStreams := Submodule.smul_mem _ _
    (Submodule.mem_span_singleton_self tent)
  exact ⟨localStreams_le_glued hm, hm⟩

theorem run_minus_anchor {d : PatchData} {a : Coeff} (ha : Admits d.childData a) (q : Target) :
    runField d ⟨a, ha⟩ q - anchorField d a = field (repairState d ⟨a, ha⟩ q a) := by
  rw [runField_eq_anchorField]
  obtain ⟨t, ht⟩ := (homogeneous_iff _).mp ((PhysicalRT0.admits_iff_relative ha _).mp
    (RT0Schedule.run_admits ⟨a, ha⟩ q))
  have hlast : (run d ⟨a, ha⟩ q).coeff 15 - a 15 = t := by
    have hz : zReal 15 = 1 := Rat.cast_one
    simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hz] using congrFun ht 15
  have he : a 15 - (run d ⟨a, ha⟩ q).coeff 15 = -t := by linarith only [hlast]
  rw [repairState, he]
  exact anchor_difference d _ _ ht

theorem anchor_add_repair {d : PatchData} {a : Coeff} (ha : Admits d.childData a) (q : Target) :
    anchorField d a + field (repairState d ⟨a, ha⟩ q a) = runField d ⟨a, ha⟩ q := by
  rw [← run_minus_anchor ha q]
  abel

theorem local_residual {d : PatchData} {a : Coeff} (ha : Admits d.childData a)
    (q : Target) (i : Cell) :
    (targetField q - anchorField d a) i - field (repairState d ⟨a, ha⟩ q a) i =
      faceField i (residualFaces d ⟨a, ha⟩ q i) := by
  rw [← run_minus_anchor ha q, ← PiLp.sub_apply]
  have h : targetField q - anchorField d a - (runField d ⟨a, ha⟩ q - anchorField d a) =
      targetField q - runField d ⟨a, ha⟩ q := by abel
  rw [h, run_residual]

theorem native_eq_line : PhysicalComparison.native localStreams = ℝ ∙ field tent := by
  rw [PhysicalComparison.native, inf_eq_right.mpr localStreams_le_glued, localStreams,
    Submodule.map_span]
  simp

instance : (PhysicalComparison.native localStreams).HasOrthogonalProjection := by
  rw [native_eq_line]
  infer_instance

/-- The affine native space consists of all physically represented repairs with the
same source and exterior normals. The coarse polynomial is fixed by these data. -/
theorem mem_native_iff {d : PatchData} {a : Coeff} (ha : Admits d.childData a) (v : Broken V) :
    v - anchorField d a ∈ PhysicalComparison.native localStreams ↔
      ∃ u : Coeff, Admits d.childData u ∧ v = anchorField d u := by
  rw [native_eq_line, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    let u := a + (-t) • zReal
    have h : u - a = (-t) • zReal := add_sub_cancel_left a _
    have had : Admits d.childData u := (PhysicalRT0.admits_iff_relative ha u).mpr
      ((homogeneous_iff _).mpr ⟨-t, h⟩)
    have he := anchor_difference d u a h
    rw [neg_neg, map_smul, ht] at he
    exact ⟨u, had, sub_left_inj.mp he.symm⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨t, ht⟩ := (homogeneous_iff _).mp ((PhysicalRT0.admits_iff_relative ha u).mp hu)
    rw [anchor_difference d u a ht, map_smul]
    exact ⟨-t, rfl⟩

end

end Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Representation
