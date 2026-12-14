import Max.Whitney.WhitneyPatchBipyramidData
import Max.Whitney.WhitneyTetrahedralMoments
import Max.Heat.PatchCurlChartSoundness
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! The exact original and target work rows of the registered two-patch bipyramid. -/

namespace Max.WhitneyPatchBipyramid

open AffineTetrahedralOverlap TetrahedronMoments WhitneyTetrahedralMoments
open WhitneyPatchBipyramidData MeasureTheory

set_option autoImplicit false
set_option maxRecDepth 8192

private def vertices (v : Fin 4 → Fin 7) : Vertices := fun i => point (v i)

def source (i : Fin 6) : Tet := ⟨vertices (sourceCorners i),
  (by decide +kernel : ∀ j, signedDetQ (vertices (sourceCorners j)) ≠ 0) i⟩

def target (i : Fin 6) : Tet := ⟨vertices (targetCorners i),
  (by decide +kernel : ∀ j, signedDetQ (vertices (targetCorners j)) ≠ 0) i⟩

def child (i : Fin 9) : Tet := ⟨vertices (childCorners i),
  (by decide +kernel : ∀ j, signedDetQ (vertices (childCorners j)) ≠ 0) i⟩

/-- The nine supplied physical tetrahedra have the registered parent assignments. -/
theorem certificate : Certificate source target child row col :=
  Certificate.ofFacetChecks (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Every nonzero local basis column is the advertised ordered pair of endpoints.
The repeated local index (0,0) gives the zero field for a missing edge. -/
theorem incidence_checked :
    ∀ i e a b, (a ≠ b ∧ incidence i e = (a,b)) ↔
      ((source i).vertex a = point (sourceEdges e).1 ∧
       (source i).vertex b = point (sourceEdges e).2) := by decide +kernel

theorem target_incidence_checked :
    ∀ i e a b, (a ≠ b ∧ incidence i e = (a,b)) ↔
      ((target i).vertex a = point (targetEdges e).1 ∧
       (target i).vertex b = point (targetEdges e).2) := by decide +kernel

private def pieceEntry (u s t : Tet) (e f : Fin 4 × Fin 4) : ℚ :=
  pieceWorkQ u s t e.1 e.2 f.1 f.2

private def crossEntryQ (i j : Fin 6) (e f : Fin 5) : ℚ :=
  tick * ∑ k ∈ Finset.univ.filter (fun k => row k = i ∧ col k = j),
    pieceEntry (child k) (source i) (target j) (incidence i e) (incidence j f)

noncomputable def field (cells : Fin 6 → Tet) (i : Fin 6) (e : Fin 5) (x : Point) : Vec :=
  scaledForm tick (whitney (cells i) (incidence i e).1 (incidence i e).2) x

noncomputable def physicalCross (i j : Fin 6) (e f : Fin 5) : ℝ :=
  ∫ y in (fun x : Point => (tick : ℝ) • x) '' (carrier (source i) ∩ carrier (target j)),
    field source i e y ⬝ᵥ field target j f y

theorem physicalCross_eq (i j : Fin 6) (e f : Fin 5) :
    physicalCross i j e f = (crossEntryQ i j e f : ℝ) := by
  simpa only [physicalCross, field, crossEntryQ, pieceEntry, Rat.cast_mul] using
    scaled_overlap_work certificate (tick : ℝ) (by norm_num [tick]) i j
      (incidence i e).1 (incidence i e).2 (incidence j f).1 (incidence j f).2

private def mixedRow (e : Fin 5) : ℚ :=
  ∑ i, ∑ j, ∑ f, probe f * crossEntryQ i j e f

theorem mixedRow_checked : ∀ e, mixedRow e = sourceGram e := by decide +kernel

/-- All five columns of the signed test row come from integration on the physical intersections. -/
theorem physical_source_gram (e : Fin 5) :
    ∑ i, ∑ j, ∑ f, (probe f : ℝ) * physicalCross i j e f = (sourceGram e : ℝ) := by
  rw [← mixedRow_checked e]
  simp only [mixedRow, physicalCross_eq, Rat.cast_sum, Rat.cast_mul]

/-- The original signed work, including the edge directions and tick-to-metre dilation. -/
theorem physical_original_work :
    (∑ e, (sourceCoefficients e : ℝ) *
      (∑ i, ∑ j, ∑ f, (probe f : ℝ) * physicalCross i j e f)) = 25 / 32 := by
  have h : ∑ e, sourceCoefficients e * sourceGram e = 25 / 32 := by decide +kernel
  simpa only [physical_source_gram, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using
    congrArg (fun q : ℚ => (q : ℝ)) h

noncomputable def targetIntegral (i : Fin 6) (e f : Fin 5) : ℝ :=
  ∫ y in (fun x : Point => (tick : ℝ) • x) '' carrier (target i),
    field target i e y ⬝ᵥ field target i f y

private def targetEntryQ (i : Fin 6) (e f : Fin 5) : ℚ :=
  tick * pieceEntry (target i) (target i) (target i) (incidence i e) (incidence i f)

theorem targetIntegral_eq (i : Fin 6) (e f : Fin 5) :
    targetIntegral i e f = (targetEntryQ i e f : ℝ) := by
  unfold targetIntegral field targetEntryQ pieceEntry
  rw [scaled_work _ (by norm_num [tick]) _ (compact_carrier _).measurableSet, integral_whitney_dot,
    Rat.cast_mul]

private def targetRowQ (cells : Finset (Fin 6)) (e : Fin 5) : ℚ :=
  ∑ i ∈ cells, ∑ f, probe f * targetEntryQ i e f

def cellsOf (p : Fin 2) : Finset (Fin 6) := Finset.univ.filter fun i => owner i = p

private theorem target_work_checked :
    (∀ e, targetRowQ Finset.univ e = targetWork e) ∧
      (∀ p e, targetRowQ (cellsOf p) e = patchWork p e) := by decide +kernel

/-- Global and owner-local target work rows are exact integrals on the registered target cells. -/
theorem physical_target_work (e : Fin 5) :
    (∑ i, ∑ f, (probe f : ℝ) * targetIntegral i e f) = (targetWork e : ℝ) ∧
    ∀ p, (∑ i ∈ cellsOf p, ∑ f, (probe f : ℝ) * targetIntegral i e f) = (patchWork p e : ℝ) := by
  constructor
  · rw [← target_work_checked.1 e]
    simp only [targetRowQ, targetIntegral_eq, Rat.cast_sum, Rat.cast_mul]
  · intro p
    rw [← target_work_checked.2 p e]
    simp only [targetRowQ, targetIntegral_eq, Rat.cast_sum, Rat.cast_mul]

private def curlEntryQ (cells : Finset (Fin 6)) (e f : Fin 5) : ℚ :=
  ∑ i ∈ cells, volumeQ (target i) / tick *
    (curlColumnQ (target i) (some (incidence i e)) ⬝ᵥ curlColumnQ (target i) (some (incidence i f)))

noncomputable def energyForm (cells : Finset (Fin 6)) :=
  patchCurlForm target (fun i e => some (incidence i e)) cells (tick : ℝ)

private theorem energy_entry (cells : Finset (Fin 6)) (e f : Fin 5) :
    energyForm cells (Pi.single e 1) (Pi.single f 1) = (curlEntryQ cells e f : ℝ) := by
  rw [energyForm, patchCurlForm_entry]
  simp only [curlEntryQ, Rat.cast_sum, Rat.cast_mul, Rat.cast_div]

private theorem energy_checked :
    (∀ e f, curlEntryQ Finset.univ e f = targetEnergy e f) ∧
      (∀ p e f, curlEntryQ (cellsOf p) e f = patchEnergy p e f) := by decide +kernel

/-- Every entry of the physical curl Gram is replayed, for both patches and the whole mesh. -/
theorem physical_energy_grams (e f : Fin 5) :
    energyForm Finset.univ (Pi.single e 1) (Pi.single f 1) = (targetEnergy e f : ℝ) ∧
    ∀ p, energyForm (cellsOf p) (Pi.single e 1) (Pi.single f 1) = (patchEnergy p e f : ℝ) := by
  simp only [energy_entry, energy_checked.1, energy_checked.2, implies_true, and_self]

/-- Full patch equilibrium at the captured primal/adjoint, with opposite shared reactions. -/
theorem local_equilibrium_table :
    ∀ p e, (∑ f, patchEnergy p e f * adjoint f) =
      covector * patchWork p e + (if p = 0 then reaction e else -reaction e) := by decide +kernel

theorem attained_calibration :
    (∑ e, sourceCoefficients e * sourceGram e) = originalWork ∧
    (∑ e, targetWork e * adjoint e) = originalWork ∧
    (∑ e, ∑ f, adjoint e * targetEnergy e f * adjoint f) = minimum ∧
    covector * originalWork = minimum ∧ minimum = 140625 / 11858 := by decide +kernel

section CapturedChart

open PatchCurlChartSoundness

private def edge (p : Fin 2) : Fin 4 → Fin 5 := ![if p = 0 then 0 else 1, 2, 3, 4]
private def block (p : Fin 2) : LinearMap.BilinForm ℚ (Fin 4 → ℚ) :=
  Matrix.toBilin' (fun i j => patchEnergy p (edge p i) (edge p j))
private def rowMap {n : ℕ} (a : Fin n → ℚ) : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
  ∑ i, a i • LinearMap.proj i
private def workMap (p : Fin 2) := rowMap fun i => patchWork p (edge p i)
private def traceMap := LinearMap.funLeft ℚ ℚ (Fin.succ : Fin 3 → Fin 4)
private def chartLift := Matrix.toLin' lift
private noncomputable def unit (n : ℕ) := Pi.basisFun ℚ (Fin n)

private noncomputable def chart (p : Fin 2) : Chart (block p) traceMap (workMap p) traceMap :=
  Chart.ofBasis (unit 4) (unit 3) chartLift
    ((by simp only [unit, Pi.basisFun_apply]; decide +kernel : ∀ j, traceMap (chartLift (unit 3 j)) = unit 3 j))
    ((by simp only [unit, Pi.basisFun_apply]; decide +kernel : ∀ i, traceMap (unit 4 i) = traceMap (chartLift (traceMap (unit 4 i)))))
    ((by simp only [unit, Pi.basisFun_apply]; decide +kernel : ∀ p i, workMap p (unit 4 i) = workMap p (chartLift (traceMap (unit 4 i)))) p)
    ((by simp only [unit, Pi.basisFun_apply]; decide +kernel : ∀ p j i, block p (chartLift (unit 3 j)) (unit 4 i) =
      block p (chartLift (unit 3 j)) (chartLift (traceMap (unit 4 i)))) p)

private def z (j : Fin 3) : ℚ := adjoint (edge 0 j.succ)
private def multiplier : ℚ →ₗ[ℚ] ℚ := covector • LinearMap.id
private def force := rowMap fun j => reaction (edge 0 j.succ)

private theorem symmetric (p : Fin 2) : (block p).IsSymm :=
  (LinearMap.BilinForm.isSymm_iff_basis (unit 4)).mpr
    ((by simp only [unit, Pi.basisFun_apply]; decide +kernel : ∀ p i j, block p (unit 4 i) (unit 4 j) = block p (unit 4 j) (unit 4 i)) p)

/-- The captured 3-coordinate charts and the nonzero signed reaction reconstruct
full equilibrium for all rational variations of the four active edges on either patch. -/
theorem reduced_adjoint : ReducedAdjoint (chart 0) (chart 1) z z multiplier force :=
  ReducedAdjoint.ofBasis (unit 3) (unit 3) (symmetric 0) (symmetric 1) rfl
    (by simp only [unit, Pi.basisFun_apply]; decide +kernel) (by simp only [unit, Pi.basisFun_apply]; decide +kernel)

set_option maxHeartbeats 1500000 in
private theorem block_psd (p : Fin 2) : (block p).IsPosSemidef := by
  refine ⟨symmetric p, ⟨fun x => ?_⟩⟩
  have squares : block p x x = (if p = 0 then 1 else 2) *
      (2 * ((x 0-x 1)^2 + (x 0-x 2)^2 + (x 0-x 3)^2) + (x 1-x 2)^2/2) := by
    fin_cases p <;> norm_num [block, Matrix.toBilin'_apply, Fin.sum_univ_four, edge, patchEnergy,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Fin.ext_iff] <;> ring
  rw [squares]
  split <;> positivity

/-- The reduced witnesses attain the exact minimum over rational full-patch fields.
At every smaller squared budget their opposite shared reactions certify strict exclusion. -/
theorem exact_patch_minimum :
    IsLeast {q : ℚ | ∃ x w, traceMap x = traceMap w ∧ workMap 0 x + workMap 1 w = originalWork ∧
      block 0 x x + block 1 w w = q} (140625 / 11858) := by
  let E := (chart 0).sectionOf.reducedForm z z + (chart 1).sectionOf.reducedForm z z
  have energy : E = 140625 / 11858 := by decide +kernel
  refine ⟨⟨(chart 0).lift z, (chart 1).lift z, rfl, by decide +kernel, energy⟩, ?_⟩
  rintro q ⟨x,w,ht,hw,he⟩
  by_contra! h
  have gap : q * E < (multiplier originalWork)^2 := by
    rw [energy]
    have bound := mul_lt_mul_of_pos_right h (show (0 : ℚ) < 140625/11858 by norm_num)
    rw [show (multiplier originalWork)^2 = (140625/11858 : ℚ) * (140625/11858) by decide +kernel]
    exact bound
  exact reduced_adjoint.excludes (block_psd 0) (block_psd 1) originalWork q gap
    ⟨x,w,ht,hw,he.le⟩

end CapturedChart

end Max.WhitneyPatchBipyramid

/-- info: 'Max.WhitneyPatchBipyramid.certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchBipyramid.certificate

/-- info: 'Max.WhitneyPatchBipyramid.physical_source_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchBipyramid.physical_source_gram

/-- info: 'Max.WhitneyPatchBipyramid.physical_original_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchBipyramid.physical_original_work

/-- info: 'Max.WhitneyPatchBipyramid.physical_target_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchBipyramid.physical_target_work

/-- info: 'Max.WhitneyPatchBipyramid.physical_energy_grams' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchBipyramid.physical_energy_grams

/-- info: 'Max.WhitneyPatchBipyramid.reduced_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchBipyramid.reduced_adjoint

/-- info: 'Max.WhitneyPatchBipyramid.exact_patch_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchBipyramid.exact_patch_minimum
