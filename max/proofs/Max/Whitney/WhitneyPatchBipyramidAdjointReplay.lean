import Max.Whitney.WhitneyPatchBipyramidPhysicalReplay
import Max.Whitney.WhitneyPatchBipyramidReplay

/-! Physical exclusion with the replayed three-coordinate charts and signed reactions. -/

namespace Max.WhitneyPatchBipyramidAdjointReplay

open Matrix AffineTetrahedralOverlap WhitneyTetrahedralMoments WhitneyPatchFrame WhitneyPatchPhysicalWork
open WhitneyPatchPhysicalCurl WhitneyPatchPhysicalSoundness PatchCurlChartSoundness
open PatchCurlChartSoundness.ActiveEdges WorkCurlCondensation
open WhitneyPatchBipyramidData (owner probe tick reaction covector minimum)
open WhitneyPatchBipyramid (target)
open WhitneyPatchBipyramidMesh (targetFrame targetMesh)
open WhitneyPatchBipyramidPhysicalReplay (physicalTests originalSignedWork original_signed_work_eq)
open WhitneyPatchGeometryReplay (localEdge)
open EllipsoidCurlReceiptSoundness (realMat realVec)

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section

local notation "RTrace" => WhitneyPatchBipyramidReplay.trace
local notation "RWork" => WhitneyPatchBipyramidReplay.localWork
local notation "RGram" => WhitneyPatchBipyramidReplay.localGram
open WhitneyPatchBipyramidReplay (replayedChart sharedReaction liftMatrix)

private def ownerB (c : Fin 6) : Bool := decide (owner c = 1)
private def patch (p : Bool) : Fin 2 := if p then 1 else 0
private abbrev S (p : Bool) := support targetFrame ownerB p
private abbrev Seam := (S false ∩ S true : Set (Fin 5))
private def pos : Fin 5 → Fin 4 := ![0,0,1,2,3]
private def seamEdge : Fin 3 → Fin 5 := ![2,3,4]
private def active (p : Bool) (e : Fin 5) := ∃ c ∈ owned ownerB p, (targetFrame.incident c e).isSome = true
private instance (p : Bool) (e : Fin 5) : Decidable (active p e) := by unfold active; infer_instance

private theorem indices :
    (∀ p i, active p (localEdge (patch p) i)) ∧
    (∀ p i, pos (localEdge (patch p) i) = i) ∧
    (∀ p e, active p e → localEdge (patch p) (pos e) = e) ∧
    (∀ i, active false (seamEdge i) ∧ active true (seamEdge i)) ∧
    (∀ e, active false e ∧ active true e → ∃ i, seamEdge i = e) ∧
    (∀ i, pos (seamEdge i) = i.succ) := by decide +kernel

/-- The four native columns enumerate exactly the active global edge IDs of this owner. -/
private def enum (p : Bool) : Fin 4 ≃ S p where
  toFun i := ⟨_, indices.1 p i⟩
  invFun e := pos e.val
  left_inv := indices.2.1 p
  right_inv e := Subtype.ext (indices.2.2.1 p e.val e.property)

private def seamId (i : Fin 3) : Seam := ⟨_, indices.2.2.2.1 i⟩
private theorem seam_surj : Function.Surjective seamId := fun e =>
  (indices.2.2.2.2.1 e.val e.property).imp fun _ he => Subtype.ext he

private def coords (p : Bool) := LinearEquiv.funCongrLeft ℝ ℝ (enum p).symm
private def tr (p : Bool) : (S p → ℝ) →ₗ[ℝ] (Seam → ℝ) :=
  LinearMap.funLeft ℝ ℝ fun e => ⟨e.val, by cases p; exact e.property.1; exact e.property.2⟩
private def multiplier : (Unit → ℝ) →ₗ[ℝ] ℝ := (covector : ℝ) • LinearMap.proj ()
private def force : (Seam → ℝ) →ₗ[ℝ] ℝ := ∑ i, (sharedReaction i : ℝ) • LinearMap.proj (seamId i)

private def work (p : Bool) := targetWork targetFrame physicalTests (owned ownerB p) tick
private def gram (p : Bool) := patchCurlForm target targetFrame.incident (owned ownerB p) tick

/-- Real work column obtained from the registered signed test on this owner's cells. -/
private theorem work_entry (p : Bool) (e : Fin 5) :
    work p (Pi.single e 1) () = (WhitneyPatchBipyramidData.patchWork (patch p) e : ℝ) := by
  have checked : ∀ p e, tick * (∑ c ∈ owned ownerB p, ∑ f : Fin 5, probe f * cellWorkQ targetFrame c f e) =
      WhitneyPatchBipyramidData.patchWork (patch p) e := by decide +kernel
  simpa [work, targetWork_apply, physicalTests, Pi.single_apply, mul_ite] using
    congrArg (fun q : ℚ => (q : ℝ)) (checked p e)

/-- The two captured Gram blocks are the assembled physical curl forms, including their absent columns. -/
private theorem gram_eq (p : Bool) :
    gram p = Matrix.toBilin' (fun i j => (WhitneyPatchBipyramidData.patchEnergy (patch p) i j : ℝ)) := by
  apply LinearMap.BilinForm.ext_basis (Pi.basisFun ℝ (Fin 5))
  intro e f
  have checked : ∀ p e f, (∑ c ∈ owned ownerB p, volumeQ (target c) / tick *
      (curlColumnQ (target c) (targetFrame.incident c e) ⬝ᵥ
        curlColumnQ (target c) (targetFrame.incident c f))) = WhitneyPatchBipyramidData.patchEnergy (patch p) e f := by decide +kernel
  simp only [Pi.basisFun_apply, Matrix.toBilin'_single, gram, patchCurlForm_entry]
  simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_mul] using congrArg (fun q : ℚ => (q : ℝ)) (checked p e f)

private theorem extend_unit (p : Bool) (i : Fin 4) :
    extend (S p) (coords p (Pi.single i 1)) = Pi.single (localEdge (patch p) i) 1 := by
  funext e
  by_cases mem : e ∈ S p
  · have iff : pos e = i ↔ e = localEdge (patch p) i := by
      constructor
      · rintro rfl
        exact (indices.2.2.1 p e mem).symm
      · rintro rfl
        exact indices.2.1 p i
    simp only [extend_apply, dif_pos mem]
    change (Pi.single i (1 : ℝ) : Fin 4 → ℝ) (pos e) = _
    simp [Pi.single_apply, iff]
  · have ne : e ≠ localEdge (patch p) i := fun he => mem (he ▸ indices.1 p i)
    simp [mem, ne]

private theorem work_coords (p : Bool) (v : Fin 4 → ℝ) :
    localWork targetFrame physicalTests (owned ownerB p) tick (coords p v) () = (realMat (RWork (patch p)) *ᵥ v) 0 := by
  suffices eq : (LinearMap.proj ()).comp ((localWork targetFrame physicalTests (owned ownerB p) tick).comp (coords p).toLinearMap) =
      (LinearMap.proj 0).comp (realMat (RWork (patch p))).mulVecLin from LinearMap.congr_fun eq v
  apply (Pi.basisFun ℝ (Fin 4)).ext
  intro i
  change work p (extend (S p) (coords p (Pi.basisFun ℝ (Fin 4) i))) () = (realMat (RWork (patch p)) *ᵥ _) 0
  rw [Pi.basisFun_apply, extend_unit, work_entry, mulVec_single_one]
  rfl

private theorem gram_coords (p : Bool) (v w : Fin 4 → ℝ) :
    localCurl targetFrame (owned ownerB p) tick (coords p v) (coords p w) =
      (realMat (RGram (patch p))).toBilin' v w := by
  suffices eq : (localCurl targetFrame (owned ownerB p) tick).compl₁₂ (coords p).toLinearMap (coords p).toLinearMap =
      (realMat (RGram (patch p))).toBilin' from LinearMap.congr_fun (LinearMap.congr_fun eq v) w
  apply LinearMap.BilinForm.ext_basis (Pi.basisFun ℝ (Fin 4))
  intro i j
  change gram p (extend (S p) (coords p (Pi.basisFun ℝ (Fin 4) i))) (extend (S p) (coords p (Pi.basisFun ℝ (Fin 4) j))) = _
  simp only [Pi.basisFun_apply, extend_unit, gram_eq, Matrix.toBilin'_single]
  rfl

private theorem trace_coords (p : Bool) (v : Fin 4 → ℝ) (i : Fin 3) :
    tr p (coords p v) (seamId i) = (realMat RTrace *ᵥ v) i := by
  change v (pos (seamEdge i)) = _
  simp [indices.2.2.2.2.2, realMat, WhitneyPatchBipyramidReplay.trace, Matrix.mulVec, dotProduct,
    apply_ite Rat.cast, ite_mul]

private def projection (p : Bool) := (realMat RTrace).mulVecLin.comp (coords p).symm.toLinearMap

/-- Move the replayed lift to physical edge coordinates. The checked projection still has three rows. -/
private def chart (p : Bool) : Chart (localCurl targetFrame (owned ownerB p) tick) (tr p)
    (localWork targetFrame physicalTests (owned ownerB p) tick) (projection p) where
  lift := (coords p).toLinearMap.comp (replayedChart (patch p)).lift
  project s := by simpa only [projection, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    using (replayedChart (patch p)).project s
  traceFactor v := by
    obtain ⟨x, rfl⟩ := (coords p).surjective v
    funext e
    obtain ⟨i, rfl⟩ := seam_surj e
    simpa only [projection, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      trace_coords, Matrix.mulVecLin_apply] using congrFun ((replayedChart (patch p)).traceFactor x) i
  workFactor v := by
    obtain ⟨x, rfl⟩ := (coords p).surjective v
    funext w
    cases w
    simpa only [projection, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      work_coords, Matrix.mulVecLin_apply] using congrFun ((replayedChart (patch p)).workFactor x) 0
  energyFactor s v := by
    obtain ⟨x, rfl⟩ := (coords p).surjective v
    simpa only [projection, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      gram_coords, Matrix.mulVecLin_apply] using (replayedChart (patch p)).energyFactor s x

private def left : LeftChart targetFrame physicalTests ownerB tick (projection false) := chart false
private def right : RightChart targetFrame physicalTests ownerB tick (projection true) := chart true

open WhitneyPatchBipyramidReplay (reducedTrace reducedWork reducedCurl reducedCoordinates)
private abbrev z := realVec reducedCoordinates

private theorem cast_action {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) (v : Fin n → ℚ) :
    realMat M *ᵥ realVec v = realVec (M *ᵥ v) := funext fun i => ((Rat.castHom ℝ).map_mulVec M v i).symm

private theorem lifted (p : Bool) (v : Fin 3 → ℚ) :
    (chart p).lift (realVec v) = coords p (realVec (liftMatrix *ᵥ v)) := by
  change coords p ((replayedChart (patch p)).lift (realVec v)) = _
  rw [WhitneyPatchBipyramidReplay.replayedChart_lift, Matrix.mulVecLin_apply, cast_action]
  rfl

private theorem trace_value (p : Bool) (v : Fin 3 → ℚ) (i : Fin 3) :
    tr p ((chart p).lift (realVec v)) (seamId i) = ((reducedTrace (patch p) *ᵥ v) i : ℝ) := by
  rw [lifted, trace_coords, cast_action]
  change ((RTrace *ᵥ liftMatrix *ᵥ v) i : ℝ) = _
  rw [mulVec_mulVec]
  rfl

private theorem work_value (p : Bool) (v : Fin 3 → ℚ) :
    multiplier (localWork targetFrame physicalTests (owned ownerB p) tick ((chart p).lift (realVec v))) =
      (((reducedWork (patch p) *ᵥ v) 0 * covector : ℚ) : ℝ) := by
  change (covector : ℝ) * localWork _ _ _ _ _ () = _
  rw [lifted, work_coords, cast_action, Rat.cast_mul, mul_comm]
  change (((RWork (patch p) *ᵥ liftMatrix *ᵥ v) 0 : ℚ) : ℝ) * _ = _
  rw [mulVec_mulVec]
  rfl

private theorem reaction_value (p : Bool) (v : Fin 3 → ℚ) :
    force (tr p ((chart p).lift (realVec v))) = (((reducedTrace (patch p) *ᵥ v) ⬝ᵥ sharedReaction : ℚ) : ℝ) := by
  simp only [force, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
    trace_value, dotProduct, Rat.cast_sum, Rat.cast_mul, mul_comm]

private theorem energy_value (p : Bool) (v w : Fin 3 → ℚ) :
    (chart p).sectionOf.reducedForm (realVec v) (realVec w) = ((v ⬝ᵥ reducedCurl (patch p) *ᵥ w : ℚ) : ℝ) := by
  change localCurl _ _ _ ((chart p).lift _) ((chart p).lift _) = _
  rw [lifted, lifted, gram_coords, Matrix.toBilin'_apply', cast_action,
    ← (show ∀ (x y : Fin 4 → ℚ), ((x ⬝ᵥ y : ℚ) : ℝ) = realVec x ⬝ᵥ realVec y from (Rat.castHom ℝ).map_dotProduct)]
  apply congrArg (fun q : ℚ => (q : ℝ))
  change _ = v ⬝ᵥ (liftMatrixᵀ * RGram (patch p) * liftMatrix) *ᵥ w
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]

private theorem equilibrium_column (p : Bool) (j : Fin 3) :
    let u := Pi.basisFun ℝ (Fin 3) j
    let work := multiplier (localWork targetFrame physicalTests (owned ownerB p) tick ((chart p).lift u))
    let r := force (tr p ((chart p).lift u))
    (chart p).sectionOf.reducedForm u z = if p then work - r else work + r := by
  have unit : Pi.basisFun ℝ (Fin 3) j = realVec (Pi.single j 1) := by
    ext k
    simp [realVec, Pi.basisFun_apply, Pi.single_apply, apply_ite Rat.cast]
  dsimp only
  rw [unit, energy_value, work_value, reaction_value]
  simp only [single_dotProduct, one_mul, Matrix.mulVec_single_one, Matrix.col_apply]
  have checked := congrArg (fun q : ℚ => (q : ℝ))
    (WhitneyPatchBipyramidReplay.reduced_equilibrium_replays (patch p) j)
  have col_eq (c : Fin 2) : (reducedTrace c).col j = fun i => reducedTrace c i j := funext fun _ => rfl
  cases p <;> simpa [patch, col_eq] using checked

/-- The checked three-coordinate adjoint lifts to both physical work/curl charts. -/
theorem physical_adjoint : ReducedAdjoint left right z z multiplier force := by
  apply ReducedAdjoint.ofBasis (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3))
    (localCurl_isPosSemidef targetFrame _ _ targetMesh.facets.positive).isSymm
    (localCurl_isPosSemidef targetFrame _ _ targetMesh.facets.positive).isSymm
  · funext e
    obtain ⟨i,rfl⟩ := seam_surj e
    change tr false ((chart false).lift z) (seamId i) = tr true ((chart true).lift z) (seamId i)
    rw [trace_value, trace_value]
    exact congrArg (fun x : Fin 3 → ℚ => (x i : ℝ)) WhitneyPatchBipyramidReplay.reduced_trace_replays
  · exact equilibrium_column false
  · exact equilibrium_column true

/-- Directed shared edge 2 carries equal and opposite nonzero patch reactions. -/
theorem opposite_reaction :
    force (Pi.single (seamId 0) 1) = -4500/5929 ∧ (-force) (Pi.single (seamId 0) 1) = 4500/5929 ∧
      force (Pi.single (seamId 0) 1) ≠ 0 := by
  have one : seamId 1 ≠ seamId 0 := fun h => (by decide : (3 : Fin 5) ≠ 2) (congrArg Subtype.val h)
  have two : seamId 2 ≠ seamId 0 := fun h => (by decide : (4 : Fin 5) ≠ 2) (congrArg Subtype.val h)
  have val : sharedReaction 0 = -4500/5929 := by decide +kernel
  norm_num [force, Fin.sum_univ_three, Pi.single_apply, one, two, val]

private theorem energy : left.sectionOf.reducedForm z z + right.sectionOf.reducedForm z z = (minimum : ℝ) := by
  change (chart false).sectionOf.reducedForm z z + (chart true).sectionOf.reducedForm z z = _
  rw [energy_value, energy_value, ← Rat.cast_add]
  exact congrArg (fun q : ℚ => (q : ℝ)) (by decide +kernel :
    reducedCoordinates ⬝ᵥ reducedCurl (patch false) *ᵥ reducedCoordinates +
    reducedCoordinates ⬝ᵥ reducedCurl (patch true) *ᵥ reducedCoordinates = minimum)

/-- The checked strict reduced comparison excludes the span of the five registered target edges. -/
theorem physical_exclusion : ¬ Feasible targetFrame physicalTests tick originalSignedWork (140624 / 11858) := by
  apply excludes targetFrame physicalTests ownerB tick targetMesh physical_adjoint
  rw [energy, original_signed_work_eq]
  change (140624 / 11858 : ℝ) * (minimum : ℝ) < ((covector : ℝ) * (25 / 32))^2
  have checked : (140624/11858 : ℚ) * minimum < (covector * (25/32))^2 :=
    WhitneyPatchBipyramidReplay.reduced_strict_replays
  have cast := (Rat.cast_lt (K := ℝ)).mpr checked
  simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow] using cast

end
end Max.WhitneyPatchBipyramidAdjointReplay

/-- info: 'Max.WhitneyPatchBipyramidAdjointReplay.opposite_reaction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchBipyramidAdjointReplay.opposite_reaction

/-- info: 'Max.WhitneyPatchBipyramidAdjointReplay.physical_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchBipyramidAdjointReplay.physical_exclusion
