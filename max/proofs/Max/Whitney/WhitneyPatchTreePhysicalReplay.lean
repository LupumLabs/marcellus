import Max.Whitney.WhitneyPatchTreePorts

/-! The captured admission scans and chart operands certify the physical weak-curl budgets of the
branching tree for fields in the registered nine-edge target span. -/

namespace Max.WhitneyPatchTreePhysicalReplay

open Matrix AffineTetrahedralOverlap WhitneyTetrahedralMoments
open WhitneyPatchFrame WhitneyPatchPhysicalWork WhitneyPatchPhysicalCurl WhitneyPatchPhysicalSoundness
open WhitneyPatchTreeData (parent localEdge traceEdge patchWork patchEnergy owner probe tick sourceCoefficients
  reducedField covector minimum belowMinimum)
open WhitneyPatchTreeMesh (TargetEdge target targetFrame sourceFrame targetMesh overlap tests sourceMoment ownedCells
  active)
open WhitneyPatchTreeAssembly (Column work gram)
open WhitneyPatchTreeReplay (Port Kept liftMatrix projection reducedTrace reducedWork reducedGram traceForce)
open WhitneyPatchTreePorts
open WhitneyPatchChainSoundness (chainWork)
open WhitneyPatchTreeSoundness (boundary Matched lifted reducedEnergy ReducedAdjoint reaction)
open EllipsoidCurlReceiptSoundness (realMat realVec)
open PatchCurlChartSoundness (Chart)

set_option autoImplicit false
set_option maxRecDepth 32768
noncomputable section

private theorem local_active : ∀ p i, localEdge p i ∈ active p := by decide +kernel

private theorem local_injective : ∀ p (i j : Column p), localEdge p i = localEdge p j → i = j := by
  decide +kernel

private theorem local_covers : ∀ p (e : TargetEdge), e ∈ active p → ∃ i, localEdge p i = e := by
  decide +kernel

/-- The submitted column order enumerates the physical edge support of each owner. -/
private def localEnum (p : Fin 4) : Column p ≃ active p :=
  Equiv.ofBijective (fun i => ⟨localEdge p i, local_active p i⟩)
    ⟨fun i j eq => local_injective p i j (congrArg Subtype.val eq),
      fun e => (local_covers p e e.property).imp fun _ h => Subtype.ext h⟩

private def coords (p : Fin 4) := LinearEquiv.funCongrLeft ℝ ℝ (localEnum p).symm

private theorem extend_unit (p : Fin 4) (i : Column p) :
    extend (active p) (coords p (Pi.single i 1)) = Pi.single (localEdge p i) 1 := by
  funext e
  by_cases h : e ∈ active p
  · have eq : (localEnum p).symm ⟨e, h⟩ = i ↔ e = localEdge p i :=
      (Equiv.symm_apply_eq (localEnum p)).trans Subtype.ext_iff
    simp only [extend_apply, dif_pos h]
    change (Pi.single i (1 : ℝ) : Column p → ℝ) ((localEnum p).symm ⟨e, h⟩) = _
    simp only [Pi.single_apply, eq]
  · have neq : e ≠ localEdge p i := fun eq => h (eq ▸ local_active p i)
    simp [h, neq]

private abbrev physicalCurl (p : Fin 4) := localCurl targetFrame (ownedCells p) tick
private abbrev physicalWork (p : Fin 4) := localWork targetFrame tests (ownedCells p) tick
private abbrev physicalTrace := WhitneyPatchTreeSoundness.trace (F := ℝ) active parent

private theorem work_entry (p : Fin 4) (e : TargetEdge) :
    targetWork targetFrame tests (ownedCells p) tick (Pi.single e 1) () = (patchWork p e : ℝ) := by
  have eq : ∀ p e, tick * (∑ c ∈ ownedCells p, ∑ f : TargetEdge, probe f * cellWorkQ targetFrame c f e) =
      patchWork p e := by decide +kernel
  simpa [targetWork_apply, tests, Pi.single_apply, mul_ite] using
    congrArg (fun q : ℚ => (q : ℝ)) (eq p e)

private theorem gram_eq (p : Fin 4) :
    patchCurlForm target targetFrame.incident (ownedCells p) tick =
      Matrix.toBilin' (fun i j => (patchEnergy p i j : ℝ)) := by
  apply LinearMap.BilinForm.ext_basis (Pi.basisFun ℝ TargetEdge)
  intro e f
  have eq : ∀ p e f, (∑ c ∈ ownedCells p, volumeQ (target c) / tick *
      (curlColumnQ (target c) (targetFrame.incident c e) ⬝ᵥ
        curlColumnQ (target c) (targetFrame.incident c f))) = patchEnergy p e f := by decide +kernel
  simp only [Pi.basisFun_apply, Matrix.toBilin'_single, patchCurlForm_entry]
  simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_mul] using congrArg (fun q : ℚ => (q : ℝ)) (eq p e f)

private theorem work_coords (p : Fin 4) (v : Column p → ℝ) :
    physicalWork p (coords p v) () = (realMat (work p) *ᵥ v) 0 := by
  suffices eq : (LinearMap.proj ()).comp ((physicalWork p).comp (coords p).toLinearMap) =
      (LinearMap.proj 0).comp (realMat (work p)).mulVecLin from LinearMap.congr_fun eq v
  apply (Pi.basisFun ℝ (Column p)).ext
  intro i
  change targetWork _ _ _ _ (extend _ (coords p (Pi.basisFun ℝ (Column p) i))) () =
    (realMat (work p) *ᵥ _) 0
  rw [Pi.basisFun_apply, extend_unit, work_entry, mulVec_single_one]
  rfl

private theorem gram_coords (p : Fin 4) (v w : Column p → ℝ) :
    physicalCurl p (coords p v) (coords p w) = (realMat (gram p)).toBilin' v w := by
  suffices eq : (physicalCurl p).compl₁₂ (coords p).toLinearMap (coords p).toLinearMap =
      (realMat (gram p)).toBilin' from LinearMap.congr_fun (LinearMap.congr_fun eq v) w
  apply LinearMap.BilinForm.ext_basis (Pi.basisFun ℝ (Column p))
  intro i j
  change patchCurlForm target targetFrame.incident (ownedCells p) tick
    (extend _ (coords p (Pi.basisFun ℝ (Column p) i)))
    (extend _ (coords p (Pi.basisFun ℝ (Column p) j))) = _
  simp only [Pi.basisFun_apply, extend_unit, gram_eq, Matrix.toBilin'_single]
  rfl

private theorem trace_coords (p : Fin 4) (v : Column p → ℝ) (i : Port p) :
    physicalTrace p (coords p v) (portId p i) = (realMat (WhitneyPatchTreeReplay.trace p) *ᵥ v) i := by
  let e : active p := ⟨(portId p i).val, (portId p i).property.1⟩
  let pos := (localEnum p).symm e
  have eq (j : Column p) : traceEdge p i = localEdge p j ↔ j = pos := by
    change e.val = ((localEnum p) j).val ↔ j = pos
    rw [← Subtype.ext_iff, eq_comm]
    exact (Equiv.eq_symm_apply (localEnum p)).symm
  change v pos = _
  simp [WhitneyPatchTreeReplay.trace, realMat, Matrix.mulVec, dotProduct, eq, apply_ite Rat.cast, ite_mul]

private def replayChart (p : Fin 4) :
    Chart (realMat (gram p)).toBilin' (realMat (WhitneyPatchTreeReplay.trace p)).mulVecLin
      (realMat (work p)).mulVecLin (realMat (projection p)).mulVecLin :=
  ((WhitneyPatchTreeReplay.chartIdentities p).map (Rat.castHom ℝ)).toChart

private def project (p : Fin 4) := (realMat (projection p)).mulVecLin.comp (coords p).symm.toLinearMap

/-- Carry the checked stationary lift into the physical basis without changing its retained rows. -/
private def chart (p : Fin 4) : Chart (physicalCurl p) (physicalTrace p) (physicalWork p) (project p) where
  lift := (coords p).toLinearMap.comp (replayChart p).lift
  project s := by
    simpa only [project, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      using (replayChart p).project s
  traceFactor v := by
    obtain ⟨x, rfl⟩ := (coords p).surjective v
    funext e
    obtain ⟨i, rfl⟩ := port_surj p e
    simpa only [project, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      trace_coords, Matrix.mulVecLin_apply] using congrFun ((replayChart p).traceFactor x) i
  workFactor v := by
    obtain ⟨x, rfl⟩ := (coords p).surjective v
    funext w
    cases w
    simpa only [project, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      work_coords, Matrix.mulVecLin_apply] using congrFun ((replayChart p).workFactor x) 0
  energyFactor s v := by
    obtain ⟨x, rfl⟩ := (coords p).surjective v
    simpa only [project, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      gram_coords, Matrix.mulVecLin_apply] using (replayChart p).energyFactor s x

private theorem cast_action {I J : Type} [Fintype J] (M : Matrix I J ℚ) (v : J → ℚ) :
    realMat M *ᵥ realVec v = realVec (M *ᵥ v) := funext fun i => ((Rat.castHom ℝ).map_mulVec M v i).symm

private theorem lift_word (p : Fin 4) (v : Kept p → ℚ) :
    (chart p).lift (realVec v) = coords p (realVec (liftMatrix p *ᵥ v)) := by
  change coords p (realMat (liftMatrix p) *ᵥ realVec v) = _
  rw [cast_action]

private theorem trace_value (p : Fin 4) (v : Kept p → ℚ) (i : Port p) :
    physicalTrace p ((chart p).lift (realVec v)) (portId p i) = ((reducedTrace p *ᵥ v) i : ℝ) := by
  rw [lift_word, trace_coords, cast_action]
  change ((WhitneyPatchTreeReplay.trace p *ᵥ liftMatrix p *ᵥ v) i : ℝ) = _
  rw [mulVec_mulVec]
  rfl

private theorem work_value (p : Fin 4) (v : Kept p → ℚ) :
    physicalWork p ((chart p).lift (realVec v)) () = ((reducedWork p *ᵥ v) 0 : ℝ) := by
  rw [lift_word, work_coords, cast_action]
  change ((work p *ᵥ liftMatrix p *ᵥ v) 0 : ℝ) = _
  rw [mulVec_mulVec]
  rfl

private theorem energy_value (p : Fin 4) (v w : Kept p → ℚ) :
    (chart p).sectionOf.reducedForm (realVec v) (realVec w) = ((v ⬝ᵥ (reducedGram p *ᵥ w) : ℚ) : ℝ) := by
  change physicalCurl p ((chart p).lift _) ((chart p).lift _) = _
  rw [lift_word, lift_word, gram_coords, Matrix.toBilin'_apply', cast_action,
    ← (show ∀ (x y : Column p → ℚ), ((x ⬝ᵥ y : ℚ) : ℝ) = realVec x ⬝ᵥ realVec y from
      (Rat.castHom ℝ).map_dotProduct)]
  apply congrArg (fun q : ℚ => (q : ℝ))
  change _ = v ⬝ᵥ ((liftMatrix p)ᵀ * gram p * liftMatrix p) *ᵥ w
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]

private def multiplier : (Unit → ℝ) →ₗ[ℝ] ℝ := (covector : ℝ) • LinearMap.proj ()

private theorem reaction_value (p : Fin 4) (v : Kept p → ℚ) :
    reaction active parent reactions p (physicalTrace p ((chart p).lift (realVec v))) =
      ((((reducedTrace p *ᵥ v) ⬝ᵥ traceForce p) : ℚ) : ℝ) := by
  rw [reaction_eq]
  simp only [trace_value, dotProduct, Rat.cast_sum, Rat.cast_mul, mul_comm]

private abbrev z (p : Fin 4) := realVec (reducedField p)

private theorem matched : Matched active parent (lifted active parent chart z) :=
  matched_of_port_values fun p i => trace_value p (reducedField p) i

private theorem balance (p : Fin 4) (j : Kept p) :
    let u := Pi.basisFun ℝ (Kept p) j
    (chart p).sectionOf.reducedForm u (z p) =
      multiplier (physicalWork p ((chart p).lift u)) +
        reaction active parent reactions p (physicalTrace p ((chart p).lift u)) := by
  have unit : Pi.basisFun ℝ (Kept p) j = realVec (Pi.single j 1) := by
    ext k
    simp [realVec, Pi.basisFun_apply, Pi.single_apply, apply_ite Rat.cast]
  dsimp only
  rw [unit, energy_value, reaction_value]
  change _ = (covector : ℝ) * physicalWork p ((chart p).lift (realVec (Pi.single j 1))) () + _
  rw [work_value]
  simp only [single_dotProduct, one_mul, Matrix.mulVec_single_one, Matrix.col_apply]
  have column : (reducedTrace p).col j = fun i => reducedTrace p i j := rfl
  simpa only [Rat.cast_add, Rat.cast_mul, mul_comm (covector : ℝ), column]
    using congrArg (fun q : ℚ => (q : ℝ)) (WhitneyPatchTreeReplay.reduced_equilibrium_replays p j)

private theorem adjoint : ReducedAdjoint active parent chart reactions z multiplier :=
  ReducedAdjoint.ofBasis active parent (c := chart) (ρ := reactions) admitted.rooted
    (fun p => Pi.basisFun ℝ (Kept p))
    (fun p => (localCurl_isPosSemidef targetFrame (ownedCells p) tick targetMesh.facets.positive).isSymm)
    matched balance

private def b (_ : Unit) : ℝ := WhitneyPatchTreeData.originalWork

private theorem source_moment : sourceMoment = b := by
  rw [sourceMoment, ← certified_source_work targetFrame tests tick overlap sourceFrame _ targetMesh.facets.positive]
  funext r
  rw [originalWork_apply]
  have eq : tick * (∑ i, ∑ c, ∑ e, ∑ f, probe f *
      crossWorkQ sourceFrame targetFrame WhitneyPatchTreeMesh.child WhitneyPatchTreeData.row
        WhitneyPatchTreeData.col i c e f * sourceCoefficients e) = WhitneyPatchTreeData.originalWork := by
    decide +kernel
  simpa only [b, tests, Rat.cast_sum, Rat.cast_mul] using congrArg (fun q : ℚ => (q : ℝ)) eq

private theorem work_replays : chainWork active physicalWork (lifted active parent chart z) = b := by
  funext r
  cases r
  rw [WhitneyPatchChainSoundness.chainWork_apply]
  simp only [Finset.sum_apply, lifted, work_value, Matrix.mulVec, ← Rat.cast_sum, b]
  exact_mod_cast WhitneyPatchTreeReplay.reduced_work_replays

private theorem energy_replays :
    reducedEnergy active parent chart z = (WhitneyPatchTreeReplay.reducedEnergy : ℝ) := by
  simp only [reducedEnergy, energy_value, ← Rat.cast_sum, WhitneyPatchTreeReplay.reducedEnergy]

private theorem energy_minimum : reducedEnergy active parent chart z = (minimum : ℝ) := by
  rw [energy_replays, WhitneyPatchTreeReplay.energy_replays]

/-- The two replayed span budgets are one numerator step apart over the same denominator. -/
theorem budgets : minimum = 70127 / 1736656 ∧ belowMinimum = 70126 / 1736656 := by
  norm_num [minimum, belowMinimum]

/-- A replayed span field realizes the original physical signed work at the closed bound. -/
theorem at_minimum : Feasible targetFrame tests tick sourceMoment minimum := by
  rw [source_moment]
  apply (WhitneyPatchTreeSoundness.Physical.budget_iff targetFrame tests owner parent tick chart targetMesh
    admitted b minimum).mpr
  refine ⟨z, matched, work_replays, ?_⟩
  change reducedEnergy active parent chart z ≤ (minimum : ℝ)
  rw [energy_replays]
  exact_mod_cast WhitneyPatchTreeReplay.upper_replays

/-- The replayed seam reactions strictly exclude the next lower budget in the span. -/
theorem below_excluded : ¬ Feasible targetFrame tests tick sourceMoment belowMinimum := by
  rw [source_moment]
  apply WhitneyPatchTreeSoundness.Physical.excludes targetFrame tests owner parent tick adjoint targetMesh b
    belowMinimum
  change (belowMinimum : ℝ) * reducedEnergy active parent chart z < (multiplier b) ^ 2
  rw [energy_replays]
  change (belowMinimum : ℝ) * (WhitneyPatchTreeReplay.reducedEnergy : ℝ) <
    ((covector : ℝ) * (WhitneyPatchTreeData.originalWork : ℝ)) ^ 2
  exact_mod_cast WhitneyPatchTreeReplay.strict_replays

/-- Within the registered nine-edge target span the threshold is sharp at every real budget.
Fields outside the span are not covered. -/
theorem physical_threshold (budget : ℝ) :
    Feasible targetFrame tests tick sourceMoment budget ↔ (minimum : ℝ) ≤ budget := by
  constructor
  · intro feasible
    by_contra! small
    have positive : 0 < (minimum : ℝ) := by exact_mod_cast (by decide +kernel : 0 < minimum)
    have pairing : multiplier b = (minimum : ℝ) := by
      change (covector : ℝ) * (WhitneyPatchTreeData.originalWork : ℝ) = _
      exact_mod_cast (by decide +kernel : covector * WhitneyPatchTreeData.originalWork = minimum)
    have strict : budget * reducedEnergy active parent chart z < (multiplier b) ^ 2 := by
      rw [energy_minimum, pairing, pow_two]
      exact mul_lt_mul_of_pos_right small positive
    exact WhitneyPatchTreeSoundness.Physical.excludes targetFrame tests owner parent tick adjoint targetMesh b budget
      strict (source_moment ▸ feasible)
  · intro enough
    obtain ⟨g, curl, work, limit⟩ := at_minimum
    exact ⟨g, curl, work, limit.trans enough⟩

end
end Max.WhitneyPatchTreePhysicalReplay

/-- info: 'Max.WhitneyPatchTreePhysicalReplay.below_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreePhysicalReplay.below_excluded

/-- info: 'Max.WhitneyPatchTreePhysicalReplay.physical_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreePhysicalReplay.physical_threshold
