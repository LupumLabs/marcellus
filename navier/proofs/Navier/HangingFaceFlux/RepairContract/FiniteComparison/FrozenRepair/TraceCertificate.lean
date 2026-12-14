import Navier.HangingFaceFlux.RepairContract.FiniteComparison.Gram

/-! A local trace solve bounds the displacement from exact frozen repair to fresh repair.
The coupled trace solve also accounts for the parent and exterior energies. -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair

noncomputable section

variable {E P O : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [NormedAddCommGroup O] [InnerProductSpace ℝ O]
variable {ι : Type*} [Fintype ι]

/-- The parent and exterior restrictions use the same physical inner product as the projection. -/
structure PhysicalSplit (E P O : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [NormedAddCommGroup O] [InnerProductSpace ℝ O] where
  parent : E →ₗ[ℝ] P
  exterior : E →ₗ[ℝ] O
  inner_eq (u v : E) :
    inner ℝ u v = inner ℝ (parent u) (parent v) + inner ℝ (exterior u) (exterior v)

theorem PhysicalSplit.norm_sq (split : PhysicalSplit E P O) (v : E) :
    ‖v‖ ^ 2 = ‖split.parent v‖ ^ 2 + ‖split.exterior v‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, split.inner_eq v v]

variable {old frozen fresh : Submodule ℝ E}

/-- Only directions orthogonal to the frozen parent variations can contribute to the gap. -/
abbrev CoupledDirections (frozen fresh : Submodule ℝ E) : Submodule ℝ E :=
  fresh ⊓ frozenᗮ

/-- The coarse parent lift can replace the fine lift while preserving the exterior.
The replacement must be legal in the old space and differ by a frozen variation. -/
structure LocalTraceLifts (split : PhysicalSplit E P O)
    (old frozen fresh : Submodule ℝ E) (ι : Type*) [Fintype ι] where
  old_le_fresh : old ≤ fresh
  frozen_le_fresh : frozen ≤ fresh
  frozen_exterior_zero : ∀ z ∈ frozen, split.exterior z = 0
  trace : CoupledDirections frozen fresh →ₗ[ℝ] (ι → ℝ)
  coarse : ι → P
  fine : ι → P
  fine_covers (z : CoupledDirections frozen fresh) :
    split.parent (z : E) = synthesis fine (trace z)
  coarsen (z : CoupledDirections frozen fresh) :
    ∃ h ∈ old, split.parent h = synthesis coarse (trace z) ∧ h - (z : E) ∈ frozen

variable {split : PhysicalSplit E P O}

/-- Freeze the exterior at the exact old projection of the common target. -/
def exactFrozenMinimizer (old frozen : Submodule ℝ E)
    [old.HasOrthogonalProjection] [frozen.HasOrthogonalProjection] (a q : E) : E :=
  affineMinimizer frozen (affineMinimizer old a q) q

private theorem affineResidual_mem_orthogonal (Z : Submodule ℝ E)
    [Z.HasOrthogonalProjection] (a q : E) :
    q - affineMinimizer Z a q ∈ Zᗮ := by
  rw [affineMinimizer_residual]
  exact Z.sub_starProjection_mem_orthogonal _

section Projection

variable [old.HasOrthogonalProjection] [frozen.HasOrthogonalProjection]

theorem exactFrozenMinimizer_sub_mem_fresh (hold : old ≤ fresh) (hfrozen : frozen ≤ fresh)
    (a q : E) : exactFrozenMinimizer old frozen a q - a ∈ fresh := by
  rw [← sub_add_sub_cancel _ (affineMinimizer old a q) a]
  exact fresh.add_mem (hfrozen (affineMinimizer_feasible frozen (affineMinimizer old a q) q))
    (hold (affineMinimizer_feasible old a q))

variable [fresh.HasOrthogonalProjection]

theorem fresh_frozen_gap_mem (hold : old ≤ fresh) (hfrozen : frozen ≤ fresh) (a q : E) :
    affineMinimizer fresh a q - exactFrozenMinimizer old frozen a q ∈
      CoupledDirections frozen fresh := by
  refine ⟨?_, ?_⟩
  · rw [← sub_sub_sub_cancel_right _ _ a]
    exact fresh.sub_mem (affineMinimizer_feasible fresh a q)
      (exactFrozenMinimizer_sub_mem_fresh hold hfrozen a q)
  · rw [← sub_sub_sub_cancel_left (exactFrozenMinimizer old frozen a q) (affineMinimizer fresh a q) q]
    exact frozenᗮ.sub_mem (affineResidual_mem_orthogonal frozen (affineMinimizer old a q) q)
      (Submodule.orthogonal_le hfrozen (affineResidual_mem_orthogonal fresh a q))

end Projection

namespace LocalTraceLifts

variable (L : LocalTraceLifts split old frozen fresh ι)

theorem coarsen_same_exterior (z : CoupledDirections frozen fresh) :
    ∃ h ∈ old, split.parent h = synthesis L.coarse (L.trace z) ∧
      h - (z : E) ∈ frozen ∧ split.exterior h = split.exterior (z : E) := by
  obtain ⟨h, hh, hparent, hdiff⟩ := L.coarsen z
  refine ⟨h, hh, hparent, hdiff, ?_⟩
  simpa only [map_sub, sub_eq_zero] using L.frozen_exterior_zero _ hdiff

/-- The Gram matrix of the fine homogeneous parent lifts in full trace coordinates. -/
def parentGram : Matrix ι ι ℝ := fun i j => inner ℝ (L.fine i) (L.fine j)

variable [old.HasOrthogonalProjection] [frozen.HasOrthogonalProjection]

/-- The old-to-frozen change paired with the differences of the two parent lifts. -/
def forcing (a q : E) : ι → ℝ := fun i =>
  inner ℝ (split.parent (affineMinimizer old a q - exactFrozenMinimizer old frozen a q))
    (L.coarse i - L.fine i)

/-- The trace forcing is linear in the shared datum when the anchor and target are linear. -/
def forcingMap {D : Type*} [AddCommGroup D] [Module ℝ D] (anchor target : D →ₗ[ℝ] E) :
    D →ₗ[ℝ] (ι → ℝ) :=
  let oldResidual := (LinearMap.id - old.starProjection.toLinearMap).comp (target - anchor)
  let parentChange := split.parent.comp ((-frozen.starProjection.toLinearMap).comp oldResidual)
  LinearMap.pi fun i => ((innerₗ P).flip (L.coarse i - L.fine i)).comp parentChange

@[simp] theorem forcingMap_apply {D : Type*} [AddCommGroup D] [Module ℝ D]
    (anchor target : D →ₗ[ℝ] E) (d : D) :
    L.forcingMap anchor target d = L.forcing (anchor d) (target d) := by
  funext i
  change inner ℝ
    (split.parent (-frozen.starProjection ((target d - anchor d) -
      old.starProjection (target d - anchor d)))) (L.coarse i - L.fine i) = _
  rw [← affineMinimizer_residual old (anchor d) (target d), forcing, exactFrozenMinimizer]
  simp only [affineMinimizer, sub_add_cancel_left]

/-- Old and frozen stationarity give the exact residual on each coupled direction. -/
theorem residual_pairing (a q : E) (z : CoupledDirections frozen fresh) :
    inner ℝ (q - exactFrozenMinimizer old frozen a q) (z : E) =
      L.trace z ⬝ᵥ L.forcing a q := by
  let tH := affineMinimizer old a q
  let tF := exactFrozenMinimizer old frozen a q
  obtain ⟨h, hh, hcoarse, hdiff, hext⟩ := L.coarsen_same_exterior z
  have hstationF := Submodule.inner_left_of_mem_orthogonal hdiff
    (affineResidual_mem_orthogonal frozen tH q)
  change inner ℝ (q - tF) (h - (z : E)) = 0 at hstationF
  rw [inner_sub_right, sub_eq_zero] at hstationF
  have hstationH : inner ℝ (q - tH) h = 0 :=
    Submodule.inner_left_of_mem_orthogonal hh (affineResidual_mem_orthogonal old a q)
  have hw : tH - tF ∈ frozen := by
    change tH - affineMinimizer frozen tH q ∈ frozen
    simpa only [neg_sub] using frozen.neg_mem (affineMinimizer_feasible frozen tH q)
  have hwz := Submodule.inner_right_of_mem_orthogonal hw z.property.2
  have hpair : inner ℝ (q - tF) (z : E) = inner ℝ (tH - tF) (h - (z : E)) := by
    calc
      _ = inner ℝ (q - tF) h := hstationF.symm
      _ = inner ℝ (q - tH + (tH - tF)) h := by rw [sub_add_sub_cancel]
      _ = _ := by rw [inner_add_left, hstationH, zero_add, inner_sub_right, hwz, sub_zero]
  have hparent : split.parent (h - (z : E)) = ∑ i, L.trace z i • (L.coarse i - L.fine i) := by
    rw [map_sub, hcoarse, L.fine_covers z]
    simp only [synthesis, smul_sub, Finset.sum_sub_distrib]
  have hextdiff : split.exterior (h - (z : E)) = 0 := by rw [map_sub, hext, sub_self]
  change inner ℝ (q - tF) (z : E) = _
  rw [hpair, split.inner_eq, hextdiff, inner_zero_right, add_zero, hparent, inner_sum]
  simp only [dotProduct, forcing, real_inner_smul_right, tH, tF]

/-- The frozen residual annihilates every zero-trace coupled direction. -/
theorem residual_pairing_zero_trace (a q : E) {z : CoupledDirections frozen fresh}
    (hz : L.trace z = 0) : inner ℝ (q - exactFrozenMinimizer old frozen a q) (z : E) = 0 := by
  rw [L.residual_pairing a q z, hz, zero_dotProduct]

variable [fresh.HasOrthogonalProjection]

theorem gap_pairing (a q : E) (z : CoupledDirections frozen fresh) :
    inner ℝ (affineMinimizer fresh a q - exactFrozenMinimizer old frozen a q) (z : E) =
      L.trace z ⬝ᵥ L.forcing a q := by
  have hstation := Submodule.inner_left_of_mem_orthogonal z.property.1
    (affineResidual_mem_orthogonal fresh a q)
  rw [← sub_sub_sub_cancel_left (exactFrozenMinimizer old frozen a q) (affineMinimizer fresh a q) q,
    inner_sub_left, hstation, sub_zero]
  exact L.residual_pairing a q z

/-- A checked parent Gram solve supplies a squared upper bound without the fresh optimizer. -/
theorem gap_sq_le_of_local_trace_solve (a q : E) {x : ι → ℝ}
    (solves : L.parentGram *ᵥ x = L.forcing a q) :
    ‖affineMinimizer fresh a q - exactFrozenMinimizer old frozen a q‖ ^ 2 ≤ x ⬝ᵥ L.forcing a q := by
  let d : CoupledDirections frozen fresh :=
    ⟨_, fresh_frozen_gap_mem L.old_le_fresh L.frozen_le_fresh a q⟩
  have hpair : inner ℝ (synthesis L.fine x) (split.parent (d : E)) = ‖(d : E)‖ ^ 2 := by
    calc
      _ = L.trace d ⬝ᵥ L.forcing a q := by
        rw [real_inner_comm, L.fine_covers d,
          inner_synthesis L.fine L.fine _ _ L.parentGram (fun _ _ => rfl), solves]
      _ = _ := by rw [← real_inner_self_eq_norm_sq]; exact (L.gap_pairing a q d).symm
  have hlocal : ‖synthesis L.fine x‖ ^ 2 = x ⬝ᵥ L.forcing a q := by
    rw [← real_inner_self_eq_norm_sq,
      inner_synthesis L.fine L.fine _ _ L.parentGram (fun _ _ => rfl), solves]
  have hsub := norm_sub_sq_real (synthesis L.fine x) (split.parent (d : E))
  rw [hpair] at hsub
  change ‖(d : E)‖ ^ 2 ≤ _
  linarith only [hlocal, hsub, split.norm_sq (d : E),
    sq_nonneg ‖synthesis L.fine x - split.parent (d : E)‖, sq_nonneg ‖split.exterior (d : E)‖]

end LocalTraceLifts

/-- A coupled lift realizes each full trace in the fresh space. Its exterior columns are
stationary against the exterior parts of zero-trace coupled directions. -/
structure CoupledTraceLifts (L : LocalTraceLifts split old frozen fresh ι) where
  exteriorLift : ι → O
  lift : (ι → ℝ) →ₗ[ℝ] CoupledDirections frozen fresh
  trace_lift (x : ι → ℝ) : L.trace (lift x) = x
  exterior_lift (x : ι → ℝ) : split.exterior (lift x : E) = synthesis exteriorLift x
  exterior_stationary (i : ι) (z : CoupledDirections frozen fresh) (hz : L.trace z = 0) :
    inner ℝ (split.exterior (z : E)) (exteriorLift i) = 0

namespace CoupledTraceLifts

variable {L : LocalTraceLifts split old frozen fresh ι} (C : CoupledTraceLifts L)

/-- The exterior Gram matrix uses the same full trace coordinates as the parent matrix. -/
def exteriorGram : Matrix ι ι ℝ := fun i j => inner ℝ (C.exteriorLift i) (C.exteriorLift j)

private theorem lift_pairing (y : ι → ℝ) (z : CoupledDirections frozen fresh) :
    inner ℝ (z : E) (C.lift y : E) =
      L.trace z ⬝ᵥ ((L.parentGram + C.exteriorGram) *ᵥ y) := by
  let z₀ := z - C.lift (L.trace z)
  have hz : L.trace z₀ = 0 := by
    rw [show z₀ = z - C.lift (L.trace z) from rfl, map_sub, C.trace_lift, sub_self]
  have hstation : inner ℝ (split.exterior (z₀ : E)) (synthesis C.exteriorLift y) = 0 := by
    simp only [synthesis, inner_sum, real_inner_smul_right]
    exact Finset.sum_eq_zero fun i _ => by rw [C.exterior_stationary i z₀ hz, mul_zero]
  change inner ℝ (split.exterior ((z : E) - (C.lift (L.trace z) : E))) _ = 0 at hstation
  rw [map_sub, inner_sub_left, C.exterior_lift, sub_eq_zero] at hstation
  rw [split.inner_eq, L.fine_covers z, L.fine_covers (C.lift y), C.trace_lift, C.exterior_lift,
    hstation, inner_synthesis L.fine L.fine _ _ L.parentGram (fun _ _ => rfl),
    inner_synthesis C.exteriorLift C.exteriorLift _ _ C.exteriorGram (fun _ _ => rfl),
    ← dotProduct_add, ← Matrix.add_mulVec]

variable [old.HasOrthogonalProjection] [frozen.HasOrthogonalProjection] [fresh.HasOrthogonalProjection]

/-- A checked coupled solve gives the actual fresh-minus-frozen field. -/
theorem gap_eq_of_coupled_trace_solve (a q : E) {y : ι → ℝ}
    (solves : (L.parentGram + C.exteriorGram) *ᵥ y = L.forcing a q) :
    affineMinimizer fresh a q - exactFrozenMinimizer old frozen a q = (C.lift y : E) := by
  let d : CoupledDirections frozen fresh :=
    ⟨_, fresh_frozen_gap_mem L.old_le_fresh L.frozen_le_fresh a q⟩
  let z : CoupledDirections frozen fresh := d - C.lift y
  have hgap := L.gap_pairing a q z
  change inner ℝ (d : E) (z : E) = _ at hgap
  have hlift := C.lift_pairing y z
  rw [solves, real_inner_comm] at hlift
  have hself : inner ℝ (z : E) (z : E) = 0 := by
    change inner ℝ ((d : E) - (C.lift y : E)) (z : E) = 0
    rw [inner_sub_left, hgap, hlift, sub_self]
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp hself)

/-- The same coupled solve gives the total, parent and exterior squared energies. -/
theorem energies_of_coupled_trace_solve (a q : E) {y : ι → ℝ}
    (solves : (L.parentGram + C.exteriorGram) *ᵥ y = L.forcing a q) :
    let d := affineMinimizer fresh a q - exactFrozenMinimizer old frozen a q
    ‖d‖ ^ 2 = y ⬝ᵥ L.forcing a q ∧
      ‖split.parent d‖ ^ 2 = y ⬝ᵥ (L.parentGram *ᵥ y) ∧
      ‖split.exterior d‖ ^ 2 = y ⬝ᵥ (C.exteriorGram *ᵥ y) := by
  dsimp only
  rw [C.gap_eq_of_coupled_trace_solve a q solves]
  have hp : ‖split.parent (C.lift y : E)‖ ^ 2 = y ⬝ᵥ (L.parentGram *ᵥ y) := by
    rw [L.fine_covers, C.trace_lift, ← real_inner_self_eq_norm_sq,
      inner_synthesis L.fine L.fine _ _ L.parentGram (fun _ _ => rfl)]
  have ho : ‖split.exterior (C.lift y : E)‖ ^ 2 = y ⬝ᵥ (C.exteriorGram *ᵥ y) := by
    rw [C.exterior_lift, ← real_inner_self_eq_norm_sq,
      inner_synthesis C.exteriorLift C.exteriorLift _ _ C.exteriorGram (fun _ _ => rfl)]
  refine ⟨?_, hp, ho⟩
  rw [split.norm_sq, hp, ho, ← dotProduct_add, ← Matrix.add_mulVec, solves]

/-- An upper exterior lift comparison on the checked local trace recovers a reverse bound.
A uniform comparison on all traces makes the local and coupled energies equivalent. -/
theorem local_energy_le_of_exterior_bound (a q : E) {x : ι → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (solves : L.parentGram *ᵥ x = L.forcing a q)
    (exteriorBound : ‖split.exterior (C.lift x : E)‖ ^ 2 ≤
      M * ‖split.parent (C.lift x : E)‖ ^ 2) :
    x ⬝ᵥ L.forcing a q ≤ (1 + M) * ‖affineMinimizer fresh a q -
      exactFrozenMinimizer old frozen a q‖ ^ 2 := by
  let d := affineMinimizer fresh a q - exactFrozenMinimizer old frozen a q
  let weight : ℝ := 1 + M
  have positive : 0 < weight := by dsimp [weight]; linarith
  have parentEnergy : ‖split.parent (C.lift x : E)‖ ^ 2 = x ⬝ᵥ L.forcing a q := by
    rw [L.fine_covers, C.trace_lift, ← real_inner_self_eq_norm_sq,
      inner_synthesis L.fine L.fine _ _ L.parentGram (fun _ _ => rfl), solves]
  have liftEnergy : ‖(C.lift x : E)‖ ^ 2 ≤ weight * (x ⬝ᵥ L.forcing a q) := by
    rw [split.norm_sq, parentEnergy]
    rw [parentEnergy] at exteriorBound
    linarith only [exteriorBound, show weight = 1 + M from rfl]
  have pairing : inner ℝ (C.lift x : E) d = x ⬝ᵥ L.forcing a q := by
    change inner ℝ (C.lift x : E) (affineMinimizer fresh a q -
      exactFrozenMinimizer old frozen a q) = _
    rw [real_inner_comm, L.gap_pairing a q, C.trace_lift]
  have remainder := norm_sub_sq_real (C.lift x : E) (weight • d)
  rw [norm_smul, Real.norm_of_nonneg positive.le, mul_pow, real_inner_smul_right, pairing]
    at remainder
  change x ⬝ᵥ L.forcing a q ≤ weight * ‖d‖ ^ 2
  apply (mul_le_mul_iff_of_pos_left positive).mp
  nlinarith only [remainder, liftEnergy, sq_nonneg ‖(C.lift x : E) - weight • d‖]

end CoupledTraceLifts

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair
