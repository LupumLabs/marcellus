import Navier.CyclicTail.Edge

/-! The ambient strong stencil projects at both endpoints of every off-diagonal block. -/

namespace Navier.CyclicTail

open scoped InnerProductSpace

noncomputable def waveVec (k : Wave) : Vec := WithLp.toLp 2 (fun i => (k i : ℝ))

private theorem wave_inner (k : Wave) : ⟪waveVec k, waveVec k⟫_ℝ = (weight k : ℝ) := by
  rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
  simp [waveVec, weight]

private theorem transverse_iff (k : Wave) (u : Vec) :
    transverse k u ↔ ⟪waveVec k, u⟫_ℝ = 0 := by
  simp only [transverse, waveVec, PiLp.inner_apply, Real.inner_apply]

/-- The Leray projector subtracts the longitudinal component. At zero it is the identity. -/
noncomputable def project (k : Wave) (u : Vec) : Vec :=
  u - (⟪waveVec k, u⟫_ℝ / (weight k : ℝ)) • waveVec k

theorem project_transverse (k : Wave) (u : Vec) : transverse k (project k u) := by
  rw [transverse_iff, project, inner_sub_right, real_inner_smul_right, wave_inner]
  by_cases h : (weight k : ℝ) = 0
  · have hw : waveVec k = 0 := inner_self_eq_zero.mp ((wave_inner k).trans h)
    simp [hw]
  · rw [div_mul_cancel₀ _ h, sub_self]

theorem project_of_transverse {k : Wave} {u : Vec} (hu : transverse k u) :
    project k u = u := by
  simp [project, (transverse_iff k u).mp hu]

@[simp] theorem project_zero_mode (u : Vec) : project 0 u = u :=
  project_of_transverse (by simp [transverse])

@[simp] theorem project_idem (k : Wave) (u : Vec) : project k (project k u) = project k u :=
  project_of_transverse (project_transverse k u)

theorem project_inner (k : Wave) (u v : Vec) :
    ⟪project k u, v⟫_ℝ = ⟪u, project k v⟫_ℝ := by
  rw [project, project, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm (waveVec k) u]
  ring

theorem norm_project_le (k : Wave) (u : Vec) : ‖project k u‖ ≤ ‖u‖ := by
  have heq : ‖project k u‖ ^ 2 = ⟪project k u, u⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← project_inner, project_idem]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have h := sq_nonneg ‖project k u - u‖
  rw [norm_sub_sq_real, ← heq] at h
  linarith only [h]

theorem project_longitudinal (k : Wave) (r : ℝ) : project k (r • waveVec k) = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [project_inner, project_idem, real_inner_smul_left,
    (transverse_iff k _).mp (project_transverse k _), mul_zero]

/-- The input weight is the strong-coordinate denominator. -/
noncomputable def block (k : Wave) (j : Fin 3) (s : Bool) (v : Vec) : Vec :=
  let l := neighbor k j s
  let q := project l v
  if tail k ∧ tail l then
    (3 / (weight l : ℝ)) • project k
      (((sign s : ℝ) * (k (j + 1) : ℝ)) • q + q j • EuclideanSpace.single (j + 1) 1)
  else 0

theorem block_inner (k : Wave) (j : Fin 3) (s : Bool) (u v : Vec) :
    ⟪block k j s v, u⟫_ℝ = edge k j s (project k u) (project (neighbor k j s) v) := by
  by_cases h : tail k ∧ tail (neighbor k j s)
  · dsimp only [block, edge]
    rw [if_pos h, if_pos h, real_inner_smul_left, project_inner, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, EuclideanSpace.inner_single_left, map_one,
      real_inner_comm (project k u) (project (neighbor k j s) v)]
    ring
  · simp [block, edge, h]

theorem block_transverse (k : Wave) (j : Fin 3) (s : Bool) (v : Vec) :
    transverse k (block k j s v) := by
  rw [transverse_iff]
  dsimp only [block]
  split
  · rw [real_inner_smul_right, (transverse_iff k _).mp (project_transverse k _), mul_zero]
  · exact inner_zero_right _

theorem block_commute (k : Wave) (j : Fin 3) (s : Bool) (v : Vec) :
    project k (block k j s v) = block k j s (project (neighbor k j s) v) := by
  rw [project_of_transverse (block_transverse k j s v)]
  simp only [block, project_idem]

theorem block_longitudinal (k : Wave) (j : Fin 3) (s : Bool) (r : ℝ) :
    block k j s (r • waveVec (neighbor k j s)) = 0 := by
  have h : project k 0 = 0 := project_of_transverse (by simp [transverse])
  simp [block, project_longitudinal, h]

/-- Only the diagonal identity survives on longitudinal fields. -/
theorem longitudinal_row (r : Wave → ℝ) (k : Wave) :
    r k • waveVec k + ∑ j, ∑ s, block k j s (r (neighbor k j s) • waveVec (neighbor k j s)) =
      r k • waveVec k := by
  simp [block_longitudinal]

end Navier.CyclicTail

/-- info: 'Navier.CyclicTail.project_transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.project_transverse

/-- info: 'Navier.CyclicTail.norm_project_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.norm_project_le

/-- info: 'Navier.CyclicTail.block_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.block_inner

/-- info: 'Navier.CyclicTail.block_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.block_commute

/-- info: 'Navier.CyclicTail.longitudinal_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.longitudinal_row
