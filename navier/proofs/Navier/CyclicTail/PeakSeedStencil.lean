import Navier.CyclicTail.PeakSeedHalo

/-!
# Exact rational assembly of the signed raw rows

At a neighbor site the change of component label determines the rotation.
Compare the wave coordinates to recover a reflection, leaving every unchanged
zero coordinate in place. The resulting scalar is the sign of the orbit
column at that site, or zero if it misses the orbit.

The two Leray projectors are evaluated in rational coordinates. The final
strong-coordinate denominator belongs to the input wave.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed

open Five SquareSymmetry ContinuousLinearMap
open scoped InnerProductSpace

set_option autoImplicit false

namespace Stencil

private def signs (u v : Key) : Sector :=
  fun i => decide (u.1 i = v.1 (i + (v.2 - u.2)))

/-- Contribution of the column represented by `u` at the site `v`. -/
def lookup (u v : Key) : ℚ :=
  let e := signs u v
  if moved (v.2 - u.2) e u = v then
    (if (∑ i, mask e i * u.1 i) % 2 = 0 then 1 else -1) * (sign (e u.2) : ℚ)
  else 0

private theorem lookup_hit {u v : Key} (r : Fin 3) (e : Sector) (h : moved r e u = v) :
    moved (v.2 - u.2) (signs u v) u = v := by
  subst v
  have hr : (moved r e u).2 - u.2 = r := add_sub_cancel_left _ _
  rw [hr]
  refine Prod.ext (funext fun j => ?_) rfl
  obtain ⟨i, hi⟩ := (Equiv.addRight r).surjective j
  change i + r = j at hi
  subst j
  simp only [signs, moved, mode_coord, add_sub_cancel_left]
  by_cases h : u.1 i = sign (e i) * u.1 i
  · rw [decide_eq_true h]
    exact (one_mul _).trans h
  · cases he : e i <;> simp [sign, he] at h ⊢

/-- The sign returned by the lookup realizes the actual transport,
including on a coordinate plane with a nontrivial stabilizer. -/
theorem transport {u v : Key} (h : signature v = signature u) :
    ∃ r e, moved r e u = v ∧ (lookup u v : ℝ) = twist e u := by
  obtain ⟨r, e, he⟩ := same_signature h.symm
  have hit := lookup_hit r e he
  refine ⟨_, _, hit, ?_⟩
  simp only [lookup, if_pos hit, twist, phase]
  split <;> simp

theorem lookup_cast {ι : Type*} [Fintype ι] (F : Frame ι) (j : ι) (v : Key) :
    (lookup (F.rep j) v : ℝ) = F.atom j v.1 v.2 := by
  classical
  let x : ι → ℝ := fun i => if i = j then 1 else 0
  have ha : F.synth x = F.atom j := by simp [Frame.synth, x]
  rw [← ha]
  dsimp only [lookup]
  split
  · rename_i hit
    have hm := F.synth_moved x j (v.2 - (F.rep j).2) (signs (F.rep j) v)
    rw [hit] at hm
    rw [hm, twist, phase]
    split <;> simp [x]
  · rename_i miss
    rw [Rat.cast_zero]
    symm
    by_cases h : ∃ i r e, moved r e (F.rep i) = v
    · obtain ⟨i, r, e, he⟩ := h
      have ne : i ≠ j := fun eq => miss (lookup_hit r e (eq ▸ he))
      rw [← he, F.synth_moved]
      simp [x, ne]
    · exact F.synth_off x v fun i r e he => h ⟨i, r, e, he⟩

private def leray (k : Wave) (a b : Fin 3) : ℚ :=
  (if a = b then 1 else 0) - (k a : ℚ) * k b / weight k

private def pair (k l : Wave) (a b : Fin 3) : ℚ :=
  let dot := ∑ i, (k i : ℚ) * l i
  leray k a b - (l a : ℚ) * l b / weight l +
    (k a : ℚ) * dot * l b / ((weight k : ℚ) * weight l)

/-- Directed scalar from component `b` at the neighbor to component `u.2`.
The deleted cube contributes zero. -/
def entry (u : Key) (j : Fin 3) (s : Bool) (b : Fin 3) : ℚ :=
  let l := neighbor u.1 j s
  let h := j + 1
  if tail u.1 ∧ tail l then
    3 / (weight l : ℚ) * ((sign s : ℚ) * l h * pair u.1 l u.2 b +
      leray u.1 u.2 h * leray l j b)
  else 0

/-- Six shifts times three input components. Coincident contributions add. -/
def row (u v : Key) : ℚ :=
  ∑ j, ∑ s, ∑ b, lookup v (neighbor u.1 j s, b) * entry u j s b

noncomputable section

private def unit (a : Fin 3) : Vec := EuclideanSpace.single a 1

private theorem leray_cast (k : Wave) (a b : Fin 3) :
    (leray k a b : ℝ) = project k (unit b) a := by
  by_cases h : a = b <;>
    simp [leray, project, unit, EuclideanSpace.inner_single_right, waveVec, h] <;> ring

private theorem pair_cast (k l : Wave) (a b : Fin 3) :
    (pair k l a b : ℝ) = ⟪project k (unit a), project l (unit b)⟫_ℝ := by
  have inner : ⟪waveVec k, waveVec l⟫_ℝ = ∑ i, (k i : ℝ) * l i := by
    simp [waveVec, PiLp.inner_apply, mul_comm]
  rw [project, project, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, inner]
  by_cases h : a = b <;>
    simp [pair, leray, unit, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      waveVec, h, div_eq_mul_inv] <;> ring

private theorem leray_symm (k : Wave) (a b : Fin 3) : leray k a b = leray k b a := by
  simp [leray, eq_comm, mul_comm]

theorem entry_cast (u : Key) (j : Fin 3) (s : Bool) (b : Fin 3) :
    (entry u j s b : ℝ) =
      ⟪block u.1 j s (EuclideanSpace.single b 1), EuclideanSpace.single u.2 1⟫_ℝ := by
  have he : neighbor u.1 j s (j + 1) = u.1 (j + 1) :=
    if_neg ((by decide : ∀ i : Fin 3, i + 1 ≠ i) j)
  rw [block_inner]
  dsimp only [entry, edge]
  split
  · rw [leray_symm u.1, he]
    simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat, Rat.cast_add,
      pair_cast, leray_cast, unit]
    ring
  · exact Rat.cast_zero

private theorem project_expand (l : Wave) (v : Vec) :
    project l v = ∑ b, v b • project l (EuclideanSpace.single b 1) := by
  apply ext_inner_right ℝ
  intro w
  rw [sum_inner, project_inner, PiLp.inner_apply v]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [real_inner_smul_left, project_inner, EuclideanSpace.inner_single_left, mul_comm]

private theorem block_expand (u : Key) (j : Fin 3) (s : Bool) (v : Vec) :
    (block u.1 j s v) u.2 = ∑ b, v b * (entry u j s b : ℝ) := by
  have hc : (block u.1 j s v) u.2 =
      ⟪block u.1 j s v, EuclideanSpace.single u.2 (1 : ℝ)⟫_ℝ := by
    simp [EuclideanSpace.inner_single_right]
  rw [hc, block_inner, project_expand _ v]
  simp only [entry_cast, block_inner, edge]
  split
  · simp only [inner_sum, real_inner_smul_right, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  · simp

/-- No lookup certificate is assumed. Computing the signed row from two keys
gives the raw entry of the actual drift between these orbits. -/
theorem row_cast {ι : Type*} [Fintype ι] (F : Frame ι) (i j : ι) :
    (row (F.rep i) (F.rep j) : ℝ) = F.raw i j := by
  simp only [row, Rat.cast_sum, Rat.cast_mul, lookup_cast, Frame.raw_eq, WithLp.ofLp_sum,
    Finset.sum_apply, block_expand]

/-- The executable rational row formula discharges the table premise for
both actions on any input with the required padding. -/
theorem actions {ι : Type*} [Fintype ι] (F : Frame ι) {R : ℕ} (cover : F.Covers (R + 1))
    (x : ι → ℝ) (pad : ∀ i, outsideCube R (F.rep i).1 → x i = 0) :
    let A : ι → ι → ℝ := fun i j => row (F.rep i) (F.rep j)
    F.synth (Frame.forward A x) = (-weightedGenerator) (F.synth x) ∧
    F.synth (F.backward A x) = adjoint (-weightedGenerator) (F.synth x) :=
  F.actions_of_table cover x pad _ (row_cast F)

private def exampleKeys (i : Bool) : Key :=
  if i then (![-4, -4, -1], 0) else (![-4, -4, 0], 0)

private def exampleFrame : Frame Bool where
  rep := exampleKeys
  outer := by decide
  parity := by unfold compatible; decide
  distinct := by unfold Function.Injective; decide

/-- A real directed edge with masses 24 and 12. The ordinary transpose
misses a factor of two on this adjoint entry. -/
theorem transpose_counterexample :
    ∃ F : Frame Bool, F.gamma true = 24 ∧ F.gamma false = 12 ∧ F.raw true false = 3 / 16 ∧
      F.readout (adjoint drift (F.atom true)) false = 3 / 8 ∧
      F.readout (adjoint drift (F.atom true)) false ≠ F.raw true false := by
  have edge : row (exampleKeys true) (exampleKeys false) = 3 / 16 := by decide +kernel
  have hm : exampleFrame.gamma true = 24 ∧ exampleFrame.gamma false = 12 := by
    norm_num [Frame.gamma, exampleFrame, exampleKeys, mult, Fin.prod_univ_three]
    decide
  have he : exampleFrame.raw true false = 3 / 16 := by
    rw [← row_cast]
    change (row (exampleKeys true) (exampleKeys false) : ℝ) = _
    rw [edge]
    norm_num
  refine ⟨exampleFrame, hm.1, hm.2, he, ?_⟩
  rw [Frame.raw_adjoint, hm.1, hm.2, he]
  norm_num

end
end Stencil
end Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Stencil.lookup_cast' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Stencil.lookup_cast

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Stencil.entry_cast' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Stencil.entry_cast

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Stencil.row_cast' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Stencil.row_cast

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Stencil.actions' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Stencil.actions

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Stencil.transpose_counterexample' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Stencil.transpose_counterexample

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Stencil.transport' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Stencil.transport
