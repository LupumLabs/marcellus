import Navier.CyclicTail.Gram3
import Navier.CyclicTail.SymmetricStencil

/-!
# Exact signed blocks on the three-dimensional lattice

Keep one denominator for all nine entries of a block. Addition retains the
signs of paths with a common endpoint, so the Gram test can be applied after
summing. The integer operations use explicit coordinates for kernel evaluation.
-/

namespace Navier.CyclicTail.Lattice

open scoped InnerProductSpace

set_option autoImplicit false

/-- The matrix `num / den`, with positivity checked separately. -/
structure FractionBlock where
  num : Mat3
  den : ℕ

namespace FractionBlock

def zero : FractionBlock := ⟨0, 1⟩

def add (A B : FractionBlock) : FractionBlock :=
  ⟨Matrix.of fun i j => A.num i j * B.den + B.num i j * A.den, A.den * B.den⟩

def mul (A B : FractionBlock) : FractionBlock :=
  ⟨Matrix.of fun i j =>
    A.num i 0 * B.num 0 j + A.num i 1 * B.num 1 j + A.num i 2 * B.num 2 j, A.den * B.den⟩

theorem zero_pos : 0 < zero.den := Nat.zero_lt_one

theorem add_pos {A B : FractionBlock} (ha : 0 < A.den) (hb : 0 < B.den) :
    0 < (A.add B).den := Nat.mul_pos ha hb

theorem mul_pos {A B : FractionBlock} (ha : 0 < A.den) (hb : 0 < B.den) :
    0 < (A.mul B).den := Nat.mul_pos ha hb

noncomputable def apply (A : FractionBlock) (v : Vec) : Vec :=
  (A.den : ℝ)⁻¹ • matVec A.num v

theorem zero_apply (v : Vec) : zero.apply v = 0 := by
  ext i
  simp [apply, zero, matVec]

theorem add_apply {A B : FractionBlock} (ha : 0 < A.den) (hb : 0 < B.den) (v : Vec) :
    (A.add B).apply v = A.apply v + B.apply v := by
  ext i
  simp [apply, add, matVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  field_simp
  ring

theorem mul_apply (A B : FractionBlock) (v : Vec) :
    (A.mul B).apply v = A.apply (B.apply v) := by
  ext i
  simp [apply, mul, matVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_inv_rev]
  ring

theorem norm_le (A : FractionBlock) (p : ℕ) (h : gramFits A.num A.den p = true) (v : Vec) :
    ‖A.apply v‖ ≤ p / (1000000 : ℝ) * ‖v‖ := by
  have hd : 0 < (A.den : ℝ) := by exact_mod_cast gramFits_pos h
  rw [apply, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hd,
    div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ (by norm_num), mul_comm, ← mul_assoc]
  exact gramFits_sound _ _ _ h v

end FractionBlock

private def active (k : Wave) : Bool :=
  decide (2 < (k 0).natAbs) || decide (2 < (k 1).natAbs) || decide (2 < (k 2).natAbs)

private theorem active_iff (k : Wave) : active k = true ↔ tail k := by
  simp [active, tail, Fin.exists_fin_succ, or_assoc]

private def lengthSq (k : Wave) : ℕ :=
  (k 0).natAbs * (k 0).natAbs + (k 1).natAbs * (k 1).natAbs + (k 2).natAbs * (k 2).natAbs

private theorem lengthSq_eq (k : Wave) : (lengthSq k : ℤ) = weight k := by
  simp [lengthSq, weight, Fin.sum_univ_three, ← sq]

private theorem lengthSq_pos {k : Wave} (hk : tail k) : 0 < lengthSq k := by
  have h := tail_weight hk
  rw [← lengthSq_eq] at h
  omega

private theorem lengthSq_real (k : Wave) : (lengthSq k : ℝ) = weight k := by
  rw [← lengthSq_eq, Int.cast_natCast]

private def projector (k : Wave) : FractionBlock :=
  ⟨Matrix.of fun i j => (if i = j then (lengthSq k : ℤ) else 0) - k i * k j, lengthSq k⟩

private theorem projector_apply {k : Wave} (hk : tail k) (v : Vec) :
    (projector k).apply v = project k v := by
  have ha : 0 < (weight k : ℝ) := by
    rw [← lengthSq_real]
    exact_mod_cast lengthSq_pos hk
  ext i
  simp [projector, FractionBlock.apply, matVec, Matrix.mulVec, dotProduct, lengthSq_real,
    project, PiLp.inner_apply, waveVec, sub_mul, ite_mul, Finset.sum_sub_distrib, Fin.sum_univ_three]
  field_simp

private def center (k l : Wave) (j : Fin 3) (s : Bool) : FractionBlock :=
  let a := lengthSq k
  let b := lengthSq l
  let h := j + 1
  let t := sign s * l h * ((a : ℤ) - b)
  ⟨Matrix.of fun r c =>
    3 * ((if r = c then t else 0) +
      (if c = j then (if r = h then (a : ℤ) else 0) else 0) +
      (if c = h then (if r = j then (b : ℤ) else 0) else 0)), 2 * a * b⟩

private theorem center_apply (k l : Wave) (j : Fin 3) (s : Bool) (v : Vec) :
    (center k l j s).apply v =
      (3 / (2 * (weight k : ℝ) * weight l)) •
        (((sign s : ℝ) * l (j + 1) * ((weight k : ℝ) - weight l)) • v +
          ((weight k : ℝ) * v j) • EuclideanSpace.single (j + 1) 1 +
          ((weight l : ℝ) * v (j + 1)) • EuclideanSpace.single j 1) := by
  ext i
  simp [center, FractionBlock.apply, matVec, Matrix.mulVec, dotProduct, lengthSq_real,
    PiLp.single_apply, mul_assoc, add_mul, ite_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  split_ifs <;> ring

private theorem project_smul (k : Wave) (c : ℝ) (v : Vec) :
    project k (c • v) = c • project k v := by
  rw [project, project, real_inner_smul_right, mul_div_assoc, mul_smul, smul_sub]

/-- Project the signed transport and both rank-one terms at their two endpoints.
For an active edge the unreduced denominator is twice the product of the squares
of the two weights. -/
def edgeFraction (k : Wave) (j : Fin 3) (s : Bool) : FractionBlock :=
  let l := neighbor k j s
  if active k && active l then
    (projector k).mul ((center k l j s).mul (projector l))
  else FractionBlock.zero

theorem edgeFraction_pos (k : Wave) (j : Fin 3) (s : Bool) : 0 < (edgeFraction k j s).den := by
  simp only [edgeFraction, Bool.and_eq_true, active_iff]
  split
  next h =>
    have ha := lengthSq_pos h.1
    have hb := lengthSq_pos h.2
    simp only [FractionBlock.mul, projector, center]
    positivity
  next => exact FractionBlock.zero_pos

theorem edgeFraction_apply (k : Wave) (j : Fin 3) (s : Bool) (v : Vec) :
    (edgeFraction k j s).apply v = symBlock k j s v := by
  simp only [edgeFraction, Bool.and_eq_true, active_iff, symBlock]
  split
  next h =>
    rw [FractionBlock.mul_apply, FractionBlock.mul_apply, projector_apply h.1,
      projector_apply h.2, center_apply, project_smul]
  next => exact FractionBlock.zero_apply _

-- Crossing the boundary in either direction gives the zero block.
example : edgeFraction ![3, 1, 1] 0 true = FractionBlock.zero := by rfl
example : edgeFraction ![2, 1, 1] 0 false = FractionBlock.zero := by rfl

-- The two paths between (3, 1, 1) and (3, 0, 2) partially cancel.
private def corner : FractionBlock :=
  let k : Wave := ![3, 1, 1]
  ((edgeFraction k 1 true).mul (edgeFraction (neighbor k 1 true) 2 false)).add
    ((edgeFraction k 2 false).mul (edgeFraction (neighbor k 2 false) 1 true))

example : gramFits corner.num corner.den 14013 = true := by decide +kernel
example : gramFits corner.num corner.den 14012 = false := by decide +kernel

end Navier.CyclicTail.Lattice

/-- info: 'Navier.CyclicTail.Lattice.FractionBlock.add_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.FractionBlock.add_apply

/-- info: 'Navier.CyclicTail.Lattice.FractionBlock.mul_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.FractionBlock.mul_apply

/-- info: 'Navier.CyclicTail.Lattice.FractionBlock.norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.FractionBlock.norm_le

/-- info: 'Navier.CyclicTail.Lattice.edgeFraction_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.edgeFraction_pos

/-- info: 'Navier.CyclicTail.Lattice.edgeFraction_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.edgeFraction_apply
