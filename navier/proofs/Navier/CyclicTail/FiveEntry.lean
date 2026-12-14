import Navier.CyclicTail.FiveEntryCore

/-! Exact integer evaluation and entrywise rounding of the cube-five form. -/

namespace Navier.CyclicTail.Lattice.Five

open scoped InnerProductSpace

set_option autoImplicit false

namespace Entry

/-- Stop at the second changed coordinate. Only distances zero and one matter. -/
def proximity (k l : Wave) : ℕ :=
  if k 0 == l 0 then
    if k 1 == l 1 then (k 2 - l 2).natAbs
    else if k 2 == l 2 then (k 1 - l 1).natAbs else 2
  else if k 1 == l 1 && k 2 == l 2 then (k 0 - l 0).natAbs else 2

theorem proximity_spec (k l : Wave) :
    proximity k l = distance k l ∨ (1 < proximity k l ∧ 1 < distance k l) := by
  simp only [proximity, distance, Bool.and_eq_true, beq_iff_eq]
  split_ifs <;> omega

def orbitSize (k : Wave) : ℕ :=
  (if k 0 = 0 then 1 else 2) * (if k 1 = 0 then 1 else 2) * (if k 2 = 0 then 1 else 2)

private theorem orbitSize_eq (k : Wave) : orbitSize k = mult k := by
  rw [mult, Fin.prod_univ_three]
  rfl

private theorem coord (k : Wave) (j : Fin 3) (s : Bool) (a b : Fin 3) :
    symBlock k j s (EuclideanSpace.single b 1) a =
      ((edgeFraction k j s).num a b : ℝ) / (edgeFraction k j s).den := by
  rw [← edgeFraction_apply, FractionBlock.apply, PiLp.smul_apply, smul_eq_mul]
  simp [matVec, Matrix.mulVec, dotProduct, mul_ite, div_eq_inv_mul]

structure Fraction where
  num : ℤ
  den : ℕ

def Fraction.add (x y : Fraction) : Fraction :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den⟩

def Fraction.rep (x : Fraction) (r : ℝ) : Prop :=
  0 < x.den ∧ r = (x.num : ℝ) / x.den

private theorem Fraction.rep.add {x y : Fraction} {r s : ℝ} (hx : x.rep r) (hy : y.rep s) :
    (x.add y).rep (r + s) := by
  refine ⟨Nat.mul_pos hx.1 hy.1, ?_⟩
  rw [hx.2, hy.2, Fraction.add]
  push_cast
  have dx := hx.1
  have dy := hy.1
  field_simp

def crossing (k : Wave) (a b j : Fin 3) : Fraction :=
  if k j = 5 then
    let f := edgeFraction (neighbor k j false) j true
    ⟨f.num 0 a * f.num 0 b + f.num 1 a * f.num 1 b + f.num 2 a * f.num 2 b, f.den * f.den⟩
  else ⟨0, 1⟩

private theorem crossing_rep (k : Wave) (a b j : Fin 3) :
    (crossing k a b j).rep (face k a b j) := by
  unfold crossing face
  split
  · have h := edgeFraction_pos (neighbor k j false) j true
    refine ⟨Nat.mul_pos h h, ?_⟩
    simp [PiLp.inner_apply, Fin.sum_univ_three, coord]
    ring
  · simp [Fraction.rep]

/-- The gap is 183547/1000000. Combine all crossings before rounding. -/
def diagonal (k : Wave) (a b : Fin 3) : Fraction :=
  let c := ((crossing k a b 0).add (crossing k a b 1)).add (crossing k a b 2)
  ⟨orbitSize k * ((if a = b then 311547 else 0) * 183547 * (c.den : ℤ) - 1000000000000 * c.num),
    1000000 * 183547 * c.den⟩

theorem diagonal_rep {k : Wave} (hk : inCore k) (a b : Fin 3) :
    (diagonal k a b).rep (coeff (k, a) (k, b)) := by
  have hc := ((crossing_rep k a b 0).add (crossing_rep k a b 1)).add (crossing_rep k a b 2)
  let c := ((crossing k a b 0).add (crossing k a b 1)).add (crossing k a b 2)
  have hd : 0 < c.den := hc.1
  refine ⟨Nat.mul_pos (by decide : 0 < 1000000 * 183547) hd, ?_⟩
  rw [onsite hk, hc.2, diagonal, orbitSize_eq, q, t]
  rw [show ((crossing k a b 0).add (crossing k a b 1)).add (crossing k a b 2) = c from rfl]
  split <;> norm_num <;> field_simp <;> ring

def edge (u v : Key) : Fraction :=
  let j := axis u.1 v.1
  let f := edgeFraction u.1 j (side u.1 v.1 j)
  ⟨-(max (orbitSize u.1) (orbitSize v.1) : ℕ) * f.num u.2 v.2, f.den⟩

theorem edge_rep {u v : Key} (hu : inCore u.1) (hv : inCore v.1) (h : distance u.1 v.1 = 1) :
    (edge u v).rep (coeff u v) := by
  refine ⟨edgeFraction_pos _ _ _, ?_⟩
  rw [adjacent hu hv h, edge, EuclideanSpace.inner_single_right, coord]
  simp [orbitSize_eq, ← mul_div_assoc]

end Entry

/-- Scale by 2^48 and round to nearest. Distant sites require no block arithmetic. -/
def rounded (u v : Key) : ℤ :=
  match Entry.proximity u.1 v.1 with
  | 0 =>
    let x := Entry.diagonal u.1 u.2 v.2
    Entry.nearest x.num x.den
  | 1 =>
    let x := Entry.edge u v
    Entry.nearest x.num x.den
  | _ + 2 => 0

theorem rounded_zero {u v : Key} (h : 1 < distance u.1 v.1) : rounded u v = 0 := by
  have := Entry.proximity_spec u.1 v.1
  unfold rounded
  split <;> first | rfl | omega

theorem rounding {u v : Key} (hu : inCore u.1) (hv : inCore v.1) :
    |2 ^ 80 * coeff u v - 2 ^ 32 * (rounded u v : ℝ)| ≤ 2 ^ 31 := by
  have := Entry.proximity_spec u.1 v.1
  unfold rounded
  split
  next =>
    have h : distance u.1 v.1 = 0 := by omega
    have eq : coeff u v = coeff (u.1, u.2) (u.1, v.2) :=
      congrArg (fun k => coeff u (k, v.2)) (Entry.distance_zero h).symm
    have hx := Entry.diagonal_rep hu u.2 v.2
    rw [eq, hx.2]
    exact Entry.nearest_bound _ hx.1
  next =>
    have hx := Entry.edge_rep hu hv (by omega)
    rw [hx.2]
    exact Entry.nearest_bound _ hx.1
  next =>
    rw [Entry.far hu hv (by omega)]
    norm_num

-- A signed edge changing orbit size, and a corner with three crossings.
example : rounded (![4, 1, 0], 2) (![4, 1, 1], 0) = -12264704867567 := by decide +kernel
example : rounded (![5, 5, 5], 0) (![5, 5, 5], 2) = 2364068096708 := by decide +kernel

end Navier.CyclicTail.Lattice.Five

/-- info: 'Navier.CyclicTail.Lattice.Five.rounding' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Five.rounding

/-- info: 'Navier.CyclicTail.Lattice.Five.rounded_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Five.rounded_zero
