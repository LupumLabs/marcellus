import Mhd.Helicity.Primitive

/-! Periodic gauge independence for the captured Kuhn stencil. -/

namespace Mhd.PeriodicHelicity

open Finset Aeneas.Std Result Mhd.Generated.PeriodicHelicity

set_option autoImplicit false

abbrev Cube := E × E × E

/-- Pair the first edge cochain with the curl of the second. -/
def mixed (p q : Cube) : ℤ :=
  let a := circulation q.2.1 q.2.2
  let b := circulation q.2.2 q.1
  let c := circulation q.1 q.2.1
  contribution p.1 a b c + contribution p.2.1 b c a + contribution p.2.2 c a b

private def cross (a b c d : ℤ) : ℤ := a * (c + 2*d) + b * (2*c + d)

private def lower (x y u v : E) : ℤ :=
  cross x.origin x.b v.origin v.c - cross u.origin u.b y.origin y.c

private def upper (x y u v : E) : ℤ :=
  cross x.c x.bc v.b v.bc - cross u.c u.bc y.b y.bc

def boundaryTerm (x y u v : E) : ℤ := lower x y u v - upper x y u v

set_option maxHeartbeats 1800000 in
/-- The antisymmetric part of the local pairing is a boundary term,
    with opposite signs on opposite faces of the cube. -/
theorem local_stokes (p q : Cube) :
    mixed p q - mixed q p =
      12 * (boundaryTerm p.1 p.2.1 q.1 q.2.1 +
        boundaryTerm p.2.1 p.2.2 q.2.1 q.2.2 +
        boundaryTerm p.2.2 p.1 q.2.2 q.1) := by
  simp only [mixed, contribution, circulation, boundaryTerm, lower, upper, cross]
  ring

variable {n m l : ℕ} [NeZero n] [NeZero m] [NeZero l]

abbrev Potential (n m l : ℕ) := Fin n → Fin m → Fin l → ℤ × ℤ × ℤ

def pairing (a b : Potential n m l) : ℤ :=
  ∑ i, ∑ j, ∑ k, mixed (edges a i j k) (edges b i j k)

private theorem opposite {d : ℕ} [NeZero d] (f : Fin d → ℤ) :
    (∑ i, (f i - f (next i))) = 0 := by
  apply neg_eq_zero.mp
  rw [← sum_neg_distrib]
  simp only [neg_sub, cycle]

theorem reciprocal (a b : Potential n m l) : pairing a b = pairing b a := by
  let p := edges a
  let q := edges b
  have xy (i : Fin n) (j : Fin m) :
      (∑ k, boundaryTerm (p i j k).1 (p i j k).2.1 (q i j k).1 (q i j k).2.1) = 0 :=
    opposite (fun k => lower (p i j k).1 (p i j k).2.1 (q i j k).1 (q i j k).2.1)
  have yz : (∑ i, ∑ j, ∑ k,
      boundaryTerm (p i j k).2.1 (p i j k).2.2 (q i j k).2.1 (q i j k).2.2) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun k _ => ?_
    exact opposite (fun i => lower (p i j k).2.1 (p i j k).2.2 (q i j k).2.1 (q i j k).2.2)
  have zx (i : Fin n) : (∑ j, ∑ k,
      boundaryTerm (p i j k).2.2 (p i j k).1 (q i j k).2.2 (q i j k).1) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun k _ => ?_
    exact opposite (fun j => lower (p i j k).2.2 (p i j k).1 (q i j k).2.2 (q i j k).1)
  apply sub_eq_zero.mp
  unfold pairing
  simp only [← sum_sub_distrib, local_stokes, ← mul_sum, sum_add_distrib]
  dsimp only [p, q] at xy yz zx
  simp only [xy, yz, zx, sum_const_zero, add_zero, mul_zero]

def Represents (a : Potential n m l) (x y z : Field n m l) : Prop :=
  ∀ i j k, let e := edges a i j k
    (circulation e.2.1 e.2.2).lower = x i j k ∧
    (circulation e.2.2 e.1).lower = y i j k ∧
    (circulation e.1 e.2.1).lower = z i j k

private theorem faces_eq (a b : F) (h : a.lower = b.lower) (g : a.upper = b.upper) : a = b := by
  cases a
  cases b
  congr

theorem same_flux {a b : Potential n m l} {x y z : Field n m l}
    (ha : Represents a x y z) (hb : Represents b x y z) (v : Potential n m l) :
    pairing v a = pairing v b := by
  unfold pairing
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  let p := edges a i j k
  let q := edges b i j k
  have fx : circulation p.2.1 p.2.2 = circulation q.2.1 q.2.2 :=
    faces_eq _ _ ((ha i j k).1.trans (hb i j k).1.symm)
      ((ha (next i) j k).1.trans (hb (next i) j k).1.symm)
  have fy : circulation p.2.2 p.1 = circulation q.2.2 q.1 :=
    faces_eq _ _ ((ha i j k).2.1.trans (hb i j k).2.1.symm)
      ((ha i (next j) k).2.1.trans (hb i (next j) k).2.1.symm)
  have fz : circulation p.1 p.2.1 = circulation q.1 q.2.1 :=
    faces_eq _ _ ((ha i j k).2.2.trans (hb i j k).2.2.symm)
      ((ha i j (next k)).2.2.trans (hb i j (next k)).2.2.symm)
  change mixed _ p = mixed _ q
  simp only [mixed, fx, fy, fz]

theorem gauge_invariant {a b : Potential n m l} {x y z : Field n m l}
    (ha : Represents a x y z) (hb : Represents b x y z) : pairing a a = pairing b b :=
  (same_flux ha hb a).trans ((reciprocal a b).trans (same_flux ha hb b))

def helicity108 (a : Potential n m l) : ℤ :=
  ∑ i, ∑ j, ∑ k, let e := edges a i j k
    kuhn108 e.1 e.2.1 e.2.2

theorem normalization (a : Potential n m l) :
    3 * pairing a a = 2 * helicity108 a := by
  simp only [pairing, helicity108, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  let e := edges a i j k
  exact reduction e.1 e.2.1 e.2.2

theorem primitive_represents (x y z : Field n m l) (hd : Solenoidal x y z) :
    Represents (potential (center x) (center y) (center z)) (center x) (center y) (center z) := by
  intro i j k
  obtain ⟨a, b, c, ha, hb, hc, h⟩ := reconstruction x y z hd i j k
  rw [curl_spec] at ha hb hc
  cases ha
  cases hb
  cases hc
  exact h

/-- Any matching periodic potential gives the same normalized total as
    the primitive, even when the potentials differ by a harmonic field. -/
theorem independent_total (x y z : Field n m l) (hd : Solenoidal x y z)
    {a : Potential n m l} (ha : Represents a (center x) (center y) (center z))
    (h : Field n m l)
    (run : ∀ i j k, let e := edges (potential (center x) (center y) (center z)) i j k
      evaluate e.1 e.2.1 e.2.2 = ok (h i j k)) :
    3 * (∑ i, ∑ j, ∑ k, h i j k) = 2 * helicity108 a := by
  let p := potential (center x) (center y) (center z)
  have measured : (∑ i, ∑ j, ∑ k, h i j k) = pairing p p := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    have t := run i j k
    simp only [evaluate, curl_spec, pair_spec, bind_tc_ok] at t
    exact (Result.ok.inj t).symm
  rw [measured, gauge_invariant (primitive_represents x y z hd) ha, normalization]

end Mhd.PeriodicHelicity
