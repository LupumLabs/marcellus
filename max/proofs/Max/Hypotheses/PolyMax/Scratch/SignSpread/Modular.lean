import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod

/-! # Modular compression costs determinant size

A square integer matrix that factors through r coordinates modulo m
has determinant divisible by m^(n−r). This works even for a prime power,
where ordinary field rank need not be the right invariant. Over a prime
field the factorization exists at the ordinary matrix rank.

This is a finite matrix estimate motivated by arithmetic tensor geometry.
No assertion that the real Coulomb roots are integral is used or implied.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Modular

open Matrix Module

set_option autoImplicit false
noncomputable section

variable {n r m : ℕ}

/-- Scaling the top rows in one block matrix gives precisely the effect
of scaling the right columns in the second block matrix. -/
theorem schur {R : Type*} [CommRing R] (t : R)
    (X : Matrix (Fin n) (Fin r) R) (Y : Matrix (Fin r) (Fin n) R)
    (Z : Matrix (Fin n) (Fin n) R) :
    t^r * (t • Z + X * Y).det =
      t^n * (fromBlocks (t • (1 : Matrix (Fin r) (Fin r) R)) (-Y) X Z).det := by
  let a : Fin r ⊕ Fin n → R := Sum.elim (fun _ => t) (fun _ => 1)
  let b : Fin r ⊕ Fin n → R := Sum.elim (fun _ => 1) (fun _ => t)
  let U := fromBlocks 1 (-Y) X (t • Z)
  let V := fromBlocks (t • (1 : Matrix (Fin r) (Fin r) R)) (-Y) X Z
  have eq : Matrix.of (fun i j => a i * U i j) = Matrix.of (fun i j => b j * V i j) := by
    ext (i|i) (j|j) <;> simp [a,b,U,V]
  have de := congrArg Matrix.det eq
  rw [det_mul_column,det_mul_row] at de
  simpa [Fintype.prod_sum_type,a,b,U,V] using de

/-- A field matrix admits a factorization through its column rank. -/
theorem factors {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) :
    ∃ (X : Matrix (Fin n) (Fin A.rank) K) (Y : Matrix (Fin A.rank) (Fin n) K), X * Y = A := by
  let S := LinearMap.range A.mulVecLin
  let e : S ≃ₗ[K] Fin A.rank → K := (finBasis K S).equivFun
  let f := S.subtype.comp e.symm.toLinearMap
  let g := e.toLinearMap.comp A.mulVecLin.rangeRestrict
  refine ⟨LinearMap.toMatrix' f,LinearMap.toMatrix' g,?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro z
  change (e.symm (e (A.mulVecLin.rangeRestrict z))).val = _
  rw [e.symm_apply_apply]
  rfl

abbrev Square (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R

def reduce (m : ℕ) (A : Square n ℤ) := A.map (Int.castRingHom (ZMod m))

def Compressed (A : Square n ℤ) (m r : ℕ) : Prop :=
  ∃ (X : Matrix (Fin n) (Fin r) (ZMod m)) (Y : Matrix (Fin r) (Fin n) (ZMod m)),
    X * Y = reduce m A

theorem lift {A : Square n ℤ} (h : Compressed A m r) :
    ∃ (X : Matrix (Fin n) (Fin r) ℤ) (Y : Matrix (Fin r) (Fin n) ℤ) (Z : Square n ℤ),
      A = (m:ℤ) • Z + X * Y := by
  obtain ⟨x,y,eq⟩ := h
  let X : Matrix (Fin n) (Fin r) ℤ := x.map ZMod.cast
  let Y : Matrix (Fin r) (Fin n) ℤ := y.map ZMod.cast
  let φ := Int.castRingHom (ZMod m)
  have left : X.map φ = x := by ext; exact ZMod.intCast_zmod_cast _
  have right : Y.map φ = y := by ext; exact ZMod.intCast_zmod_cast _
  have red : (X * Y).map φ = A.map φ := by rw [Matrix.map_mul,left,right]; exact eq
  have div (i j) : (m:ℤ) ∣ A i j - (X * Y) i j :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrArg (fun C => C i j) red)
  choose z hz using div
  refine ⟨X,Y,Matrix.of z,?_⟩
  ext i j
  exact sub_eq_iff_eq_add.mp (hz i j)

theorem divisibility {A : Square n ℤ} (hm : 0 < m) (h : Compressed A m r) :
    (m:ℤ)^(n-r) ∣ A.det := by
  by_cases low : r ≤ n
  · obtain ⟨X,Y,Z,rfl⟩ := lift h
    apply (mul_dvd_mul_iff_left (show (m:ℤ)^r ≠ 0 by positivity)).mp
    rw [← pow_add,Nat.add_sub_of_le low,schur]
    exact dvd_mul_right _ _
  rw [Nat.sub_eq_zero_of_le (by omega : n ≤ r),pow_zero]
  exact one_dvd _

theorem at_prime (A : Square n ℤ) {p : ℕ} [hp : Fact p.Prime] :
    (p:ℤ)^(n - (reduce p A).rank) ∣ A.det :=
  divisibility hp.out.pos (factors (reduce p A))

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Modular
