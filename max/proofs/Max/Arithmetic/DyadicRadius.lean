import Max.Arithmetic.DyadicFixedDivisor
import Max.Arithmetic.DyadicLinearCoset
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.BigOperators

/-! Lift one column at a time. Only the largest ordinate exponent controls the radius. -/

namespace Max.Arithmetic.DyadicRadius

open Polynomial Finset

set_option autoImplicit false

variable {R : Type*} [CommRing R] {b k : ℕ}

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def sample (w : ι → ι → R) (e : ι → ℕ) (a : ι → R) : Matrix ι ι R :=
  Matrix.of fun i j => w i j * a j ^ e i

private lemma one_column [IsDomain R] (w : ι → ι → R) (e : ι → ℕ)
    (he : ∀ i, e i < 2 ^ (b + 1)) (a : ι → R) (j : ι) (c s x : R)
    (h : ∀ m : ℕ, (2 : R) ^ k ∣ (sample w e (Function.update a j (c + s * m))).det) :
    (2 : R) ^ k ∣ (sample w e (Function.update a j (c + s * (2 ^ b * x)))).det := by
  let v := Function.update (fun i => C (a i)) j (C c + C s * X)
  let P := (sample (fun i t => C (w i t)) e v).det
  have ev (t : R) : P.eval t = (sample w e (Function.update a j (c + s * t))).det := by
    change (evalRingHom t) _ = _
    rw [RingHom.map_det]
    congr 1
    ext i l
    by_cases hl : l = j <;> simp [sample, v, hl]
  have hd : P.natDegree < 2 ^ (b + 1) := by
    rw [Nat.lt_iff_le_pred (by positivity)]
    unfold P
    rw [det_apply']
    apply natDegree_sum_le_of_forall_le
    intro σ _
    apply natDegree_mul_le.trans
    rw [natDegree_intCast, zero_add]
    apply (natDegree_prod_le _ _).trans
    rw [sum_eq_single j]
    · simp only [sample, of_apply, v, Function.update_self]
      apply (natDegree_C_mul_le _ _).trans
      apply natDegree_pow_le.trans
      have hlin : (C c + C s * X).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
      have hi := he (σ j)
      exact (Nat.mul_le_mul_left _ hlin).trans (by omega)
    · intro i _ hi
      simp only [sample, of_apply, v, Function.update_of_ne hi, ← C_pow, ← C_mul, natDegree_C]
    · simp
  rw [← ev]
  exact lift P hd (fun m => by rw [ev]; exact h m) x

/-- Each column may move by an independent polynomial. The radius depends
only on the largest exponent in one column. -/
theorem grid [IsDomain R] (w : ι → ι → R) (e : ι → ℕ)
    (he : ∀ i, e i < 2 ^ (b + 1)) (c : ι → R) (s : R)
    (h : ∀ u : ι → ℕ, (2 : R) ^ k ∣ (sample w e (fun j => c j + s * u j)).det)
    (x : ι → R) :
    (2 : R) ^ k ∣ (sample w e (fun j => c j + s * (2 ^ b * x j))).det := by
  suffices ∀ S : Finset ι, ∀ u : ι → ℕ, (2 : R) ^ k ∣ (sample w e (fun j =>
      c j + s * (if j ∈ S then 2 ^ b * x j else (u j : R)))).det by
    simpa using this univ (fun _ => 0)
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using h
  | @insert j S hj ih =>
    intro u
    let a := fun l => c l + s * (if l ∈ S then 2 ^ b * x l else (u l : R))
    have hs (m : ℕ) : (2 : R) ^ k ∣ (sample w e (Function.update a j (c j + s * m))).det := by
      convert ih (Function.update u j m) using 3
      funext i
      by_cases hi : i = j <;> simp [a, hi, hj]
    convert one_column w e he a j (c j) s (x j) hs using 3
    funext i
    by_cases hi : i = j <;> simp [a, hi]

open DyadicExchange

variable {U : ℤ} {V : ℕ}

private lemma grid_values (hv : 2 ≤ V) (hu : depth (U - 1) = V)
    (w : ι → ι → ℤ) (e : ι → ℕ)
    (h : ∀ z : ι → ℕ, (2 : ℤ) ^ k ∣ (sample w e (fun j => U ^ z j)).det)
    (z u : ι → ℕ) :
    (2 : ℤ) ^ k ∣ (sample w e (fun j => U ^ z j + 2 ^ V * u j)).det := by
  have hu' : U ≡ 1 [ZMOD 2 ^ V] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd, pow_dvd_iff_le_emultiplicity, ← depth_eq, hu]
  have rep (j : ι) : ∃ t : ℕ, U ^ z j + 2 ^ V * u j ≡ U ^ t [ZMOD 2 ^ k] := by
    simpa only [one_mul] using (DyadicLinearCoset.powers hv hu odd_one k
      (U ^ z j + 2 ^ V * u j)).mpr (by
        apply Int.ModEq.of_dvd (pow_dvd_pow _ (min_le_right k V))
        have ha : U ^ z j + 2 ^ V * u j ≡ U ^ z j [ZMOD 2 ^ V] := by
          rw [Int.modEq_iff_dvd]
          exact ⟨-(u j : ℤ), by ring⟩
        simpa using ha.trans (hu'.pow (z j)))
  choose t ht using rep
  apply Int.ModEq.dvd_iff _ |>.mpr (h t)
  rw [← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]
  let φ := Int.castRingHom (ZMod (2 ^ k))
  change φ _ = φ _
  rw [RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  have he := ((ht j).pow (e i)).mul_left (w i j)
  rw [← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff] at he
  exact he

/-- A fixed - perturbation divisor is exactly a coefficientwise divisor after
moving the common base on a disc. No dependence on the matrix size. -/
theorem disc_iff (hv : 2 ≤ V) (hu : depth (U - 1) = V) (w : ι → ι → ℤ)
    (e : ι → ℕ) (he : ∀ i, e i < 2 ^ (b + 1)) :
    (∀ z : ι → ℕ, (2 : ℤ) ^ k ∣ (sample w e (fun j => U ^ z j)).det) ↔
    ∀ z : ι → ℕ, (2 : ℤ[X]) ^ k ∣ (sample (fun i j => C (w i j)) e
      (fun j => (C U + 2 ^ (V + b) * X) ^ z j)).det := by
  constructor
  · intro h z
    have step (j : ι) : ∃ y : ℤ[X], (C U + 2 ^ (V + b) * X) ^ z j =
        C (U ^ z j) + 2 ^ V * (2 ^ b * y) := by
      obtain ⟨y, hy⟩ := sub_dvd_pow_sub_pow (C U + 2 ^ (V + b) * X) (C U) (z j)
      rw [add_sub_cancel_left, pow_add] at hy
      exact ⟨X * y, by rw [C_pow, pow_add]; linear_combination hy⟩
    choose x hx using step
    simp_rw [hx]
    apply grid _ _ he _ _ _ x
    intro u
    have hd := map_dvd (C : ℤ →+* ℤ[X]) (grid_values hv hu w e h z u)
    rw [RingHom.map_det] at hd
    convert hd using 1
    · simp
    · congr 1
      ext i j
      simp [sample]
  · intro h z
    have hd := map_dvd (evalRingHom (0 : ℤ)) (h z)
    rw [RingHom.map_det] at hd
    convert hd using 1 <;> try rfl
    · simp
    · congr 1
      ext i j
      simp [sample]

#print axioms disc_iff

end Max.Arithmetic.DyadicRadius
