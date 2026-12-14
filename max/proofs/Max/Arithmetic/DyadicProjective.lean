import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-!. Projective changes of the polynomial coordinate over dyadic residues. -/

namespace Max.Arithmetic.DyadicProjective

set_option autoImplicit false

abbrev I (n : ℕ) := Fin n × Fin 3

variable {n k : ℕ} {a b c : ℤ} {x t y : I n → ℤ}

def matrix (x y : I n → ℤ) :=
  Matrix.of fun i j : I n => x j ^ i.1.val * y j ^ i.2.val

theorem det_congr {M N : Matrix (I n) (I n) ℤ}
    (h : ∀ i j, M i j ≡ N i j [ZMOD 2 ^ k]) : M.det ≡ N.det [ZMOD 2 ^ k] := by
  rw [← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]
  let φ := Int.castRingHom (ZMod (2 ^ k))
  change φ _ = φ _
  rw [RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  have he := h i j
  rw [← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff] at he
  exact he

-- Homogenizing all polynomial degrees to n-1 gives the same column factor in each row.
private lemma transfer (hc : Odd c) (hb : Even b)
    (he : ∀ j, (c + b * x j) * t j ≡ a * x j [ZMOD 2 ^ k])
    (h : (2 : ℤ)^k ∣ (matrix x y).det) : (2 : ℤ)^k ∣ (matrix t y).det := by
  let v := fun j => c + b * x j
  let w := fun j => v j ^ (n-1)
  have cop : IsCoprime ((2 : ℤ)^k) (∏ j, w j) := by
    refine IsCoprime.prod_right fun j _ => IsCoprime.pow_left (IsCoprime.pow_right ?_)
    obtain ⟨u, hu⟩ : Odd (v j) := hc.add_even (hb.mul_right _)
    exact ⟨-u, 1, by rw [hu]; ring⟩
  apply cop.dvd_of_dvd_mul_left
  rw [← Matrix.det_mul_row]
  let M := Matrix.of fun i j : I n =>
    (a * x j) ^ i.1.val * v j ^ (n-1-i.1.val) * y j ^ i.2.val
  suffices (2 : ℤ)^k ∣ M.det by
    refine (det_congr ?_).dvd_iff.mpr this
    intro i j
    have e : w j * matrix t y i j =
        (v j * t j) ^ i.1.val * v j ^ (n-1-i.1.val) * y j ^ i.2.val := by
      have hi := i.1.isLt
      rw [matrix, Matrix.of_apply, mul_pow]
      unfold w
      rw [show v j ^ (n-1) = v j ^ i.1.val * v j ^ (n-1-i.1.val) by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]]
      ring
    rw [Matrix.of_apply, e]
    exact (((he j).pow i.1.val).mul_right _).mul_right _
  let S := Submodule.span ℤ (Set.range (matrix x y))
  have rows (i : I n) : M i ∈ S := by
    have aux (p q : ℕ) (hpq : p + q < n) :
        (fun j => x j ^ p * v j ^ q * y j ^ i.2.val) ∈ S := by
      induction q generalizing p with
      | zero =>
        simp only [pow_zero, mul_one]
        exact Submodule.subset_span ⟨(⟨p, hpq⟩, i.2), rfl⟩
      | succ q ih =>
        have hh := S.add_mem (S.smul_mem c (ih p (by omega)))
          (S.smul_mem b (ih (p+1) (by omega)))
        convert hh using 1
        funext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_succ, v]
        ring
    have hh := S.smul_mem (a ^ i.1.val) (aux i.1.val (n-1-i.1.val) (by omega))
    convert hh using 1
    funext j
    simp only [M, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, mul_pow]
    ring
  choose f hf using fun i => (Submodule.mem_span_range_iff_exists_fun ℤ).mp (rows i)
  have e : Matrix.of f * matrix x y = M := by
    ext i j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply]
      using congrFun (hf i) j
  rw [← e, Matrix.det_mul]
  exact dvd_mul_of_dvd_right h _

/-- The inverse relation has odd denominator a-bt, so the same argument works both ways. -/
theorem invariant {n k : ℕ} {a b : ℤ} (ha : Odd a) (hb : Even b) {x t y : I n → ℤ}
    (he : ∀ j, (1 + b * x j) * t j ≡ a * x j [ZMOD 2 ^ k]) :
    (2 : ℤ)^k ∣ (matrix x y).det ↔ (2 : ℤ)^k ∣ (matrix t y).det := by
  refine ⟨transfer odd_one hb he, transfer (a := 1) ha hb.neg ?_⟩
  intro j
  have h := (he j).symm.sub (Int.ModEq.refl (b * x j * t j))
  convert h using 1 <;> ring

end Max.Arithmetic.DyadicProjective
