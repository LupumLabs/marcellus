import Max.Arithmetic.DyadicRadius
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Sharpness at slope nine. A single moving point collides with a fixed point,
so the linear coefficient measures the loss against the scalar divisor. -/

namespace Max.Arithmetic.DyadicRadius

open Polynomial Finset

set_option autoImplicit false

open Matrix

variable {R : Type*} [CommRing R]
variable {n : ℕ}

private lemma nine_depth : DyadicExchange.depth ((9 : ℤ) - 1) = ((3 : ℕ) : ℕ∞) := by
  rw [DyadicExchange.depth_eq, emultiplicity_eq_coe]
  decide

private lemma leading (v : Fin (n + 1) → R) :
    (vandermonde v).det = (∏ i : Fin n, (v i.succ - v 0)) *
      (vandermonde fun i : Fin n => v i.succ).det := by
  rw [det_vandermonde, Fin.prod_univ_succAbove _ 0, det_vandermonde]
  simp

private noncomputable def path (n b r : ℕ) : Fin (n + 2) → ℤ[X] :=
  Fin.cases (2 ^ b * X) (fun i => (i.val : ℤ[X]) - r)

private lemma linear (n b r s : ℕ) (he : n = r + s) :
    (vandermonde (path n b r)).det.coeff 1 =
      -(2 ^ b * ((-1 : ℤ) ^ r * r.factorial) * s.factorial * n.superFactorial) := by
  rw [leading]
  simp only [path, Fin.cases_succ, Fin.cases_zero, det_vandermonde_sub,
    det_vandermonde_id_eq_superFactorial]
  let f := fun i : ℕ => ((i:ℤ[X]) - (r:ℤ[X]) - 2 ^ b * X)
  let p := ∏ i ∈ range r, f i
  let q := ∏ i ∈ range s, f (r + (i + 1))
  have ep : p.eval 0 = (-1 : ℤ) ^ r * r.factorial := by
    simp only [p, f, eval_prod, eval_sub, eval_natCast, eval_mul, eval_X, mul_zero, sub_zero]
    rw [← prod_range_reflect (fun i => (i:ℤ) - r) r]
    have hi (i : ℕ) (h : i ∈ range r) :
        ((r - 1 - i : ℕ) : ℤ) - r = -1 * ((i + 1 : ℕ) : ℤ) := by
      have := mem_range.mp h
      omega
    rw [prod_congr rfl hi, prod_mul_distrib, prod_const, card_range, ← Nat.cast_prod,
      prod_range_add_one_eq_factorial]
  have eq : q.eval 0 = (s.factorial : ℤ) := by
    simp only [q, f, eval_prod, eval_sub, eval_natCast, eval_mul, eval_X, mul_zero, sub_zero]
    simp only [Nat.cast_add, add_sub_cancel_left]
    norm_cast
    rw [prod_range_add_one_eq_factorial]
  rw [Fin.prod_univ_eq_prod_range f, show n + 1=r+(s + 1) by omega, prod_range_add, prod_range_succ']
  change (p * (q * f r) * (n.superFactorial : ℤ[X])).coeff 1 = _
  have hr : f r = -(2 ^ b * X) := by simp [f]
  rw [hr, show p * (q * -(2 ^ b * X)) * (n.superFactorial : ℤ[X]) =
      X * ((-(2 ^ b) : ℤ[X]) * p * q * (n.superFactorial : ℤ[X])) by ring,
    coeff_X_mul _ 0, coeff_zero_eq_eval_zero]
  simp only [eval_mul, ep, eq, eval_neg, eval_pow, eval_ofNat, eval_natCast]
  ring

private lemma scale (v : Fin n → R) :
    (vandermonde (fun j => (9 : R) + 8 * v j)).det =
      (∏ i : Fin n, (8 : R) ^ i.val) * (vandermonde v).det := by
  simp_rw [add_comm (9 : R)]
  rw [det_vandermonde_add, ← det_mul_row]
  congr 1
  ext i j
  simp [vandermonde_apply, mul_pow]

private def base (n r : ℕ) : Fin (n + 2) → ℤ :=
  Fin.cases 1 (fun i => 9 + 8 * ((i.val:ℤ) - r))

private def changeFirst (n : ℕ) : Fin (n + 2) → ℕ :=
  Fin.cases 1 (fun _ => 0)

private lemma scalar (v : Fin (n + 2) → ℤ) (hg : ∀ j, v j ≡ 1 [ZMOD 8]) :
    (∏ i : Fin (n + 2), (8 : ℤ) ^ i.val) * (Nat.superFactorial (n + 1) : ℤ) ∣
      (vandermonde v).det := by
  have fact (j : Fin (n + 2)) : ∃ r : ℤ, v j = 9 + 8 * r := by
    have he := (show (9 : ℤ) ≡ 1 [ZMOD 8] by decide).trans (hg j).symm
    obtain ⟨r, hr⟩ := Int.modEq_iff_dvd.mp he
    exact ⟨r, by omega⟩
  choose r hr using fact
  rw [funext hr, scale]
  exact mul_dvd_mul dvd_rfl (superFactorial_dvd_vandermonde_det r)

private lemma witness (n b r s : ℕ) (he : n = r + s) :
    (vandermonde (fun j => C (base n r j) *
      (C (9 : ℤ) + 2 ^ (3 + b) * X) ^ changeFirst n j)).det.coeff 1 =
    -((∏ i : Fin (n + 2), (8 : ℤ) ^ i.val) * 2 ^ b * ((-1 : ℤ) ^ r * r.factorial) * s.factorial * n.superFactorial) := by
  have heq (j : Fin (n + 2)) : C (base n r j) * (C (9 : ℤ) + 2 ^ (3 + b) * X) ^ changeFirst n j =
      9 + 8 * path n b r j := by
    cases j using Fin.cases <;> simp [base, path, changeFirst, pow_add]; ring
  rw [funext heq, scale, show (∏ i : Fin (n + 2), (8 : ℤ[X]) ^ i.val) =
      C (∏ i : Fin (n + 2), (8 : ℤ) ^ i.val) by simp, coeff_C_mul, linear n b r s he]
  ring

private lemma sf_ne (n : ℕ) : (n.superFactorial : ℤ) ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.superFactorial_succ, Nat.cast_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) ih

/-- For each b, every order above the cutoff breaks uniformity.
The same moving base is used in every column. -/
theorem sharp (n b : ℕ) (hn : 2 ^ (b + 1) ≤ n + 1) :
    ∃ k : ℕ, (∀ x z : Fin (n + 2) → ℕ,
      (2 : ℤ) ^ k ∣ (vandermonde (fun j => 9 ^ x j * 9 ^ z j)).det) ∧
      ∃ x z : Fin (n + 2) → ℕ, ¬ (2 : ℤ[X]) ^ k ∣ (vandermonde (fun j => C ((9 : ℤ) ^ x j) *
        (C (9 : ℤ) + 2 ^ (3 + b) * X) ^ z j)).det := by
  let r := 2 ^ (b + 1) - 1
  let s := n - r
  have hr : r + 1 = 2 ^ (b + 1) := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  have he : n = r + s := by unfold s; omega
  let D : ℤ := (∏ i : Fin (n + 2), (8 : ℤ) ^ i.val) * 2 ^ b * r.factorial * s.factorial * n.superFactorial
  have nz : D ≠ 0 := by
    have hs := sf_ne n
    have hf (j : ℕ) : (j.factorial : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hp : (∏ i : Fin (n + 2), (8 : ℤ) ^ i.val) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => by positivity
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hp (by positivity)) (hf _)) (hf _)) hs
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp
    (show emultiplicity (2 : ℤ) D ≠ ⊤ from
      finiteMultiplicity_iff_emultiplicity_ne_top.mp (Int.finiteMultiplicity_iff.mpr ⟨by decide, nz⟩))
  have h9 : (9 : ℤ) ≡ 1 [ZMOD 8] := by decide
  refine ⟨t + 1, fun x z => dvd_trans ?_ (scalar _ (fun j => by
    simpa using (h9.pow (x j)).mul (h9.pow (z j)))), ?_⟩
  · have fact : ((r + 1 : ℕ) : ℤ) * (r.factorial : ℤ) * s.factorial ∣
        ((n + 1).factorial : ℤ) := by
      rw [← Nat.cast_mul, ← Nat.factorial_succ, ← Nat.cast_mul, show n + 1=r + 1 + s by omega]
      exact Nat.cast_dvd_cast (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
    obtain ⟨m, hm⟩ := fact
    rw [show ((r + 1 : ℕ) : ℤ) = 2 ^ (b + 1) by rw [hr]; push_cast; rfl, pow_succ] at hm
    rw [Nat.superFactorial_succ, Nat.cast_mul, hm, pow_succ']
    apply dvd_trans (mul_dvd_mul dvd_rfl (emultiplicity_eq_coe.mp ht.symm).1)
    exact ⟨m, by unfold D; ring⟩
  · have approx (j : Fin (n + 2)) : ∃ a : ℕ, base n r j ≡ 9 ^ a [ZMOD 2 ^ (t + 1)] := by
      have hh := DyadicLinearCoset.powers (by decide : 2 ≤ 3) nine_depth odd_one (t + 1) (base n r j)
      simp only [one_mul] at hh
      apply hh.mpr
      apply Int.ModEq.of_dvd (pow_dvd_pow _ (min_le_right _ _))
      cases j using Fin.cases with
      | zero => rfl
      | succ i =>
        simp only [base, Fin.cases_succ, Int.modEq_iff_dvd]
        exact ⟨-1 - ((i.val : ℤ) - r), by ring⟩
    choose x hx using approx
    refine ⟨x, changeFirst n, ?_⟩
    intro hw
    let I := Ideal.span {((2 : ℤ[X]) ^ (t + 1))}
    let φ := Ideal.Quotient.mk I
    have hc (j) : φ (C ((9 : ℤ) ^ x j)) = φ (C (base n r j)) := by
      apply Ideal.Quotient.eq.mpr
      apply Ideal.mem_span_singleton.mpr
      simpa only [map_pow, map_ofNat, map_sub] using
        map_dvd (C : ℤ →+* ℤ[X]) (Int.modEq_iff_dvd.mp (hx j))
    have h : (2 : ℤ[X]) ^ (t + 1) ∣ (vandermonde (fun j => C (base n r j) *
        (C (9 : ℤ) + 2 ^ (3 + b) * X) ^ changeFirst n j)).det := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem] at hw ⊢
      rw [RingHom.map_det] at hw ⊢
      convert hw using 2
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, vandermonde_apply, map_pow, map_mul]
      have eq := hc i
      rw [map_pow, map_pow] at eq
      unfold φ I at eq
      rw [eq]
    rw [← show C ((2 : ℤ) ^ (t + 1)) = (2 : ℤ[X]) ^ (t + 1) by simp, C_dvd_iff_dvd_coeff] at h
    have h₁ := h 1
    rw [witness n b r s he, dvd_neg] at h₁
    have hD : (2 : ℤ) ^ (t + 1) ∣ D := by
      have hc : IsCoprime (2 : ℤ) ((-1 : ℤ) ^ r) := (show IsCoprime (2 : ℤ) (-1) from ⟨0, -1, by decide⟩).pow_right
      apply hc.pow_left.dvd_of_dvd_mul_left
      convert h₁ using 1
      unfold D
      ring
    exact (emultiplicity_eq_coe.mp ht.symm).2 hD

#print axioms sharp

/-- At slope and perturbation base nine the uniform coefficientwise test is
exact precisely up to 2 ^ (b + 1) ordinate powers. This includes repeated points. -/
theorem exact_radius (n b : ℕ) :
    (∀ k : ℕ, (∀ x z : Fin (n + 2) → ℕ,
      (2 : ℤ) ^ k ∣ (vandermonde (fun j => 9 ^ x j * 9 ^ z j)).det) ↔
      ∀ x z : Fin (n + 2) → ℕ, (2 : ℤ[X]) ^ k ∣
        (vandermonde (fun j => C ((9 : ℤ) ^ x j) * (C (9 : ℤ) + 2 ^ (3 + b) * X) ^ z j)).det) ↔
    n + 2 ≤ 2 ^ (b + 1) := by
  constructor
  · intro h
    by_contra! bad
    obtain ⟨k, hk, x, z, hn⟩ := sharp n b (by omega)
    exact hn ((h k).mp hk x z)
  intro he k
  apply forall_congr'
  intro x
  have hs := disc_iff (k := k) (by decide : 2 ≤ 3) nine_depth
    (fun i j : Fin (n + 2) => ((9 : ℤ) ^ x j) ^ i.val) (fun i => i.val)
    (fun i => i.isLt.trans_le he)
  have eq {S : Type} [CommRing S] (u v : Fin (n + 2) → S) :
      (vandermonde (fun j => u j * v j)).det =
        (sample (fun i j => u j ^ i.val) (fun i => i.val) v).det := by
    rw [← det_transpose]
    congr 1
    ext i j
    simp [vandermonde_apply, sample, mul_pow]
  simp only [eq (fun j => (9 : ℤ) ^ x j), eq (fun j => C ((9 : ℤ) ^ x j))]
  simpa only [map_pow] using hs

#print axioms exact_radius

end Max.Arithmetic.DyadicRadius
