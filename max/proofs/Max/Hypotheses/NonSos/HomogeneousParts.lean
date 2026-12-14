import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Max.Hypotheses.NonSos.NewtonPolytopeHalving

/-!
# Homogeneous-Part Extraction & Polynomial Jet Helpers for Multivariate SOS Obstructions

Provides reusable total-degree support bounds, top-degree homogeneous-part
extraction (`homogPart`), top-degree SOS splitting (`homogPart_mvSos_top`),
scaling identities (`eval_homog_scale`), and low-order jet SOS coefficient
extractors over `MvPolynomial (Fin n) ℝ`.
-/

namespace Max.Hypotheses.NonSos.HomogeneousParts

open scoped BigOperators
open Max.Hypotheses.NonSos.NewtonPolytopeHalving

set_option autoImplicit false

/-- Total degree `∑ i, α i` of an exponent vector `α : Fin n →₀ ℕ`. -/
def totalDeg {n : ℕ} (α : Fin n →₀ ℕ) : ℕ :=
  ∑ i : Fin n, α i

lemma totalDeg_add {n : ℕ} (α β : Fin n →₀ ℕ) :
    totalDeg (α + β) = totalDeg α + totalDeg β := by
  unfold totalDeg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finsupp.add_apply α β i

/-- Extract the degree-`d` homogeneous part of a multivariate polynomial. -/
noncomputable def homogPart {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ α ∈ p.support.filter (fun α => totalDeg α = d),
    MvPolynomial.monomial α (MvPolynomial.coeff α p)

lemma coeff_homogPart {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (α : Fin n →₀ ℕ) :
    MvPolynomial.coeff α (homogPart d p) =
      if totalDeg α = d then MvPolynomial.coeff α p else 0 := by
  unfold homogPart
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hd : totalDeg α = d
  · rw [if_pos hd]
    by_cases hmem : α ∈ p.support
    · have hmem' : α ∈ p.support.filter (fun β => totalDeg β = d) :=
        Finset.mem_filter.mpr ⟨hmem, hd⟩
      rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hne
        exact if_neg hne
      · intro hnot
        exact False.elim (hnot hmem')
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun β hβ => ?_
      have hne : β ≠ α := fun heq => hmem (heq ▸ (Finset.mem_filter.mp hβ).1)
      exact if_neg hne
  · rw [if_neg hd]
    refine Finset.sum_eq_zero fun β hβ => ?_
    have hne : β ≠ α := fun heq => hd (heq ▸ (Finset.mem_filter.mp hβ).2)
    exact if_neg hne

lemma homogPart_support_deg {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ)
    {α : Fin n →₀ ℕ} (hα : α ∈ (homogPart d p).support) :
    totalDeg α = d := by
  by_contra hne
  have hc := coeff_homogPart d p α
  rw [if_neg hne] at hc
  exact MvPolynomial.mem_support_iff.mp hα hc

lemma homogPart_mul_top {n : ℕ} {d1 d2 : ℕ}
    {p q : MvPolynomial (Fin n) ℝ}
    (hp : ∀ α ∈ p.support, totalDeg α ≤ d1)
    (hq : ∀ β ∈ q.support, totalDeg β ≤ d2) :
    homogPart (d1 + d2) (p * q) = homogPart d1 p * homogPart d2 q := by
  apply MvPolynomial.ext
  intro γ
  rw [coeff_homogPart]
  by_cases hγ : totalDeg γ = d1 + d2
  · rw [if_pos hγ, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hsum : ab.1 + ab.2 = γ := Finset.mem_antidiagonal.mp hab
    have hdeg_sum : totalDeg ab.1 + totalDeg ab.2 = d1 + d2 := by
      rw [← totalDeg_add, hsum, hγ]
    by_cases h1 : ab.1 ∈ p.support
    · by_cases h2 : ab.2 ∈ q.support
      · have hd1 : totalDeg ab.1 ≤ d1 := hp ab.1 h1
        have hd2 : totalDeg ab.2 ≤ d2 := hq ab.2 h2
        have he1 : totalDeg ab.1 = d1 := by omega
        have he2 : totalDeg ab.2 = d2 := by omega
        rw [coeff_homogPart, coeff_homogPart, if_pos he1, if_pos he2]
      · have h0 := MvPolynomial.notMem_support_iff.mp h2
        rw [coeff_homogPart, coeff_homogPart, h0, mul_zero]
        split_ifs <;> simp
    · have h0 := MvPolynomial.notMem_support_iff.mp h1
      rw [coeff_homogPart, coeff_homogPart, h0, zero_mul]
      split_ifs <;> simp
  · rw [if_neg hγ, MvPolynomial.coeff_mul]
    symm
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hsum : ab.1 + ab.2 = γ := Finset.mem_antidiagonal.mp hab
    rw [coeff_homogPart, coeff_homogPart]
    split_ifs with h1 h2
    · exfalso
      apply hγ
      rw [← hsum, totalDeg_add, h1, h2]
    · simp
    · simp
    · simp

lemma homogPart_add {n : ℕ} (d : ℕ) (p q : MvPolynomial (Fin n) ℝ) :
    homogPart d (p + q) = homogPart d p + homogPart d q := by
  apply MvPolynomial.ext
  intro α
  rw [MvPolynomial.coeff_add, coeff_homogPart, coeff_homogPart, coeff_homogPart,
    MvPolynomial.coeff_add]
  split_ifs <;> ring

lemma homogPart_eq_zero_of_lt {n : ℕ} {d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : ∀ α ∈ p.support, totalDeg α < d) :
    homogPart d p = 0 := by
  apply MvPolynomial.ext
  intro α
  rw [coeff_homogPart, MvPolynomial.coeff_zero]
  split_ifs with h
  · by_contra hne
    have hlt := hp α (MvPolynomial.mem_support_iff.mpr hne)
    omega
  · rfl

lemma homogPart_mvSos_top {n : ℕ} (d : ℕ) (ps : List (MvPolynomial (Fin n) ℝ))
    (hbound : ∀ p ∈ ps, ∀ α ∈ p.support, totalDeg α ≤ d) :
    homogPart (2 * d) (mvSos ps) = mvSos (ps.map (homogPart d)) := by
  induction ps with
  | nil =>
      apply MvPolynomial.ext
      intro α
      simp [mvSos, coeff_homogPart]
  | cons p ps ih =>
      have hcons1 : mvSos (p :: ps) = p ^ 2 + mvSos ps := by simp [mvSos]
      have hcons2 : mvSos ((p :: ps).map (homogPart d)) =
          homogPart d p ^ 2 + mvSos (ps.map (homogPart d)) := by simp [mvSos]
      rw [hcons1, hcons2, homogPart_add, ih (fun q hq => hbound q (by simp [hq]))]
      congr 1
      rw [sq, sq, show 2 * d = d + d by omega]
      exact homogPart_mul_top (hbound p (by simp)) (hbound p (by simp))

lemma support_mul_totalDeg_le {n : ℕ} {d1 d2 : ℕ}
    {p q : MvPolynomial (Fin n) ℝ}
    (hp : ∀ α ∈ p.support, totalDeg α ≤ d1)
    (hq : ∀ β ∈ q.support, totalDeg β ≤ d2) :
    ∀ γ ∈ (p * q).support, totalDeg γ ≤ d1 + d2 := by
  intro γ hγ
  by_contra hgt
  have hc : MvPolynomial.coeff γ (p * q) = 0 := by
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hsum : ab.1 + ab.2 = γ := Finset.mem_antidiagonal.mp hab
    by_cases h1 : ab.1 ∈ p.support
    · by_cases h2 : ab.2 ∈ q.support
      · have := hp ab.1 h1
        have := hq ab.2 h2
        have : totalDeg γ = totalDeg ab.1 + totalDeg ab.2 := by rw [← hsum, totalDeg_add]
        omega
      · rw [MvPolynomial.notMem_support_iff.mp h2, mul_zero]
    · rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul]
  exact MvPolynomial.mem_support_iff.mp hγ hc

lemma support_add_totalDeg_le {n : ℕ} {d : ℕ}
    {p q : MvPolynomial (Fin n) ℝ}
    (hp : ∀ α ∈ p.support, totalDeg α ≤ d)
    (hq : ∀ β ∈ q.support, totalDeg β ≤ d) :
    ∀ γ ∈ (p + q).support, totalDeg γ ≤ d := by
  intro γ hγ
  have hmem := MvPolynomial.support_add hγ
  rcases Finset.mem_union.mp hmem with h1 | h2
  · exact hp γ h1
  · exact hq γ h2

lemma support_sub_totalDeg_le {n : ℕ} {d : ℕ}
    {p q : MvPolynomial (Fin n) ℝ}
    (hp : ∀ α ∈ p.support, totalDeg α ≤ d)
    (hq : ∀ β ∈ q.support, totalDeg β ≤ d) :
    ∀ γ ∈ (p - q).support, totalDeg γ ≤ d := by
  rw [sub_eq_add_neg]
  refine support_add_totalDeg_le hp fun β hβ => hq β ?_
  rwa [MvPolynomial.support_neg] at hβ

lemma support_X_totalDeg_le {n : ℕ} (i : Fin n) :
    ∀ α ∈ (MvPolynomial.X i : MvPolynomial (Fin n) ℝ).support, totalDeg α = 1 := by
  intro α hα
  rw [MvPolynomial.support_X] at hα
  rw [Finset.mem_singleton.mp hα]
  unfold totalDeg
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hne; simp [Finsupp.single_eq_of_ne hne]
  · intro h; exact False.elim (h (Finset.mem_univ i))

lemma support_C_totalDeg_eq_zero {n : ℕ} (c : ℝ) :
    ∀ α ∈ (MvPolynomial.C c : MvPolynomial (Fin n) ℝ).support, totalDeg α = 0 := by
  intro α hα
  have hα0 : α = 0 := by
    by_contra hne
    have hc : MvPolynomial.coeff α (MvPolynomial.C c : MvPolynomial (Fin n) ℝ) = 0 := by
      rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne)]
    exact MvPolynomial.mem_support_iff.mp hα hc
  subst hα0
  simp [totalDeg]

lemma support_pow_totalDeg_le {n : ℕ} {d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : ∀ α ∈ p.support, totalDeg α ≤ d) (m : ℕ) :
    ∀ γ ∈ (p ^ m).support, totalDeg γ ≤ m * d := by
  induction m with
  | zero =>
      intro γ hγ
      rw [pow_zero] at hγ
      have h0 : totalDeg γ = 0 := support_C_totalDeg_eq_zero 1 γ (by simpa using hγ)
      omega
  | succ m ih =>
      rw [pow_succ, Nat.succ_mul]
      exact support_mul_totalDeg_le ih hp

lemma poly_mvSos_coeff_zero {n : ℕ} (qs : List (Polynomial (MvPolynomial (Fin n) ℝ))) :
    ((qs.map (fun q => q ^ 2)).sum).coeff 0 = mvSos (qs.map (fun q => q.coeff 0)) := by
  induction qs with
  | nil => simp [mvSos]
  | cons q qs ih =>
      have hcons : mvSos (q.coeff 0 :: qs.map (fun r => r.coeff 0)) =
          (q.coeff 0) ^ 2 + mvSos (qs.map (fun r => r.coeff 0)) := by simp [mvSos]
      simp only [List.map_cons, List.sum_cons, Polynomial.coeff_add, ih, hcons]
      rw [sq, sq, Polynomial.mul_coeff_zero]

lemma poly_mvSos_coeff_two_of_c0_zero {n : ℕ}
    (qs : List (Polynomial (MvPolynomial (Fin n) ℝ)))
    (hc0 : ∀ q ∈ qs, q.coeff 0 = 0) :
    ((qs.map (fun q => q ^ 2)).sum).coeff 2 = mvSos (qs.map (fun q => q.coeff 1)) := by
  induction qs with
  | nil => simp [mvSos]
  | cons q qs ih =>
      have hcons : mvSos (q.coeff 1 :: qs.map (fun r => r.coeff 1)) =
          (q.coeff 1) ^ 2 + mvSos (qs.map (fun r => r.coeff 1)) := by simp [mvSos]
      simp only [List.map_cons, List.sum_cons, Polynomial.coeff_add, hcons]
      have hq2 : (q ^ 2).coeff 2 = (q.coeff 1) ^ 2 := by
        rw [sq, sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
          Finset.Nat.sum_antidiagonal_succ]
        simp [hc0 q (by simp)]
      rw [hq2, ih (fun r hr => hc0 r (by simp [hr]))]

lemma poly_mvSos_coeff_four_of_c01_zero {n : ℕ}
    (qs : List (Polynomial (MvPolynomial (Fin n) ℝ)))
    (hc0 : ∀ q ∈ qs, q.coeff 0 = 0) (hc1 : ∀ q ∈ qs, q.coeff 1 = 0) :
    ((qs.map (fun q => q ^ 2)).sum).coeff 4 = mvSos (qs.map (fun q => q.coeff 2)) := by
  induction qs with
  | nil => simp [mvSos]
  | cons q qs ih =>
      have hcons : mvSos (q.coeff 2 :: qs.map (fun r => r.coeff 2)) =
          (q.coeff 2) ^ 2 + mvSos (qs.map (fun r => r.coeff 2)) := by simp [mvSos]
      simp only [List.map_cons, List.sum_cons, Polynomial.coeff_add, hcons]
      have hq4 : (q ^ 2).coeff 4 = (q.coeff 2) ^ 2 := by
        rw [sq, sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
          Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
          Finset.Nat.sum_antidiagonal_succ]
        simp [hc0 q (by simp), hc1 q (by simp)]
      rw [hq4, ih (fun r hr => hc0 r (by simp [hr])) (fun r hr => hc1 r (by simp [hr]))]

lemma eval_homog_scale {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (hp : ∀ α ∈ p.support, totalDeg α = d) (t : ℝ) (v : Fin n → ℝ) :
    MvPolynomial.eval (fun k => t * v k) p = t ^ d * MvPolynomial.eval v p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hprod : ∏ k : Fin n, (t * v k) ^ α k =
      t ^ (totalDeg α) * ∏ k : Fin n, v k ^ α k := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hprod, hp α hα]
  ring

end Max.Hypotheses.NonSos.HomogeneousParts
