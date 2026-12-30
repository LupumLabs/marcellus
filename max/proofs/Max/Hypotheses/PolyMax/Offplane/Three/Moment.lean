import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Moments of an isotropic law on three points

Let complex numbers z₀, z₁, z₂ carry positive weights w₀, w₁, w₂ of sum 1, and write E for
the expectation. Suppose E Z = 0, E Z² = 0 and E |Z|² = 2 (`Isotropic`). With
e₁ = z₀ + z₁ + z₂ and e₃ = z₀z₁z₂,

  E Z³ = e₃, E Z⁴ = e₁e₃, E |Z|² Z = e₁, E |Z|² Z² = (e₁² + conj(e₁) e₃) / 2,
  E |Z|⁴ = |e₁|² + 4 and |e₃|² = |e₁|² + 8

(`cube`, `fourth`, `mixed`, `mixed_square`, `quartic`, `product`). Hence |e₁| < |e₃| and
8 ≤ |e₃|² (`sum_lt`, `eight_le`).

Each zᵢ is a root of t³ − e₁t² + e₂t − e₃, so a power of Z reduces to a polynomial
a + bZ + cZ², whose expectation is a. This gives E Zᵏ for k ≤ 6. The points are distinct,
for a centred law on two points with E Z² = 0 sits at 0 (`distinct`). So conj Z agrees on
the points with a polynomial α + βZ + γZ², and the three hypotheses give α = 0, γe₃ = 2 and
2β + γe₁ = 0. Substituting βZ + γZ² for conj Z turns each remaining moment into a
combination of powers of Z, and the sum and product of the conj zᵢ into polynomials in the
zᵢ; the identities then follow from γe₃ = 2 and 2β + γe₁ = 0.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Moment

open ComplexConjugate

set_option autoImplicit false

variable {w : Fin 3 → ℝ} {z : Fin 3 → ℂ}

/-- A law on three complex numbers with positive weights of sum 1, mean 0, second moment 0
and mean squared modulus 2. -/
structure Isotropic (w : Fin 3 → ℝ) (z : Fin 3 → ℂ) : Prop where
  /-- The weights are positive. -/
  pos : ∀ i, 0 < w i
  /-- The weights sum to 1. -/
  one : ∑ i, w i = 1
  /-- The mean is 0. -/
  mean : ∑ i, (w i : ℂ) * z i = 0
  /-- The second moment is 0. -/
  square : ∑ i, (w i : ℂ) * z i ^ 2 = 0
  /-- The mean squared modulus is 2. -/
  size : ∑ i, w i * ‖z i‖ ^ 2 = 2

private lemma one' (h : Isotropic w z) : (w 0 : ℂ) + w 1 + w 2 = 1 := by
  have e := h.one
  rw [Fin.sum_univ_three] at e
  exact_mod_cast e

private lemma mean' (h : Isotropic w z) : (w 0 : ℂ) * z 0 + w 1 * z 1 + w 2 * z 2 = 0 := by
  have e := h.mean
  rwa [Fin.sum_univ_three] at e

private lemma square' (h : Isotropic w z) :
    (w 0 : ℂ) * z 0 ^ 2 + w 1 * z 1 ^ 2 + w 2 * z 2 ^ 2 = 0 := by
  have e := h.square
  rwa [Fin.sum_univ_three] at e

/-- The third moment is the product of the points. -/
theorem cube (h : Isotropic w z) : ∑ i, (w i : ℂ) * z i ^ 3 = z 0 * z 1 * z 2 := by
  rw [Fin.sum_univ_three]
  linear_combination (z 0 + z 1 + z 2) * square' h
    - (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) * mean' h + z 0 * z 1 * z 2 * one' h

/-- The fourth moment is the sum of the points times their product. -/
theorem fourth (h : Isotropic w z) :
    ∑ i, (w i : ℂ) * z i ^ 4 = (z 0 + z 1 + z 2) * (z 0 * z 1 * z 2) := by
  have k := cube h
  rw [Fin.sum_univ_three] at k ⊢
  linear_combination (z 0 + z 1 + z 2) * k
    - (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) * square' h + z 0 * z 1 * z 2 * mean' h

private lemma fifth (h : Isotropic w z) :
    (w 0 : ℂ) * z 0 ^ 5 + w 1 * z 1 ^ 5 + w 2 * z 2 ^ 5 =
      ((z 0 + z 1 + z 2) ^ 2 - (z 0 * z 1 + z 0 * z 2 + z 1 * z 2)) * (z 0 * z 1 * z 2) := by
  have k3 := cube h
  have k4 := fourth h
  rw [Fin.sum_univ_three] at k3 k4
  linear_combination (z 0 + z 1 + z 2) * k4
    - (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) * k3 + z 0 * z 1 * z 2 * square' h

private lemma sixth (h : Isotropic w z) :
    (w 0 : ℂ) * z 0 ^ 6 + w 1 * z 1 ^ 6 + w 2 * z 2 ^ 6 =
      ((z 0 + z 1 + z 2) ^ 3 - 2 * (z 0 + z 1 + z 2) * (z 0 * z 1 + z 0 * z 2 + z 1 * z 2)
        + z 0 * z 1 * z 2) * (z 0 * z 1 * z 2) := by
  have k3 := cube h
  have k4 := fourth h
  rw [Fin.sum_univ_three] at k3 k4
  linear_combination (z 0 + z 1 + z 2) * fifth h
    - (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) * k4 + z 0 * z 1 * z 2 * k3

/-- A centred law on two points with positive weights and second moment 0 sits at 0. -/
private lemma two {p q : ℝ} {a b : ℂ} (hp : 0 < p) (hq : 0 < q) (m : (p : ℂ) * a + q * b = 0)
    (s : (p : ℂ) * a ^ 2 + q * b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hpq : (p : ℂ) + q ≠ 0 := by exact_mod_cast (add_pos hp hq).ne'
  have hb : b = 0 := by
    have e : (q : ℂ) * (p + q) * b ^ 2 = 0 := by
      linear_combination (p : ℂ) * s - ((p : ℂ) * a - q * b) * m
    simpa [hq',hpq] using e
  subst hb
  exact ⟨by simpa [hp'] using m,rfl⟩

private lemma pair (h : Isotropic w z) : z 0 ≠ z 1 := by
  intro e
  have n := h.size
  rw [Fin.sum_univ_three] at n
  obtain ⟨h0,h2⟩ := two (p := w 0 + w 1) (q := w 2) (a := z 0) (b := z 2)
    (add_pos (h.pos 0) (h.pos 1)) (h.pos 2)
    (by push_cast; linear_combination mean' h + (w 1 : ℂ) * e)
    (by push_cast; linear_combination square' h + (w 1 : ℂ) * (z 0 + z 1) * e)
  rw [← e,h0,h2] at n
  norm_num at n

private lemma perm (h : Isotropic w z) (σ : Equiv.Perm (Fin 3)) : Isotropic (w ∘ σ) (z ∘ σ) :=
  ⟨fun i => h.pos (σ i), (Equiv.sum_comp σ w).trans h.one,
    (Equiv.sum_comp σ fun i => (w i : ℂ) * z i).trans h.mean,
    (Equiv.sum_comp σ fun i => (w i : ℂ) * z i ^ 2).trans h.square,
    (Equiv.sum_comp σ fun i => w i * ‖z i‖ ^ 2).trans h.size⟩

/-- The points are distinct. -/
theorem distinct (h : Isotropic w z) : Function.Injective z := by
  intro i j e
  by_contra ne
  have key : ∀ i j : Fin 3, i ≠ j → ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j := by
    decide
  obtain ⟨σ,hi,hj⟩ := key i j ne
  exact pair (perm h σ) (by simp [hi,hj,e])

/-- Values at three distinct points are those of a polynomial of degree at most 2. -/
private lemma interp (hz : Function.Injective z) (c : Fin 3 → ℂ) :
    ∃ a b g : ℂ, ∀ i, c i = a + b * z i + g * z i ^ 2 := by
  have h01 : z 0 - z 1 ≠ 0 := sub_ne_zero.mpr (hz.ne (by decide))
  have h02 : z 0 - z 2 ≠ 0 := sub_ne_zero.mpr (hz.ne (by decide))
  have h12 : z 1 - z 2 ≠ 0 := sub_ne_zero.mpr (hz.ne (by decide))
  have h10 : z 1 - z 0 ≠ 0 := sub_ne_zero.mpr (hz.ne (by decide))
  have h20 : z 2 - z 0 ≠ 0 := sub_ne_zero.mpr (hz.ne (by decide))
  have h21 : z 2 - z 1 ≠ 0 := sub_ne_zero.mpr (hz.ne (by decide))
  refine ⟨c 0 * z 1 * z 2 / ((z 0 - z 1) * (z 0 - z 2))
      + c 1 * z 0 * z 2 / ((z 1 - z 0) * (z 1 - z 2))
      + c 2 * z 0 * z 1 / ((z 2 - z 0) * (z 2 - z 1)),
    -(c 0 * (z 1 + z 2) / ((z 0 - z 1) * (z 0 - z 2))
      + c 1 * (z 0 + z 2) / ((z 1 - z 0) * (z 1 - z 2))
      + c 2 * (z 0 + z 1) / ((z 2 - z 0) * (z 2 - z 1))),
    c 0 / ((z 0 - z 1) * (z 0 - z 2)) + c 1 / ((z 1 - z 0) * (z 1 - z 2))
      + c 2 / ((z 2 - z 0) * (z 2 - z 1)), ?_⟩
  intro i
  fin_cases i <;> simp <;> field_simp <;> ring

private lemma conj_mean (h : Isotropic w z) : ∑ i, (w i : ℂ) * conj (z i) = 0 := by
  have e := congrArg conj h.mean
  simpa [map_sum] using e

private lemma conj_square (h : Isotropic w z) : ∑ i, (w i : ℂ) * conj (z i) ^ 2 = 0 := by
  have e := congrArg conj h.square
  simpa [map_sum] using e

private lemma size' (h : Isotropic w z) : ∑ i, (w i : ℂ) * (z i * conj (z i)) = 2 := by
  have e := congrArg (fun x : ℝ => (x : ℂ)) h.size
  push_cast at e
  simpa [Complex.mul_conj'] using e

/-- On the points, conj Z = βZ + γZ² with γe₃ = 2 and 2β + γe₁ = 0. -/
private lemma key (h : Isotropic w z) : ∃ b g : ℂ, (∀ i, conj (z i) = b * z i + g * z i ^ 2) ∧
    g * (z 0 * z 1 * z 2) = 2 ∧ 2 * b + g * (z 0 + z 1 + z 2) = 0 := by
  obtain ⟨a,b,g,hc⟩ := interp (distinct h) fun i => conj (z i)
  have hc' : ∀ i, conj (z i) = a + b * z i + g * z i ^ 2 := hc
  have c1 := conj_mean h
  have c2 := conj_square h
  have n := size' h
  have k3 := cube h
  have k4 := fourth h
  simp only [hc'] at c1 c2 n
  rw [Fin.sum_univ_three] at c1 c2 n k3 k4
  have ha : a = 0 := by linear_combination c1 - b * mean' h - g * square' h - a * one' h
  subst ha
  have G : g * (z 0 * z 1 * z 2) = 2 := by linear_combination n - b * square' h - g * k3
  refine ⟨b,g,fun i => by simpa using hc' i,G,?_⟩
  linear_combination (c2 - b ^ 2 * square' h - 2 * b * g * k3 - g ^ 2 * k4) / 2
    - (2 * b + g * (z 0 + z 1 + z 2)) / 2 * G

/-- The mean of |Z|² Z is the sum of the points. -/
theorem mixed (h : Isotropic w z) :
    ∑ i, (w i : ℂ) * ((‖z i‖ : ℂ) ^ 2 * z i) = z 0 + z 1 + z 2 := by
  obtain ⟨b,g,hc,G,B⟩ := key h
  have k3 := cube h
  have k4 := fourth h
  simp only [← Complex.mul_conj',hc]
  rw [Fin.sum_univ_three] at k3 k4 ⊢
  linear_combination b * k3 + g * k4 + z 0 * z 1 * z 2 / 2 * B + (z 0 + z 1 + z 2) / 2 * G

/-- The mean of |Z|² Z² is (e₁² + conj(e₁) e₃) / 2. -/
theorem mixed_square (h : Isotropic w z) : ∑ i, (w i : ℂ) * ((‖z i‖ : ℂ) ^ 2 * z i ^ 2) =
    ((z 0 + z 1 + z 2) ^ 2 + (starRingEnd ℂ) (z 0 + z 1 + z 2) * (z 0 * z 1 * z 2)) / 2 := by
  obtain ⟨b,g,hc,G,B⟩ := key h
  have k4 := fourth h
  simp only [← Complex.mul_conj',map_add,hc]
  rw [Fin.sum_univ_three] at k4 ⊢
  linear_combination b * k4 + g * fifth h + (z 0 + z 1 + z 2) * (z 0 * z 1 * z 2) / 4 * B
    + (z 0 + z 1 + z 2) ^ 2 / 4 * G

/-- The mean of |Z|⁴ is |e₁|² + 4. -/
theorem quartic (h : Isotropic w z) : ∑ i, w i * ‖z i‖ ^ 4 = ‖z 0 + z 1 + z 2‖ ^ 2 + 4 := by
  obtain ⟨b,g,hc,G,B⟩ := key h
  have k4 := fourth h
  apply Complex.ofReal_injective
  push_cast
  have e : ∀ x : ℂ, (‖x‖ : ℂ) ^ 4 = (x * conj x) ^ 2 := fun x => by
    rw [Complex.mul_conj']; ring
  simp only [e,← Complex.mul_conj',map_add,hc]
  rw [Fin.sum_univ_three] at k4 ⊢
  have hb : b = -(g * (z 0 + z 1 + z 2)) / 2 := by linear_combination B / 2
  subst hb
  linear_combination (g * (z 0 + z 1 + z 2) / 2) ^ 2 * k4
    - g ^ 2 * (z 0 + z 1 + z 2) * fifth h + g ^ 2 * sixth h
    + (g * ((z 0 + z 1 + z 2) ^ 3 / 4
      - (z 0 + z 1 + z 2) * (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) + z 0 * z 1 * z 2) + 2) * G

/-- The squared modulus of the product of the points exceeds that of their sum by 8. -/
theorem product (h : Isotropic w z) : ‖z 0 * z 1 * z 2‖ ^ 2 = ‖z 0 + z 1 + z 2‖ ^ 2 + 8 := by
  obtain ⟨b,g,hc,G,B⟩ := key h
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj',map_add,map_mul,hc]
  have hb : b = -(g * (z 0 + z 1 + z 2)) / 2 := by linear_combination B / 2
  subst hb
  linear_combination (g * ((z 0 + z 1 + z 2) ^ 3 / 8
      - (z 0 + z 1 + z 2) * (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) / 2 + z 0 * z 1 * z 2)
    * (g * (z 0 * z 1 * z 2) + 2) + 4) * G

/-- The sum of the points is shorter than their product. -/
theorem sum_lt (h : Isotropic w z) : ‖z 0 + z 1 + z 2‖ < ‖z 0 * z 1 * z 2‖ := by
  have e := product h
  nlinarith [norm_nonneg (z 0 + z 1 + z 2), norm_nonneg (z 0 * z 1 * z 2)]

/-- The squared modulus of the product of the points is at least 8. -/
theorem eight_le (h : Isotropic w z) : 8 ≤ ‖z 0 * z 1 * z 2‖ ^ 2 := by
  rw [product h]
  nlinarith [sq_nonneg ‖z 0 + z 1 + z 2‖]

end Max.Hypotheses.PolyMax.Offplane.Moment
