import Max.Hypotheses.PolyMax.Offplane.Three.Moment

/-! # Moments of a signed law on three points

Let complex numbers z₀, z₁, z₂ carry nonzero real weights w₀, w₁, w₂ of sum 1, and write E for
the expectation. Suppose E Z = 0, E Z² = 0 and E |Z|² = s (`Law`); an isotropic law is such a
law with s = 2 (`Isotropic.law`). With e₁ = z₀ + z₁ + z₂ and e₃ = z₀z₁z₂,

  E Z³ = e₃ and E Z⁴ = e₁e₃

(`Law.cube`, `Law.fourth`). Suppose s ≠ 0. Then the points are distinct (`Law.distinct`), and

  E |Z|² Z = (s/2) e₁, E |Z|² Z² = (s/4) e₁² + conj(e₁) e₃ / 2,
  E |Z|⁴ = (s/2) |e₁|² + s² and |e₃|² = (s/2)² |e₁|² + s³

(`Law.mixed`, `Law.mixed_square`, `Law.quartic`, `Law.product`). Moreover
Re(zᵢ conj zⱼ) = −s/2 for i ≠ j and wᵢ (s + 2|zᵢ|²) = s (`Law.inner`, `Law.weight`), so
|e₃|² = (s/2)³ (Σ 1/wᵢ − 1) (`Law.product_weights`). For s = −2 with w₀ < 0 and w₁ < 0 this
gives 1 < |e₃|² and |e₁| < 3|e₃| (`Law.one_lt`, `Law.sum_lt`).

E Z³ and E Z⁴ follow as in `Moment.cube` and `Moment.fourth`, since each zᵢ is a root of
t³ − e₁t² + e₂t − e₃, where e₂ = z₀z₁ + z₀z₂ + z₁z₂. A centred law on two points with weights
of sum 1, the second nonzero, and E Z² = 0 has E |Z|² = 0, so the points are distinct when
s ≠ 0, and conj Z agrees on them with α + βZ + γZ². The hypotheses give α = 0, γe₃ = s and
s(2β + γe₁) = 0, and `Law.mixed`, `Law.mixed_square`, `Law.quartic` and `Law.product` follow
from γe₃ = s and 2β + γe₁ = 0 as `Moment.mixed`, `Moment.mixed_square`, `Moment.quartic` and
`Moment.product` do.

For `Law.inner` and `Law.weight`, let M be the matrix with rows 1, Re zⱼ and Im zⱼ. Then
M diag(w) Mᵀ = diag(1, s/2, s/2), so Mᵀ diag(1, 2/s, 2/s) M diag(w) = 1, and its entries are
wⱼ (1 + (2/s) Re(zᵢ conj zⱼ)) = δᵢⱼ.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Moment

open ComplexConjugate

set_option autoImplicit false

variable {w : Fin 3 → ℝ} {z : Fin 3 → ℂ} {s : ℝ}

/-- A law on three complex numbers with nonzero weights of sum 1, mean 0, second moment 0 and
mean squared modulus s. -/
structure Law (w : Fin 3 → ℝ) (z : Fin 3 → ℂ) (s : ℝ) : Prop where
  /-- The weights are nonzero. -/
  ne : ∀ i, w i ≠ 0
  /-- The weights sum to 1. -/
  one : ∑ i, w i = 1
  /-- The mean is 0. -/
  mean : ∑ i, (w i : ℂ) * z i = 0
  /-- The second moment is 0. -/
  square : ∑ i, (w i : ℂ) * z i ^ 2 = 0
  /-- The mean squared modulus is s. -/
  size : ∑ i, w i * ‖z i‖ ^ 2 = s

/-- An isotropic law is a law with mean squared modulus 2. -/
theorem Isotropic.law (h : Isotropic w z) : Law w z 2 :=
  ⟨fun i => (h.pos i).ne', h.one, h.mean, h.square, h.size⟩

private lemma Law.one' (h : Law w z s) : (w 0 : ℂ) + w 1 + w 2 = 1 := by
  have e := h.one
  rw [Fin.sum_univ_three] at e
  exact_mod_cast e

private lemma Law.mean' (h : Law w z s) : (w 0 : ℂ) * z 0 + w 1 * z 1 + w 2 * z 2 = 0 := by
  have e := h.mean
  rwa [Fin.sum_univ_three] at e

private lemma Law.square' (h : Law w z s) :
    (w 0 : ℂ) * z 0 ^ 2 + w 1 * z 1 ^ 2 + w 2 * z 2 ^ 2 = 0 := by
  have e := h.square
  rwa [Fin.sum_univ_three] at e

/-- For a law, the third moment is the product of the points. -/
theorem Law.cube (h : Law w z s) : ∑ i, (w i : ℂ) * z i ^ 3 = z 0 * z 1 * z 2 := by
  rw [Fin.sum_univ_three]
  linear_combination (z 0 + z 1 + z 2) * h.square'
    - (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) * h.mean' + z 0 * z 1 * z 2 * h.one'

/-- For a law, the fourth moment is the sum of the points times their product. -/
theorem Law.fourth (h : Law w z s) :
    ∑ i, (w i : ℂ) * z i ^ 4 = (z 0 + z 1 + z 2) * (z 0 * z 1 * z 2) := by
  have k := h.cube
  rw [Fin.sum_univ_three] at k ⊢
  linear_combination (z 0 + z 1 + z 2) * k
    - (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) * h.square' + z 0 * z 1 * z 2 * h.mean'

private lemma Law.fifth (h : Law w z s) :
    (w 0 : ℂ) * z 0 ^ 5 + w 1 * z 1 ^ 5 + w 2 * z 2 ^ 5 =
      ((z 0 + z 1 + z 2) ^ 2 - (z 0 * z 1 + z 0 * z 2 + z 1 * z 2)) * (z 0 * z 1 * z 2) := by
  have k3 := h.cube
  have k4 := h.fourth
  rw [Fin.sum_univ_three] at k3 k4
  linear_combination (z 0 + z 1 + z 2) * k4
    - (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) * k3 + z 0 * z 1 * z 2 * h.square'

private lemma Law.sixth (h : Law w z s) :
    (w 0 : ℂ) * z 0 ^ 6 + w 1 * z 1 ^ 6 + w 2 * z 2 ^ 6 =
      ((z 0 + z 1 + z 2) ^ 3 - 2 * (z 0 + z 1 + z 2) * (z 0 * z 1 + z 0 * z 2 + z 1 * z 2)
        + z 0 * z 1 * z 2) * (z 0 * z 1 * z 2) := by
  have k3 := h.cube
  have k4 := h.fourth
  rw [Fin.sum_univ_three] at k3 k4
  linear_combination (z 0 + z 1 + z 2) * h.fifth
    - (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) * k4 + z 0 * z 1 * z 2 * k3

/-- A centred law on two points a, b with weights p, q, where q ≠ 0 and p + q ≠ 0, and with
second moment 0 has p a = 0 and b = 0. -/
private lemma two {p q : ℝ} {a b : ℂ} (hq : q ≠ 0) (hpq : p + q ≠ 0)
    (m : (p : ℂ) * a + q * b = 0) (n : (p : ℂ) * a ^ 2 + q * b ^ 2 = 0) :
    (p : ℂ) * a = 0 ∧ b = 0 := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hpq' : (p : ℂ) + q ≠ 0 := by exact_mod_cast hpq
  have hb : b = 0 := by
    have e : (q : ℂ) * (p + q) * b ^ 2 = 0 := by
      linear_combination (p : ℂ) * n - ((p : ℂ) * a - q * b) * m
    simpa [hq', hpq'] using e
  subst hb
  exact ⟨by simpa using m, rfl⟩

private lemma Law.pair (h : Law w z s) (hs : s ≠ 0) : z 0 ≠ z 1 := by
  intro e
  have n := h.size
  have one := h.one
  rw [Fin.sum_univ_three] at n one
  obtain ⟨h0, h2⟩ := two (p := w 0 + w 1) (q := w 2) (a := z 0) (b := z 2) (h.ne 2)
    (by rw [one]; exact one_ne_zero)
    (by push_cast; linear_combination h.mean' + (w 1 : ℂ) * e)
    (by push_cast; linear_combination h.square' + (w 1 : ℂ) * (z 0 + z 1) * e)
  apply hs
  rw [← n, ← e, h2]
  rcases mul_eq_zero.mp h0 with h0 | h0
  · have h0' : w 0 + w 1 = 0 := by exact_mod_cast h0
    simp only [norm_zero]
    linear_combination ‖z 0‖ ^ 2 * h0'
  · simp [h0]

private lemma Law.perm (h : Law w z s) (σ : Equiv.Perm (Fin 3)) : Law (w ∘ σ) (z ∘ σ) s :=
  ⟨fun i => h.ne (σ i), (Equiv.sum_comp σ w).trans h.one,
    (Equiv.sum_comp σ fun i => (w i : ℂ) * z i).trans h.mean,
    (Equiv.sum_comp σ fun i => (w i : ℂ) * z i ^ 2).trans h.square,
    (Equiv.sum_comp σ fun i => w i * ‖z i‖ ^ 2).trans h.size⟩

/-- For a law with s ≠ 0, the points are distinct. -/
theorem Law.distinct (h : Law w z s) (hs : s ≠ 0) : Function.Injective z := by
  intro i j e
  by_contra ne
  have key : ∀ i j : Fin 3, i ≠ j → ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j := by
    decide
  obtain ⟨σ, hi, hj⟩ := key i j ne
  exact (h.perm σ).pair hs (by simp [hi, hj, e])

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

private lemma Law.conj_mean (h : Law w z s) : ∑ i, (w i : ℂ) * conj (z i) = 0 := by
  have e := congrArg conj h.mean
  simpa [map_sum] using e

private lemma Law.conj_square (h : Law w z s) : ∑ i, (w i : ℂ) * conj (z i) ^ 2 = 0 := by
  have e := congrArg conj h.square
  simpa [map_sum] using e

private lemma Law.size' (h : Law w z s) : ∑ i, (w i : ℂ) * (z i * conj (z i)) = s := by
  have e := congrArg (fun x : ℝ => (x : ℂ)) h.size
  push_cast at e
  simpa [Complex.mul_conj'] using e

/-- For a law with s ≠ 0, on the points conj Z = βZ + γZ² with γe₃ = s and 2β + γe₁ = 0. -/
private lemma Law.key (h : Law w z s) (hs : s ≠ 0) :
    ∃ b g : ℂ, (∀ i, conj (z i) = b * z i + g * z i ^ 2) ∧
      g * (z 0 * z 1 * z 2) = s ∧ 2 * b + g * (z 0 + z 1 + z 2) = 0 := by
  obtain ⟨a, b, g, hc⟩ := interp (h.distinct hs) fun i => conj (z i)
  have hc' : ∀ i, conj (z i) = a + b * z i + g * z i ^ 2 := hc
  have c1 := h.conj_mean
  have c2 := h.conj_square
  have n := h.size'
  have k3 := h.cube
  have k4 := h.fourth
  simp only [hc'] at c1 c2 n
  rw [Fin.sum_univ_three] at c1 c2 n k3 k4
  have ha : a = 0 := by linear_combination c1 - b * h.mean' - g * h.square' - a * h.one'
  subst ha
  have G : g * (z 0 * z 1 * z 2) = s := by linear_combination n - b * h.square' - g * k3
  refine ⟨b, g, fun i => by simpa using hc' i, G, ?_⟩
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have E : (s : ℂ) * (2 * b + g * (z 0 + z 1 + z 2)) = 0 := by
    linear_combination c2 - b ^ 2 * h.square' - 2 * b * g * k3 - g ^ 2 * k4
      - (2 * b + g * (z 0 + z 1 + z 2)) * G
  exact (mul_eq_zero.mp E).resolve_left hs'

/-- For a law with s ≠ 0, the mean of |Z|² Z is s/2 times the sum of the points. -/
theorem Law.mixed (h : Law w z s) (hs : s ≠ 0) :
    ∑ i, (w i : ℂ) * ((‖z i‖ : ℂ) ^ 2 * z i) = ((s / 2 : ℝ) : ℂ) * (z 0 + z 1 + z 2) := by
  obtain ⟨b, g, hc, G, B⟩ := h.key hs
  have k3 := h.cube
  have k4 := h.fourth
  simp only [← Complex.mul_conj', hc]
  rw [Fin.sum_univ_three] at k3 k4 ⊢
  push_cast
  linear_combination b * k3 + g * k4 + z 0 * z 1 * z 2 / 2 * B + (z 0 + z 1 + z 2) / 2 * G

/-- For a law with s ≠ 0, the mean of |Z|² Z² is (s/4) e₁² + conj(e₁) e₃ / 2, where e₁ and e₃
are the sum and the product of the points. -/
theorem Law.mixed_square (h : Law w z s) (hs : s ≠ 0) :
    ∑ i, (w i : ℂ) * ((‖z i‖ : ℂ) ^ 2 * z i ^ 2) =
      ((s / 4 : ℝ) : ℂ) * (z 0 + z 1 + z 2) ^ 2 +
        conj (z 0 + z 1 + z 2) * (z 0 * z 1 * z 2) / 2 := by
  obtain ⟨b, g, hc, G, B⟩ := h.key hs
  have k4 := h.fourth
  simp only [← Complex.mul_conj', map_add, hc]
  rw [Fin.sum_univ_three] at k4 ⊢
  push_cast
  linear_combination b * k4 + g * h.fifth + (z 0 + z 1 + z 2) * (z 0 * z 1 * z 2) / 4 * B
    + (z 0 + z 1 + z 2) ^ 2 / 4 * G

/-- For a law with s ≠ 0, the mean of |Z|⁴ is (s/2) |e₁|² + s², where e₁ is the sum of the
points. -/
theorem Law.quartic (h : Law w z s) (hs : s ≠ 0) :
    ∑ i, w i * ‖z i‖ ^ 4 = s / 2 * ‖z 0 + z 1 + z 2‖ ^ 2 + s ^ 2 := by
  obtain ⟨b, g, hc, G, B⟩ := h.key hs
  have k4 := h.fourth
  apply Complex.ofReal_injective
  push_cast
  have e : ∀ x : ℂ, (‖x‖ : ℂ) ^ 4 = (x * conj x) ^ 2 := fun x => by
    rw [Complex.mul_conj']; ring
  simp only [e, ← Complex.mul_conj', map_add, hc]
  rw [Fin.sum_univ_three] at k4 ⊢
  have hb : b = -(g * (z 0 + z 1 + z 2)) / 2 := by linear_combination B / 2
  subst hb
  linear_combination (g * (z 0 + z 1 + z 2) / 2) ^ 2 * k4
    - g ^ 2 * (z 0 + z 1 + z 2) * h.fifth + g ^ 2 * h.sixth
    + (g * ((z 0 + z 1 + z 2) ^ 3 / 4
      - (z 0 + z 1 + z 2) * (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) + z 0 * z 1 * z 2) + s) * G

/-- For a law with s ≠ 0, the squared modulus of the product of the points is (s/2)² times
that of their sum plus s³. -/
theorem Law.product (h : Law w z s) (hs : s ≠ 0) :
    ‖z 0 * z 1 * z 2‖ ^ 2 = (s / 2) ^ 2 * ‖z 0 + z 1 + z 2‖ ^ 2 + s ^ 3 := by
  obtain ⟨b, g, hc, G, B⟩ := h.key hs
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj', map_add, map_mul, hc]
  have hb : b = -(g * (z 0 + z 1 + z 2)) / 2 := by linear_combination B / 2
  subst hb
  linear_combination (g * ((z 0 + z 1 + z 2) ^ 3 / 8
      - (z 0 + z 1 + z 2) * (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) / 2 + z 0 * z 1 * z 2)
    * (g * (z 0 * z 1 * z 2) + s) + s ^ 2) * G

/-- For a law, the real and imaginary parts have mean 0, mean square s/2 and mean product 0. -/
private lemma Law.second (h : Law w z s) :
    ∑ i, w i * (z i).re = 0 ∧ ∑ i, w i * (z i).im = 0 ∧ ∑ i, w i * (z i).re ^ 2 = s / 2 ∧
      ∑ i, w i * (z i).im ^ 2 = s / 2 ∧ ∑ i, w i * ((z i).re * (z i).im) = 0 := by
  have m := h.mean
  have q := h.square
  have n := h.size
  rw [Fin.sum_univ_three] at m q n
  simp only [Complex.sq_norm, Complex.normSq_apply] at n
  have m1 := congrArg Complex.re m
  have m2 := congrArg Complex.im m
  have q1 := congrArg Complex.re q
  have q2 := congrArg Complex.im q
  simp [pow_two] at m1 m2 q1 q2
  simp only [Fin.sum_univ_three]
  exact ⟨by linear_combination m1, by linear_combination m2,
    by linear_combination (n + q1) / 2, by linear_combination (n - q1) / 2,
    by linear_combination q2 / 2⟩

/-- For a law with s ≠ 0, wⱼ (1 + (2/s) Re(zᵢ conj zⱼ)) is the (i, j) entry of the identity. -/
private lemma Law.delta (h : Law w z s) (hs : s ≠ 0) (i j : Fin 3) :
    w j * (1 + 2 / s * (z i * conj (z j)).re) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  obtain ⟨mx, my, xx, yy, xy⟩ := h.second
  have one := h.one
  rw [Fin.sum_univ_three] at mx my xx yy xy one
  let V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun k j => ![1, (z j).re, (z j).im] k
  let U : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun k j => ![w j, 2 / s * w j * (z j).re, 2 / s * w j * (z j).im] k
  have e : U * V.transpose = 1 := by
    ext k l
    fin_cases k <;> fin_cases l <;> simp [U, V, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp <;> linarith
  have k : (V.transpose * U) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    rw [mul_eq_one_comm.mp e]
  rw [← k]
  simp [U, V, Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- For a law with s ≠ 0 and indices i ≠ j, Re(zᵢ conj zⱼ) = −s/2. -/
theorem Law.inner (h : Law w z s) (hs : s ≠ 0) {i j : Fin 3} (hij : i ≠ j) :
    (z i * conj (z j)).re = -(s / 2) := by
  have k := h.delta hs i j
  rw [Matrix.one_apply_ne hij] at k
  have k' := (mul_eq_zero.mp k).resolve_left (h.ne j)
  field_simp at k'
  linear_combination k' / 2

/-- For a law with s ≠ 0, wᵢ (s + 2|zᵢ|²) = s at each index i. -/
theorem Law.weight (h : Law w z s) (hs : s ≠ 0) (i : Fin 3) :
    w i * (s + 2 * ‖z i‖ ^ 2) = s := by
  have k := h.delta hs i i
  rw [Matrix.one_apply_eq, Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm] at k
  field_simp at k
  linear_combination k

/-- For a law with s ≠ 0, the squared modulus of the product of the points is
(s/2)³ (Σ 1/wᵢ − 1). -/
theorem Law.product_weights (h : Law w z s) (hs : s ≠ 0) :
    ‖z 0 * z 1 * z 2‖ ^ 2 = (s / 2) ^ 3 * (∑ i, 1 / w i - 1) := by
  have one := h.one
  rw [Fin.sum_univ_three] at one ⊢
  have r : ∀ i, ‖z i‖ ^ 2 = s / 2 * (1 / w i - 1) := fun i => by
    linear_combination (1 / w i) / 2 * h.weight hs i
      - (s / 2 + ‖z i‖ ^ 2) * mul_one_div_cancel (h.ne i)
  rw [norm_mul, norm_mul, mul_pow, mul_pow, r 0, r 1, r 2]
  linear_combination (s / 2) ^ 3 * (-(1 / w 0 * (1 / w 1) * (1 / w 2)) * one
    + 1 / w 1 * (1 / w 2) * mul_one_div_cancel (h.ne 0)
    + 1 / w 0 * (1 / w 2) * mul_one_div_cancel (h.ne 1)
    + 1 / w 0 * (1 / w 1) * mul_one_div_cancel (h.ne 2))

/-- For a law with s = −2, w₀ < 0 and w₁ < 0, the squared modulus of the product of the points
exceeds 1. -/
theorem Law.one_lt (h : Law w z (-2)) (h0 : w 0 < 0) (h1 : w 1 < 0) :
    1 < ‖z 0 * z 1 * z 2‖ ^ 2 := by
  have one := h.one
  rw [Fin.sum_univ_three] at one
  have a : 1 / w 2 < 1 / -w 0 := one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have b : 1 / w 1 < 0 := div_neg_of_pos_of_neg one_pos h1
  rw [one_div_neg_eq_neg_one_div] at a
  rw [h.product_weights (by norm_num), Fin.sum_univ_three]
  linear_combination a + b

/-- For a law with s = −2, w₀ < 0 and w₁ < 0, the sum of the points is shorter than three times
their product. -/
theorem Law.sum_lt (h : Law w z (-2)) (h0 : w 0 < 0) (h1 : w 1 < 0) :
    ‖z 0 + z 1 + z 2‖ < 3 * ‖z 0 * z 1 * z 2‖ := by
  have e : ‖z 0 + z 1 + z 2‖ ^ 2 = ‖z 0 * z 1 * z 2‖ ^ 2 + 8 := by
    linear_combination -h.product (by norm_num)
  have l := h.one_lt h0 h1
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  nlinarith

end Max.Hypotheses.PolyMax.Offplane.Moment
