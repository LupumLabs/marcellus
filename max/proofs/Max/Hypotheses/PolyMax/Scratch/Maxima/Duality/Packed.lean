import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.PackedDigits

/-! # Packing trivariate polynomials

The first two exponent bounds make the index injective. A computed upper bound
on the sum of absolute coefficients controls carries, even with cancellation.
The proof uses the potentially very large family of individual terms only as an
existential witness. The kernel checks degrees, a mass bound and a single integer.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Packed

open Finset PackedDigits

set_option autoImplicit false

/-- Exponent triples use componentwise addition and maximum. -/
abbrev D := ℕ × ℕ × ℕ

/-- Exponent of the packed base. No a priori bound on the third coordinate. -/
def key (d : D) := d.1 + 64 * d.2.1 + 2048 * d.2.2

/-- Data retained when evaluating an expression. -/
structure Info where
  deg : D
  mass : ℤ
  code : ℤ

/-- One nonnegative scalar times a monomial. -/
def term (b a : ℕ) (d : D) : Info := ⟨d, a, a * (bit ((b + 1) * key d) : ℤ)⟩

instance : Add Info := ⟨fun p q => ⟨p.deg ⊔ q.deg, p.mass + q.mass, p.code + q.code⟩⟩
instance : Neg Info := ⟨fun p => ⟨p.deg, p.mass, -p.code⟩⟩
instance : Mul Info := ⟨fun p q => ⟨p.deg + q.deg, p.mass * q.mass, p.code * q.code⟩⟩

/-- Repeated product. -/
def power (b : ℕ) (p : Info) : ℕ → Info
  | 0 => term b 1 0
  | n + 1 => power b p n * p

noncomputable section

/-- Real arguments of the unpacked test. -/
abbrev Args := ℝ × ℝ × ℝ

/-- Value of one monomial. -/
def value (v : Args) (d : D) := v.1 ^ d.1 * v.2.1 ^ d.2.1 * v.2.2 ^ d.2.2

/-- The real and the packed integer are sums over the very same family of terms. -/
def Correct (b : ℕ) (v : Args) (r : ℝ) (p : Info) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (d : ι → D) (c : ι → ℤ),
    (∀ i, d i ≤ p.deg) ∧
    (∑ i, |c i|) ≤ p.mass ∧
    (∑ i, c i * (2 ^ (b + 1) : ℤ) ^ key (d i)) = p.code ∧
    (∑ i, (c i : ℝ) * value v (d i)) = r

variable {b : ℕ} {v : Args} {r s : ℝ} {p q : Info}

theorem single (b a : ℕ) (v : Args) (d : D) :
    Correct b v (a * value v d) (term b a d) := by
  refine ⟨Unit, inferInstance, fun _ => d, fun _ => a, fun _ => le_rfl, ?_, ?_, ?_⟩
  · simp [term]
  · simp only [Fintype.sum_unique, term, bit_eq, Int.natCast_pow, Nat.cast_ofNat, pow_mul]
  · simp

theorem const (b a : ℕ) (v : Args) : Correct b v a (term b a 0) := by
  simpa [value] using single b a v 0

theorem Correct.add (h : Correct b v r p) (g : Correct b v s q) :
    Correct b v (r + s) (p + q) := by
  obtain ⟨ι, fi, d, c, hd, hc, he, hr⟩ := h
  obtain ⟨κ, fk, e, a, ge, ga, gg, gs⟩ := g
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim d e, Sum.elim c a, ?_, ?_, ?_, ?_⟩
  · rintro (i | j)
    · exact (hd i).trans le_sup_left
    · exact (ge j).trans le_sup_right
  · rw [Fintype.sum_sum_type]
    exact add_le_add hc ga
  · rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) he gg
  · rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) hr gs

theorem Correct.neg (h : Correct b v r p) : Correct b v (-r) (-p) := by
  obtain ⟨ι, fi, d, c, hd, hc, he, hr⟩ := h
  refine ⟨ι, fi, d, fun i => -c i, hd, ?_, ?_, ?_⟩
  · simp only [abs_neg]; exact hc
  · simp only [neg_mul, sum_neg_distrib, he]; rfl
  · simp only [Int.cast_neg, neg_mul, sum_neg_distrib, hr]

private theorem key_add (d e : D) : key (d + e) = key d + key e := by
  simp [key]; ring

private theorem value_add (v : Args) (d e : D) :
    value v (d + e) = value v d * value v e := by
  simp [value, pow_add]; ring

theorem Correct.mul (h : Correct b v r p) (g : Correct b v s q) :
    Correct b v (r * s) (p * q) := by
  obtain ⟨ι, fi, d, c, hd, hc, he, hr⟩ := h
  obtain ⟨κ, fk, e, a, ge, ga, gg, gs⟩ := g
  refine ⟨ι × κ, inferInstance, fun ij => d ij.1 + e ij.2, fun ij => c ij.1 * a ij.2,
    fun ij => ⟨add_le_add (hd ij.1).1 (ge ij.2).1,
      add_le_add (hd ij.1).2.1 (ge ij.2).2.1, add_le_add (hd ij.1).2.2 (ge ij.2).2.2⟩, ?_, ?_, ?_⟩
  · simp only [Fintype.sum_prod_type, abs_mul]
    rw [← sum_mul_sum]
    exact mul_le_mul hc ga (sum_nonneg fun _ _ => abs_nonneg _)
      ((sum_nonneg fun _ _ => abs_nonneg _).trans hc)
  · change _ = p.code * q.code
    rw [← he, ← gg, Fintype.sum_prod_type, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      simp only [key_add, pow_add]; ring
  · rw [← hr, ← gs, Fintype.sum_prod_type, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      simp only [Int.cast_mul, value_add]; ring

theorem Correct.pow (h : Correct b v r p) (n : ℕ) : Correct b v (r ^ n) (power b p n) := by
  induction n with
  | zero => simpa [power] using const b 1 v
  | succ n ih => rw [pow_succ, power]; exact ih.mul h

/-- Unpacking only needs room for the first two exponents. -/
def unpack (j : ℕ) : D := (j % 64, (j / 64) % 32, j / 2048)

theorem unpack_key (d : D) (hx : d.1 < 64) (hy : d.2.1 < 32) : unpack (key d) = d := by
  unfold unpack key
  ext <;> simp only <;> omega

/-- Polynomial sign certificate. All five tests involve only integers. -/
def Valid (b : ℕ) (p : Info) : Prop :=
  p.deg.1 < 64 ∧ p.deg.2.1 < 32 ∧ p.mass ≤ (bit b : ℤ) ∧ 0 < p.code ∧
    Safe b (key p.deg + 1) p.code

instance (b : ℕ) (p : Info) : Decidable (Valid b p) := by unfold Valid; infer_instance

/-- Positive inside the orthant, nonnegative on its boundary. -/
theorem Correct.sign (h : Correct b v r p) (t : Valid b p)
    (hx : 0 ≤ v.1) (hy : 0 ≤ v.2.1) (hz : 0 ≤ v.2.2) :
    0 ≤ r ∧ (0 < v.1 → 0 < v.2.1 → 0 < v.2.2 → 0 < r) := by
  obtain ⟨ι, fi, d, c, hd, hc, he, hr⟩ := h
  obtain ⟨dx, dy, mass, pos, safe⟩ := t
  let K := fun i => key (d i)
  let S := univ.image K
  let C := fun j => ∑ i with K i = j, c i
  have map : ∀ i ∈ univ, K i ∈ S := fun i hi => mem_image_of_mem K hi
  have inv (i : ι) : unpack (K i) = d i :=
    unpack_key _ ((hd i).1.trans_lt dx) ((hd i).2.1.trans_lt dy)
  have bound : (∑ j ∈ S, |C j|) ≤ 2 ^ b := by
    rw [bit_eq, Int.natCast_pow, Nat.cast_ofNat] at mass
    refine le_trans ?_ (hc.trans mass)
    rw [← sum_fiberwise_of_maps_to map]
    exact sum_le_sum fun j _ => abs_sum_le_sum_abs _ _
  have pack : (∑ j ∈ S, C j * (2 ^ (b + 1) : ℤ) ^ j) = p.code := by
    rw [← he, ← sum_fiberwise_of_maps_to map]
    refine sum_congr rfl fun j _ => ?_
    unfold C
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [show key (d i) = j from (mem_filter.mp hi).2]
  have real : (∑ j ∈ S, (C j : ℝ) * value v (unpack j)) = r := by
    rw [← hr, ← sum_fiberwise_of_maps_to map]
    refine sum_congr rfl fun j _ => ?_
    unfold C
    rw [Int.cast_sum, sum_mul]
    exact sum_congr rfl fun i hi => by rw [← (mem_filter.mp hi).2, inv]
  rw [← pack] at safe pos
  have nn := coefficients bound safe
  have good (j) (hj : j ∈ S) : 0 ≤ (C j : ℝ) * value v (unpack j) := by
    refine mul_nonneg (by exact_mod_cast nn j hj) ?_
    unfold value; positivity
  rw [← real]
  refine ⟨sum_nonneg good, fun x y z => sum_pos' good ?_⟩
  have one : ∃ j ∈ S, 0 < C j := by
    by_contra! none
    exact pos.not_ge (sum_nonpos fun j hj =>
      mul_nonpos_of_nonpos_of_nonneg (none j hj) (by positivity))
  obtain ⟨j, hj, hp⟩ := one
  exact ⟨j, hj, mul_pos (by exact_mod_cast hp) (by unfold value; positivity)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Packed
