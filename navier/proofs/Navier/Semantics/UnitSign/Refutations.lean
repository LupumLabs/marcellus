import Navier.Semantics.UnitSign.Certificate
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.ComputeDegree

/-! Refutations F1 to F4: nonnegativity on `[0, 1]` is not certified by native Bernstein
coefficients, by degree elevation, by dyadic subdivision, or by subdivision at rational
points. F2 to F4 follow from an interior root and T2; F1 and F2 are also computed exactly. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial BernsteinEnclosure

set_option autoImplicit false

noncomputable section

/-- Bernstein coefficients of a quadratic at any formal degree `N ≥ 2`. -/
theorem bernstein_quadratic {N : ℕ} (hN : 2 ≤ N) {p : ℝ[X]} (hp : p.natDegree ≤ 2)
    (k : Fin (N + 1)) :
    bernstein N p k = p.coeff 0 + p.coeff 1 * k / N +
      p.coeff 2 * (k * (k - 1)) / (N * (N - 1)) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  unfold bernstein controls powers
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  · have hM : ((M + 2 : ℕ) : ℝ) * ((M + 2 : ℕ) - 1) ≠ 0 := by
      push_cast
      nlinarith
    have h2 : ((M + 2).choose 2 : ℝ) = (M + 2 : ℕ) * ((M + 2 : ℕ) - 1) / 2 :=
      Nat.cast_choose_two ℝ _
    simp only [Fin.val_succ, Fin.val_zero, zero_add, Nat.reduceAdd]
    rw [Nat.cast_choose_two ℝ (k : ℕ), h2]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, div_one, mul_one]
    field_simp
    ring
  · intro i _
    rw [coeff_eq_zero_of_natDegree_lt (by simp; omega), zero_mul]

/-- Middle coefficient of a quadratic on `[low, low + width]` at formal degree `2`. -/
theorem restricted_middle (p : ℝ[X]) (low width : ℝ) :
    restricted 2 p low width 1 =
      p.coeff 0 + p.coeff 1 * low + p.coeff 2 * low ^ 2 +
        width * (p.coeff 1 + 2 * p.coeff 2 * low) / 2 := by
  simp [restricted, controls, restrictAxis, powers, Fin.sum_univ_three]
  ring

theorem half_square_eq : (2 * X - 1 : ℝ[X]) ^ 2 = C 4 * X ^ 2 + C (-4) * X + C 1 := by
  simp only [map_neg, map_one, map_ofNat]
  ring

theorem half_square_degree : ((2 * X - 1 : ℝ[X]) ^ 2).natDegree = 2 := by
  compute_degree!

theorem half_square_bernstein {N : ℕ} (hN : 2 ≤ N) (k : Fin (N + 1)) :
    bernstein N ((2 * X - 1) ^ 2) k = 1 - 4 * k / N + 4 * (k * (k - 1)) / (N * (N - 1)) := by
  rw [bernstein_quadratic hN half_square_degree.le, half_square_eq]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num
  ring

/-- F1 data: at the native degree `(2X - 1)^2` has coefficients `(1, -1, 1)`. -/
theorem half_square_native : bernstein 2 ((2 * X - 1) ^ 2) = ![1, -1, 1] := by
  funext k
  rw [half_square_bernstein le_rfl]
  fin_cases k <;> norm_num

theorem half_square_nonneg :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ((2 * X - 1 : ℝ[X]) ^ 2).eval u := by
  intro u _
  simp only [eval_pow]
  positivity

/-- F1 refuted: nonnegativity on `[0, 1]` does not give nonnegative native coefficients. -/
theorem native_refuted :
    ¬ ∀ p : ℝ[X], (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval u) →
      ∀ k, 0 ≤ bernstein p.natDegree p k := by
  intro h
  have h' := h _ half_square_nonneg
  revert h'
  rw [half_square_degree]
  intro h'
  have := h' 1
  rw [half_square_native] at this
  norm_num at this

/-- F2 data, even degree `2m`: the middle coefficient is `-1 / (2m - 1)`. -/
theorem elevation_even (m : ℕ) (hm : 1 ≤ m) :
    bernstein (2 * m) ((2 * X - 1) ^ 2) ⟨m, by omega⟩ = -1 / (2 * m - 1) := by
  rw [half_square_bernstein (by omega)]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (2 * m - 1 : ℝ) ≠ 0 := by linarith
  have h2 : (m : ℝ) ≠ 0 := by linarith
  have h3 : (2 * m * (2 * m - 1) : ℝ) ≠ 0 := mul_ne_zero (by positivity) h1
  have e1 : 4 * (m : ℝ) / (2 * m) = 2 := by
    rw [div_eq_iff (by positivity)]
    ring
  have e2 : 4 * ((m : ℝ) * (m - 1)) / (2 * m * (2 * m - 1)) = 2 * (m - 1) / (2 * m - 1) := by
    rw [div_eq_div_iff h3 h1]
    ring
  push_cast
  rw [e1, e2, eq_div_iff h1, add_mul, div_mul_cancel₀ _ h1]
  ring

/-- F2 data, odd degree `2m + 1`: coefficient `m` is `-1 / (2m + 1)`. -/
theorem elevation_odd (m : ℕ) (hm : 1 ≤ m) :
    bernstein (2 * m + 1) ((2 * X - 1) ^ 2) ⟨m, by omega⟩ = -1 / (2 * m + 1) := by
  rw [half_square_bernstein (by omega)]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (2 * m + 1 : ℝ) ≠ 0 := by linarith
  have h2 : (m : ℝ) ≠ 0 := by linarith
  push_cast
  field_simp
  ring

/-- F2 refuted by computation: every elevation degree leaves a negative coefficient. -/
theorem elevation_refuted (N : ℕ) (hN : 2 ≤ N) :
    ∃ k, bernstein N ((2 * X - 1) ^ 2) k < 0 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' N
  · refine ⟨⟨m, by omega⟩, ?_⟩
    rw [elevation_even m (by omega)]
    have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    apply div_neg_of_neg_of_pos (by norm_num)
    linarith
  · refine ⟨⟨m, by omega⟩, ?_⟩
    rw [elevation_odd m (by omega)]
    apply div_neg_of_neg_of_pos (by norm_num)
    positivity

/-- A nonzero polynomial with a root in `(0, 1)` has a negative Bernstein coefficient on
`[0, 1]` at every admissible formal degree. -/
theorem bernstein_negative_of_root {N : ℕ} {p : ℝ[X]} (hp : p ≠ 0) (hN : p.natDegree ≤ N)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hroot : p.eval r = 0) :
    ∃ k, bernstein N p k < 0 := by
  rw [← restricted_unit]
  exact negative_of_interior_root hp hN one_pos (by simpa using hr) hroot

theorem half_square_ne_zero : (2 * X - 1 : ℝ[X]) ^ 2 ≠ 0 := by
  intro h
  have := congrArg (eval 0) h
  norm_num at this

/-- F2 refuted again, from T2 and the root `1 / 2`. -/
theorem elevation_refuted_of_root (N : ℕ) (hN : 2 ≤ N) :
    ∃ k, bernstein N ((2 * X - 1) ^ 2) k < 0 :=
  bernstein_negative_of_root half_square_ne_zero (half_square_degree.trans_le hN)
    (r := 1 / 2) ⟨by norm_num, by norm_num⟩ (by norm_num)

/-- F2 refuted as a hypothesis. -/
theorem elevation_hypothesis_refuted :
    ¬ ∀ p : ℝ[X], (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval u) →
      ∃ N, p.natDegree ≤ N ∧ ∀ k, 0 ≤ bernstein N p k := by
  intro h
  obtain ⟨N, hN, hk⟩ := h _ half_square_nonneg
  rw [half_square_degree] at hN
  obtain ⟨k, hk'⟩ := elevation_refuted N hN
  exact (hk k).not_gt hk'

/-- F3, general form: a nonzero polynomial with a non-dyadic root in `(0, 1)` has, for every
finite list of dyadic leaves covering `[0, 1]` and every admissible formal degree, a leaf
with a negative coefficient. Nonnegativity of `p` is not needed. -/
theorem subdivision_refuted {p : ℝ[X]} (hp : p ≠ 0) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hroot : p.eval r = 0) (hdyadic : ∀ j d : ℕ, r ≠ j / 2 ^ d) {leaves : List Leaf}
    (hcover : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∃ l ∈ leaves, u ∈ Set.Icc l.low l.high)
    {N : ℕ} (hN : p.natDegree ≤ N) :
    ∃ l ∈ leaves, ∃ k, restricted N p l.low l.width k < 0 := by
  obtain ⟨l, hl, hrl⟩ := hcover r ⟨hr.1.le, hr.2.le⟩
  have hlow : l.low ≠ r := fun h => hdyadic l.index l.depth h.symm
  have hhigh : l.high ≠ r := by
    rw [Leaf.high_eq]
    intro h
    exact hdyadic (l.index + 1) l.depth (by rw [← h]; push_cast; ring)
  exact ⟨l, hl, negative_of_interior_root hp hN l.width_pos
    ⟨lt_of_le_of_ne hrl.1 hlow, lt_of_le_of_ne hrl.2 hhigh.symm⟩ hroot⟩

theorem third_not_dyadic (j d : ℕ) : (1 / 3 : ℝ) ≠ j / 2 ^ d := by
  intro h
  have h' : ((2 ^ d : ℕ) : ℝ) = ((3 * j : ℕ) : ℝ) := by
    push_cast
    field_simp at h
    linarith
  have h'' : 2 ^ d = 3 * j := by exact_mod_cast h'
  have h3 : 3 ∣ 2 ^ d := ⟨j, h''⟩
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
  omega

theorem third_square_ne_zero : (3 * X - 1 : ℝ[X]) ^ 2 ≠ 0 := by
  intro h
  have := congrArg (eval 0) h
  norm_num at this

theorem third_square_degree : ((3 * X - 1 : ℝ[X]) ^ 2).natDegree ≤ 2 := by
  compute_degree

/-- F3 refuted on `(3X - 1)^2`: no dyadic covering, at any admissible formal degree. -/
theorem third_refuted {leaves : List Leaf}
    (hcover : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∃ l ∈ leaves, u ∈ Set.Icc l.low l.high)
    {N : ℕ} (hN : 2 ≤ N) :
    ∃ l ∈ leaves, ∃ k, restricted N ((3 * X - 1) ^ 2) l.low l.width k < 0 :=
  subdivision_refuted third_square_ne_zero (r := 1 / 3) ⟨by norm_num, by norm_num⟩
    (by norm_num) third_not_dyadic hcover (third_square_degree.trans hN)

/-- F3 refuted as a hypothesis, for tilings and the weakest leaf test. -/
theorem subdivision_hypothesis_refuted :
    ¬ ∀ p : ℝ[X], p ≠ 0 → (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval u) →
      ∃ (leaves : List Leaf) (N : ℕ), DyadicTiling leaves ∧ p.natDegree ≤ N ∧
        ∀ l ∈ leaves, ∀ k, 0 ≤ restricted N p l.low l.width k := by
  intro h
  obtain ⟨leaves, N, ht, hN, hk⟩ := h _ third_square_ne_zero (fun u _ => by
    simp only [eval_pow]
    positivity)
  have hN2 : 2 ≤ N := by
    have : ((3 * X - 1 : ℝ[X]) ^ 2).natDegree = 2 := by compute_degree!
    omega
  obtain ⟨l, hl, k, hneg⟩ := third_refuted ht.covers hN2
  exact (hk l hl k).not_gt hneg

theorem root_half_irrational : Irrational (Real.sqrt 2 / 2) :=
  irrational_sqrt_two.div_natCast (by norm_num)

theorem root_half_mem : Real.sqrt 2 / 2 ∈ Set.Ioo (0 : ℝ) 1 := by
  have h2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor
  · positivity
  · linarith

theorem root_half_root : ((2 * X ^ 2 - 1 : ℝ[X]) ^ 2).eval (Real.sqrt 2 / 2) = 0 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [eval_pow, eval_sub, eval_mul, eval_ofNat, eval_X, eval_one]
  rw [div_pow, h]
  norm_num

theorem irrational_square_ne_zero : (2 * X ^ 2 - 1 : ℝ[X]) ^ 2 ≠ 0 := by
  intro h
  have := congrArg (eval 0) h
  norm_num at this

/-- F4 refuted on `(2X^2 - 1)^2`: no covering by intervals with rational ends and positive
widths passes even the weakest leaf test, at any admissible formal degree. -/
theorem rational_refuted {cover : List (ℚ × ℚ)} (hwidth : ∀ c ∈ cover, 0 < c.2)
    (hcover : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∃ c ∈ cover, u ∈ Set.Icc (c.1 : ℝ) (c.1 + c.2))
    {N : ℕ} (hN : 4 ≤ N) :
    ∃ c ∈ cover, ∃ k, restricted N ((2 * X ^ 2 - 1) ^ 2) c.1 c.2 k < 0 := by
  have hr := root_half_mem
  obtain ⟨c, hc, hrc⟩ := hcover _ ⟨hr.1.le, hr.2.le⟩
  have hlow : (c.1 : ℝ) ≠ Real.sqrt 2 / 2 := (root_half_irrational.ne_rat c.1).symm
  have hhigh : (c.1 : ℝ) + c.2 ≠ Real.sqrt 2 / 2 := by
    have := root_half_irrational.ne_rat (c.1 + c.2)
    push_cast at this
    exact this.symm
  have hdeg : ((2 * X ^ 2 - 1 : ℝ[X]) ^ 2).natDegree ≤ N := by
    have : ((2 * X ^ 2 - 1 : ℝ[X]) ^ 2).natDegree ≤ 4 := by compute_degree
    omega
  exact ⟨c, hc, negative_of_interior_root irrational_square_ne_zero hdeg
    (by exact_mod_cast hwidth c hc)
    ⟨lt_of_le_of_ne hrc.1 hlow, lt_of_le_of_ne hrc.2 hhigh.symm⟩ root_half_root⟩

/-- F4 refuted as a hypothesis: rational split points do not replace the squared factor. -/
theorem rational_hypothesis_refuted :
    ¬ ∀ p : ℝ[X], p ≠ 0 → (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval u) →
      ∃ (cover : List (ℚ × ℚ)) (N : ℕ), (∀ c ∈ cover, 0 < c.2) ∧
        (∀ u ∈ Set.Icc (0 : ℝ) 1, ∃ c ∈ cover, u ∈ Set.Icc (c.1 : ℝ) (c.1 + c.2)) ∧
        p.natDegree ≤ N ∧ ∀ c ∈ cover, ∀ k, 0 ≤ restricted N p c.1 c.2 k := by
  intro h
  obtain ⟨cover, N, hw, hc, hN, hk⟩ := h _ irrational_square_ne_zero (fun u _ => by
    simp only [eval_pow]
    positivity)
  have hN4 : 4 ≤ N := by
    have : ((2 * X ^ 2 - 1 : ℝ[X]) ^ 2).natDegree = 4 := by compute_degree!
    omega
  obtain ⟨c, hcm, k, hneg⟩ := rational_refuted hw hc hN4
  exact (hk c hcm k).not_gt hneg

/-- The squared factor closes F4: `s = 2X^2 - 1`, `h = 1`, one leaf at degree `0`. -/
def irrationalSquareCertificate : Certificate where
  scale := 1
  alpha := 0
  beta := 0
  square := 2 * X ^ 2 - 1
  cofactor := 1
  degree := 0
  leaves := [⟨0, 0⟩]

theorem irrationalSquareCertificate_valid :
    irrationalSquareCertificate.Valid ((2 * X ^ 2 - 1) ^ 2) where
  scale_pos := one_pos
  factor := by simp [irrationalSquareCertificate]
  degree_le := by simp [irrationalSquareCertificate]
  tiling := by
    simp [irrationalSquareCertificate, DyadicTiling, Contiguous, Leaf.high, Leaf.low,
      Leaf.width]
  leaves_pass := by
    intro l hl
    simp only [irrationalSquareCertificate, List.mem_singleton] at hl
    subst hl
    simp [irrationalSquareCertificate, LeafPositive, Passes, restricted, controls,
      restrictAxis, powers]

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.half_square_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.half_square_native

/-- info: 'Navier.Semantics.UnitSign.native_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.native_refuted

/-- info: 'Navier.Semantics.UnitSign.elevation_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.elevation_even

/-- info: 'Navier.Semantics.UnitSign.elevation_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.elevation_odd

/-- info: 'Navier.Semantics.UnitSign.elevation_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.elevation_refuted

/-- info: 'Navier.Semantics.UnitSign.elevation_refuted_of_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.elevation_refuted_of_root

/-- info: 'Navier.Semantics.UnitSign.elevation_hypothesis_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.elevation_hypothesis_refuted

/-- info: 'Navier.Semantics.UnitSign.subdivision_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.subdivision_refuted

/-- info: 'Navier.Semantics.UnitSign.third_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.third_refuted

/-- info: 'Navier.Semantics.UnitSign.subdivision_hypothesis_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.subdivision_hypothesis_refuted

/-- info: 'Navier.Semantics.UnitSign.rational_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.rational_refuted

/-- info: 'Navier.Semantics.UnitSign.rational_hypothesis_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.rational_hypothesis_refuted

/-- info: 'Navier.Semantics.UnitSign.irrationalSquareCertificate_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.irrationalSquareCertificate_valid
