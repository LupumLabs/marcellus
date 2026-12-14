import Navier.Semantics.UnitSign.Curvature
import Navier.Semantics.UnitSign.DepthLower
import Navier.Semantics.UnitSign.Greedy

/-! Boundary cases for the leaf test and the depth bound around a dyadic anchor.

(i) The least leaf count at the native degree is not a function of the root set and the degree:
`q = 5X^2 - 5X + 2`, `g = 1 + X`; `q g^3` passes on `[0, 1]` at degree `5`, `q^2 g` does not and
its two halves do. One elevation step repairs it: `q^2 g` passes on `[0, 1]` at degree `6`.

(ii) A deep pair need not cost leaves: `A^2 (2X - 1)^2 + 1`, real `A > 1`, has the root
`1/2 + i / (2A)` and least leaf count exactly `2` at the native degree `2`; at higher formal
degree it can be `1` (`curvature_elevated`).

(iii) The endpoint exception: for `X^m + (4X - 1)^2` and `R ≥ m ≥ 2` the two depth-two cells
beside `1/4` pass at formal degree `R`, and a three-leaf tiling of depth two is accepted
uniformly in `m`: a dyadic anchor of tiny value and large curvature forces no growing depth
(H2). For odd `A ≥ 3` the repaired bound `2 A^m ≤ 2^(m + 2D)` at the native degree `R = m` is
the landed `dip_leaf_native`; W1 gives `2 A^m ≤ R (R - 1) 4^D` at every formal degree `R ≥ m`
(`dip_leaf_curvature`), sharper than the landed `A^m ≤ 3 R^2 4^D` (`dip_leaf_elevated`). -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial BernsteinEnclosure DepthLower Curvature

set_option autoImplicit false

noncomputable section

namespace LowerFamilies

/-- A root cell that fails forces at least two leaves at that formal degree. -/
theorem two_le_length {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) (hroot : ¬ Passes N p 0 1)
    {leaves : List Leaf} (ht : DyadicTiling leaves) (hacc : ∀ l ∈ leaves, LeafPositive N p l) :
    2 ≤ leaves.length := by
  obtain ⟨hfin, hlen, -⟩ := accepting_length hN ht hacc
  have hmem : (⟨0, 0⟩ : Leaf) ∈ Greedy.Rejected N p :=
    ⟨by simp, by simpa [LeafPositive, Leaf.low, Leaf.width] using hroot⟩
  have := (Set.ncard_pos hfin).mpr ⟨_, hmem⟩
  omega

theorem halves_low_width :
    (⟨1, 0⟩ : Leaf).low = 0 ∧ (⟨1, 0⟩ : Leaf).width = 1 / 2 ∧
      (⟨1, 1⟩ : Leaf).low = 1 / 2 ∧ (⟨1, 1⟩ : Leaf).width = 1 / 2 := by
  simp [Leaf.low, Leaf.width]

/-- The two root sets agree: every complex root of one product is a root of the other. -/
theorem same_roots (z : ℂ) :
    (((5 * X ^ 2 - 5 * X + 2) * (1 + X) ^ 3 : ℝ[X]).map (algebraMap ℝ ℂ)).eval z = 0 ↔
      (((5 * X ^ 2 - 5 * X + 2) ^ 2 * (1 + X) : ℝ[X]).map (algebraMap ℝ ℂ)).eval z = 0 := by
  simp only [Polynomial.map_mul, Polynomial.map_pow, eval_mul, eval_pow, mul_eq_zero,
    pow_eq_zero_iff (two_ne_zero), ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    pow_eq_zero_iff]

theorem multQ_natDegree : ((5 * X ^ 2 - 5 * X + 2) * (1 + X) ^ 3 : ℝ[X]).natDegree = 5 := by
  compute_degree!

theorem multP_natDegree : ((5 * X ^ 2 - 5 * X + 2) ^ 2 * (1 + X) : ℝ[X]).natDegree = 5 := by
  compute_degree!

theorem multQ_restricted :
    restricted 5 ((5 * X ^ 2 - 5 * X + 2) * (1 + X) ^ 3) 0 1 = ![2, 11/5, 2, 8/5, 16/5, 16] := by
  refine restricted_eq_of_expansion multQ_natDegree.le ?_
  apply Polynomial.funext
  intro x
  simp [Fin.sum_univ_six, bernsteinPolynomial, Nat.choose]
  ring

theorem multP_restricted :
    restricted 5 ((5 * X ^ 2 - 5 * X + 2) ^ 2 * (1 + X)) 0 1 =
      ![4, 4/5, 1/10, 7/5, -4/5, 8] := by
  refine restricted_eq_of_expansion multP_natDegree.le ?_
  apply Polynomial.funext
  intro x
  simp [Fin.sum_univ_six, bernsteinPolynomial, Nat.choose]
  ring

theorem multP_restricted_six :
    restricted 6 ((5 * X ^ 2 - 5 * X + 2) ^ 2 * (1 + X)) 0 1 =
      ![4, 4/3, 1/3, 3/4, 2/3, 2/3, 8] := by
  refine restricted_eq_of_expansion (multP_natDegree.trans_le (by norm_num)) ?_
  apply Polynomial.funext
  intro x
  simp [Fin.sum_univ_seven, bernsteinPolynomial, Nat.choose]
  ring

theorem multP_left :
    restricted 5 ((5 * X ^ 2 - 5 * X + 2) ^ 2 * (1 + X)) 0 (1 / 2) =
      ![4, 12/5, 57/40, 81/80, 63/80, 27/32] := by
  refine restricted_eq_of_expansion multP_natDegree.le ?_
  apply Polynomial.funext
  intro x
  simp [Fin.sum_univ_six, bernsteinPolynomial, Nat.choose]
  ring

theorem multP_right :
    restricted 5 ((5 * X ^ 2 - 5 * X + 2) ^ 2 * (1 + X)) (1 / 2) (1 / 2) =
      ![27/32, 9/10, 99/80, 39/20, 18/5, 8] := by
  refine restricted_eq_of_expansion multP_natDegree.le ?_
  apply Polynomial.funext
  intro x
  simp [Fin.sum_univ_six, bernsteinPolynomial, Nat.choose]
  ring

/-- A vector of explicit positive entries passes. -/
theorem passes_of_restricted {N : ℕ} {p : ℝ[X]} {l w : ℝ} {b : Fin (N + 1) → ℝ}
    (h : restricted N p l w = b) (hb : ∀ k, 0 < b k) : Passes N p l w := by
  rw [Passes, h]
  exact ⟨fun k => (hb k).le, hb 0, hb (Fin.last N)⟩

end LowerFamilies

open LowerFamilies

/-- W3 (i): multiplicity matters. `q g^3` and `q^2 g`, `q = 5X^2 - 5X + 2`, `g = 1 + X`, have
degree `5`, the same complex roots and are positive on `[0, 1]`. At the native degree `5` the
interval `[0, 1]` passes for `q g^3` (one leaf) and fails for `q^2 g`, whose halves pass (least
count two); at degree `6` the interval passes for `q^2 g` as well. -/
theorem multiplicity_matters :
    ((5 * X ^ 2 - 5 * X + 2) * (1 + X) ^ 3 : ℝ[X]).natDegree = 5 ∧
      ((5 * X ^ 2 - 5 * X + 2) ^ 2 * (1 + X) : ℝ[X]).natDegree = 5 ∧
      (∀ z : ℂ,
        (((5 * X ^ 2 - 5 * X + 2) * (1 + X) ^ 3 : ℝ[X]).map (algebraMap ℝ ℂ)).eval z = 0 ↔
        (((5 * X ^ 2 - 5 * X + 2) ^ 2 * (1 + X) : ℝ[X]).map (algebraMap ℝ ℂ)).eval z = 0) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1,
        0 < ((5 * X ^ 2 - 5 * X + 2) * (1 + X) ^ 3 : ℝ[X]).eval u ∧
          0 < ((5 * X ^ 2 - 5 * X + 2) ^ 2 * (1 + X) : ℝ[X]).eval u) ∧
      Passes 5 ((5 * X ^ 2 - 5 * X + 2) * (1 + X) ^ 3) 0 1 ∧
      ¬ Passes 5 ((5 * X ^ 2 - 5 * X + 2) ^ 2 * (1 + X)) 0 1 ∧
      (∀ l ∈ [(⟨1, 0⟩ : Leaf), ⟨1, 1⟩],
        LeafPositive 5 ((5 * X ^ 2 - 5 * X + 2) ^ 2 * (1 + X)) l) ∧
      (∀ leaves : List Leaf, DyadicTiling leaves →
        (∀ l ∈ leaves, LeafPositive 5 ((5 * X ^ 2 - 5 * X + 2) ^ 2 * (1 + X)) l) →
          2 ≤ leaves.length) ∧
      Passes 6 ((5 * X ^ 2 - 5 * X + 2) ^ 2 * (1 + X)) 0 1 := by
  have hroot : ¬ Passes 5 ((5 * X ^ 2 - 5 * X + 2) ^ 2 * (1 + X)) 0 1 := by
    intro h
    have := h.1 4
    have e : (![4, 4/5, 1/10, 7/5, -4/5, 8] : Fin 6 → ℝ) 4 = -4 / 5 := rfl
    rw [multP_restricted, e] at this
    norm_num at this
  obtain ⟨h1, h2, h3, h4⟩ := halves_low_width
  refine ⟨multQ_natDegree, multP_natDegree, same_roots, fun u hu => ?_,
    passes_of_restricted multQ_restricted (by intro k; fin_cases k <;> norm_num), hroot, ?_,
    fun leaves ht hacc => two_le_length multP_natDegree.le hroot ht hacc,
    passes_of_restricted multP_restricted_six (by intro k; fin_cases k <;> norm_num)⟩
  · have hq : 0 < 5 * u ^ 2 - 5 * u + 2 := by nlinarith [sq_nonneg (u - 1 / 2)]
    have hg : 0 < 1 + u := by linarith [hu.1]
    simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_ofNat, eval_one]
    exact ⟨by positivity, by positivity⟩
  · intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · rw [LeafPositive, h1, h2]
      exact passes_of_restricted multP_left (by intro k; fin_cases k <;> norm_num)
    · rw [LeafPositive, h3, h4]
      exact passes_of_restricted multP_right (by intro k; fin_cases k <;> norm_num)

/-- W3 (ii): a deep pair need not cost leaves. For real `A > 1`, `p = A^2 (2X - 1)^2 + 1`
vanishes at `1/2 + i / (2A)`, fails on `[0, 1]` at its native degree `2` and passes on both
halves: its least native leaf count is exactly `2` for every such `A`, although the imaginary
part `1 / (2A)` of its upper root is arbitrarily small. -/
theorem deep_pair_two_leaves {A : ℝ} (hA1 : 1 < A) :
    ((C (A ^ 2) * (2 * X - 1) ^ 2 + 1 : ℝ[X]).map (algebraMap ℝ ℂ)).eval
        (1 / 2 + Complex.I / (2 * A)) = 0 ∧
      ¬ Passes 2 (C (A ^ 2) * (2 * X - 1) ^ 2 + 1) 0 1 ∧
      (∀ l ∈ [(⟨1, 0⟩ : Leaf), ⟨1, 1⟩],
        LeafPositive 2 (C (A ^ 2) * (2 * X - 1) ^ 2 + 1) l) ∧
      (∀ leaves : List Leaf, DyadicTiling leaves →
        (∀ l ∈ leaves, LeafPositive 2 (C (A ^ 2) * (2 * X - 1) ^ 2 + 1) l) →
          2 ≤ leaves.length) := by
  have hdeg : (C (A ^ 2) * (2 * X - 1) ^ 2 + 1 : ℝ[X]).natDegree ≤ 2 := by compute_degree
  have hA : 1 < A ^ 2 := by nlinarith
  have hA0 : A ≠ 0 := by positivity
  have hroot : ¬ Passes 2 (C (A ^ 2) * (2 * X - 1) ^ 2 + 1) 0 1 := by
    intro h
    have e : restricted 2 (C (A ^ 2) * (2 * X - 1) ^ 2 + 1) 0 1 =
        ![A ^ 2 + 1, 1 - A ^ 2, A ^ 2 + 1] := by
      refine restricted_eq_of_expansion hdeg ?_
      apply Polynomial.funext
      intro x
      simp [Fin.sum_univ_three, bernsteinPolynomial]
      ring
    have := h.1 1
    have e1 : (![A ^ 2 + 1, 1 - A ^ 2, A ^ 2 + 1] : Fin 3 → ℝ) 1 = 1 - A ^ 2 := rfl
    rw [e, e1] at this
    linarith
  obtain ⟨h1, h2, h3, h4⟩ := halves_low_width
  refine ⟨?_, hroot, ?_, fun leaves ht hacc => two_le_length hdeg hroot ht hacc⟩
  · have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA0
    have hz : (2 : ℂ) * (1 / 2 + Complex.I / (2 * A)) - 1 = Complex.I / A := by
      field_simp
      ring
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_ofNat, map_X, Polynomial.map_one, eval_add, eval_mul,
      eval_C, eval_pow, eval_sub, eval_ofNat, eval_X, eval_one]
    rw [hz]
    simp only [Complex.coe_algebraMap, Complex.ofReal_pow, div_pow, Complex.I_sq]
    field_simp
    ring
  · intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · rw [LeafPositive, h1, h2]
      refine passes_of_restricted (b := ![A ^ 2 + 1, 1, 1]) ?_ ?_
      · refine restricted_eq_of_expansion hdeg ?_
        apply Polynomial.funext
        intro x
        simp [Fin.sum_univ_three, bernsteinPolynomial]
        ring
      · intro k
        have hA2 : 0 < A ^ 2 + 1 := by positivity
        fin_cases k <;> simp [hA2]
    · rw [LeafPositive, h3, h4]
      refine passes_of_restricted (b := ![1, 1, A ^ 2 + 1]) ?_ ?_
      · refine restricted_eq_of_expansion hdeg ?_
        apply Polynomial.funext
        intro x
        simp [Fin.sum_univ_three, bernsteinPolynomial]
        ring
      · intro k
        have hA2 : 0 < A ^ 2 + 1 := by positivity
        fin_cases k <;> simp [hA2]

namespace LowerFamilies

/-- The dip at the dyadic anchor `1/4`. -/
abbrev dyadicDip (m : ℕ) : ℝ[X] := X ^ m + (C (4 : ℝ) * X - 1) ^ 2

theorem dyadicDip_eq (m : ℕ) : dyadicDip m = dipR m 4 := by
  simp [dyadicDip, dipR]

/-- The second derivative of a dip at any point: `m (m - 1) u^(m - 2) + 2 A^2`, `m = n + 2`. -/
theorem dip_second (n : ℕ) (A u : ℝ) :
    (derivative (derivative (X ^ (n + 2) + (C A * X - 1) ^ 2 : ℝ[X]))).eval u =
      ((n : ℝ) + 2) * (n + 1) * u ^ n + 2 * A ^ 2 := by
  simp only [derivative_add, derivative_pow, derivative_mul, derivative_C, derivative_X,
    derivative_sub, derivative_one]
  simp
  ring

end LowerFamilies

/-- W3 (iii) and H2: the endpoint exception. For every `m ≥ 2` and every formal degree
`R ≥ m`, the dyadic tiling `[0, 1/4], [1/4, 1/2], [1/2, 1]` passes for `X^m + (4X - 1)^2`,
although the value at the dyadic anchor `1/4` is `(1/4)^m` and the second derivative there is
at least `32`. -/
theorem dyadic_anchor_cells {m R : ℕ} (hm : 2 ≤ m) (hR : m ≤ R) :
    DyadicTiling [(⟨2, 0⟩ : Leaf), ⟨2, 1⟩, ⟨1, 1⟩] ∧
      (∀ l ∈ [(⟨2, 0⟩ : Leaf), ⟨2, 1⟩, ⟨1, 1⟩],
        LeafPositive R (X ^ m + (C (4 : ℝ) * X - 1) ^ 2) l) ∧
      (X ^ m + (C (4 : ℝ) * X - 1) ^ 2 : ℝ[X]).eval (1 / 4) = (1 / 4) ^ m ∧
      32 ≤
        (derivative (derivative (X ^ m + (C (4 : ℝ) * X - 1) ^ 2 : ℝ[X]))).eval (1 / 4) := by
  have hdeg := dipR_degree hm 4
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by simp [Leaf.low], ?_, ?_, ?_⟩ <;>
      norm_num [Contiguous, Leaf.high, Leaf.low, Leaf.width]
  · intro l hl
    rw [← dyadicDip, dyadicDip_eq]
    refine passes_mono hdeg hR (dipR_far hm 4 (by simp [Leaf.low]; positivity)
      l.width_pos.le ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> norm_num [Leaf.low, Leaf.width]
  · simp
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    rw [dip_second]
    have : (0 : ℝ) ≤ ((n : ℝ) + 2) * (n + 1) * (1 / 4) ^ n := by positivity
    linarith

/-- H2: W2 needs a non-dyadic anchor. The odd-anchor law of `curvature_odd` fails for the
power-of-two denominator `v = 4`: at `m = R = 3`, the cell `[0, 1/4]` passes for `X^3 + (4X - 1)^2`
and holds `1/4 = 1/v`, `v = 4 ∤ 1`, yet `|p''(1/4)| > R (R - 1) p(1/4) v^2 4^depth`. -/
theorem dyadic_anchor_refuted :
    ¬ ∀ (R : ℕ) (p : ℝ[X]) (l : Leaf) (c v : ℕ), p.natDegree ≤ R →
      (∀ k, 0 ≤ restricted R p l.low l.width k) → ¬ v ∣ c →
        (c : ℝ) / v ∈ Set.Icc l.low l.high →
          |(derivative (derivative p)).eval ((c : ℝ) / v)| ≤
            R * (R - 1) * p.eval ((c : ℝ) / v) * v ^ 2 * 4 ^ l.depth := by
  intro h
  obtain ⟨-, hpass, -, -⟩ := dyadic_anchor_cells (m := 3) (R := 3) (by norm_num) le_rfl
  have hl := hpass ⟨2, 0⟩ (by simp)
  have := h 3 (X ^ 3 + (C (4 : ℝ) * X - 1) ^ 2) ⟨2, 0⟩ 1 4 (dipR_degree (by norm_num) 4)
    hl.1 (by norm_num) (by norm_num [Leaf.low, Leaf.high, Leaf.width])
  rw [show (X ^ 3 + (C (4 : ℝ) * X - 1) ^ 2 : ℝ[X]) = X ^ (1 + 2) + (C 4 * X - 1) ^ 2 from rfl,
    dip_second] at this
  norm_num at this

/-- W3 (iii) at every formal degree, from W1: a cell of depth `D` holding `1/A`, `A ≥ 3` odd,
that passes for `X^m + (A X - 1)^2` at degree `R ≥ m ≥ 2` has `2 A^m ≤ R (R - 1) 4^D`. The
native form `2 A^m ≤ 2^(m + 2D)` is the landed `dip_leaf_native`. -/
theorem dip_leaf_curvature {m A R : ℕ} (hm : 2 ≤ m) (hmR : m ≤ R) (hA : 3 ≤ A)
    (hodd : Odd A) (l : Leaf) (hx : (1 / A : ℝ) ∈ Set.Icc l.low l.high)
    (h : LeafPositive R (X ^ m + (C (A : ℝ) * X - 1) ^ 2) l) :
    2 * (A : ℝ) ^ m ≤ R * (R - 1) * 4 ^ l.depth := by
  have hdeg := (dipR_degree hm A).trans hmR
  have hA0 : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
  have hndvd : ¬ A ∣ 1 := by
    intro hd
    have := Nat.le_of_dvd one_pos hd
    omega
  have key := curvature_odd (c := 1) hdeg h.1 hodd hndvd (by simpa using hx)
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  simp only [Nat.cast_one] at key
  rw [dip_second, dipR_eval] at key
  have hval : (1 / (A : ℝ)) ^ (n + 2) + (A * (1 / A) - 1) ^ 2 = (1 / (A : ℝ)) ^ (n + 2) := by
    field_simp
    ring
  rw [hval] at key
  have hpos : (0 : ℝ) ≤ ((n : ℝ) + 2) * (n + 1) * (1 / A) ^ n := by positivity
  rw [abs_of_nonneg (by positivity)] at key
  have hAm : (0 : ℝ) < (A : ℝ) ^ (n + 2) := by positivity
  have hinv : (1 / (A : ℝ)) ^ (n + 2) * A ^ (n + 2) = 1 := by
    rw [← mul_pow, one_div_mul_cancel hA0.ne', one_pow]
  have e : (R : ℝ) * (R - 1) * (1 / (A : ℝ)) ^ (n + 2) * A ^ 2 * 4 ^ l.depth *
      A ^ (n + 2) = R * (R - 1) * 4 ^ l.depth * A ^ 2 := by
    calc
      _ = R * (R - 1) * 4 ^ l.depth * A ^ 2 * ((1 / (A : ℝ)) ^ (n + 2) * A ^ (n + 2)) := by
        ring
      _ = _ := by rw [hinv, mul_one]
  have h2 : 2 * (A : ℝ) ^ 2 * A ^ (n + 2) ≤ R * (R - 1) * 4 ^ l.depth * A ^ 2 := by
    rw [← e]
    exact mul_le_mul_of_nonneg_right (by linarith) hAm.le
  have hA2 : (0 : ℝ) < A ^ 2 := by positivity
  nlinarith

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.multiplicity_matters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.multiplicity_matters

/-- info: 'Navier.Semantics.UnitSign.deep_pair_two_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.deep_pair_two_leaves

/-- info: 'Navier.Semantics.UnitSign.dyadic_anchor_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.dyadic_anchor_cells

/-- info: 'Navier.Semantics.UnitSign.dyadic_anchor_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.dyadic_anchor_refuted

/-- info: 'Navier.Semantics.UnitSign.dip_leaf_curvature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.dip_leaf_curvature
