import Navier.Stokes3Analytic.DefectRecord
import Navier.Stokes3Analytic.Lattice
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Jensen

/-! The per-cell Bernstein defect specification of `bernstein/defect.rs`.

On cell `c` of a decoded record `B` every coefficient of the defect
`r = v_t + nu A v + Pi B(v, v) - g` is a degree-12 Bernstein polynomial in the cell coordinate.
Its integer parts, each times `C(12, j)`, are plain `Finset` sums over the record, in the
kernel's conventions (`kernel.rs` `cell`):

* `Z c l j a = sum_(p + q = l) sum_(i + k = j) d_(p,q,i) y_(q,k,a)` over the ordered signed pairs
  of `pairOk` (not parallel, positive sum), `y = ± C(6, k) m`, `d = n(q) . y_p`;
* `Zp = |n|^2 Z - n (n . Z)`, the projection times `|n|^2`;
* `T = sum_k C(5, k) C(7, j - k) (m_(k+1) - m_k)` (`derivative`) and
  `E = sum_(i+k=j) C(6, i) C(6, k) m_i - C(12, j) U` (`elevation`), `U` control `0` of cell `0`,
  summed over the rows equal to `l`.

The real coefficient is `rcoef = sigma ((6/h) T + nu pi^2 |n|^2/D^2 E)/C(12, j) +
pi sigma^2/(D |n|^2 C(12, j)) Zp`, `sigma = 2^e/d`, which is `sigma x/C(12, j)` for the slot
`x = Zp pi sigma/(D |n|^2) + T (6/h) + E nu pi^2 |n|^2/D^2` of `cell_bound`. `DefectSpec B c` is
the inequality that the Rust test `eps_up <= eps_c` realises: `eps_c >= 0` and, for every `j`,
`2 |T| sum_(l in Out) sum_a rcoef^2 <= eps_c^2`. `defect_sup_of_spec` turns it into the bound on
the whole cell: by the partition of unity and Jensen, `2 |T| sum ||sum_j B_j^12(s) rcoef_j||^2 <=
eps_c^2` for `s` in `[0, 1]`.

Two packages. `outputs_cover`: every `l` outside `Out` (the rows and the admitted pair sums) has
zero coefficients, a fact about the definitions. `parallel_zero`: a parallel pair has
`n(q) . m_p = 0` when `m_p` is solenoidal and `p ≠ 0`; `dd_eq_zero_of_parallel` lifts it to the
record under `solOk` and nonzero rows, the hypotheses that depend on the record. -/

namespace Navier.Stokes3Analytic.BernsteinDefect

open Finset Lattice

/-! ### Bernstein algebra -/

/-- `C(12, j)` times the coefficients of `sum_k (m_(k+1) - m_k) B_k^5`, elevated by seven. -/
def derivT (m : ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ k ∈ range 6, ∑ t ∈ range 8, if k + t = j then b5 k * b7 t * (m (k + 1) - m k) else 0

/-- `C(12, j)` times the coefficients of `sum_i m_i B_i^6`, elevated by six. -/
def elev (m : ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ range 7, ∑ k ∈ range 7, if i + k = j then b6 i * b6 k * m i else 0

theorem b5_eq : ∀ k < 6, b5 k = Nat.choose 5 k := by decide

theorem b6_eq : ∀ k < 7, b6 k = Nat.choose 6 k := by decide

theorem b7_eq : ∀ k < 8, b7 k = Nat.choose 7 k := by decide

theorem b12_eq : ∀ k < 13, b12 k = Nat.choose 12 k := by decide

theorem b12_pos : ∀ k < 13, 0 < b12 k := by decide

namespace BRecord

variable (B : BRecord)

/-! ### Integer coefficients -/

/-- `C(12, j)` times the `B_j^12` coefficient of `(n(q) . b_p) b_q`, component `a`, scaled. -/
def conv (c p q j a : ℕ) : ℤ :=
  ∑ i ∈ range 7, ∑ k ∈ range 7, if i + k = j then B.dd c p q i * B.y c q k a else 0

/-- The convolution at output `l` over the admitted ordered signed pairs. -/
def Z (c : ℕ) (l : Z3) (j a : ℕ) : ℤ :=
  ∑ p ∈ range (2 * B.R), ∑ q ∈ range (2 * B.R),
    if B.pairOk p q = true ∧ add3 (B.sig p) (B.sig q) = l then B.conv c p q j a else 0

/-- `|n|^2 Pi_l Z = |n|^2 Z - n (n . Z)`. -/
def Zp (c : ℕ) (l : Z3) (j a : ℕ) : ℤ :=
  nn l * B.Z c l j a - cmp (wave l) a * ∑ b ∈ range 3, cmp (wave l) b * B.Z c l j b

/-- The derivative part, over the rows equal to `l`. -/
def T (c : ℕ) (l : Z3) (j a : ℕ) : ℤ :=
  ∑ r ∈ range B.R, if B.row r = l then derivT (fun k => B.mant c k r a) j else 0

/-- The elevated `m - U`, over the rows equal to `l`. -/
def E (c : ℕ) (l : Z3) (j a : ℕ) : ℤ :=
  ∑ r ∈ range B.R,
    if B.row r = l then elev (fun k => B.mant c k r a) j - b12 j * B.mant 0 0 r a else 0

/-- The outputs: the rows and the admitted pair sums. -/
def Out : Finset Z3 := B.outList.toFinset

/-! ### Real coefficients and the specification -/

/-- The control scale `sigma = 2^e/d`. -/
noncomputable def sigma : ℝ := (2 : ℝ) ^ B.e / B.d

/-- The `B_j^12` coefficient of component `a` of the defect at output `l`. -/
noncomputable def rcoef (c : ℕ) (l : Z3) (j a : ℕ) : ℝ :=
  B.sigma * (6 / (B.h : ℝ) * B.T c l j a +
      (problem.ν : ℝ) * Real.pi ^ 2 * nn l / (problem.D : ℝ) ^ 2 * B.E c l j a) / b12 j +
    Real.pi * B.sigma ^ 2 / ((problem.D : ℝ) * nn l * b12 j) * B.Zp c l j a

/-- The per-cell defect bound: `eps_c ≥ 0` and every Bernstein coefficient vector is within it. -/
def DefectSpec (c : ℕ) : Prop :=
  0 ≤ B.epsC c ∧ ∀ j < 13, 2 * (problem.vol : ℝ) * ∑ l ∈ B.Out, ∑ a ∈ range 3, B.rcoef c l j a ^ 2 ≤
    (B.epsC c : ℝ) ^ 2

/-- `B_j^12(s)`. -/
noncomputable def bern (j : ℕ) (s : ℝ) : ℝ := (bernsteinPolynomial ℝ 12 j).eval s

/-- Component `a` of the defect at output `l` and cell coordinate `s`. -/
noncomputable def rcurve (c : ℕ) (l : Z3) (a : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ range 13, bern j s * B.rcoef c l j a

end BRecord

open BRecord

theorem bern_nonneg (j : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ bern j s := by
  have h1 : 0 ≤ 1 - s := by linarith [hs.2]
  simp only [bern, bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_natCast]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs.1 _)) (pow_nonneg h1 _)

theorem bern_sum (s : ℝ) : ∑ j ∈ range 13, bern j s = 1 := by
  simp only [bern, ← Polynomial.eval_finsetSum, bernsteinPolynomial.sum, Polynomial.eval_one]

/-- Jensen for squares: a convex combination squared is at most the combination of squares. -/
theorem sq_comb_le (w x : ℕ → ℝ) (n : ℕ) (hw : ∀ j ∈ range n, 0 ≤ w j)
    (h1 : ∑ j ∈ range n, w j = 1) : (∑ j ∈ range n, w j * x j) ^ 2 ≤ ∑ j ∈ range n, w j * x j ^ 2 := by
  have := (Even.convexOn_pow (𝕜 := ℝ) even_two).map_sum_le hw h1 (p := x)
    (fun _ _ => Set.mem_univ _)
  simpa only [smul_eq_mul] using this

/-- The specification bounds the defect on the whole cell. -/
theorem defect_sup_of_spec (B : BRecord) {c : ℕ} (h : B.DefectSpec c) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    2 * (problem.vol : ℝ) * ∑ l ∈ B.Out, ∑ a ∈ range 3, B.rcurve c l a s ^ 2 ≤
      (B.epsC c : ℝ) ^ 2 := by
  have hv : (0 : ℝ) ≤ 2 * (problem.vol : ℝ) := by norm_num [problem]
  have hw : ∀ j ∈ range 13, 0 ≤ bern j s := fun j _ => bern_nonneg j hs
  calc 2 * (problem.vol : ℝ) * ∑ l ∈ B.Out, ∑ a ∈ range 3, B.rcurve c l a s ^ 2
      ≤ 2 * (problem.vol : ℝ) * ∑ l ∈ B.Out, ∑ a ∈ range 3,
          ∑ j ∈ range 13, bern j s * B.rcoef c l j a ^ 2 := by
        gcongr with l _ a _
        exact sq_comb_le _ _ 13 hw (bern_sum s)
    _ = ∑ j ∈ range 13, bern j s *
          (2 * (problem.vol : ℝ) * ∑ l ∈ B.Out, ∑ a ∈ range 3, B.rcoef c l j a ^ 2) := by
        simp only [mul_sum]
        symm
        rw [sum_comm]
        refine sum_congr rfl fun l _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun a _ => sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j ∈ range 13, bern j s * (B.epsC c : ℝ) ^ 2 := by
        gcongr with j hj
        · exact hw j hj
        · exact h.2 j (mem_range.1 hj)
    _ = (B.epsC c : ℝ) ^ 2 := by rw [← sum_mul, bern_sum, one_mul]

/-! ### `outputs_cover` -/

namespace BRecord

variable (B : BRecord)

theorem row_mem_outList {r : ℕ} (hr : r < B.R) : B.row r ∈ B.outList := by
  refine List.mem_append_left _ ?_
  rw [row, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr, Option.getD_some]
  exact Array.mem_toList_iff.2 (Array.getElem_mem hr)

theorem pair_mem_outList {p q : ℕ} (hp : p < 2 * B.R) (hq : q < 2 * B.R)
    (h : B.pairOk p q = true) : add3 (B.sig p) (B.sig q) ∈ B.outList := by
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨p, List.mem_range.2 hp, ?_⟩)
  exact List.mem_map.2 ⟨q, List.mem_filter.2 ⟨List.mem_range.2 hq, h⟩, rfl⟩

theorem Z_eq_zero {c : ℕ} {l : Z3} (h : l ∉ B.Out) (j a : ℕ) : B.Z c l j a = 0 := by
  refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => if_neg ?_
  rintro ⟨ho, rfl⟩
  exact h (List.mem_toFinset.2 (B.pair_mem_outList (mem_range.1 hp) (mem_range.1 hq) ho))

/-- `outputs_cover`: outside `Out` the coefficients vanish. -/
theorem outputs_cover {c : ℕ} {l : Z3} (h : l ∉ B.Out) (j a : ℕ) :
    B.Zp c l j a = 0 ∧ B.T c l j a = 0 ∧ B.E c l j a = 0 ∧ B.rcoef c l j a = 0 := by
  have hr : ∀ r ∈ range B.R, ¬B.row r = l := fun r hr hl =>
    h (List.mem_toFinset.2 (hl ▸ B.row_mem_outList (mem_range.1 hr)))
  have hZ : B.Zp c l j a = 0 := by simp [Zp, B.Z_eq_zero h]
  have hT : B.T c l j a = 0 := sum_eq_zero fun r hr' => if_neg (hr r hr')
  have hE : B.E c l j a = 0 := sum_eq_zero fun r hr' => if_neg (hr r hr')
  refine ⟨hZ, hT, hE, ?_⟩
  simp [rcoef, hZ, hT, hE]

/-! ### `parallel_zero` -/

end BRecord

/-- A parallel pair: `n(q) . m = 0` when `n(p) . m = 0` and `p ≠ 0`. -/
theorem parallel_zero {p q m : Z3} (hp : p ≠ (0, 0, 0)) (hpq : parallel p q = true)
    (hs : dot3 (wave p) m = 0) : dot3 (wave q) m = 0 := by
  obtain ⟨p1, p2, p3⟩ := p
  obtain ⟨q1, q2, q3⟩ := q
  obtain ⟨m1, m2, m3⟩ := m
  simp only [parallel, Bool.and_eq_true, decide_eq_true_eq] at hpq
  obtain ⟨⟨e1, e2⟩, e3⟩ := hpq
  simp only [dot3, wave, factors] at hs ⊢
  by_cases h1 : p1 = 0
  · by_cases h2 : p2 = 0
    · have h3 : p3 ≠ 0 := fun h3 => hp (by simp [h1, h2, h3])
      have : p3 * (15 * q1 * m1 + 10 * q2 * m2 + 6 * q3 * m3) = 0 := by
        linear_combination q3 * hs + 15 * m1 * e2 - 10 * m2 * e1
      exact (mul_eq_zero.1 this).resolve_left h3
    · have : p2 * (15 * q1 * m1 + 10 * q2 * m2 + 6 * q3 * m3) = 0 := by
        linear_combination q2 * hs - 15 * m1 * e3 + 6 * m3 * e1
      exact (mul_eq_zero.1 this).resolve_left h2
  · have : p1 * (15 * q1 * m1 + 10 * q2 * m2 + 6 * q3 * m3) = 0 := by
      linear_combination q1 * hs + 10 * m2 * e3 - 6 * m3 * e2
    exact (mul_eq_zero.1 this).resolve_left h1

theorem parallel_neg_left {p q : Z3} (h : parallel (neg3 p) q = true) : parallel p q = true := by
  obtain ⟨p1, p2, p3⟩ := p
  simp only [parallel, neg3, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨e1, e2⟩, e3⟩ := h
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

namespace BRecord

variable (B : BRecord)

/-- `parallel_zero` on the record: a parallel pair has `d = 0` for solenoidal controls. -/
theorem dd_eq_zero_of_parallel {c p q i : ℕ} (hsol : B.solOk c = true)
    (hrow : ∀ r < B.R, B.row r ≠ (0, 0, 0)) (hp : p < 2 * B.R) (hi : i < 7)
    (hpq : parallel (B.sig p) (B.sig q) = true) : B.dd c p q i = 0 := by
  have hb : B.base p < B.R := by unfold base; split_ifs <;> omega
  have hpar : parallel (B.row (B.base p)) (B.sig q) = true := by
    have : B.sig p = B.row (B.base p) ∨ B.sig p = neg3 (B.row (B.base p)) := by
      unfold sig base; split_ifs <;> simp
    rcases this with h | h <;> rw [h] at hpq
    · exact hpq
    · exact parallel_neg_left hpq
  have hs : dot3 (wave (B.row (B.base p))) (B.m3 c i (B.base p)) = 0 := by
    simp only [solOk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hsol
    exact hsol i hi _ hb
  have h0 := parallel_zero (hrow _ hb) hpar hs
  simp only [dd, y, m3, dot3] at h0 ⊢
  linear_combination B.sgn p * b6 i * h0

end BRecord

/-! ### The torus -/

/-- The mode of a triple. -/
def toMode (l : Z3) : Mode := ![l.1, l.2.1, l.2.2]

/-- `kappa = (pi/D) n` on `fixtureLengths`. -/
theorem kappa_wave (l : Z3) (i : Fin 3) :
    kappa fixtureLengths (toMode l) i = Real.pi / (problem.D : ℝ) * cmp (wave l) i := by
  rw [kappa_apply]
  fin_cases i <;> simp [toMode, fixtureLengths, cmp, wave, factors, problem] <;> ring

/-- `|T| = L_1 L_2 L_3`. -/
theorem vol_eq : (problem.vol : ℝ) = ∏ i, fixtureLengths.L i := by
  simp [problem, fixtureLengths, Fin.prod_univ_three]; norm_num

end Navier.Stokes3Analytic.BernsteinDefect

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.defect_sup_of_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.defect_sup_of_spec

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.outputs_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.outputs_cover

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.parallel_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.parallel_zero

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.dd_eq_zero_of_parallel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.dd_eq_zero_of_parallel

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.kappa_wave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.kappa_wave
