import Navier.Semantics.UnitSign.ElevationBound.Functional
import Navier.Semantics.UnitSign.Charge

/-! Elevation descent (report section 3, the relative-depth lemma). If `p` with
`natDegree p ≤ d ≤ R` passes on `[l, l + w]` at formal degree `R`, it passes at degree `d` on
`[l + w s, l + w (s + μ)]` whenever `0 ≤ s`, `0 ≤ μ`, `s + μ ≤ 1` and `R μ ≤ 1 - s` or
`R μ ≤ s + μ`; in particular whenever `2 R μ ≤ 1`.

Proof. `p (l + w t) = ∑ b_k B_k(t)` with `b_k ≥ 0` the degree-`R` coefficients and `B_k` the
degree-`R` Bernstein basis. The degree-`d` coefficients of the subinterval are
`control d j` of `∑ b_k B_k (s + μ t)` up to the positive factor `C(d, j)`; `control d j` is
linear on all polynomials and nonnegative on each restricted `B_k` when `R μ ≤ 1 - s`
(`control_basis_nonneg`). The case `R μ ≤ s + μ` is the mirror image, read through
`passes_affine` with `s = 1`, `t = 0`. The end coefficients are values of `p` inside the
parent. Degree elevation (`passes_raise`) is the converse direction at one interval. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial BernsteinEnclosure Heredity Greedy

set_option autoImplicit false

noncomputable section

namespace ElevationBound

/-- Degree elevation: a passing interval passes at every higher formal degree. -/
theorem passes_raise {n R : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) (hnR : n ≤ R) {l w : ℝ}
    (h : Passes n p l w) : Passes R p l w := by
  have hR := hp.trans hnR
  have hcone : Cone n (p.comp (C l + C w * X)) := by
    rw [comp_eq_restricted hp]
    exact cone_sum univ _ fun k _ => cone_smul (h.1 k) (cone_basis n k)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hnR
  have hone : Cone m (1 : ℝ[X]) := by
    have h1 := cone_pow (cone_affine zero_le_one zero_le_one) m
    rwa [show C (1 : ℝ) * (1 - X) + C 1 * X = 1 by rw [C_1]; ring, one_pow] at h1
  obtain ⟨c, hc, hceq⟩ := cone_mul hcone hone
  rw [mul_one, comp_eq_restricted hR] at hceq
  have hcoef := coefficients_unique hceq
  refine ⟨fun k => hcoef ▸ hc k, ?_, ?_⟩
  · rw [restricted_first hR, ← restricted_first hp]
    exact h.2.1
  · rw [restricted_last hR, ← restricted_last hp]
    exact h.2.2

/-- Descent anchored at the left end of the parent: `0 ≤ s`, `0 ≤ μ`, `s + μ ≤ 1`,
`R μ ≤ 1 - s`. -/
theorem passes_descend_left {d R : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) (hdR : d ≤ R)
    {l w s μ : ℝ} (h : Passes R p l w) (hs : 0 ≤ s) (hμ : 0 ≤ μ) (hsμ1 : s + μ ≤ 1)
    (hsμ : R * μ ≤ 1 - s) : Passes d p (l + w * s) (w * μ) := by
  have hR := hp.trans hdR
  have hcomp : p.comp (C (l + w * s) + C (w * μ) * X) =
      ∑ k, restricted R p l w k • (bernsteinPolynomial ℝ R k).comp (C s + C μ * X) := by
    have h1 : p.comp (C (l + w * s) + C (w * μ) * X) =
        (p.comp (C l + C w * X)).comp (C s + C μ * X) := by
      apply Polynomial.funext
      intro x
      simp only [eval_comp, eval_add, eval_C, eval_mul, eval_X]
      ring_nf
    rw [h1, comp_eq_restricted hR, Polynomial.sum_comp]
    simp only [smul_comp]
  refine ⟨fun j => ?_, ?_, ?_⟩
  · have hj : (j : ℕ) ≤ d := Nat.le_of_lt_succ j.isLt
    have hpos : (0 : ℝ) < d.choose j := by exact_mod_cast Nat.choose_pos hj
    have key := bernstein_eq_control (p.comp (C (l + w * s) + C (w * μ) * X)) j
    rw [← DepthLower.restricted_eq_comp hp] at key
    have hnn : 0 ≤ control d j (p.comp (C (l + w * s) + C (w * μ) * X)) := by
      rw [hcomp, control_sum]
      refine sum_nonneg fun k _ => ?_
      rw [control_smul]
      exact mul_nonneg (h.1 k) (control_basis_nonneg k hs hμ hsμ hj)
    rw [← key] at hnn
    exact nonneg_of_mul_nonneg_right (by linarith) hpos
  · rw [restricted_first hp]
    exact pos_of_passes hR h ⟨hs, by linarith⟩
  · rw [restricted_last hp, show l + w * s + w * μ = l + w * (s + μ) by ring]
    exact pos_of_passes hR h ⟨by linarith, hsμ1⟩

/-- Elevation descent on an interval: for `0 ≤ s`, `0 ≤ μ`, `s + μ ≤ 1`, either `R μ ≤ 1 - s`
(near the left end) or `R μ ≤ s + μ` (near the right end). -/
theorem passes_descend {d R : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) (hdR : d ≤ R)
    {l w s μ : ℝ} (h : Passes R p l w) (hs : 0 ≤ s) (hμ : 0 ≤ μ) (hsμ1 : s + μ ≤ 1)
    (hsmall : R * μ ≤ 1 - s ∨ R * μ ≤ s + μ) : Passes d p (l + w * s) (w * μ) := by
  rcases hsmall with hleft | hright
  · exact passes_descend_left hp hdR h hs hμ hsμ1 hleft
  have hR := hp.trans hdR
  have hrev : Passes R p (l + w) (-w) := by
    have := passes_affine hR h (s := 1) (t := 0) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    rwa [show l + w * 1 = l + w by ring, show w * (0 - 1) = -w by ring] at this
  have hd := passes_descend_left hp hdR hrev (s := 1 - s - μ) (μ := μ) (by linarith) hμ
    (by linarith) (by linarith)
  have := passes_affine hp hd (s := 1) (t := 0) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  rwa [show l + w + -w * (1 - s - μ) + -w * μ * 1 = l + w * s by ring,
    show -w * μ * (0 - 1) = w * μ by ring] at this

/-- The symmetric sufficient condition: `0 ≤ s`, `0 ≤ μ`, `s + μ ≤ 1`, `2 R μ ≤ 1`. -/
theorem passes_descend_small {d R : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) (hdR : d ≤ R)
    {l w s μ : ℝ} (h : Passes R p l w) (hs : 0 ≤ s) (hμ : 0 ≤ μ) (hsμ1 : s + μ ≤ 1)
    (hsmall : 2 * R * μ ≤ 1) : Passes d p (l + w * s) (w * μ) := by
  refine passes_descend hp hdR h hs hμ hsμ1 ?_
  by_cases hhalf : s ≤ 1 / 2
  · left
    linarith
  · right
    linarith

/-- The open diameter disc of a subinterval lies in that of the interval. -/
theorem disc_sub {a c : Leaf} (hlow : a.low ≤ c.low) (hhigh : c.high ≤ a.high) {z : ℂ}
    (hd : ‖z - ((c.low + c.width / 2 : ℝ) : ℂ)‖ < c.width / 2) :
    ‖z - ((a.low + a.width / 2 : ℝ) : ℂ)‖ < a.width / 2 := by
  unfold Leaf.high at hhigh
  have hcen : ‖((c.low + c.width / 2 : ℝ) : ℂ) - ((a.low + a.width / 2 : ℝ) : ℂ)‖ ≤
      a.width / 2 - c.width / 2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  calc ‖z - ((a.low + a.width / 2 : ℝ) : ℂ)‖ ≤ ‖z - ((c.low + c.width / 2 : ℝ) : ℂ)‖ +
        ‖((c.low + c.width / 2 : ℝ) : ℂ) - ((a.low + a.width / 2 : ℝ) : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < c.width / 2 + (a.width / 2 - c.width / 2) := add_lt_add_of_lt_of_le hd hcen
    _ = a.width / 2 := by ring

/-- Two cells whose discs share a point are nested, the shallower one above. -/
theorem below_of_disc {c c' : Leaf} (hdep : c.depth ≤ c'.depth) {z : ℂ}
    (hd : ‖z - ((c.low + c.width / 2 : ℝ) : ℂ)‖ < c.width / 2)
    (hd' : ‖z - ((c'.low + c'.width / 2 : ℝ) : ℂ)‖ < c'.width / 2) : Below c c' := by
  set a : Leaf := ⟨c.depth, c'.index / 2 ^ (c'.depth - c.depth)⟩
  have hb : Below a c' := ⟨hdep, rfl⟩
  have ha := disc_sub hb.within.1 hb.within.2 hd'
  have hac : a = c := Charge.eq_of_disc rfl ha hd
  exact hac ▸ hb

/-- L5 on dyadic cells: a cell accepted at formal degree `R` has every descendant at relative
depth at least `⌈log₂ (2 R)⌉` accepted at every degree `d` with `natDegree p ≤ d ≤ R`. -/
theorem leaf_descend {d R : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) (hdR : d ≤ R) {a c : Leaf}
    (ha : LeafPositive R p a) (hb : Below a c) (hrel : Nat.clog 2 (2 * R) ≤ c.depth - a.depth) :
    LeafPositive d p c := by
  have h2 : 2 * R ≤ 2 ^ (c.depth - a.depth) := (Nat.clog_le_iff_le_pow (by norm_num)).mp hrel
  have h2' : (2 * R : ℝ) ≤ 2 ^ (c.depth - a.depth) := by exact_mod_cast h2
  obtain ⟨hlow, hhigh⟩ := hb.within
  have hw := a.width_pos
  have hpow : (2 : ℝ) ^ c.depth = 2 ^ a.depth * 2 ^ (c.depth - a.depth) := by
    rw [← pow_add, Nat.add_sub_cancel' hb.1]
  have hμ : c.width / a.width = 1 / 2 ^ (c.depth - a.depth) := by
    unfold Leaf.width
    rw [hpow]
    field_simp
  unfold Leaf.high at hhigh
  have hd := passes_descend_small hp hdR ha (s := (c.low - a.low) / a.width)
    (μ := c.width / a.width) (div_nonneg (by linarith) hw.le) (div_nonneg c.width_pos.le hw.le)
    (by rw [← add_div, div_le_one hw]; linarith) (by
      rw [hμ, mul_one_div, div_le_one (by positivity)]
      linarith)
  unfold LeafPositive
  convert hd using 2
  · field_simp
    ring
  · field_simp

end ElevationBound

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.ElevationBound.passes_raise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.ElevationBound.passes_raise

/-- info: 'Navier.Semantics.UnitSign.ElevationBound.passes_descend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.ElevationBound.passes_descend

/-- info: 'Navier.Semantics.UnitSign.ElevationBound.leaf_descend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.ElevationBound.leaf_descend
