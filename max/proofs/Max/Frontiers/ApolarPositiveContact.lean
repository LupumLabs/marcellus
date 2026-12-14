import Max.Frontiers.ApolarDivisibility
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A polynomial with a strict minimum at zero has a positive definite Hessian somewhere.
Minimize the polynomial minus a small multiple of the sum of coordinate squares on a
closed ball. Compactness gives an interior contact, whose restriction to each line has
nonnegative second derivative. A Gram factorization then excludes semidefinite apolar
quadratics by contraction with the Hessian at that point. -/

namespace Max.ApolarPositiveContact

open MvPolynomial Filter Metric Max.ApolarDivisibility
open scoped Topology BigOperators MatrixOrder

noncomputable section

variable {I : Type*} [Fintype I]

private lemma deriv_deriv_nonneg {f : ℝ → ℝ} {a : ℝ}
    (hm : IsLocalMin f a) (hc : ContinuousAt f a) : 0 ≤ deriv (deriv f) a := by
  by_contra! hn
  have hM := isLocalMax_of_deriv_deriv_neg hn hm.deriv_eq_zero hc
  have hconst : f =ᶠ[𝓝 a] fun _ => f a := by
    filter_upwards [hm, hM] with x hx hy using le_antisymm hy hx
  have heq := hconst.deriv.deriv_eq
  simp at heq
  linarith

/-- Differentiating along a line contracts the formal gradient with its direction. -/
private lemma hasDerivAt_line (p : MvPolynomial I ℝ) (x v : I → ℝ) (t : ℝ) :
    HasDerivAt (fun s => eval (fun i => x i + s * v i) p)
      (∑ i, v i * eval (fun k => x k + t * v k) (pderiv i p)) t := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simpa [pderiv_C] using hasDerivAt_const t r
  | add p q hp hq =>
    simpa [map_add, mul_add, Finset.sum_add_distrib] using! hp.fun_add hq
  | mul_X p j hp =>
    have hcoord : HasDerivAt (fun s : ℝ => x j + s * v j) (v j) t := by
      simpa using ((hasDerivAt_id t).mul_const (v j)).const_add (x j)
    convert! hp.fun_mul hcoord using 1
    · simp
    · simp only [pderiv_mul, map_add, map_mul, eval_X, mul_add,
        Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
      congr 1
      simp [pderiv_X, Pi.single_apply, apply_ite, mul_comm]

private def hessian (p : MvPolynomial I ℝ) (x v : I → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * (v j * eval x (pderiv j (pderiv i p)))

private lemma second_line (p : MvPolynomial I ℝ) (x v : I → ℝ) :
    deriv (deriv (fun t : ℝ => eval (fun i => x i + t * v i) p)) 0 = hessian p x v := by
  have hfirst : deriv (fun t : ℝ => eval (fun i => x i + t * v i) p) =
      fun t => ∑ i, v i * eval (fun k => x k + t * v k) (pderiv i p) :=
    funext (fun t => (hasDerivAt_line p x v t).deriv)
  rw [hfirst]
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (hasDerivAt_line (pderiv i p) x v 0).const_mul (v i))
  simpa [hessian, Finset.mul_sum] using h.deriv

private def sumSquares : MvPolynomial I ℝ := ∑ i, X i ^ 2

private lemma eval_sumSquares (x : I → ℝ) :
    eval x (sumSquares (I := I)) = ∑ i, x i ^ 2 := by simp [sumSquares]

private lemma pderiv_sumSquares (i : I) : pderiv i sumSquares = 2 * X i := by
  classical
  simp [sumSquares, Pi.single_apply, mul_ite]

private lemma hessian_sub_bowl (p : MvPolynomial I ℝ) (c : ℝ) (x v : I → ℝ) :
    hessian (p - C c * sumSquares) x v =
      hessian p x v - 2 * c * ∑ i, v i ^ 2 := by
  classical
  have htwo (j : I) : pderiv j (2 : MvPolynomial I ℝ) = 0 :=
    (pderiv j).map_natCast 2
  simp only [hessian, map_sub, pderiv_C_mul, map_mul, eval_C, mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp [pderiv_sumSquares, htwo, Pi.single_apply, apply_ite, Finset.mul_sum,
    mul_assoc, mul_left_comm, mul_comm, sq]

private lemma exists_bowl_contact [Nonempty I] (p : MvPolynomial I ℝ)
    (hpos : ∀ x : I → ℝ, x ≠ 0 → eval 0 p < eval x p) :
    ∃ c : ℝ, 0 < c ∧ ∃ x : I → ℝ, IsLocalMin (fun z =>
      eval z (p - C c * sumSquares)) x := by
  let gap (x : I → ℝ) := (eval x p - eval 0 p) / (eval x sumSquares + 1)
  have hd (x : I → ℝ) : 0 < eval x sumSquares + 1 := by
    rw [eval_sumSquares]
    positivity
  have hcont : Continuous gap :=
    (p.continuous_eval.sub continuous_const).div
      (sumSquares.continuous_eval.add continuous_const) (fun x => (hd x).ne')
  have hs : (sphere (0 : I → ℝ) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨a, ha, hmin⟩ := (isCompact_sphere (0 : I → ℝ) 1).exists_isMinOn hs hcont.continuousOn
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  have hc : 0 < gap a := div_pos (sub_pos.mpr (hpos a ha0)) (hd a)
  refine ⟨gap a, hc, ?_⟩
  have hboundary (z : I → ℝ) (hz : z ∈ sphere 0 1) :
      eval 0 (p - C (gap a) * sumSquares) < eval z (p - C (gap a) * sumSquares) := by
    have hz' := (le_div_iff₀ (hd z)).mp (isMinOn_iff.mp hmin z hz)
    simp only [map_sub, map_mul, eval_C, eval_sumSquares, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero, mul_zero, sub_zero]
    rw [eval_sumSquares, mul_add, mul_one] at hz'
    linarith
  obtain ⟨x, _, hx⟩ := Metric.exists_isLocalMin_mem_ball
    (p - C (gap a) * sumSquares).continuous_eval.continuousOn
    (mem_closedBall_self (x := (0 : I → ℝ)) zero_le_one) hboundary
  exact ⟨x, hx⟩

/-- At one point the directional Hessian is strictly positive in every nonzero direction. -/
theorem exists_positive_hessian [Nonempty I] (p : MvPolynomial I ℝ)
    (hpos : ∀ x : I → ℝ, x ≠ 0 → eval 0 p < eval x p) :
    ∃ x : I → ℝ, ∀ v : I → ℝ, v ≠ 0 → 0 <
      ∑ i, ∑ j, v i * (v j * eval x (pderiv j (pderiv i p))) := by
  obtain ⟨c, hc, x, hx⟩ := exists_bowl_contact p hpos
  refine ⟨x, fun v hv => ?_⟩
  let q := p - C c * sumSquares
  let line (t : ℝ) (i : I) := x i + t * v i
  have hline : Continuous line := by dsimp [line]; fun_prop
  have hzero : line 0 = x := by ext i; simp [line]
  have hm : IsLocalMin (fun t => eval (line t) q) 0 :=
    (show IsLocalMin (fun z => eval z q) (line 0) from hzero ▸ hx).comp_continuous
      hline.continuousAt
  have h := deriv_deriv_nonneg hm (q.continuous_eval.comp hline).continuousAt
  change 0 ≤ deriv (deriv (fun t => eval (fun i => x i + t * v i) q)) 0 at h
  rw [second_line, hessian_sub_bowl] at h
  have hv' : ∃ i, v i ≠ 0 := by contrapose! hv; ext i; exact hv i
  have hsum : 0 < ∑ i, v i ^ 2 :=
    Finset.sum_pos' (fun i _ => sq_nonneg (v i)) (by
      obtain ⟨i, hi⟩ := hv'
      exact ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩)
  change 0 < hessian p x v
  linarith [mul_pos (show 0 < 2 * c by linarith) hsum]

private lemma quadApply_expansion (Q : Matrix I I ℝ) (p : MvPolynomial I ℝ) :
    quadApply Q p = ∑ i, ∑ j, C (Q i j) * pderiv j (pderiv i p) := by
  rw [quadApply_apply]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [MvPolynomial.smul_eq_C_mul, pderiv_comm i j]

private lemma eval_gram_contraction (B : Matrix I I ℝ) (p : MvPolynomial I ℝ) (x : I → ℝ) :
    eval x (quadApply (star B * B) p) = ∑ k, hessian p x (B k) := by
  classical
  simp only [quadApply_expansion, map_sum, map_mul, eval_C, Matrix.mul_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial, Finset.sum_mul]
  symm
  simp only [hessian, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

/-- A nonzero positive semidefinite quadratic differential operator cannot annihilate
a polynomial with a strict global minimum at the origin. -/
theorem quadApply_ne_zero_of_posSemidef [Nonempty I] (p : MvPolynomial I ℝ)
    (hpos : ∀ x : I → ℝ, x ≠ 0 → eval 0 p < eval x p)
    {Q : Matrix I I ℝ} (hQ : Q.PosSemidef) (hne : Q ≠ 0) :
    quadApply Q p ≠ 0 := by
  classical
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.nonneg
  have hrow : ∃ k, B k ≠ 0 := by
    by_contra! he
    apply hne
    have hB : B = 0 := funext he
    simp [hB]
  obtain ⟨x, hx⟩ := exists_positive_hessian p hpos
  have hnonneg (k : I) : 0 ≤ hessian p x (B k) := by
    by_cases h : B k = 0
    · simp [hessian, h]
    · exact (hx (B k) h).le
  obtain ⟨k, hk⟩ := hrow
  have hsum : 0 < ∑ k, hessian p x (B k) :=
    Finset.sum_pos' (fun k _ => hnonneg k) ⟨k, Finset.mem_univ _, hx (B k) hk⟩
  intro h
  rw [← eval_gram_contraction, h, map_zero] at hsum
  exact lt_irrefl _ hsum

/-- A strictly positive homogeneous form of positive degree excludes both signs of
nonzero semidefinite annihilator. -/
theorem no_semidefinite_annihilator [Nonempty I] {d : ℕ} (hd : 0 < d)
    {p : MvPolynomial I ℝ} (hp : p.IsHomogeneous d)
    (hpos : ∀ x : I → ℝ, x ≠ 0 → 0 < eval x p) {Q : Matrix I I ℝ}
    (hne : Q ≠ 0) (hkill : quadApply Q p = 0) :
    ¬ Q.PosSemidef ∧ ¬ (-Q).PosSemidef := by
  have hp0 : eval 0 p = 0 := by
    rw [eval_zero]
    change coeff (0 : I →₀ ℕ) p = 0
    exact hp.coeff_eq_zero (by simpa using hd.ne)
  have hmin : ∀ x : I → ℝ, x ≠ 0 → eval 0 p < eval x p := by simpa only [hp0] using hpos
  refine ⟨fun hQ => quadApply_ne_zero_of_posSemidef p hmin hQ hne hkill, ?_⟩
  intro hQ
  apply quadApply_ne_zero_of_posSemidef p hmin hQ (neg_ne_zero.mpr hne)
  simpa [quadApply_expansion, Matrix.neg_apply, Finset.sum_neg_distrib] using
    congrArg Neg.neg hkill

/- A symmetric matrix with neither semidefinite sign has eigenvalues on both sides of
zero. The negative spectrum is the image of the original spectrum under negation. -/
private lemma eigenvalues_both_signs [DecidableEq I] {Q : Matrix I I ℝ}
    (hS : Q.IsHermitian) (hQ : ¬ Q.PosSemidef ∧ ¬ (-Q).PosSemidef) :
    (∃ i, 0 < hS.eigenvalues i) ∧ ∃ j, hS.eigenvalues j < 0 := by
  constructor
  · by_contra! h
    apply hQ.2
    refine Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg.mpr ⟨hS.neg, ?_⟩
    intro r hr
    rw [← spectrum.neg_eq, Set.mem_neg, hS.spectrum_real_eq_range_eigenvalues] at hr
    obtain ⟨i, hi⟩ := hr
    change 0 ≤ r
    linarith [h i]
  · by_contra! h
    exact hQ.1 (hS.posSemidef_iff_eigenvalues_nonneg.mpr h)

/-- For a symmetric annihilator of rank at most two, the only nonzero eigenvalues
are one positive and one negative. In four dimensions the remaining two are zero. -/
theorem inertia_of_rank_le_two [Nonempty I] [DecidableEq I] {d : ℕ} (hd : 0 < d)
    {p : MvPolynomial I ℝ} (hp : p.IsHomogeneous d)
    (hpos : ∀ x : I → ℝ, x ≠ 0 → 0 < eval x p) {Q : Matrix I I ℝ}
    (hS : Q.IsHermitian) (hne : Q ≠ 0) (hkill : quadApply Q p = 0)
    (hrank : Q.rank ≤ 2) :
    Q.rank = 2 ∧ ∃ i j, i ≠ j ∧ 0 < hS.eigenvalues i ∧ hS.eigenvalues j < 0 ∧
      ∀ k, k ≠ i → k ≠ j → hS.eigenvalues k = 0 := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := eigenvalues_both_signs hS
    (no_semidefinite_annihilator hd hp hpos hne hkill)
  have hij : i ≠ j := by rintro rfl; linarith
  let nz := Finset.univ.filter (fun k => hS.eigenvalues k ≠ 0)
  have hcard : Q.rank = nz.card := hS.rank_eq_card_non_zero_eigs.trans (Fintype.card_subtype _)
  have hsub : ({i, j} : Finset I) ⊆ nz := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.ne'⟩
    · obtain rfl := Finset.mem_singleton.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.ne⟩
  have hnz : nz = {i, j} := Finset.eq_of_superset_of_card_ge hsub (by
    rwa [Finset.card_pair hij, ← hcard])
  refine ⟨by rw [hcard, hnz, Finset.card_pair hij], i, j, hij, hi, hj, ?_⟩
  intro k hki hkj
  by_contra h
  have hk : k ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  simp [hnz, hki, hkj] at hk

end
end Max.ApolarPositiveContact
