import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Set.Card
import Navier.Semantics.PlaneElimination.Degree

/-! # Local sheet count by Rolle

`rolle_count`: on an order-connected set a differentiable real function has at most one zero
more than its derivative. Iterated for a polynomial (`zeros_encard_le_of_iterate`): if the
`m`-th derivative has no zero on the set, the polynomial has at most `m` zeros there.

`local_sheets`: if `∂ᵐq/∂Yᵐ` does not vanish at `(s₀, y₀)`, some box around the point carries at
most `m` distinct zeros of `q` on each of its fibres. This bounds roots fibre by fibre, with no
complex analysis. It is not a count of branches: `y² = 2 s²` at the origin has `m = 2` and four
half-branches.
-/

open Polynomial Set
open scoped Polynomial.Bivariate

namespace Navier.Semantics.PlaneElimination

/-- **Rolle count.** Zeros of `f` on an order-connected set number at most one more than the
zeros of its derivative there. -/
theorem rolle_count {f f' : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hf : ∀ x ∈ I, HasDerivAt f (f' x) x) :
    {x | x ∈ I ∧ f x = 0}.encard ≤ {x | x ∈ I ∧ f' x = 0}.encard + 1 := by
  classical
  by_cases hfin : {x | x ∈ I ∧ f' x = 0}.Finite
  swap
  · rw [Set.Infinite.encard_eq hfin]
    simp
  set Z := hfin.toFinset with hZ
  have hrolle : ∀ a ∈ {x | x ∈ I ∧ f x = 0}, ∀ b ∈ {x | x ∈ I ∧ f x = 0}, a < b →
      ∃ c ∈ Z, a < c ∧ c < b := by
    rintro a ⟨haI, ha⟩ b ⟨hbI, hb⟩ hab
    have hsub : Icc a b ⊆ I := hI.out haI hbI
    obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero hab
      (fun x hx => (hf x (hsub hx)).continuousAt.continuousWithinAt) (ha.trans hb.symm)
      (fun x hx => hf x (hsub (Ioo_subset_Icc_self hx)))
    exact ⟨c, hfin.mem_toFinset.2 ⟨hsub (Ioo_subset_Icc_self hc), hc0⟩, hc.1, hc.2⟩
  let g : ℝ → ℕ := fun x => (Z.filter (· < x)).card
  have hmono : StrictMonoOn g {x | x ∈ I ∧ f x = 0} := by
    intro a ha b hb hab
    obtain ⟨c, hcZ, hac, hcb⟩ := hrolle a ha b hb hab
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨c, ?_, ?_⟩)
    · exact fun x hx => Finset.mem_filter.2
        ⟨(Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2.trans hab⟩
    · exact Finset.mem_filter.2 ⟨hcZ, hcb⟩
    · exact fun h => absurd (Finset.mem_filter.1 h).2 (not_lt.2 hac.le)
  have himg : g '' {x | x ∈ I ∧ f x = 0} ⊆ (Finset.range (Z.card + 1) : Set ℕ) := by
    rintro _ ⟨x, -, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_range.2
      (Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _))))
  calc {x | x ∈ I ∧ f x = 0}.encard = (g '' {x | x ∈ I ∧ f x = 0}).encard :=
        (hmono.injOn.encard_image).symm
    _ ≤ ((Finset.range (Z.card + 1) : Set ℕ)).encard := Set.encard_le_encard himg
    _ = {x | x ∈ I ∧ f' x = 0}.encard + 1 := by
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range, hfin.encard_eq_coe_toFinset_card]
        rfl

/-- If the `m`-th derivative of a real polynomial has no zero on an order-connected set, the
polynomial has at most `m` zeros there. -/
theorem zeros_encard_le_of_iterate {I : Set ℝ} (hI : I.OrdConnected) (m : ℕ) (p : ℝ[X])
    (h : ∀ y ∈ I, (derivative^[m] p).eval y ≠ 0) : {y | y ∈ I ∧ p.eval y = 0}.encard ≤ m := by
  induction m generalizing p with
  | zero =>
    have : {y | y ∈ I ∧ p.eval y = 0} = ∅ := by
      ext y
      simpa using fun hy => h y hy
    simp [this]
  | succ m ih =>
    have h1 := ih (derivative p) (by simpa [Function.iterate_succ] using h)
    have h2 := rolle_count (f := fun y => p.eval y) (f' := fun y => (derivative p).eval y) hI
      (fun y _ => p.hasDerivAt y)
    calc _ ≤ {y | y ∈ I ∧ (derivative p).eval y = 0}.encard + 1 := h2
      _ ≤ (m : ℕ∞) + 1 := by gcongr
      _ = ((m + 1 : ℕ) : ℕ∞) := by norm_cast

/-- A bivariate real polynomial is continuous in both variables. -/
theorem continuous_evalEval (q : ℝ[X][Y]) : Continuous fun z : ℝ × ℝ => q.evalEval z.1 z.2 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [evalEval_add]
    exact hp.add hq
  | monomial n a =>
    have : (fun z : ℝ × ℝ => (monomial n a : ℝ[X][Y]).evalEval z.1 z.2) =
        fun z => a.eval z.1 * z.2 ^ n := by
      funext z
      simp [evalEval, eval_monomial]
    rw [this]
    exact (a.continuous.comp continuous_fst).mul (continuous_snd.pow n)

/-- The real fibre polynomial `q (s, Y)`. -/
noncomputable def realFibre (q : ℝ[X][Y]) (s : ℝ) : ℝ[X] := q.map (evalRingHom s)

theorem eval_realFibre (q : ℝ[X][Y]) (s y : ℝ) : (realFibre q s).eval y = q.evalEval s y := by
  rw [realFibre, ← map_evalRingHom_eval]

theorem iterate_derivative_realFibre (q : ℝ[X][Y]) (s : ℝ) (m : ℕ) :
    derivative^[m] (realFibre q s) = realFibre (derivative^[m] q) s := by
  rw [realFibre, realFibre, iterate_derivative_map]

/-- **Local sheets.** If `∂ᵐq/∂Yᵐ` is nonzero at `(s₀, y₀)`, then for some `δ > 0` every fibre
`s` with `|s - s₀| < δ` has at most `m` zeros `y` of `q` with `|y - y₀| < δ`. -/
theorem local_sheets (q : ℝ[X][Y]) (m : ℕ) {s₀ y₀ : ℝ}
    (h : (derivative^[m] q).evalEval s₀ y₀ ≠ 0) :
    ∃ δ > 0, ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ),
      {y | y ∈ Ioo (y₀ - δ) (y₀ + δ) ∧ q.evalEval s y = 0}.encard ≤ m := by
  have hopen : IsOpen {z : ℝ × ℝ | (derivative^[m] q).evalEval z.1 z.2 ≠ 0} :=
    isOpen_ne_fun (continuous_evalEval _) continuous_const
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen (s₀, y₀) h
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have key := zeros_encard_le_of_iterate (I := Ioo (y₀ - δ) (y₀ + δ)) ordConnected_Ioo m
    (realFibre q s) (fun y hy => by
      rw [iterate_derivative_realFibre, eval_realFibre]
      refine hball (a := (s, y)) ?_
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, abs_lt]
      exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩)
  simpa only [eval_realFibre] using key

end Navier.Semantics.PlaneElimination

/-- info: 'Navier.Semantics.PlaneElimination.rolle_count' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PlaneElimination.rolle_count

/-- info: 'Navier.Semantics.PlaneElimination.local_sheets' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PlaneElimination.local_sheets
