import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On a finite set of real knots, supporting lines give a convex linear interpolant.
Its successive increases in slope are nonnegative multiples of one-sided hinges. -/

namespace Navier.Endpoint.SharedRemesh.Internal

open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private inductive Spline : (ℝ → ℝ) → Prop where
  | affine (c d : ℝ) : Spline (fun x => c + d * x)
  | bend {g : ℝ → ℝ} (prior : Spline g) {t c : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
      (hc : 0 ≤ c) : Spline (fun x => g x + c * max (x - t) 0)

/-- Beyond the last interpolated knot the current segment stays below the supported function. -/
private structure Interpolant (f : ℝ → ℝ) (s : Finset ℝ) where
  value : ℝ → ℝ
  spline : Spline value
  last : ℝ
  last_mem : last ∈ s
  le_last : ∀ x ∈ s, x ≤ last
  agrees : ∀ x ∈ s, value x = f x
  slope : ℝ
  tail : ∀ x, last ≤ x → value x = f last + slope * (x - last)
  below : ∀ x, last ≤ x → value x ≤ f x

private theorem interpolate (f : ℝ → ℝ)
    (support : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ d, ∀ y, f x + d * (y - x) ≤ f y)
    (s : Finset ℝ) (hs : ∀ x ∈ s, x ∈ Set.Icc (0 : ℝ) 1) (hne : s.Nonempty) :
    Nonempty (Interpolant f s) := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp at hne
  | insert x s hlt ih =>
    have hx := hs x (Finset.mem_insert_self x s)
    obtain ⟨d, hd⟩ := support x hx
    rcases s.eq_empty_or_nonempty with rfl | hne'
    · refine ⟨⟨fun y => (f x - d * x) + d * y, .affine _ _, x, by simp, ?_, ?_, d, ?_, ?_⟩⟩
      · simp
      · simp
      · intro y _; ring
      · intro y _; linarith only [hd y]
    · obtain ⟨g⟩ := ih (fun y hy => hs y (Finset.mem_insert_of_mem hy)) hne'
      have gap : 0 < x - g.last := sub_pos.mpr (hlt _ g.last_mem)
      let slope := (f x - f g.last) / (x - g.last)
      have secant : slope * (x - g.last) = f x - f g.last := div_mul_cancel₀ _ gap.ne'
      have increases : g.slope ≤ slope := by
        apply (le_div_iff₀ gap).mpr
        linarith only [g.below x (hlt _ g.last_mem).le, g.tail x (hlt _ g.last_mem).le]
      have bounded : slope ≤ d := by
        apply (div_le_iff₀ gap).mpr
        linarith only [hd g.last]
      let v := fun y => g.value y + (slope - g.slope) * max (y - g.last) 0
      have seg (y : ℝ) (hy : x ≤ y) : v y = f x + slope * (y - x) := by
        have hb := (hlt _ g.last_mem).le.trans hy
        dsimp only [v]
        rw [g.tail y hb, max_eq_left (sub_nonneg.mpr hb)]
        linarith only [secant]
      refine ⟨⟨v, .bend g.spline (hs _ (Finset.mem_insert_of_mem g.last_mem))
        (sub_nonneg.mpr increases), x, Finset.mem_insert_self _ _, ?_, ?_, slope, seg, ?_⟩⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact le_rfl
        · exact (hlt _ hy).le
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · simpa using seg y le_rfl
        · simp [v, max_eq_right (sub_nonpos.mpr (g.le_last _ hy)), g.agrees _ hy]
      · intro y hy
        rw [seg y hy]
        exact (add_le_add_right (mul_le_mul_of_nonneg_right bounded (sub_nonneg.mpr hy)) _).trans
          (hd y)

/-- Finite measures with equal mass and first moment are ordered on all supported convex tests
if they are ordered on the one-sided hinges. Only the observed knots need to be interpolated. -/
theorem weighted_support_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w x : ι → ℝ) (W X : κ → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hX : ∀ j, X j ∈ Set.Icc (0 : ℝ) 1)
    (mass : (∑ j, W j) = ∑ i, w i) (moment : (∑ j, W j * X j) = ∑ i, w i * x i)
    (hinges : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∑ j, W j * max (X j - t) 0) ≤ ∑ i, w i * max (x i - t) 0)
    (f : ℝ → ℝ)
    (support : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∃ d, ∀ y, f z + d * (y - z) ≤ f y) :
    (∑ j, W j * f (X j)) ≤ ∑ i, w i * f (x i) := by
  classical
  let knots := insert 0 (Finset.univ.image x ∪ Finset.univ.image X)
  have hknots (z) (hz : z ∈ knots) : z ∈ Set.Icc (0 : ℝ) 1 := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨le_rfl, zero_le_one⟩
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact hx i
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz; exact hX j
  obtain ⟨g⟩ := interpolate f support knots hknots (Finset.insert_nonempty _ _)
  have compare {v : ℝ → ℝ} (hv : Spline v) :
      (∑ j, W j * v (X j)) ≤ ∑ i, w i * v (x i) := by
    induction hv with
    | affine c d =>
      have expand (u v : ℝ) : u * (c + d * v) = c * u + d * (u * v) := by ring
      simp only [expand, Finset.sum_add_distrib, ← Finset.mul_sum, mass, moment, le_refl]
    | @bend v _ t c ht hc ih =>
      have expand (u a b : ℝ) : u * (a + c * b) = u * a + c * (u * b) := by ring
      simp only [expand, Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add ih (mul_le_mul_of_nonneg_left (hinges t ht) hc)
  have old (i) : g.value (x i) = f (x i) :=
    g.agrees _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have new (j) : g.value (X j) = f (X j) :=
    g.agrees _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
  simpa only [old, new] using compare g.spline

end

end Navier.Endpoint.SharedRemesh.Internal
