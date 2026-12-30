import Max.Hypotheses.PolyMax.Packing.Incidence.Count

/-! # A local packing law from sign changes in cubical shells

A selected ball yields many disjoint shells. Their squared widths sum
to at least the squared ball radius divided by 204800n. Counting their
incidences with coordinate lines therefore gives a local packing constant
linear in both the site count and the line bound.
-/

namespace Max.Hypotheses.PolyMax.Packing.Incidence

open Metric Finset

set_option autoImplicit false
noncomputable section

theorem shell_subset {x : Space} {s w r : ℝ} (hr : 0 < r) (hs : s ≤ r/4) (hw : w ≤ r) :
    shell x s w ⊆ ball x r := by
  intro y hy
  have high := (abs_nonneg _).trans (hy.1 0)
  exact mem_ball.mpr ((dist_le_three high hy.1).trans_lt (by linarith))

theorem shell_disjoint {x : Space} {s t w : ℝ} (hw : 0 < w) (sep : w ≤ |s-t|) :
    Disjoint (shell x s w) (shell x t w) := by
  apply Set.disjoint_left.mpr
  intro y hs ht
  obtain ⟨i, hi⟩ := hs.2
  obtain ⟨j, hj⟩ := ht.2
  exact sep.not_gt (abs_lt.mpr ⟨by linarith [hs.1 j], by linarith [ht.1 i]⟩)

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {u : Space → ℝ}

/-- A collection of shells at each root can have arbitrary widths if
their squared sum controls the squared radius of that ball. -/
theorem localBound_of_shells (lines : Lines p u L)
    (cont : ∀ y, (∀ i, y ≠ p i) → ContinuousAt u y) {B : ℝ} (hb : 0 ≤ B)
    (shells : ∀ x, Electrostatics.Equilibrium p q x → ∀ r : ℝ, 0 < r →
      (∀ i, 2*r ≤ dist x (p i)) →
      ∃ (S : Finset ℝ) (w : ℝ → ℝ),
        r^2 ≤ B * ∑ s ∈ S, w s ^ 2 ∧
        (∀ s ∈ S, 0 < w s ∧ Signs u x s (w s) ∧ shell x s (w s) ⊆ ball x r) ∧
        (S : Set ℝ).PairwiseDisjoint (fun s => shell x s (w s))) :
    LocalBound p q (995328 * B * L) := by
  classical
  intro Z r sel c R hr cover
  have each (x) (hx : x ∈ Z) := shells x (sel.root x hx) (r x) (sel.pos x hx) (sel.size x hx)
  choose! S w size signs disj using each
  let A := Z.sigma S
  let X (a : (_ : Space) × ℝ) := a.1
  let t (a : (_ : Space) × ℝ) := a.2
  let W (a : (_ : Space) × ℝ) := w a.1 a.2
  have sub (a) (ha : a ∈ A) : shell (X a) (t a) (W a) ⊆ ball a.1 (r a.1) :=
    (signs a.1 (mem_sigma.mp ha).1 a.2 (mem_sigma.mp ha).2).2.2
  have pair : (A : Set ((_ : Space) × ℝ)).PairwiseDisjoint fun a => shell (X a) (t a) (W a) := by
    rintro ⟨x,s⟩ ha ⟨y,t⟩ hb ne
    obtain ⟨hx, hs⟩ := mem_sigma.mp ha
    obtain ⟨hy, ht⟩ := mem_sigma.mp hb
    by_cases e : x = y
    · subst y
      exact disj x hx hs ht (fun eq => ne (by cases eq; rfl))
    exact (sel.disjoint hx hy e).mono (sub _ ha) (sub _ hb)
  have bound := sum_widths lines cont A X t W
    (fun a ha => (signs a.1 (mem_sigma.mp ha).1 a.2 (mem_sigma.mp ha).2).1)
    (fun a ha => (signs a.1 (mem_sigma.mp ha).1 a.2 (mem_sigma.mp ha).2).2.1)
    pair (by
      intro a ha y hy i e
      have hx := (mem_sigma.mp ha).1
      have d := mem_ball.mp (sub a ha hy)
      rw [e, dist_comm] at d
      linarith [sel.pos a.1 hx, sel.size a.1 hx i])
    c hr (fun a ha => (sub a ha).trans (cover a.1 (mem_sigma.mp ha).1))
  calc
    _ ≤ ∑ x ∈ Z, B * ∑ s ∈ S x, w x s ^ 2 := sum_le_sum size
    _ = B * ∑ a ∈ A, W a ^ 2 := by rw [← mul_sum, sum_sigma]
    _ ≤ B * (995328 * L * R ^ 2) := mul_le_mul_of_nonneg_left bound hb
    _ = _ := by ring

/-- The specified 800n shells per selected ball give an explicit local
radius-squared law, with no assumptions on derivatives or isolation. -/
theorem localBound [NeZero n] (lines : Lines p u L)
    (cont : ∀ y, (∀ i, y ≠ p i) → ContinuousAt u y) (many : Many p q u) :
    LocalBound p q (203843174400 * n * L) := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [show (203843174400:ℝ) * n = 995328 * (204800 * n) by ring]
  refine localBound_of_shells lines cont (by positivity) ?_
  intro x eq r hr small
  obtain ⟨S, card, good, sep⟩ := many x eq r hr small
  let w := r / (12800*n)
  have hw : 0 < w := by unfold w; positivity
  have one : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have wr : w ≤ r := div_le_self hr.le (by linarith : (1:ℝ) ≤ 12800*n)
  refine ⟨S, fun _ => w, ?_, fun s hs => ⟨hw, (good s hs).2.2,
    shell_subset hr (good s hs).2.1 wr⟩, ?_⟩
  · rw [sum_const, nsmul_eq_mul]
    have count : 800 * (n:ℝ) ≤ S.card := by exact_mod_cast card
    calc
      _ = 204800 * n * (800 * n * w^2) := by unfold w; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right count (sq_nonneg _)) (by positivity)
  · exact fun s hs t ht ne => shell_disjoint hw (sep s hs t ht ne)

end
end Max.Hypotheses.PolyMax.Packing.Incidence
