import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount.Oriented
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount.Gap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Two cells on the square: eleven pieces, conditionally

A square slab with two cells is one face-free gap. Each direction `k` has a ratio cubic `Q k`
(the dehomogenized stop residual, degree at most three) and the affine numerator
`D k (r) = d₀ k + d₁ k r` of `r'` along the axis line. The analysis enters through one map
`mark` from inner stop components to (direction, ratio) pairs, with two hypotheses:

* orientation (`hmark`): the ratio of each mark is a root of its direction's cubic eligible for the
  required orientation `σ k` (Rolle on the threshold difference, the Taylor and Gronwall expansion
  at a singleton, traversal of the ratio along the axis line);
* one mark per ratio line (`hinj`): distinct inner components have distinct (direction, ratio)
  pairs (the signed comparison theorem on the ratio line).

The caller supplies the clamped momentum `q`, the mark assignment, and its injectivity.
`two_cell_eleven_of_momentum` and `two_cell_fifteen_of_momentum` take the implication from
`ClampedMomentum` to the mark condition as a premise. The normal-cone clauses are
`q ≤ F_w(·, 0)` on lower stops and `q ≥ F_w(·, 1)` on upper stops.

Both stop cubics are assumed nonzero. Each direction has at most two marks
(`eligible_le_two`), so at most four inner components, and the gap has at most `3 + 2·4 = 11`
pieces (`two_cell_eleven`). With positive roots in place of eligible ones, at most three per
direction give `3 + 2·6 = 15` (`two_cell_fifteen`).
-/

open Set Polynomial MeasureTheory

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount

/-- Pairs `(k, α)` with `α` in `E k` have at most `Σₖ |E k|` elements, `k : Fin 2`. -/
theorem encard_pairs_le (E : Fin 2 → Set ℝ) :
    {p : Fin 2 × ℝ | p.2 ∈ E p.1}.encard ≤ (E 0).encard + (E 1).encard := by
  have hsub : {p : Fin 2 × ℝ | p.2 ∈ E p.1} ⊆ Prod.mk 0 '' E 0 ∪ Prod.mk 1 '' E 1 := by
    rintro ⟨k, α⟩ h
    fin_cases k
    · exact Or.inl ⟨α, h, rfl⟩
    · exact Or.inr ⟨α, h, rfl⟩
  refine (encard_le_encard hsub).trans ((encard_union_le _ _).trans ?_)
  rw [(Prod.mk_right_injective 0).injOn.encard_image,
    (Prod.mk_right_injective 1).injOn.encard_image]

/-- Inner components injected into pairs `(k, α)`, `α ∈ E k`, bound the pieces. -/
theorem pieces_of_marks {a b : ℝ} {w : ℝ → ℝ} (hw : ContinuousOn w (Ioo a b))
    (h01 : ∀ t ∈ Ioo a b, w t ∈ Icc 0 1) (E : Fin 2 → Set ℝ) {m : ℕ}
    (hE : (E 0).encard + (E 1).encard ≤ m) (mark : Set ℝ → Fin 2 × ℝ)
    (hmark : ∀ K ∈ innerStops a b w, (mark K).2 ∈ E (mark K).1)
    (hinj : InjOn mark (innerStops a b w)) : (pieces a b w).encard ≤ (3 + 2 * m : ℕ) := by
  refine gap_pieces hw h01 ?_
  rw [← hinj.encard_image]
  refine (encard_le_encard ?_).trans ((encard_pairs_le E).trans hE)
  rintro _ ⟨K, hK, rfl⟩
  exact hmark K hK

/-- **N9.** Two cells on the square need at most eleven pieces, given the orientation hypothesis
`hmark` and one mark per eligible ratio line `hinj`. -/
theorem two_cell_eleven {a b : ℝ} {w : ℝ → ℝ} (hw : ContinuousOn w (Ioo a b))
    (h01 : ∀ t ∈ Ioo a b, w t ∈ Icc 0 1) {Q : Fin 2 → ℝ[X]} (hQ : ∀ k, Q k ≠ 0)
    (hdeg : ∀ k, (Q k).natDegree ≤ 3) (d₀ d₁ σ : Fin 2 → ℝ) (mark : Set ℝ → Fin 2 × ℝ)
    (hmark : ∀ K ∈ innerStops a b w,
      Eligible (Q (mark K).1) (fun r => d₀ (mark K).1 + d₁ (mark K).1 * r) (σ (mark K).1)
        (mark K).2)
    (hinj : InjOn mark (innerStops a b w)) :
    (pieces a b w).encard ≤ 11 := by
  have hE : ({α | Eligible (Q 0) (fun r => d₀ 0 + d₁ 0 * r) (σ 0) α}.encard +
      {α | Eligible (Q 1) (fun r => d₀ 1 + d₁ 1 * r) (σ 1) α}.encard) ≤ (4 : ℕ) :=
    (add_le_add (eligible_le_two (hQ 0) (hdeg 0) _ _ _)
      (eligible_le_two (hQ 1) (hdeg 1) _ _ _)).trans (by norm_num)
  exact pieces_of_marks hw h01
    (fun k => {α | Eligible (Q k) (fun r => d₀ k + d₁ k * r) (σ k) α}) hE mark hmark hinj

theorem positive_roots_le_three {Q : ℝ[X]} (hQ : Q ≠ 0) (hdeg : Q.natDegree ≤ 3) :
    {α | 0 < α ∧ Q.IsRoot α}.encard ≤ 3 := by
  classical
  have hsub : {α | 0 < α ∧ Q.IsRoot α} ⊆ (Q.roots.toFinset : Set ℝ) := fun α h => by
    simpa [mem_roots hQ] using h.2
  refine (encard_le_encard hsub).trans ?_
  rw [encard_coe_eq_coe_finsetCard]
  exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' Q).trans hdeg)

/-- **N9.** Without orientation: one mark per positive root line and at most three positive roots
per direction give fifteen pieces. -/
theorem two_cell_fifteen {a b : ℝ} {w : ℝ → ℝ} (hw : ContinuousOn w (Ioo a b))
    (h01 : ∀ t ∈ Ioo a b, w t ∈ Icc 0 1) {Q : Fin 2 → ℝ[X]} (hQ : ∀ k, Q k ≠ 0)
    (hdeg : ∀ k, (Q k).natDegree ≤ 3) (mark : Set ℝ → Fin 2 × ℝ)
    (hmark : ∀ K ∈ innerStops a b w, 0 < (mark K).2 ∧ (Q (mark K).1).IsRoot (mark K).2)
    (hinj : InjOn mark (innerStops a b w)) :
    (pieces a b w).encard ≤ 15 := by
  have hE : ({α | 0 < α ∧ (Q 0).IsRoot α}.encard + {α | 0 < α ∧ (Q 1).IsRoot α}.encard) ≤
      (6 : ℕ) :=
    (add_le_add (positive_roots_le_three (hQ 0) (hdeg 0))
      (positive_roots_le_three (hQ 1) (hdeg 1))).trans (by norm_num)
  exact pieces_of_marks hw h01 (fun k => {α | 0 < α ∧ (Q k).IsRoot α}) hE mark hmark hinj

section Momentum

/-- `F_w(x, w)` for a length density `F(x, w)`, `x = (s, y)`. Both this and `stateDeriv` are
`deriv`s, so they are the partial derivatives where those exist; for `density a b c P` with
`P > 0` and `N > 0` the slope derivative is `hasDerivAt_density_slope`. -/
noncomputable def slopeDeriv (F : ℝ × ℝ → ℝ → ℝ) (x : ℝ × ℝ) (w : ℝ) : ℝ := deriv (F x) w

/-- `F_y(x, w)` for a length density `F(x, w)`, `x = (s, y)`. -/
noncomputable def stateDeriv (F : ℝ × ℝ → ℝ → ℝ) (x : ℝ × ℝ) (w : ℝ) : ℝ :=
  deriv (fun y => F (x.1, y) w) x.2

/-- **Clamped momentum hypothesis.** On the face-free open progress interval `(a, b)` there is a
Lipschitz `q` with `q' = F_y(s, y, y')` a.e., `y' = 0` where `q < F_w(s, y, 0)`, `y' = 1` where
`q > F_w(s, y, 1)`, and `F_w(s, y, y') = q` where `0 < y' < 1`; and `q - F_w(s, y, y')` lies in
the normal cone of `[0, 1]` at `y'`: `q ≤ F_w(s, y, 0)` where `y' = 0`, `q ≥ F_w(s, y, 1)` where
`y' = 1`. Here `y' = deriv y`; `y` is differentiable on `(a, b)`, so that `deriv y` is its
slope there, and the slope is feasible, `y' ∈ [0, 1]`. `F_w` is required to exist at `0`, `1` and
`y'` along the route, and `F_y` a.e. where `q'` is used, so no `deriv` takes its default value.
The normal-cone clauses exclude a stop whose momentum lies strictly between the thresholds. `q`
need not be unique: where the slope is saturated on the whole interval, `q` is fixed only up to
additive shifts that keep the clamp inequality (downward at the lower clamp, upward at the upper
clamp). -/
def ClampedMomentum (F : ℝ × ℝ → ℝ → ℝ) (a b : ℝ) (y : ℝ → ℝ) : Prop :=
  (∀ s ∈ Ioo a b, DifferentiableAt ℝ y s ∧ deriv y s ∈ Icc 0 1 ∧
    DifferentiableAt ℝ (F (s, y s)) 0 ∧ DifferentiableAt ℝ (F (s, y s)) 1 ∧
    DifferentiableAt ℝ (F (s, y s)) (deriv y s)) ∧
  ∃ q : ℝ → ℝ, (∃ K, LipschitzOnWith K q (Ioo a b)) ∧
    (∀ᵐ s ∂(volume.restrict (Ioo a b)),
      DifferentiableAt ℝ (fun y' => F (s, y') (deriv y s)) (y s) ∧
        HasDerivAt q (stateDeriv F (s, y s) (deriv y s)) s) ∧
    ∀ s ∈ Ioo a b, (q s < slopeDeriv F (s, y s) 0 → deriv y s = 0) ∧
      (slopeDeriv F (s, y s) 1 < q s → deriv y s = 1) ∧
      (0 < deriv y s → deriv y s < 1 → slopeDeriv F (s, y s) (deriv y s) = q s) ∧
      (deriv y s = 0 → q s ≤ slopeDeriv F (s, y s) 0) ∧
      (deriv y s = 1 → slopeDeriv F (s, y s) 1 ≤ q s)

/-- The clamped momentum carries a feasible slope. -/
theorem ClampedMomentum.slope_mem {F : ℝ × ℝ → ℝ → ℝ} {a b : ℝ} {y : ℝ → ℝ}
    (hq : ClampedMomentum F a b y) : ∀ t ∈ Ioo a b, deriv y t ∈ Icc 0 1 :=
  fun t ht => (hq.1 t ht).2.1

/-- **N9.** Two cells on the square need at most eleven pieces. Named hypotheses: the clamped
momentum `hq`; the orientation of the marks `hmark`, as a consequence of the momentum (Rolle on
`q - F_w`, the singleton expansion, traversal along the axis line); one mark per eligible ratio
line `hinj` (the signed comparison theorem). The slope is `y' = deriv y`. -/
theorem two_cell_eleven_of_momentum {F : ℝ × ℝ → ℝ → ℝ} {a b : ℝ} {y : ℝ → ℝ}
    (hw : ContinuousOn (deriv y) (Ioo a b)) (hq : ClampedMomentum F a b y) {Q : Fin 2 → ℝ[X]}
    (hQ : ∀ k, Q k ≠ 0)
    (hdeg : ∀ k, (Q k).natDegree ≤ 3) (d₀ d₁ σ : Fin 2 → ℝ) (mark : Set ℝ → Fin 2 × ℝ)
    (hmark : ClampedMomentum F a b y → ∀ K ∈ innerStops a b (deriv y),
      Eligible (Q (mark K).1) (fun r => d₀ (mark K).1 + d₁ (mark K).1 * r) (σ (mark K).1)
        (mark K).2)
    (hinj : InjOn mark (innerStops a b (deriv y))) :
    (pieces a b (deriv y)).encard ≤ 11 :=
  two_cell_eleven hw hq.slope_mem hQ hdeg d₀ d₁ σ mark (hmark hq) hinj

/-- **N9.** Without orientation: at most fifteen pieces. Named hypotheses: the clamped momentum
`hq`; `hmark`, as a consequence of the momentum, assigns each inner stop component a positive
root of its direction's nonzero cubic; `hinj`, the assignment is injective. The momentum alone
does not bound the pieces. -/
theorem two_cell_fifteen_of_momentum {F : ℝ × ℝ → ℝ → ℝ} {a b : ℝ} {y : ℝ → ℝ}
    (hw : ContinuousOn (deriv y) (Ioo a b)) (hq : ClampedMomentum F a b y) {Q : Fin 2 → ℝ[X]}
    (hQ : ∀ k, Q k ≠ 0)
    (hdeg : ∀ k, (Q k).natDegree ≤ 3) (mark : Set ℝ → Fin 2 × ℝ)
    (hmark : ClampedMomentum F a b y → ∀ K ∈ innerStops a b (deriv y),
      0 < (mark K).2 ∧ (Q (mark K).1).IsRoot (mark K).2)
    (hinj : InjOn mark (innerStops a b (deriv y))) :
    (pieces a b (deriv y)).encard ≤ 15 :=
  two_cell_fifteen hw hq.slope_mem hQ hdeg mark (hmark hq) hinj

end Momentum

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.JunctionCount
