import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.Inflection
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.Count

/-! # Flattened faces as region pieces

Over a root-free stretch of an edge the flattened face `u ↦ F_c(kψ(u) + b)` is `C²`; for `k ≠ 0`
its second derivative is `k N(ψ u)` over a positive factor, `N` the curvature numerator, and for
`k = 0` it is constant. So on such a stretch it
is an upper piece of `Region` (strictly concave, or `C²` with `h'' ≥ 0`) and a lower piece (strictly
convex, or `C²` with `h'' ≤ 0`), as `Minimal.pieces` requires.
-/

open Polynomial MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable

noncomputable section

/-- Headline (flattened faces are `C²`). Under the hypotheses of `face_convexity` with `k ≠ 0`, the
flattened face over `(F_a(x₀), F_a(x₁))` is twice differentiable with continuous second derivative
`k N(ψ u)/(2 a √a √c Q₁² Q₂² √a)` evaluated at `x = ψ(u)`, whose denominator is positive. -/
theorem face_arc {a c : ℝ → ℝ} {P₁ Q₁ P₂ Q₂ : ℝ[X]}
    (ha : ∀ x ∈ Icc (0 : ℝ) 1, a x = P₁.eval x / Q₁.eval x)
    (hc : ∀ y ∈ Icc (0 : ℝ) 1, c y = P₂.eval y / Q₂.eval y)
    (pos₁ : ∀ x ∈ Icc (0 : ℝ) 1, 0 < P₁.eval x ∧ 0 < Q₁.eval x)
    (pos₂ : ∀ y ∈ Icc (0 : ℝ) 1, 0 < P₂.eval y ∧ 0 < Q₂.eval y) {ψ : ℝ → ℝ}
    (hψ : ∀ u ∈ Icc (0 : ℝ) (∫ y in (0 : ℝ)..1, Real.sqrt (a y)),
      ψ u ∈ Icc (0 : ℝ) 1 ∧ ∫ y in (0 : ℝ)..ψ u, Real.sqrt (a y) = u)
    {k b x₀ x₁ : ℝ} (hx : x₀ < x₁)
    (edge : ∀ x ∈ Icc x₀ x₁, x ∈ Icc (0 : ℝ) 1 ∧ k * x + b ∈ Icc (0 : ℝ) 1) (hk : k ≠ 0) :
    ∃ h₁ h₂ : ℝ → ℝ,
      Arc (Ioo (∫ y in (0 : ℝ)..x₀, Real.sqrt (a y)) (∫ y in (0 : ℝ)..x₁, Real.sqrt (a y)))
        (fun u => ∫ y in (0 : ℝ)..k * ψ u + b, Real.sqrt (c y)) h₁ h₂ ∧
      ∀ u ∈ Ioo (∫ y in (0 : ℝ)..x₀, Real.sqrt (a y)) (∫ y in (0 : ℝ)..x₁, Real.sqrt (a y)),
        ψ u ∈ Ioo x₀ x₁ ∧
        0 < 2 * a (ψ u) * Real.sqrt (a (ψ u)) * Real.sqrt (c (k * ψ u + b)) *
          Q₁.eval (ψ u) ^ 2 * Q₂.eval (k * ψ u + b) ^ 2 * Real.sqrt (a (ψ u)) ∧
        h₂ u = k * (curvature P₁ Q₁ P₂ Q₂ k b).eval (ψ u) /
          (2 * a (ψ u) * Real.sqrt (a (ψ u)) * Real.sqrt (c (k * ψ u + b)) *
            Q₁.eval (ψ u) ^ 2 * Q₂.eval (k * ψ u + b) ^ 2 * Real.sqrt (a (ψ u))) := by
  have cA := ratio_continuousOn ha pos₁
  have cC := ratio_continuousOn hc pos₂
  have pA (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 < a x := by
    rw [ha x hx]; exact div_pos (pos₁ x hx).1 (pos₁ x hx).2
  have pC (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : 0 < c y := by
    rw [hc y hy]; exact div_pos (pos₂ y hy).1 (pos₂ y hy).2
  obtain ⟨-, -, hder⟩ := face_geometry cA cC pA pC hψ hx.le edge
  have inside (x : ℝ) (hxI : x ∈ Ioo x₀ x₁) : x ∈ Ioo (0 : ℝ) 1 ∧ k * x + b ∈ Ioo (0 : ℝ) 1 := by
    have l₀ := edge x₀ ⟨le_rfl, hx.le⟩
    have l₁ := edge x₁ ⟨hx.le, le_rfl⟩
    refine ⟨⟨l₀.1.1.trans_lt hxI.1, hxI.2.trans_le l₁.1.2⟩, ?_⟩
    rcases lt_or_gt_of_ne hk with hk | hk
    · constructor <;> nlinarith [l₀.2.1, l₀.2.2, l₁.2.1, l₁.2.2, hxI.1, hxI.2]
    · constructor <;> nlinarith [l₀.2.1, l₀.2.2, l₁.2.1, l₁.2.2, hxI.1, hxI.2]
  set I := Ioo (∫ y in (0 : ℝ)..x₀, Real.sqrt (a y)) (∫ y in (0 : ℝ)..x₁, Real.sqrt (a y))
  set D : ℝ → ℝ := fun x => 2 * a x * Real.sqrt (a x) * Real.sqrt (c (k * x + b)) *
    Q₁.eval x ^ 2 * Q₂.eval (k * x + b) ^ 2
  have Dpos (x : ℝ) (hxI : x ∈ Ioo x₀ x₁) : 0 < D x := by
    have e := edge x (Ioo_subset_Icc_self hxI)
    have := pA x e.1
    have := Real.sqrt_pos.2 (pA x e.1)
    have := Real.sqrt_pos.2 (pC _ e.2)
    have := (pos₁ x e.1).2
    have := (pos₂ _ e.2).2
    positivity
  set h₁ : ℝ → ℝ := fun u => k * Real.sqrt (c (k * ψ u + b)) / Real.sqrt (a (ψ u))
  set h₂ : ℝ → ℝ := fun u =>
    k * (curvature P₁ Q₁ P₂ Q₂ k b).eval (ψ u) / D (ψ u) * (Real.sqrt (a (ψ u)))⁻¹
  have ψcont : ContinuousOn ψ I := fun u hu => (hder u hu).2.2.continuousAt.continuousWithinAt
  have ψmaps : MapsTo ψ I (Ioo x₀ x₁) := fun u hu => (hder u hu).1
  -- The slope derivative is continuous on the open edge.
  have cD : ContinuousOn (fun x => k * (curvature P₁ Q₁ P₂ Q₂ k b).eval x / D x) (Ioo x₀ x₁) := by
    have ca : ContinuousOn a (Ioo x₀ x₁) :=
      cA.mono fun x hx' => (edge x (Ioo_subset_Icc_self hx')).1
    have cc : ContinuousOn (fun x => c (k * x + b)) (Ioo x₀ x₁) :=
      cC.comp (continuousOn_const.mul continuousOn_id |>.add continuousOn_const)
        fun x hx' => (edge x (Ioo_subset_Icc_self hx')).2
    refine (continuousOn_const.mul (curvature P₁ Q₁ P₂ Q₂ k b).continuous.continuousOn).div ?_
      fun x hx' => (Dpos x hx').ne'
    simp only [D]
    exact ((((continuousOn_const.mul ca).mul (Real.continuous_sqrt.comp_continuousOn ca)).mul
      (Real.continuous_sqrt.comp_continuousOn cc)).mul
      ((Q₁.continuous.comp_continuousOn continuousOn_id).pow 2)).mul
      ((Q₂.continuous.comp_continuousOn (continuousOn_const.mul continuousOn_id |>.add
        continuousOn_const)).pow 2)
  have csa : ContinuousOn (fun x => (Real.sqrt (a x))⁻¹) (Ioo x₀ x₁) :=
    (Real.continuous_sqrt.comp_continuousOn (cA.mono fun x hx' =>
      (edge x (Ioo_subset_Icc_self hx')).1)).inv₀ fun x hx' =>
        (Real.sqrt_pos.2 (pA x (edge x (Ioo_subset_Icc_self hx')).1)).ne'
  refine ⟨h₁, h₂, ⟨isOpen_Ioo, fun u hu => (hder u hu).2.1, fun u hu => ?_,
    (cD.mul csa).comp ψcont ψmaps⟩, fun u hu => ⟨(hder u hu).1, ?_, ?_⟩⟩
  · have hin := inside (ψ u) (hder u hu).1
    exact (face_slope_hasDerivAt ha hc pos₁ pos₂ hin.1 hin.2).comp u (hder u hu).2.2
  · have := Dpos (ψ u) (hder u hu).1
    have := Real.sqrt_pos.2 (pA (ψ u) (edge _ (Ioo_subset_Icc_self (hder u hu).1)).1)
    exact mul_pos (by assumption) this
  · have s := (Real.sqrt_pos.2 (pA (ψ u) (edge _ (Ioo_subset_Icc_self (hder u hu).1)).1)).ne'
    have dn := (Dpos (ψ u) (hder u hu).1).ne'
    simp only [h₂, D] at dn ⊢
    field_simp

private theorem const_arc {J : Set ℝ} (hJ : IsOpen J) (C : ℝ) :
    Arc J (fun _ => C) (fun _ => 0) (fun _ => 0) :=
  ⟨hJ, fun z _ => hasDerivAt_const z C, fun z _ => hasDerivAt_const z 0, continuousOn_const⟩

/-- Headline (faces as region pieces). Under the hypotheses of `face_convexity`, if `k N ≥ 0` on
`(x₀, x₁)` the flattened face is `C²` there with `h'' ≥ 0`, and if `k N < 0` it is strictly concave;
symmetrically `k N ≤ 0` gives `C²` with `h'' ≤ 0` and `k N > 0` strict convexity. These are the
upper and lower piece conditions of `Region` over `(F_a(x₀), F_a(x₁))`. -/
theorem face_pieces_region {a c : ℝ → ℝ} {P₁ Q₁ P₂ Q₂ : ℝ[X]}
    (ha : ∀ x ∈ Icc (0 : ℝ) 1, a x = P₁.eval x / Q₁.eval x)
    (hc : ∀ y ∈ Icc (0 : ℝ) 1, c y = P₂.eval y / Q₂.eval y)
    (pos₁ : ∀ x ∈ Icc (0 : ℝ) 1, 0 < P₁.eval x ∧ 0 < Q₁.eval x)
    (pos₂ : ∀ y ∈ Icc (0 : ℝ) 1, 0 < P₂.eval y ∧ 0 < Q₂.eval y) {ψ : ℝ → ℝ}
    (hψ : ∀ u ∈ Icc (0 : ℝ) (∫ y in (0 : ℝ)..1, Real.sqrt (a y)),
      ψ u ∈ Icc (0 : ℝ) 1 ∧ ∫ y in (0 : ℝ)..ψ u, Real.sqrt (a y) = u)
    {k b x₀ x₁ : ℝ} (hx : x₀ < x₁)
    (edge : ∀ x ∈ Icc x₀ x₁, x ∈ Icc (0 : ℝ) 1 ∧ k * x + b ∈ Icc (0 : ℝ) 1) :
    ((∀ x ∈ Ioo x₀ x₁, 0 ≤ k * (curvature P₁ Q₁ P₂ Q₂ k b).eval x) →
      ∃ h₁ h₂ : ℝ → ℝ, Arc (Ioo (∫ y in (0 : ℝ)..x₀, Real.sqrt (a y))
        (∫ y in (0 : ℝ)..x₁, Real.sqrt (a y))) (fun u => ∫ y in (0 : ℝ)..k * ψ u + b,
          Real.sqrt (c y)) h₁ h₂ ∧
        ∀ z ∈ Ioo (∫ y in (0 : ℝ)..x₀, Real.sqrt (a y)) (∫ y in (0 : ℝ)..x₁, Real.sqrt (a y)),
          0 ≤ h₂ z) ∧
    ((∀ x ∈ Ioo x₀ x₁, k * (curvature P₁ Q₁ P₂ Q₂ k b).eval x ≤ 0) →
      ∃ h₁ h₂ : ℝ → ℝ, Arc (Ioo (∫ y in (0 : ℝ)..x₀, Real.sqrt (a y))
        (∫ y in (0 : ℝ)..x₁, Real.sqrt (a y))) (fun u => ∫ y in (0 : ℝ)..k * ψ u + b,
          Real.sqrt (c y)) h₁ h₂ ∧
        ∀ z ∈ Ioo (∫ y in (0 : ℝ)..x₀, Real.sqrt (a y)) (∫ y in (0 : ℝ)..x₁, Real.sqrt (a y)),
          h₂ z ≤ 0) ∧
    ((∀ x ∈ Ioo x₀ x₁, k * (curvature P₁ Q₁ P₂ Q₂ k b).eval x < 0) →
      StrictConcaveOn ℝ (Ioo (∫ y in (0 : ℝ)..x₀, Real.sqrt (a y))
        (∫ y in (0 : ℝ)..x₁, Real.sqrt (a y))) fun u => ∫ y in (0 : ℝ)..k * ψ u + b,
          Real.sqrt (c y)) ∧
    ((∀ x ∈ Ioo x₀ x₁, 0 < k * (curvature P₁ Q₁ P₂ Q₂ k b).eval x) →
      StrictConvexOn ℝ (Ioo (∫ y in (0 : ℝ)..x₀, Real.sqrt (a y))
        (∫ y in (0 : ℝ)..x₁, Real.sqrt (a y))) fun u => ∫ y in (0 : ℝ)..k * ψ u + b,
          Real.sqrt (c y)) := by
  have conv := face_convexity ha hc pos₁ pos₂ hψ (k := k) (b := b) hx edge
  -- `k = 0`: the flattened face is a horizontal line.
  have flatk (hk : k = 0) : ∃ C : ℝ, (fun u => ∫ y in (0 : ℝ)..k * ψ u + b, Real.sqrt (c y)) =
      fun _ => C := ⟨∫ y in (0 : ℝ)..b, Real.sqrt (c y), by funext u; simp [hk]⟩
  refine ⟨fun hnn => ?_, fun hnp => ?_, fun hneg => ?_, fun hpos => ?_⟩
  · by_cases hk : k = 0
    · obtain ⟨C, hC⟩ := flatk hk
      exact ⟨_, _, hC ▸ const_arc isOpen_Ioo C, fun _ _ => le_rfl⟩
    · obtain ⟨h₁, h₂, A, hform⟩ := face_arc ha hc pos₁ pos₂ hψ hx edge hk
      refine ⟨h₁, h₂, A, fun z hz => ?_⟩
      obtain ⟨hin, hD, he⟩ := hform z hz
      rw [he]
      exact div_nonneg (hnn _ hin) hD.le
  · by_cases hk : k = 0
    · obtain ⟨C, hC⟩ := flatk hk
      exact ⟨_, _, hC ▸ const_arc isOpen_Ioo C, fun _ _ => le_rfl⟩
    · obtain ⟨h₁, h₂, A, hform⟩ := face_arc ha hc pos₁ pos₂ hψ hx edge hk
      refine ⟨h₁, h₂, A, fun z hz => ?_⟩
      obtain ⟨hin, hD, he⟩ := hform z hz
      rw [he]
      exact div_nonpos_of_nonpos_of_nonneg (hnp _ hin) hD.le
  · exact (conv.2.1 hneg).subset Ioo_subset_Icc_self (convex_Ioo _ _)
  · exact (conv.1 hpos).subset Ioo_subset_Icc_self (convex_Ioo _ _)

end

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.face_arc'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms face_arc

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.face_pieces_region'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms face_pieces_region

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable
