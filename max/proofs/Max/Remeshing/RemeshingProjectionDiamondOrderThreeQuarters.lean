import Max.Remeshing.RemeshingProjectionGramOrder
import Max.Remeshing.SimplexBernsteinDiamondThreeQuarters

/-! # Constant one for the diamond family on the interval `[-3/4, 3/4]`

The parameters are the centers `a ∈ [-3/4, 3/4]` (`tqCenters`, doubled coordinates). The data of
`Max.SimplexBernsteinDiamondThreeQuarters` give the cross Gram `gram s t` of
`Max.SimplexBernsteinDiamond`, the frames `tqVec a`, one field `tqField a` for every start, and the
load `load a`. `tq_signs` gives `OrthogonalFrames`, `PositiveFrames`, `CrossNonneg`, `Rise` and
`Fall` for `tqField`, on `tqCenters`; `PositiveFrames` comes from `tqVec_pos`, which reads the
bound of `frameUK` through the two frame-form identities. For a center `a`, `tq_read` rewrites the
read condition `⟪g, b a j⟫_ℝ = c * load a j` in the form that `Max.RemeshingProjectionGramOrder`
assumes, with the constant `c * (3 * scaleC a)⁻¹`.

Let `b : ℝ → Fin 2 → H` be fields in a real inner product space with `Realizes tqCenters b gram`,
let `P t` satisfy `Fixes tqCenters P b` and `Into tqCenters P b`, let `Visits tqCenters P τ w`
hold, let `τ w.length = a`, let `⟪g, b a j⟫_ℝ = c * load a j` for both `j`, and let `x` lie in the
span of `b a`. Then `tq_closed_read_le`, through `closed_read_le_of_gram_projection`, gives
`|⟪g, Wx - x⟫_ℝ| ≤ ‖Π_a g‖ √(2 L(x))`, where `W` is the word map, `L` the loss and `Π_a` the
orthogonal projection onto the span of `b a`. `tq_closed_read_le_odd`, through
`closed_read_le_of_gram_commuting`, gives the same bound under `Realizes` and `Fixes` without
`Into`, for a projector `Q` that commutes with every `P t` for every center `t`, fixes every
`b s j` for every center `s`, and such that every field fixed by both `P t` and `Q` lies in the
span of `b t` for every center `t`, when `Q g = g` and `P a x = x`.

Control. `tq_crossNonneg_fails`: on every parameter set that contains `19/25` and `761/1000`, the
frames `tqVec` do not satisfy `CrossNonneg` for `gram`, by `tqCross_01_neg`. This is a limit of the
certificate on `tqCenters`.
-/

namespace Max.RemeshingProjectionDiamondOrderThreeQuarters

open RemeshingProjectionCycle RemeshingProjectionGramOrder SimplexBernsteinDiamond
  SimplexBernsteinDiamondThreeQuarters Matrix
open scoped InnerProductSpace

set_option autoImplicit false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The centers `[-3/4, 3/4]` of the diamond family, in doubled coordinates. -/
def tqCenters : Set ℝ := Set.Icc (-3 / 4) (3 / 4)

section Signs

/-- The frames `tqVec` satisfy `OrthogonalFrames`, `PositiveFrames` and `CrossNonneg` for `gram`
on `tqCenters`, and the field `tqField` satisfies `Rise` and `Fall`. -/
theorem tq_signs :
    OrthogonalFrames tqCenters gram tqVec ∧ PositiveFrames tqCenters gram tqVec ∧
      CrossNonneg tqCenters gram tqVec ∧ Rise tqCenters gram tqVec tqField ∧
      Fall tqCenters gram tqVec tqField := by
  refine ⟨fun s _ i i' h => ?_, fun s hs i => tqVec_pos hs.1 hs.2 i,
    fun s hs t ht hst i j => ?_, fun s hs t ht hst i => ?_, fun s hs t ht hst i => ?_⟩
  · fin_cases i <;> fin_cases i'
    · exact absurd rfl h
    · exact tqVec_orthogonal s
    · change tqVec s 1 ⬝ᵥ (gram s s *ᵥ tqVec s 0) = 0
      rw [dotProduct_mulVec, ← mulVec_transpose, gram_symm, dotProduct_comm]
      exact tqVec_orthogonal s
    · exact absurd rfl h
  · rw [tqVec_cross]
    exact tqCross_nonneg hs.1 hst.le ht.2 i j
  · rw [tqVec_forward]
    exact tqForward_nonneg hs.1 hst.le ht.2 i
  · rw [tqVec_reverse]
    exact tqReverse_nonneg hs.1 hst.le ht.2 i

/-- For a center `a`, `⟪g, b a j⟫_ℝ = c * load a j` for both `j` is the read condition of
`Max.RemeshingProjectionGramOrder` for the field `tqField` with the constant
`c * (3 * scaleC a)⁻¹`. -/
theorem tq_read {b : ℝ → Fin 2 → H} {a c : ℝ} (ha : a ∈ tqCenters) {g : H}
    (read : ∀ j, ⟪g, b a j⟫_ℝ = c * load a j) (j : Fin 2) :
    ⟪g, b a j⟫_ℝ = (c * (3 * scaleC a)⁻¹) * (gram a a *ᵥ tqField a) j := by
  rw [read, load_eq_tqField ha.1 ha.2, Pi.smul_apply, smul_eq_mul]
  ring

end Signs

section Words

private theorem center_of_visits {P : ℝ → Projection H} {τ : ℕ → ℝ}
    {w : List (Projection H)} {a : ℝ} (visits : Visits tqCenters P τ w)
    (closed : τ w.length = a) (h : 0 < w.length) : a ∈ tqCenters := by
  have mem := (visits (w.length - 1) (by omega)).1
  rwa [Nat.sub_add_cancel h, closed] at mem

/-- Let `Realizes tqCenters b gram`, `Fixes tqCenters P b`, `Into tqCenters P b`,
`Visits tqCenters P τ w`, `τ w.length = a`, `⟪g, b a j⟫_ℝ = c * load a j` for both `j`, and let `x`
lie in the span of `b a`. Then the absolute signed read of `g` is at most the norm of the
orthogonal projection of `g` onto the span of `b a` times the root of twice the loss. -/
theorem tq_closed_read_le (P : ℝ → Projection H) (b : ℝ → Fin 2 → H)
    (realizes : Realizes tqCenters b gram) (fixes : Fixes tqCenters P b)
    (into : Into tqCenters P b) (w : List (Projection H)) (τ : ℕ → ℝ) (a c : ℝ) (g x : H)
    (visits : Visits tqCenters P τ w) (closed : τ w.length = a)
    (read : ∀ j, ⟪g, b a j⟫_ℝ = c * load a j)
    (input : x ∈ Submodule.span ℝ (Set.range (b a))) :
    |⟪g, wordMap w x - x⟫_ℝ| ≤
      ‖(Submodule.span ℝ (Set.range (b a))).starProjection g‖ * Real.sqrt (2 * loss w x) := by
  rcases Nat.eq_zero_or_pos w.length with h | h
  · rw [List.length_eq_zero_iff.mp h, wordMap_nil, sub_self, inner_zero_right, abs_zero]
    positivity
  have ha := center_of_visits visits closed h
  obtain ⟨orthogonal, positive, cross, rise, fall⟩ := tq_signs
  exact closed_read_le_of_gram_projection tqCenters P b gram tqVec tqField realizes orthogonal
    positive fixes into cross rise fall w τ a (c * (3 * scaleC a)⁻¹) g x visits closed
    (tq_read ha read) input

/-- Let `Realizes tqCenters b gram` and `Fixes tqCenters P b`. Let the projector `Q` commute with
every `P t` for every center `t`, fix every `b s j` for every center `s`, and let every field fixed
by both `P t` and `Q` lie in the span of `b t` for every center `t`. Let `Visits tqCenters P τ w`,
`τ w.length = a`, `⟪g, b a j⟫_ℝ = c * load a j` for both `j`, `Q g = g`, and `P a x = x`. Then the
absolute signed read of `g` is at most the norm of the orthogonal projection of `g` onto the span
of `b a` times the root of twice the loss. -/
theorem tq_closed_read_le_odd (P : ℝ → Projection H) (b : ℝ → Fin 2 → H)
    (realizes : Realizes tqCenters b gram) (fixes : Fixes tqCenters P b) (Q : Projection H)
    (commute : ∀ t ∈ tqCenters, ∀ y, Q (P t y) = P t (Q y))
    (odd : ∀ s ∈ tqCenters, ∀ j, Q (b s j) = b s j)
    (spanned : ∀ t ∈ tqCenters, ∀ y, P t y = y → Q y = y →
      y ∈ Submodule.span ℝ (Set.range (b t)))
    (w : List (Projection H)) (τ : ℕ → ℝ) (a c : ℝ) (g x : H)
    (visits : Visits tqCenters P τ w) (closed : τ w.length = a)
    (read : ∀ j, ⟪g, b a j⟫_ℝ = c * load a j) (fixed : Q g = g) (base : P a x = x) :
    |⟪g, wordMap w x - x⟫_ℝ| ≤
      ‖(Submodule.span ℝ (Set.range (b a))).starProjection g‖ * Real.sqrt (2 * loss w x) := by
  rcases Nat.eq_zero_or_pos w.length with h | h
  · rw [List.length_eq_zero_iff.mp h, wordMap_nil, sub_self, inner_zero_right, abs_zero]
    positivity
  have ha := center_of_visits visits closed h
  obtain ⟨orthogonal, positive, cross, rise, fall⟩ := tq_signs
  have into := into_of_commuting tqCenters P b Q commute odd spanned
  have bound := closed_read_le_of_gram_commuting tqCenters P b gram tqVec tqField realizes
    orthogonal positive fixes into cross rise fall w τ a (c * (3 * scaleC a)⁻¹) g x visits closed
    (tq_read ha read) Q commute fixed (spanned a ha) base
  have constant : |c * (3 * scaleC a)⁻¹| * ‖∑ j, tqField a j • b a j‖ =
      ‖(Submodule.span ℝ (Set.range (b a))).starProjection g‖ := by
    rw [starProjection_eq realizes ha tqField _ g (tq_read ha read), norm_smul,
      Real.norm_eq_abs]
  rw [← constant]
  exact bound

end Words

/-- On every parameter set `S` that contains `19/25` and `761/1000`, the frames `tqVec` do not
satisfy `CrossNonneg S gram tqVec`. -/
theorem tq_crossNonneg_fails {S : Set ℝ} (h1 : (19 / 25 : ℝ) ∈ S) (h2 : (761 / 1000 : ℝ) ∈ S) :
    ¬ CrossNonneg S gram tqVec := by
  intro cross
  have h := cross _ h1 _ h2 (by norm_num) 0 1
  rw [tqVec_cross] at h
  exact absurd h (not_le.mpr tqCross_01_neg)

end Max.RemeshingProjectionDiamondOrderThreeQuarters

/-- info: 'Max.RemeshingProjectionDiamondOrderThreeQuarters.tq_signs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionDiamondOrderThreeQuarters.tq_signs

/-- info: 'Max.RemeshingProjectionDiamondOrderThreeQuarters.tq_closed_read_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionDiamondOrderThreeQuarters.tq_closed_read_le

/-- info: 'Max.RemeshingProjectionDiamondOrderThreeQuarters.tq_closed_read_le_odd' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionDiamondOrderThreeQuarters.tq_closed_read_le_odd

/-- info: 'Max.RemeshingProjectionDiamondOrderThreeQuarters.tq_crossNonneg_fails' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionDiamondOrderThreeQuarters.tq_crossNonneg_fails
