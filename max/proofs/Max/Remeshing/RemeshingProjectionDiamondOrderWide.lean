import Max.Remeshing.RemeshingProjectionGramOrder
import Max.Remeshing.SimplexBernsteinDiamondWide

/-! # Constant one for the diamond family on the wider interval

The parameters are the centers `a ∈ [-1/2, 1/2]` (`wideCenters`, doubled coordinates). The data of
`Max.SimplexBernsteinDiamondWide` give the cross Gram `gram s t` of `Max.SimplexBernsteinDiamond`,
the frames `wideVec a`, the fields `fieldH a` and `fieldHp a`, and the load `load a`.
`wide_signs` gives `OrthogonalFrames`, `PositiveFrames`, `CrossNonneg`, and `Rise` and `Fall` for
both fields, on `wideCenters`. For a center `a` the field of the start is
`(1 - startTheta a) • fieldH + startTheta a • fieldHp` with `0 < startTheta a < 1`, and
`wide_read` rewrites the read condition `⟪g, b a j⟫_ℝ = c * load a j` in the form that
`Max.RemeshingProjectionGramOrder` assumes, with the constant `c * wideScale a`.

Let `b : ℝ → Fin 2 → H` be fields in a real inner product space with `Realizes wideCenters b gram`,
let `P t` satisfy `Fixes wideCenters P b` and `Into wideCenters P b`, let
`Visits wideCenters P τ w` hold, let `τ w.length = a`, let `⟪g, b a j⟫_ℝ = c * load a j` for both
`j`, and let `x` lie in the span of `b a`. Then `wide_closed_read_le`, through
`closed_read_le_of_two_fields`, gives `|⟪g, Wx - x⟫_ℝ| ≤ ‖Π_a g‖ √(2 L(x))`, where `W` is the word
map, `L` the loss and `Π_a` the orthogonal projection onto the span of `b a`.
`wide_closed_read_le_odd`, through `closed_read_le_of_gram_commuting`, gives the same bound under
`Realizes` and `Fixes` without `Into`, for a projector `Q` that commutes with every `P t` for every
center `t`, fixes every `b s j` for every center `s`, and such that every field fixed by both `P t`
and `Q` lies in the span of `b t` for every center `t`, when `Q g = g` and `P a x = x`.
-/

namespace Max.RemeshingProjectionDiamondOrderWide

open RemeshingProjectionCycle RemeshingProjectionGramOrder SimplexBernsteinDiamond
  SimplexBernsteinDiamondWide Matrix
open scoped InnerProductSpace

set_option autoImplicit false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The centers `[-1/2, 1/2]` of the diamond family, in doubled coordinates. -/
def wideCenters : Set ℝ := Set.Icc (-1 / 2) (1 / 2)

/-- The field of the start `a`, `(1 - startTheta a) • fieldH s + startTheta a • fieldHp s`, at
every real `s`. -/
noncomputable def startField (a : ℝ) (s : ℝ) : Fin 2 → ℝ :=
  (1 - startTheta a) • fieldH s + startTheta a • fieldHp s

section Signs

/-- The frames `wideVec` satisfy `OrthogonalFrames`, `PositiveFrames` and `CrossNonneg` for
`gram` on `wideCenters`, and the fields `fieldH` and `fieldHp` satisfy `Rise` and `Fall`. -/
theorem wide_signs :
    OrthogonalFrames wideCenters gram wideVec ∧ PositiveFrames wideCenters gram wideVec ∧
      CrossNonneg wideCenters gram wideVec ∧ Rise wideCenters gram wideVec fieldH ∧
      Fall wideCenters gram wideVec fieldH ∧ Rise wideCenters gram wideVec fieldHp ∧
      Fall wideCenters gram wideVec fieldHp := by
  refine ⟨fun s _ i i' h => ?_, fun s hs i => wideVec_pos hs.1 hs.2 i,
    fun s hs t ht hst i j => ?_, fun s hs t ht hst i => ?_, fun s hs t ht hst i => ?_,
    fun s hs t ht hst i => ?_, fun s hs t ht hst i => ?_⟩
  · fin_cases i <;> fin_cases i'
    · exact absurd rfl h
    · exact wideVec_orthogonal s
    · change wideVec s 1 ⬝ᵥ (gram s s *ᵥ wideVec s 0) = 0
      rw [dotProduct_mulVec, ← mulVec_transpose, gram_symm, dotProduct_comm]
      exact wideVec_orthogonal s
    · exact absurd rfl h
  · rw [wideVec_cross]
    exact wideCross_nonneg hs.1 hst.le ht.2 i j
  · rw [wideVec_forward]
    exact wideForward_fieldH_nonneg hs.1 hst.le ht.2 i
  · rw [wideVec_reverse]
    exact wideReverse_fieldH_nonneg hs.1 hst.le ht.2 i
  · rw [wideVec_forward]
    exact wideForward_fieldHp_nonneg hs.1 hst.le ht.2 i
  · rw [wideVec_reverse]
    exact wideReverse_fieldHp_nonneg hs.1 hst.le ht.2 i

/-- For a center `a`, `⟪g, b a j⟫_ℝ = c * load a j` for both `j` is the read condition of
`Max.RemeshingProjectionGramOrder` for the field `startField a` with the constant
`c * wideScale a`. -/
theorem wide_read {b : ℝ → Fin 2 → H} {a c : ℝ} (ha : a ∈ wideCenters) {g : H}
    (read : ∀ j, ⟪g, b a j⟫_ℝ = c * load a j) (j : Fin 2) :
    ⟪g, b a j⟫_ℝ = (c * wideScale a) * (gram a a *ᵥ startField a a) j := by
  rw [read, (load_eq_wideMixed ha.1 ha.2).1, Pi.smul_apply, smul_eq_mul, startField]
  ring

end Signs

section Words

private theorem center_of_visits {P : ℝ → Projection H} {τ : ℕ → ℝ}
    {w : List (Projection H)} {a : ℝ} (visits : Visits wideCenters P τ w)
    (closed : τ w.length = a) (h : 0 < w.length) : a ∈ wideCenters := by
  have mem := (visits (w.length - 1) (by omega)).1
  rwa [Nat.sub_add_cancel h, closed] at mem

private theorem empty_word (g x : H) {K : ℝ} (hK : 0 ≤ K) :
    |⟪g, wordMap [] x - x⟫_ℝ| ≤ K * Real.sqrt (2 * loss [] x) := by
  rw [wordMap_nil, sub_self, inner_zero_right, abs_zero]
  positivity

/-- Let `Realizes wideCenters b gram`, `Fixes wideCenters P b`, `Into wideCenters P b`,
`Visits wideCenters P τ w`, `τ w.length = a`, `⟪g, b a j⟫_ℝ = c * load a j` for both `j`, and let
`x` lie in the span of `b a`. Then the absolute signed read of `g` is at most the norm of the
orthogonal projection of `g` onto the span of `b a` times the root of twice the loss. -/
theorem wide_closed_read_le (P : ℝ → Projection H) (b : ℝ → Fin 2 → H)
    (realizes : Realizes wideCenters b gram) (fixes : Fixes wideCenters P b)
    (into : Into wideCenters P b) (w : List (Projection H)) (τ : ℕ → ℝ) (a c : ℝ) (g x : H)
    (visits : Visits wideCenters P τ w) (closed : τ w.length = a)
    (read : ∀ j, ⟪g, b a j⟫_ℝ = c * load a j)
    (input : x ∈ Submodule.span ℝ (Set.range (b a))) :
    |⟪g, wordMap w x - x⟫_ℝ| ≤
      ‖(Submodule.span ℝ (Set.range (b a))).starProjection g‖ * Real.sqrt (2 * loss w x) := by
  rcases Nat.eq_zero_or_pos w.length with h | h
  · rw [List.length_eq_zero_iff.mp h]
    exact empty_word g x (norm_nonneg _)
  have ha := center_of_visits visits closed h
  obtain ⟨-, θ0, θ1⟩ := load_eq_wideMixed ha.1 ha.2
  obtain ⟨orthogonal, positive, cross, riseH, fallH, riseHp, fallHp⟩ := wide_signs
  have bound := closed_read_le_of_two_fields wideCenters P b gram wideVec fieldH fieldHp
    (startTheta a) θ0.le θ1.le realizes orthogonal positive fixes into cross riseH fallH riseHp
    fallHp w τ a (c * wideScale a) g x visits closed (wide_read ha read) input
  have constant : |c * wideScale a| * ‖∑ j, startField a a j • b a j‖ =
      ‖(Submodule.span ℝ (Set.range (b a))).starProjection g‖ := by
    rw [starProjection_eq realizes ha (startField a) _ g (wide_read ha read), norm_smul,
      Real.norm_eq_abs]
  rw [← constant]
  exact bound

/-- Let `Realizes wideCenters b gram` and `Fixes wideCenters P b`. Let the projector `Q` commute
with every `P t` for every center `t`, fix every `b s j` for every center `s`, and let every field
fixed by both `P t` and `Q` lie in the span of `b t` for every center `t`. Let
`Visits wideCenters P τ w`, `τ w.length = a`, `⟪g, b a j⟫_ℝ = c * load a j` for both `j`,
`Q g = g`, and `P a x = x`. Then the absolute signed read of `g` is at most the norm of the
orthogonal projection of `g` onto the span of `b a` times the root of twice the loss. -/
theorem wide_closed_read_le_odd (P : ℝ → Projection H) (b : ℝ → Fin 2 → H)
    (realizes : Realizes wideCenters b gram) (fixes : Fixes wideCenters P b) (Q : Projection H)
    (commute : ∀ t ∈ wideCenters, ∀ y, Q (P t y) = P t (Q y))
    (odd : ∀ s ∈ wideCenters, ∀ j, Q (b s j) = b s j)
    (spanned : ∀ t ∈ wideCenters, ∀ y, P t y = y → Q y = y →
      y ∈ Submodule.span ℝ (Set.range (b t)))
    (w : List (Projection H)) (τ : ℕ → ℝ) (a c : ℝ) (g x : H)
    (visits : Visits wideCenters P τ w) (closed : τ w.length = a)
    (read : ∀ j, ⟪g, b a j⟫_ℝ = c * load a j) (fixed : Q g = g) (base : P a x = x) :
    |⟪g, wordMap w x - x⟫_ℝ| ≤
      ‖(Submodule.span ℝ (Set.range (b a))).starProjection g‖ * Real.sqrt (2 * loss w x) := by
  rcases Nat.eq_zero_or_pos w.length with h | h
  · rw [List.length_eq_zero_iff.mp h]
    exact empty_word g x (norm_nonneg _)
  have ha := center_of_visits visits closed h
  obtain ⟨-, θ0, θ1⟩ := load_eq_wideMixed ha.1 ha.2
  obtain ⟨orthogonal, positive, cross, riseH, fallH, riseHp, fallHp⟩ := wide_signs
  have into := into_of_commuting wideCenters P b Q commute odd spanned
  have bound := closed_read_le_of_gram_commuting wideCenters P b gram wideVec (startField a)
    realizes orthogonal positive fixes into cross (rise_convex θ0.le θ1.le riseH riseHp)
    (fall_convex θ0.le θ1.le fallH fallHp) w τ a (c * wideScale a) g x visits closed
    (wide_read ha read) Q commute fixed (spanned a ha) base
  have constant : |c * wideScale a| * ‖∑ j, startField a a j • b a j‖ =
      ‖(Submodule.span ℝ (Set.range (b a))).starProjection g‖ := by
    rw [starProjection_eq realizes ha (startField a) _ g (wide_read ha read), norm_smul,
      Real.norm_eq_abs]
  rw [← constant]
  exact bound

end Words

end Max.RemeshingProjectionDiamondOrderWide

/-- info: 'Max.RemeshingProjectionDiamondOrderWide.wide_signs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionDiamondOrderWide.wide_signs

/-- info: 'Max.RemeshingProjectionDiamondOrderWide.wide_closed_read_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionDiamondOrderWide.wide_closed_read_le

/-- info: 'Max.RemeshingProjectionDiamondOrderWide.wide_closed_read_le_odd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionDiamondOrderWide.wide_closed_read_le_odd
