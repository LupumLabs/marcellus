import Max.Remeshing.RemeshingClosedInstrument
import Max.Remeshing.RemeshingProjectionGramOrder
import Max.Remeshing.SimplexBernsteinDiamond

/-! # Constant one for the diamond family of closed projection words

The parameters are the centers `a ∈ [-1/4, 1/4]` (`centers`, doubled coordinates). The data of
`Max.SimplexBernsteinDiamond` give the cross Gram `gram s t`, the frames `frameVec a`, the fields
`mixedWeight θ a` and the load `load a`. Let `b : ℝ → Fin 2 → H` be fields in a real inner product
space with `⟪b s i, b t j⟫_ℝ = gram s t i j` for all `s ≤ t` in `centers` (`Realizes`), and let
`P t` fix every `b t j` for every center `t` and send every `b s j` into the span of `b t` for all
centers `s`, `t`. Let target `n` of a word be `P (τ (n + 1))` with `τ (n + 1)` a center, let
`τ w.length = a`, let `⟪g, b a j⟫_ℝ = c * load a j` for both `j`, and let the input lie in the span
of `b a`. Then the absolute signed read of the word is at most the norm of the orthogonal
projection of `g` onto the span of `b a` times the root of twice the loss
(`diamond_closed_read_le`). For a center `a`, under `Realizes` and the same read condition, the
square of that norm is `c ^ 2` times `load a ⬝ᵥ ((gram a a)⁻¹ *ᵥ load a)` (`diamond_constant_sq`),
and `load 0 ⬝ᵥ ((gram 0 0)⁻¹ *ᵥ load 0) = 17 / 144` (`diamond_constant_zero`).

A field fixed by every target of a word has zero signed read (`read_eq_zero_of_fixed`). Assume
`Realizes`, `Fixes` (not `Into`), `Visits`, `τ w.length = a` and `⟪g, b a j⟫_ℝ = c * load a j` for
both `j`. Let a projector `Q` commute with every `P t` for every center `t` and fix every `b s j`
for every center `s`, such that every field fixed by both `P t` and `Q` lies in the span of `b t`
for every center `t`. If every target of the word fixes `g - Q g` and `P a x = x`, the same bound
holds (`diamond_closed_read_le_commuting`); the condition on `g - Q g` holds when `Q g = g`
(`diamond_closed_read_le_odd`). For any fields indexed by a finite type, on every parameter set,
the projectors onto the spans of `b t` satisfy `Fixes` and `Into` (`spanProjection_fixes_into`).
`Realizes centers b gram` forces `0 ≤ ∑ k, ∑ l, c k * c l * crossGram (σ k) (σ l) (ι k) (ι l)` for
every finite family of centers `σ k`, indices `ι k` and real coefficients `c k`
(`crossGram_psd_of_realizes`).
-/

namespace Max.RemeshingProjectionDiamondOrder

open RemeshingProjectionCycle RemeshingProjectionGramOrder SimplexBernsteinDiamond Matrix
open scoped InnerProductSpace

set_option autoImplicit false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The centers `[-1/4, 1/4]` of the diamond family, in doubled coordinates. -/
def centers : Set ℝ := Set.Icc (-1 / 4) (1 / 4)

theorem abs_le_of_center {a : ℝ} (ha : a ∈ centers) : |a| ≤ 1 / 4 :=
  abs_le.mpr ⟨by linarith [ha.1], ha.2⟩

/-- The weight `4 * startShift a / 5` of `weightMinus a` in the field of the start `a`. -/
noncomputable def startWeight (a : ℝ) : ℝ := 4 * startShift a / 5

section Signs

/-- For `0 ≤ θ ≤ 1`, the frames `frameVec` and the field `mixedWeight θ` satisfy
`OrthogonalFrames`, `PositiveFrames`, `CrossNonneg`, `Rise` and `Fall` for `gram` on
`centers`. -/
theorem diamond_signs {θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1) :
    OrthogonalFrames centers gram frameVec ∧ PositiveFrames centers gram frameVec ∧
      CrossNonneg centers gram frameVec ∧ Rise centers gram frameVec (mixedWeight θ) ∧
      Fall centers gram frameVec (mixedWeight θ) := by
  refine ⟨fun s _ i i' h => ?_, fun s hs i => frameVec_pos hs.1 hs.2 i,
    fun s hs t ht hst i j => ?_, fun s hs t ht hst i => ?_, fun s hs t ht hst i => ?_⟩
  · fin_cases i <;> fin_cases i'
    · exact absurd rfl h
    · exact frameVec_orthogonal s
    · change frameVec s 1 ⬝ᵥ (gram s s *ᵥ frameVec s 0) = 0
      rw [dotProduct_mulVec, ← mulVec_transpose, gram_symm, dotProduct_comm]
      exact frameVec_orthogonal s
    · exact absurd rfl h
  · rw [frameVec_cross]
    exact crossFrame_nonneg hs.1 hst.le ht.2 i j
  · rw [frameVec_forward]
    exact forwardDiff_mixed_nonneg θ0 θ1 hs.1 hst.le ht.2 i
  · rw [frameVec_reverse]
    exact reverseDiff_mixed_nonneg θ0 θ1 hs.1 hst.le ht.2 i

/-- For every center `a`, the determinant of `gram a a` is nonzero. -/
theorem gram_det_ne {a : ℝ} (ha : a ∈ centers) : (gram a a).det ≠ 0 := by
  have h := congrArg det (frame_gram_frame a)
  rw [det_mul, det_mul, det_transpose, det_fin_two_of] at h
  have p0 := frameVec_pos ha.1 ha.2 0
  have p1 := frameVec_pos ha.1 ha.2 1
  simp only [frameVec, Matrix.cons_val_zero, Matrix.cons_val_one] at p0 p1
  intro zero
  rw [zero, mul_zero, zero_mul, mul_zero, sub_zero] at h
  nlinarith

/-- For every center `a`, `load a` is `startScale a / 12` times
`gram a a *ᵥ mixedWeight (startWeight a) a`, and `0 ≤ startWeight a ≤ 1`. -/
theorem load_mixed {a : ℝ} (ha : a ∈ centers) :
    load a = (startScale a / 12) • (gram a a *ᵥ mixedWeight (startWeight a) a) ∧
      0 ≤ startWeight a ∧ startWeight a ≤ 1 :=
  load_eq_mixed (abs_le_of_center ha)

end Signs

section Words

/-- A field fixed by every target of a word has zero signed read for every input. -/
theorem read_eq_zero_of_fixed (w : List (Projection H)) (q x : H)
    (fixed : ∀ p ∈ w, p q = q) : ⟪q, wordMap w x - x⟫_ℝ = 0 := by
  have h := RemeshingClosedInstrument.read_eq_sub_common w q q x fixed
  rwa [sub_self, inner_zero_left] at h

private theorem center_of_visits {P : ℝ → Projection H} {τ : ℕ → ℝ}
    {w : List (Projection H)} {a : ℝ} (visits : Visits centers P τ w) (closed : τ w.length = a)
    (h : 0 < w.length) : a ∈ centers := by
  have mem := (visits (w.length - 1) (by omega)).1
  rwa [Nat.sub_add_cancel h, closed] at mem

private theorem empty_word (g x : H) {K : ℝ} (hK : 0 ≤ K) :
    |⟪g, wordMap [] x - x⟫_ℝ| ≤ K * Real.sqrt (2 * loss [] x) := by
  rw [wordMap_nil, sub_self, inner_zero_right, abs_zero]
  positivity

private theorem read_mixed {b : ℝ → Fin 2 → H} {a c : ℝ} (ha : a ∈ centers) {g : H}
    (read : ∀ j, ⟪g, b a j⟫_ℝ = c * load a j) (j : Fin 2) :
    ⟪g, b a j⟫_ℝ = (c * (startScale a / 12)) *
      (gram a a *ᵥ mixedWeight (startWeight a) a) j := by
  rw [read, (load_mixed ha).1, Pi.smul_apply, smul_eq_mul]
  ring

/-- Let `Realizes centers b gram`, `Fixes centers P b`, `Into centers P b`,
`Visits centers P τ w`, `τ w.length = a`, `⟪g, b a j⟫_ℝ = c * load a j` for both `j`, and let `x`
lie in the span of `b a`. Then the absolute signed read of `g` is at most the norm of the
orthogonal projection of `g` onto the span of `b a` times the root of twice the loss. -/
theorem diamond_closed_read_le (P : ℝ → Projection H) (b : ℝ → Fin 2 → H)
    (realizes : Realizes centers b gram) (fixes : Fixes centers P b) (into : Into centers P b)
    (w : List (Projection H)) (τ : ℕ → ℝ) (a c : ℝ) (g x : H)
    (visits : Visits centers P τ w) (closed : τ w.length = a)
    (read : ∀ j, ⟪g, b a j⟫_ℝ = c * load a j)
    (input : x ∈ Submodule.span ℝ (Set.range (b a))) :
    |⟪g, wordMap w x - x⟫_ℝ| ≤
      ‖(Submodule.span ℝ (Set.range (b a))).starProjection g‖ * Real.sqrt (2 * loss w x) := by
  rcases Nat.eq_zero_or_pos w.length with h | h
  · rw [List.length_eq_zero_iff.mp h]
    exact empty_word g x (norm_nonneg _)
  have ha := center_of_visits visits closed h
  obtain ⟨-, θ0, θ1⟩ := load_mixed ha
  obtain ⟨orthogonal, positive, cross, rise, fall⟩ := diamond_signs θ0 θ1
  exact closed_read_le_of_gram_projection centers P b gram frameVec
    (mixedWeight (startWeight a)) realizes orthogonal positive fixes into cross rise fall w τ a
    (c * (startScale a / 12)) g x visits closed (read_mixed ha read) input

/-- For a center `a`, `Realizes centers b gram` and `⟪g, b a j⟫_ℝ = c * load a j` for both `j`,
the squared norm of the orthogonal projection of `g` onto the span of `b a` is
`c ^ 2 * (load a ⬝ᵥ ((gram a a)⁻¹ *ᵥ load a))` and also
`(c * (startScale a / 12)) ^ 2` times
`mixedWeight (startWeight a) a ⬝ᵥ (gram a a *ᵥ mixedWeight (startWeight a) a)`. -/
theorem diamond_constant_sq (b : ℝ → Fin 2 → H) (realizes : Realizes centers b gram) {a : ℝ}
    (ha : a ∈ centers) (c : ℝ) (g : H) (read : ∀ j, ⟪g, b a j⟫_ℝ = c * load a j) :
    ‖(Submodule.span ℝ (Set.range (b a))).starProjection g‖ ^ 2 =
        c ^ 2 * (load a ⬝ᵥ ((gram a a)⁻¹ *ᵥ load a)) ∧
      ‖(Submodule.span ℝ (Set.range (b a))).starProjection g‖ ^ 2 =
        (c * (startScale a / 12)) ^ 2 *
          (mixedWeight (startWeight a) a ⬝ᵥ (gram a a *ᵥ mixedWeight (startWeight a) a)) := by
  obtain ⟨hload, -, -⟩ := load_mixed ha
  set m := mixedWeight (startWeight a) a with hm
  set r := startScale a / 12 with hr
  have proj := starProjection_eq realizes ha (fun _ => m) (c * r) g (read_mixed ha read)
  have mixed : ‖(Submodule.span ℝ (Set.range (b a))).starProjection g‖ ^ 2 =
      (c * r) ^ 2 * (m ⬝ᵥ (gram a a *ᵥ m)) := by
    rw [proj, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact congrArg _ (norm_field_sq realizes ha (fun _ => m))
  have unit : IsUnit (gram a a).det := isUnit_iff_ne_zero.mpr (gram_det_ne ha)
  have inv : (gram a a)⁻¹ *ᵥ load a = r • m := by
    rw [hload, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ unit, one_mulVec]
  refine ⟨?_, mixed⟩
  rw [mixed, inv, hload, dotProduct_smul, smul_dotProduct, dotProduct_comm, smul_eq_mul,
    smul_eq_mul]
  ring

/-- `load 0 ⬝ᵥ ((gram 0 0)⁻¹ *ᵥ load 0) = 17 / 144`. -/
theorem diamond_constant_zero : load 0 ⬝ᵥ ((gram 0 0)⁻¹ *ᵥ load 0) = 17 / 144 := by
  have center : (0 : ℝ) ∈ centers := by norm_num [centers]
  have unit : IsUnit (gram 0 0).det := isUnit_iff_ne_zero.mpr (gram_det_ne center)
  have l : load 0 = (1 / 12 : ℝ) • (gram 0 0 *ᵥ weight 0) := by
    rw [gram_zero_weight, smul_smul]
    norm_num
  have inv : (gram 0 0)⁻¹ *ᵥ load 0 = (1 / 12 : ℝ) • weight 0 := by
    rw [l, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ unit, one_mulVec]
  rw [inv, load_eq]
  simp [weight, dotProduct, Fin.sum_univ_two]
  norm_num

/-- Let `Realizes centers b gram` and `Fixes centers P b`. Let the projector `Q` commute with every
`P t` for every center `t`, fix every `b s j` for every center `s`, and let every field fixed by
both `P t` and `Q` lie in the span of `b t` for every center `t`. Let `Visits centers P τ w`,
`τ w.length = a`, `⟪g, b a j⟫_ℝ = c * load a j` for both `j`, let every target of the word fix
`g - Q g`, and let `P a x = x`. Then the absolute signed read of `g` is at most the norm of the
orthogonal projection of `g` onto the span of `b a` times the root of twice the loss. -/
theorem diamond_closed_read_le_commuting (P : ℝ → Projection H) (b : ℝ → Fin 2 → H)
    (realizes : Realizes centers b gram) (fixes : Fixes centers P b) (Q : Projection H)
    (commute : ∀ t ∈ centers, ∀ y, Q (P t y) = P t (Q y))
    (odd : ∀ s ∈ centers, ∀ j, Q (b s j) = b s j)
    (spanned : ∀ t ∈ centers, ∀ y, P t y = y → Q y = y →
      y ∈ Submodule.span ℝ (Set.range (b t)))
    (w : List (Projection H)) (τ : ℕ → ℝ) (a c : ℝ) (g x : H)
    (visits : Visits centers P τ w) (closed : τ w.length = a)
    (read : ∀ j, ⟪g, b a j⟫_ℝ = c * load a j) (common : ∀ p ∈ w, p (g - Q g) = g - Q g)
    (base : P a x = x) :
    |⟪g, wordMap w x - x⟫_ℝ| ≤
      ‖(Submodule.span ℝ (Set.range (b a))).starProjection g‖ * Real.sqrt (2 * loss w x) := by
  rcases Nat.eq_zero_or_pos w.length with h | h
  · rw [List.length_eq_zero_iff.mp h]
    exact empty_word g x (norm_nonneg _)
  have ha := center_of_visits visits closed h
  obtain ⟨-, θ0, θ1⟩ := load_mixed ha
  obtain ⟨orthogonal, positive, cross, rise, fall⟩ := diamond_signs θ0 θ1
  have into := into_of_commuting centers P b Q commute odd spanned
  have readQ (j : Fin 2) : ⟪Q g, b a j⟫_ℝ = c * load a j := by
    rw [Q.symmetric, odd a ha j, read]
  have bound := closed_read_le_of_gram_commuting centers P b gram frameVec
    (mixedWeight (startWeight a)) realizes orthogonal positive fixes into cross rise fall w τ a
    (c * (startScale a / 12)) (Q g) x visits closed (read_mixed ha readQ) Q commute
    (Q.idempotent g) (spanned a ha) base
  have split : ⟪g, wordMap w x - x⟫_ℝ = ⟪Q g, wordMap w x - x⟫_ℝ := by
    have zero := read_eq_zero_of_fixed w (g - Q g) x common
    rw [inner_sub_left] at zero
    linarith
  have constant : |c * (startScale a / 12)| *
      ‖∑ j, mixedWeight (startWeight a) a j • b a j‖ =
        ‖(Submodule.span ℝ (Set.range (b a))).starProjection g‖ := by
    rw [starProjection_eq realizes ha (mixedWeight (startWeight a)) _ g (read_mixed ha read),
      norm_smul, Real.norm_eq_abs]
  rw [split, ← constant]
  exact bound

/-- Let `Realizes centers b gram` and `Fixes centers P b`. Let the projector `Q` commute with every
`P t` for every center `t`, fix every `b s j` for every center `s`, and let every field fixed by
both `P t` and `Q` lie in the span of `b t` for every center `t`. Let `Visits centers P τ w`,
`τ w.length = a`, `⟪g, b a j⟫_ℝ = c * load a j` for both `j`, `Q g = g`, and `P a x = x`. Then the
absolute signed read of `g` is at most the norm of the orthogonal projection of `g` onto the span
of `b a` times the root of twice the loss. -/
theorem diamond_closed_read_le_odd (P : ℝ → Projection H) (b : ℝ → Fin 2 → H)
    (realizes : Realizes centers b gram) (fixes : Fixes centers P b) (Q : Projection H)
    (commute : ∀ t ∈ centers, ∀ y, Q (P t y) = P t (Q y))
    (odd : ∀ s ∈ centers, ∀ j, Q (b s j) = b s j)
    (spanned : ∀ t ∈ centers, ∀ y, P t y = y → Q y = y →
      y ∈ Submodule.span ℝ (Set.range (b t)))
    (w : List (Projection H)) (τ : ℕ → ℝ) (a c : ℝ) (g x : H)
    (visits : Visits centers P τ w) (closed : τ w.length = a)
    (read : ∀ j, ⟪g, b a j⟫_ℝ = c * load a j) (fixed : Q g = g) (base : P a x = x) :
    |⟪g, wordMap w x - x⟫_ℝ| ≤
      ‖(Submodule.span ℝ (Set.range (b a))).starProjection g‖ * Real.sqrt (2 * loss w x) :=
  diamond_closed_read_le_commuting P b realizes fixes Q commute odd spanned w τ a c g x visits
    closed read (fun p _ => by rw [fixed, sub_self, map_zero]) base

end Words

section Models

variable {ι : Type*} [Fintype ι]

/-- For any fields `b`, on every parameter set `S`, the projectors onto the spans of `b t`
satisfy `Fixes` and `Into`. -/
theorem spanProjection_fixes_into (S : Set ℝ) (b : ℝ → ι → H) :
    Fixes S (fun t => Projection.ofSubmodule (Submodule.span ℝ (Set.range (b t)))) b ∧
      Into S (fun t => Projection.ofSubmodule (Submodule.span ℝ (Set.range (b t)))) b := by
  refine ⟨fun t _ j => ?_, fun s _ t _ j => ?_⟩
  · exact Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span ⟨j, rfl⟩)
  · exact Submodule.starProjection_apply_mem _ _

/-- If `Realizes centers b gram`, then for every finite family of centers `σ k`, indices `ι k` and
real coefficients `c k`, `0 ≤ ∑ k, ∑ l, c k * c l * crossGram (σ k) (σ l) (ι k) (ι l)`. -/
theorem crossGram_psd_of_realizes (b : ℝ → Fin 2 → H) (realizes : Realizes centers b gram)
    {n : ℕ} (σ : Fin n → ℝ) (index : Fin n → Fin 2) (c : Fin n → ℝ)
    (mem : ∀ k, σ k ∈ centers) :
    0 ≤ ∑ k, ∑ l, c k * c l * crossGram (σ k) (σ l) (index k) (index l) := by
  have entry (s t : ℝ) (hs : s ∈ centers) (ht : t ∈ centers) (i j : Fin 2) :
      crossGram s t i j = ⟪b s i, b t j⟫_ℝ := by
    rcases le_or_gt s t with hst | hst
    · rw [crossGram_of_le hst, realizes s hs t ht hst]
    · rw [crossGram_of_lt hst, transpose_apply, ← realizes t ht s hs hst.le, real_inner_comm]
  have sum : ∑ k, ∑ l, c k * c l * crossGram (σ k) (σ l) (index k) (index l) =
      ⟪∑ k, c k • b (σ k) (index k), ∑ l, c l • b (σ l) (index l)⟫_ℝ := by
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [entry _ _ (mem k) (mem l), real_inner_comm (b (σ k) (index k)), mul_assoc]
  rw [sum, real_inner_self_eq_norm_sq]
  positivity

end Models

end Max.RemeshingProjectionDiamondOrder

/-- info: 'Max.RemeshingProjectionDiamondOrder.diamond_closed_read_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionDiamondOrder.diamond_closed_read_le

/-- info: 'Max.RemeshingProjectionDiamondOrder.diamond_constant_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionDiamondOrder.diamond_constant_sq

/-- info: 'Max.RemeshingProjectionDiamondOrder.diamond_constant_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionDiamondOrder.diamond_constant_zero

/-- info: 'Max.RemeshingProjectionDiamondOrder.diamond_closed_read_le_commuting' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionDiamondOrder.diamond_closed_read_le_commuting

/-- info: 'Max.RemeshingProjectionDiamondOrder.read_eq_zero_of_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionDiamondOrder.read_eq_zero_of_fixed

/-- info: 'Max.RemeshingProjectionDiamondOrder.spanProjection_fixes_into' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionDiamondOrder.spanProjection_fixes_into

/-- info: 'Max.RemeshingProjectionDiamondOrder.crossGram_psd_of_realizes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionDiamondOrder.crossGram_psd_of_realizes
