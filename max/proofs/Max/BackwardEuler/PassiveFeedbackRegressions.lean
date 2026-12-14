import Max.BackwardEuler.PassiveFeedback

/-! Rational controls for passivity, hidden modes, and feedback residuals. -/

namespace Max.PassiveFeedback.Regressions

set_option autoImplicit false

open LinearMap (BilinForm)

private def unit : BilinForm ℚ ℚ := BilinForm.linMulLin LinearMap.id LinearMap.id

@[simp] private theorem unit_apply (x y : ℚ) : unit x y = x * y := rfl

private theorem unit_metric : IsMetric unit where
  symm := ⟨fun x y => by simp [mul_comm]⟩
  pos := fun x hx => by simpa only [unit_apply, pow_two] using sq_pos_of_ne_zero hx

private def one : ℚ →ₗ[ℚ] ℚ := LinearMap.id

@[simp] private theorem one_apply (x : ℚ) : one x = x := rfl

private theorem one_preserves : Preserves unit one := fun _ _ => rfl

/-! The first internal coordinate couples to the exterior. The second is hidden. -/

private def two : BilinForm ℚ (ℚ × ℚ) := productForm unit unit

private def coupled : ℚ × (ℚ × ℚ) →ₗ[ℚ] ℚ × (ℚ × ℚ) where
  toFun v := (v.2.1, (v.1, v.2.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem coupled_lossless : Preserves (productForm unit two) coupled := by
  rintro ⟨x, u, v⟩ ⟨x', u', v'⟩
  change u * u' + (x * x' + v * v') = x * x' + (u * u' + v * v')
  ring

private theorem coupled_compatible (x u v : ℚ) :
    Compatible coupled LinearMap.id x (u, v) ↔ u = x := by
  change (u, v) = (x, v) ↔ u = x
  simp

/-- A lossless coupled system has a unique exterior response and a free internal coordinate. -/
theorem singular_with_hidden_observable :
    Preserves (productForm unit two) coupled ∧
      (∀ x v : ℚ, Compatible coupled LinearMap.id x (x, v)) ∧
      (∀ (x : ℚ) (y : ℚ × ℚ), Compatible coupled LinearMap.id x y → (coupled (x, y)).1 = x) ∧
      ¬ (LinearMap.ker (feedbackDefect coupled LinearMap.id) ≤
        LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)) := by
  refine ⟨coupled_lossless, fun x v => (coupled_compatible x x v).mpr rfl, ?_, ?_⟩
  · rintro x ⟨u, v⟩ h
    exact (coupled_compatible x u v).mp h
  · intro contain
    have hidden : (0, 1) ∈ LinearMap.ker (feedbackDefect coupled LinearMap.id) :=
      LinearMap.mem_ker.mpr (by
        change (0, 1) - ((0, 1) : ℚ × ℚ) = 0
        exact sub_self _)
    have zero := LinearMap.mem_ker.mp (contain hidden)
    change (1 : ℚ) = 0 at zero
    norm_num at zero

/-- The hidden mode also rejects a forcing that is incompatible with the singular equation. -/
theorem hidden_source_incompatible (x : ℚ) :
    ¬ ∃ y : ℚ × ℚ, feedbackDefect coupled LinearMap.id y =
      drive coupled LinearMap.id x + (0, 1) := by
  rintro ⟨⟨u, v⟩, h⟩
  have bad := congrArg Prod.snd h
  change v - v = (0 : ℚ) + 1 at bad
  simp at bad

/-! Rational rotations give both a mismatched interface and a small feedback gap. -/

private def cosine (t : ℚ) : ℚ := (1 - t ^ 2) / (1 + t ^ 2)
private def sine (t : ℚ) : ℚ := (2 * t) / (1 + t ^ 2)

private theorem circle (t : ℚ) : cosine t ^ 2 + sine t ^ 2 = 1 := by
  have h : (1 : ℚ) + t ^ 2 ≠ 0 := ne_of_gt (by positivity)
  unfold cosine sine
  field_simp
  ring

private theorem rotation_gap (t : ℚ) : 1 - cosine t = t * sine t := by
  have h : (1 : ℚ) + t ^ 2 ≠ 0 := ne_of_gt (by positivity)
  unfold cosine sine
  field_simp
  ring

private def rotation (t : ℚ) : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ where
  toFun v := (cosine t * v.1 - sine t * v.2, sine t * v.1 + cosine t * v.2)
  map_add' x y := by
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' a := by
    rintro ⟨x, y⟩
    change (cosine t * (a * x) - sine t * (a * y), sine t * (a * x) + cosine t * (a * y)) =
      (a * (cosine t * x - sine t * y), a * (sine t * x + cosine t * y))
    apply Prod.ext <;> ring

@[simp] private theorem rotation_apply (t x y : ℚ) :
    rotation t (x, y) = (cosine t * x - sine t * y, sine t * x + cosine t * y) := rfl

private theorem rotation_lossless (t : ℚ) : Preserves (productForm unit unit) (rotation t) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩
  simp only [productForm_apply, rotation_apply, unit_apply]
  calc
    _ = (cosine t ^ 2 + sine t ^ 2) * (x * x' + y * y') := by ring
    _ = _ := by rw [circle, one_mul]

private def expandReturn : ℚ →ₗ[ℚ] ℚ := (5 / 3 : ℚ) • LinearMap.id

/-- Contractive children require a compatible interface metric. A scaled return makes
the lossless three-four-five rotation inconsistent on exterior input one. -/
theorem mismatched_return_inconsistent :
    Preserves (productForm unit unit) (rotation (1 / 2)) ∧
      ¬ Preserves unit expandReturn ∧
      ¬ ∃ y : ℚ, Compatible (rotation (1 / 2)) expandReturn 1 y := by
  refine ⟨rotation_lossless _, ?_, ?_⟩
  · intro h
    have eq := h 1 1
    change ((5 / 3 : ℚ) * 1) * ((5 / 3 : ℚ) * 1) = 1 * 1 at eq
    norm_num at eq
  · rintro ⟨y, h⟩
    change y = (5 / 3 : ℚ) * (sine (1 / 2) * 1 + cosine (1 / 2) * y) at h
    norm_num [cosine, sine] at h
    linarith

private def expansive : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ where
  toFun v := (v.2, v.1 + v.2)
  map_add' x y := by
    apply Prod.ext
    · rfl
    · change x.1 + y.1 + (x.2 + y.2) = (x.1 + x.2) + (y.1 + y.2)
      abel
  map_smul' a x := by
    apply Prod.ext
    · rfl
    · change a * x.1 + a * x.2 = a * (x.1 + x.2)
      ring

/-- Positive metrics and an isometric return cannot replace child passivity. -/
theorem expansive_child_inconsistent :
    IsMetric unit ∧ Preserves unit one ∧ ¬ Contractive unit unit expansive ∧
      ¬ ∃ y : ℚ, Compatible expansive one 1 y := by
  refine ⟨unit_metric, one_preserves, ?_, ?_⟩
  · intro h
    have pass := h (0, 1)
    change (1 : ℚ) * 1 + (0 + 1) * (0 + 1) ≤ 0 * 0 + 1 * 1 at pass
    norm_num at pass
  · rintro ⟨y, h⟩
    change y = 1 + y at h
    linarith

private def copyInside : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ :=
  (LinearMap.snd ℚ ℚ ℚ).prod (LinearMap.snd ℚ ℚ ℚ)

/-- An exterior quadratic form that vanishes on a channel cannot establish uniqueness
of the value on that channel. -/
theorem semidefinite_exterior_allows_distinct_outputs :
    Preserves (productForm (0 : BilinForm ℚ ℚ) unit) copyInside ∧
      IsMetric unit ∧ Preserves unit one ∧
      Compatible copyInside one 0 0 ∧ Compatible copyInside one 0 1 ∧
      (copyInside (0, 0)).1 ≠ (copyInside (0, 1)).1 := by
  refine ⟨?_, unit_metric, one_preserves, rfl, rfl, zero_ne_one⟩
  intro v w
  simp [productForm, copyInside]

private theorem defect_rotation (t y : ℚ) :
    feedbackDefect (rotation t) one y = (t * sine t) * y := by
  simp only [feedbackDefect_apply, rotation_apply, one_apply, mul_zero, zero_add]
  rw [← rotation_gap]
  ring

/-- There is no universal residual-only multiplier for exterior error, even with a
lossless child, an isometric return and an invertible feedback defect. -/
theorem no_uniform_residual_bound (C : ℚ) (nonneg : 0 ≤ C) :
    ∃ S : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ,
      Preserves (productForm unit unit) S ∧ Preserves unit one ∧
      Function.Bijective (feedbackDefect S one) ∧
      C ^ 2 * (feedbackDefect S one 1) ^ 2 < (S (0, 1)).1 ^ 2 := by
  let t : ℚ := 1 / (C + 1)
  have denom : 0 < C + 1 := by positivity
  have ht : 0 < t := one_div_pos.mpr denom
  have hs : 0 < sine t := by unfold sine; positivity
  have hm : t * sine t ≠ 0 := ne_of_gt (mul_pos ht hs)
  refine ⟨rotation t, rotation_lossless t, one_preserves, ⟨?_, ?_⟩, ?_⟩
  · intro a b eq
    simp only [defect_rotation] at eq
    exact mul_left_cancel₀ hm eq
  · intro b
    refine ⟨b / (t * sine t), ?_⟩
    rw [defect_rotation, mul_div_cancel₀ b hm]
  · have product : C * t < 1 := by
      dsimp [t]
      rw [mul_one_div, div_lt_iff₀ denom]
      linarith
    have squared : (C * t) ^ 2 < 1 := by
      nlinarith [mul_pos (sub_pos.mpr product) (show 0 < 1 + C * t by positivity)]
    have scaled := mul_lt_mul_of_pos_right squared (sq_pos_of_ne_zero hs.ne')
    simp only [one_mul] at scaled
    simp only [defect_rotation, rotation_apply, mul_one, mul_zero, zero_sub, neg_sq]
    calc
      C ^ 2 * (t * sine t) ^ 2 = (C * t) ^ 2 * sine t ^ 2 := by ring
      _ < sine t ^ 2 := scaled

end Max.PassiveFeedback.Regressions

/-- info: 'Max.PassiveFeedback.Regressions.singular_with_hidden_observable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveFeedback.Regressions.singular_with_hidden_observable

/-- info: 'Max.PassiveFeedback.Regressions.hidden_source_incompatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveFeedback.Regressions.hidden_source_incompatible

/-- info: 'Max.PassiveFeedback.Regressions.mismatched_return_inconsistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveFeedback.Regressions.mismatched_return_inconsistent

/-- info: 'Max.PassiveFeedback.Regressions.expansive_child_inconsistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveFeedback.Regressions.expansive_child_inconsistent

/-- info: 'Max.PassiveFeedback.Regressions.semidefinite_exterior_allows_distinct_outputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveFeedback.Regressions.semidefinite_exterior_allows_distinct_outputs

/-- info: 'Max.PassiveFeedback.Regressions.no_uniform_residual_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PassiveFeedback.Regressions.no_uniform_residual_bound
