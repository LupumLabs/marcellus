import Max.Contact.SingularLowRankInertia
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Rational controls for updates of the singular old energy `p²`. -/

namespace Max.SingularLowRankInertia.Controls

set_option autoImplicit false

private abbrev Plane := ℚ × ℚ
private abbrev first := LinearMap.fst ℚ ℚ ℚ
private abbrev second := LinearMap.snd ℚ ℚ ℚ
private abbrev scalarDual := (LinearMap.ringLmapEquivSelf ℚ ℚ ℚ).symm
private def planeDual : Plane ≃ₗ[ℚ] (Plane →ₗ[ℚ] ℚ) :=
  (scalarDual.prodCongr scalarDual).trans (LinearMap.coprodEquiv ℚ)

private def old : QuadraticForm ℚ Plane := QuadraticMap.linMulLin first first

private def border : (Plane →ₗ[ℚ] ℚ) ≃ₗ[ℚ] Plane :=
  planeDual.symm.trans ((LinearEquiv.refl ℚ ℚ).prodCongr (LinearEquiv.neg ℚ))

private def channels (c : ℚ) : Plane →ₗ[ℚ] Plane →ₗ[ℚ] ℚ :=
  planeDual.toLinearMap.comp ((second + c • first).prod (c • first))

private theorem border_symmetric (x y : Plane) : border.symm x y = border.symm y x := by
  change y.1 * x.1 + y.2 * (-x.2) = x.1 * y.1 + x.2 * (-y.2)
  ring

private theorem border_apply (v : Plane) : border (planeDual v) = (v.1, -v.2) := by
  change ((LinearEquiv.refl ℚ ℚ).prodCongr (LinearEquiv.neg ℚ)) (planeDual.symm (planeDual v)) = _
  rw [planeDual.symm_apply_apply]
  rfl

/-- A fixed split border `diag(1,-1)` with row channels `n + c p` and `c p`. -/
def energy (c p n : ℚ) : ℚ := edited old (channels c) border (p, n)

theorem energy_eq (c p n : ℚ) : energy c p n = p ^ 2 + (n + c * p) ^ 2 - (c * p) ^ 2 := by
  let v : Plane := (n + c * p, c * p)
  change p * p + planeDual v (border (planeDual v)) = _
  rw [border_apply]
  change p * p + ((n + c * p) * (n + c * p) + -(c * p) * (c * p)) = _
  ring

private def oldSplit : OldSplit old ℚ ℚ where
  coords := LinearEquiv.refl ℚ Plane
  pivot := scalarDual
  symmetric u v := mul_comm v u
  energy _ := rfl

private def coupling (c : ℚ) : CouplingSplit (oldSplit.nullChannels (channels c)) ℚ (PUnit : Type) ℚ where
  nullCoords := scalarDual.trans (LinearEquiv.prodUnique.symm)
  borderCoords := LinearEquiv.refl ℚ Plane
  pairing n w := by
    change w.1 * (n + c * 0) + w.2 * (c * 0) = w.1 * n
    ring

/-- The coupling has rank one for every `c`. Its restricted Schur form,
including its zero at the tie, is exactly `(1-c²)t²`. -/
theorem rank_one_restriction (c t : ℚ) :
    Module.finrank ℚ (LinearMap.range (oldSplit.nullChannels (channels c)).flip) = 1 ∧
      (coupling c).restricted (oldSplit.small (channels c) border) t = (1 - c ^ 2) * t ^ 2 := by
  refine ⟨(coupling c).rank_eq.trans (by simp), ?_⟩
  change -(0 * 0 + t * (-t)) -
    (oldSplit.pivotLift (channels c) (0, t)) * (oldSplit.pivotLift (channels c) (0, t)) = _
  have h : oldSplit.pivotLift (channels c) (0, t) = c * t := by
    change 0 * (0 + c * 1) + t * (c * 1) = _
    ring
  rw [h]
  ring

private def axialChannels : Plane →ₗ[ℚ] Plane →ₗ[ℚ] ℚ :=
  planeDual.toLinearMap.comp (first.prod (0 : Plane →ₗ[ℚ] ℚ))

/-- A nonzero update with zero null coupling leaves the old kernel free. -/
theorem zero_coupling_retains_kernel :
    oldSplit.nullChannels axialChannels = 0 ∧
    ∀ p n, edited old axialChannels border (p, n) = 2 * p ^ 2 := by
  constructor
  · apply LinearMap.ext₂
    intro n w
    change w.1 * 0 + w.2 * 0 = 0
    ring
  · intro p n
    change p * p + planeDual (p, 0) (border (planeDual (p, 0))) = _
    rw [border_apply]
    change p * p + (p * p + (-0) * 0) = _
    ring

private theorem border_negative_count : sigNeg (-(quadratic border.symm.toLinearMap)) = 1 := by
  let Q := quadratic scalarDual.toLinearMap
  have hQ : sigNeg Q = 0 := (sigNeg_zero_iff_nonnegative Q).2 fun x => mul_self_nonneg x
  have hp : sigPos Q = 1 := by
    have htop : (Q.restrict ⊤).PosDef := by
      intro x hx
      apply mul_self_pos.mpr
      simpa using hx
    have hlo := le_sigPos_of_posDef Q htop
    have hhi := sigPos_le_finrank Q
    simpa using le_antisymm hhi (by simpa using hlo)
  have hB : -(quadratic border.symm.toLinearMap) = (-Q).prod Q := by
    ext x
    change -(x.1 * x.1 + x.2 * (-x.2)) = -(x.1 * x.1) + x.2 * x.2
    ring
  rw [hB, (inertia_prod (-Q) Q).2.1, sigNeg_neg, hp, hQ, add_zero]

/-- The update theorem admits exactly the closed parameter interval `c² ≤ 1`. -/
theorem update_admitted_iff (c : ℚ) : (∀ x, 0 ≤ edited old (channels c) border x) ↔ c ^ 2 ≤ 1 := by
  have hA (x : Plane) : 0 ≤ old x := mul_self_nonneg _
  have h := oldSplit.edited_nonnegative_iff (channels c) border (coupling c)
    hA border_symmetric 1 border_negative_count
  have e : QuadraticMap.Equivalent
      ((oldSplit.small (channels c) border).restrict (oldSplit.nullChannels (channels c)).flip.ker)
      ((coupling c).restricted (oldSplit.small (channels c) border)) :=
    ⟨(coupling c).restrictionEquiv _⟩
  rw [h, (coupling c).rank_eq, Module.finrank_self, e.sigNeg_eq,
    Nat.add_eq_left, sigNeg_zero_iff_nonnegative]
  simp only [(rank_one_restriction c _).2]
  constructor
  · intro hx
    simpa using hx 1
  · intro hc t
    exact mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg t)

/-- The positive and old-kernel restrictions agree at all three settings.
The complete form is strictly positive, tied, or indefinite as the mixed term changes. -/
theorem same_restrictions_three_verdicts :
    (∀ c t, energy c t 0 = t ^ 2 ∧ energy c 0 t = t ^ 2) ∧
    (∀ p n, (p, n) ≠ (0, 0) → 0 < energy (1 / 2) p n) ∧
    (∀ p n, 0 ≤ energy 1 p n) ∧ energy 1 1 (-1) = 0 ∧
    energy 2 1 (-1) < 0 := by
  simp only [energy_eq]
  refine ⟨fun c t => ⟨by simp, by simp⟩, ?_, ?_, ?_, ?_⟩
  · intro p n h
    by_cases hn : n = 0
    · subst n
      have hp : p ≠ 0 := fun hp => h (by simp [hp])
      simpa using sq_pos_of_ne_zero hp
    · nlinarith only [sq_pos_of_ne_zero hn, sq_nonneg (p + n / 2)]
  · intro p n
    have tied : 0 ≤ energy 1 p n := (update_admitted_iff 1).2 (by norm_num) (p, n)
    simpa only [energy_eq] using tied
  · norm_num
  · norm_num

end Max.SingularLowRankInertia.Controls

/-- info: 'Max.SingularLowRankInertia.Controls.rank_one_restriction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SingularLowRankInertia.Controls.rank_one_restriction

/-- info: 'Max.SingularLowRankInertia.Controls.zero_coupling_retains_kernel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SingularLowRankInertia.Controls.zero_coupling_retains_kernel

/-- info: 'Max.SingularLowRankInertia.Controls.same_restrictions_three_verdicts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SingularLowRankInertia.Controls.same_restrictions_three_verdicts

/-- info: 'Max.SingularLowRankInertia.Controls.update_admitted_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SingularLowRankInertia.Controls.update_admitted_iff
