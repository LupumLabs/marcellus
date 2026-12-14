import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison.Chord

/-! # The tangency rule cannot be dropped or weakened

* `not_continuationNoTangency`: without the tangency rule a family continuous in `C¹` with good
  short chords can have a bad member. On `(0, 1]`,
  `z d s = s (s - d) ((2s - d)² + 1 - d)`; at `d = 1` the member `s (s - 1)(2s - 1)²` touches
  zero from below at `s = 1/2` with zero slope, which is exactly what the rule forbids, so the
  good set is open but not closed.
* `not_continuationWeakTangency`: nonnegativity near a tangency (what a weak residual sign could
  at best give) does not suffice: `z d s = s (s - d)(1 - d)` vanishes identically at `d = 1`.
* `not_weakResidualStrict`: for a constant metric, an arc with residual `R_g ≥ 0` need not lie
  strictly above its chords: the straight arc `g s = s/2` has `R_g = 0` and is its own chord.
-/

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison

open Set

/-- The continuation principle without the tangency rule. -/
def ContinuationNoTangency : Prop :=
  ∀ (a b : ℝ) (F : Family a b),
    (∃ d₀ ∈ Ioc a b, ∀ d ∈ Ioc a d₀,
      (∀ s ∈ Ioo a d, F.z d s < 0) ∧ F.z' d a < 0 ∧ 0 < F.z' d d) →
    ∀ d ∈ Ioc a b, (∀ s ∈ Ioo a d, F.z d s < 0) ∧ F.z' d a < 0 ∧ 0 < F.z' d d

/-- The continuation principle with the tangency rule weakened to nonnegativity. -/
def ContinuationWeakTangency : Prop :=
  ∀ (a b : ℝ) (F : Family a b),
    (∀ d ∈ Ioc a b, ∀ s ∈ Icc a d, F.z d s = 0 → F.z' d s = 0 →
      ∃ ε > 0, ∀ u ∈ Icc a d, u ≠ s → |u - s| < ε → 0 ≤ F.z d u) →
    (∃ d₀ ∈ Ioc a b, ∀ d ∈ Ioc a d₀,
      (∀ s ∈ Ioo a d, F.z d s < 0) ∧ F.z' d a < 0 ∧ 0 < F.z' d d) →
    ∀ d ∈ Ioc a b, (∀ s ∈ Ioo a d, F.z d s < 0) ∧ F.z' d a < 0 ∧ 0 < F.z' d d

/-- A weak residual sign gives the strict comparison for a constant metric. -/
def WeakResidualStrict : Prop :=
  ∀ (p q r a b : ℝ) (g g' g'' : ℝ → ℝ), 0 < p → q ^ 2 < p * r → a < b →
    (∀ s ∈ Icc a b, HasDerivAt g (g' s) s) → (∀ s ∈ Icc a b, HasDerivAt g' (g'' s) s) →
    (∀ s ∈ Icc a b, 0 < g' s ∧ g' s < 1) →
    (∀ s ∈ Icc a b,
      0 ≤ residual (fun _ _ w => Real.sqrt (p * (1 - w) ^ 2 + 2 * q * (1 - w) * w + r * w ^ 2))
        g g' g'' s) →
    ∀ d ∈ Ioc a b, ∀ s ∈ Ioo a d, g a + (g d - g a) / (d - a) * (s - a) < g s

namespace NoTangency

def z (d s : ℝ) : ℝ := s * (s - d) * ((2 * s - d) ^ 2 + 1 - d)

def z' (d s : ℝ) : ℝ :=
  (2 * s - d) * ((2 * s - d) ^ 2 + 1 - d) + s * (s - d) * (4 * (2 * s - d))

theorem z_hasDerivAt (d s : ℝ) : HasDerivAt (z d) (z' d s) s := by
  have h1 := (hasDerivAt_id' s).mul ((hasDerivAt_id' s).sub_const d)
  have h2 := ((((hasDerivAt_id' s).const_mul 2).sub_const d).pow 2).add_const 1 |>.sub_const d
  refine (HasDerivAt.mul h1 h2).congr_deriv ?_
  simp only [z', Pi.mul_apply, Pi.pow_apply]
  push_cast
  ring

/-- The family, continuous in `C¹` (polynomial in `d` and `s`). -/
def family : Family 0 1 where
  z := z
  z' := z'
  hasDeriv d _ s _ := (z_hasDerivAt d s).hasDerivWithinAt
  left d _ := by simp [z]
  right d _ := by simp [z]
  cont := by unfold z; fun_prop
  cont' := by unfold z'; fun_prop

theorem good_short {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) (1 / 2)) :
    (∀ s ∈ Ioo 0 d, family.z d s < 0) ∧ family.z' d 0 < 0 ∧ 0 < family.z' d d := by
  obtain ⟨h0, h1⟩ := hd
  simp only [family, z, z']
  refine ⟨fun s hs => ?_, by nlinarith [sq_nonneg (d - 1 / 2)], by nlinarith⟩
  have hq : 0 < (2 * s - d) ^ 2 + 1 - d := by nlinarith [sq_nonneg (2 * s - d)]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs.1 (by linarith [hs.2])) hq

/-- The member at `d = 1` vanishes with zero slope at `s = 1/2` and is nonpositive: the tangency
rule fails there, and the member is not good. -/
theorem bad_member :
    family.z 1 (1 / 2) = 0 ∧ family.z' 1 (1 / 2) = 0 ∧ (∀ s ∈ Icc (0 : ℝ) 1, family.z 1 s ≤ 0) := by
  refine ⟨by norm_num [family, z], by norm_num [family, z'], fun s hs => ?_⟩
  simp only [family, z]
  have : s * (s - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.1 (by linarith [hs.2])
  nlinarith [sq_nonneg (2 * s - 1)]

end NoTangency

/-- K6: the tangency rule cannot be dropped. -/
theorem not_continuationNoTangency : ¬ ContinuationNoTangency := by
  intro H
  have := (H 0 1 NoTangency.family ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
    fun d hd => NoTangency.good_short hd⟩ 1 ⟨by norm_num, le_rfl⟩).1 (1 / 2)
    ⟨by norm_num, by norm_num⟩
  rw [NoTangency.bad_member.1] at this
  exact lt_irrefl 0 this

namespace WeakTangency

def z (d s : ℝ) : ℝ := s * (s - d) * (1 - d)

def z' (d s : ℝ) : ℝ := (2 * s - d) * (1 - d)

def family : Family 0 1 where
  z := z
  z' := z'
  hasDeriv d _ s _ := by
    refine (((hasDerivAt_id' s).mul ((hasDerivAt_id' s).sub_const d)).mul_const (1 - d)
      |>.congr_deriv ?_).hasDerivWithinAt
    simp only [z']
    ring
  left d _ := by simp [z]
  right d _ := by simp [z]
  cont := by unfold z; fun_prop
  cont' := by unfold z'; fun_prop

end WeakTangency

/-- K6: nonnegativity near tangencies does not replace the tangency rule. -/
theorem not_continuationWeakTangency : ¬ ContinuationWeakTangency := by
  intro H
  have ht : ∀ d ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Icc 0 d, WeakTangency.family.z d s = 0 →
      WeakTangency.family.z' d s = 0 →
      ∃ ε > 0, ∀ u ∈ Icc 0 d, u ≠ s → |u - s| < ε → 0 ≤ WeakTangency.family.z d u := by
    intro d hd s hs h0 h0'
    simp only [WeakTangency.family, WeakTangency.z, WeakTangency.z'] at h0 h0' ⊢
    rcases eq_or_lt_of_le hd.2 with h1 | h1
    · exact ⟨1, one_pos, fun u _ _ _ => by rw [h1]; simp⟩
    · exfalso
      have hne : (1 - d) ≠ 0 := by linarith
      have h2 : 2 * s - d = 0 := (mul_eq_zero.1 h0').resolve_right hne
      have h3 : s * (s - d) = 0 := (mul_eq_zero.1 h0).resolve_right hne
      rcases mul_eq_zero.1 h3 with h | h <;> nlinarith [hd.1]
  have hs : ∃ d₀ ∈ Ioc (0 : ℝ) 1, ∀ d ∈ Ioc 0 d₀,
      (∀ s ∈ Ioo 0 d, WeakTangency.family.z d s < 0) ∧ WeakTangency.family.z' d 0 < 0 ∧
        0 < WeakTangency.family.z' d d := by
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun d hd => ?_⟩
    simp only [WeakTangency.family, WeakTangency.z, WeakTangency.z']
    have h1 : 0 < 1 - d := by linarith [hd.2]
    refine ⟨fun s hs => mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg hs.1 (by linarith [hs.2])) h1, ?_, ?_⟩ <;> nlinarith [hd.1]
  have := (H 0 1 WeakTangency.family ht hs 1 ⟨by norm_num, le_rfl⟩).2.1
  simp [WeakTangency.family, WeakTangency.z'] at this

/-- K6: a weak residual sign does not give the strict comparison. -/
theorem not_weakResidualStrict : ¬ WeakResidualStrict := by
  intro H
  have hg : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => s / 2) ((fun _ => 1 / 2) s) s :=
    fun s _ => by simpa using (hasDerivAt_id' s).div_const 2
  have hg' : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun _ : ℝ => (1 : ℝ) / 2) ((fun _ => (0 : ℝ)) s) s :=
    fun s _ => hasDerivAt_const s _
  have hR : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ residual
      (fun _ _ w => Real.sqrt (1 * (1 - w) ^ 2 + 2 * 0 * (1 - w) * w + 1 * w ^ 2))
      (fun s => s / 2) (fun _ => 1 / 2) (fun _ => 0) s := fun s _ => by
    rw [residual_const (by norm_num) (by norm_num)]
    simp
  have := H 1 0 1 0 1 _ _ _ one_pos (by norm_num) one_pos hg hg'
    (fun _ _ => ⟨by norm_num, by norm_num⟩) hR 1 ⟨one_pos, le_rfl⟩ (1 / 2)
    ⟨by norm_num, by norm_num⟩
  norm_num at this

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison
