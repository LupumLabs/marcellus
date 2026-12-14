import Navier.Semantics.FreeSurfaceExposureCovarianceEnclosure

/-! The joint decision made exact on the zero strata `thi = 0` and `V = 0`. -/

namespace Navier.Semantics.FreeSurfaceExposureCovariance

open Set

set_option autoImplicit false

noncomputable section

/-! ### The joint decision, exact on the zero strata -/

/-- `t ≤ 0` forces `t = m = 0`. -/
theorem change_zero_of_omitted_nonpos {v t m : ℝ} (h : Admissible v t m) (ht : t ≤ 0) :
    2 * m + t = 0 := by
  have ht0 : t = 0 := le_antisymm ht h.omitted
  rw [h.cross_eq_zero_of_omitted_eq_zero ht0, ht0]
  ring

/-- `v ≤ 0` forces `v = m = 0`, so `ΔV = t`. -/
theorem change_eq_omitted_of_retained_nonpos {v t m : ℝ} (h : Admissible v t m) (hv : v ≤ 0) :
    2 * m + t = t := by
  rw [h.cross_eq_zero_of_retained_eq_zero (le_antisymm hv h.retained)]
  ring

/-- `jointVerdict`, made exact on the zero strata: `thi = 0` forces `ΔV = 0`, and `V = 0` forces
`ΔV = t` over `[max tlo 0, thi]`. Rejection is that of `jointVerdict`. -/
def jointDecision (V mlo mhi tlo thi eps : ℝ) : Verdict :=
  open Classical in
  if jointVerdict V mlo mhi tlo thi eps = .rejected then .rejected
  else if thi = 0 then verdict 0 0 eps
  else if V = 0 then verdict (max tlo 0) thi eps
  else jointVerdict V mlo mhi tlo thi eps

section JointDecision

variable {v t m V mlo mhi tlo thi eps : ℝ}

theorem jointDecision_accept_sound (hj : jointDecision V mlo mhi tlo thi eps = .accept)
    (h : Admissible v t m) (hv : v ≤ V) (hm : m ∈ Icc mlo mhi) (ht : t ∈ Icc tlo thi) :
    |2 * m + t| ≤ eps := by
  unfold jointDecision at hj
  split_ifs at hj with h1 h2 h3
  · rw [change_zero_of_omitted_nonpos h (h2 ▸ ht.2)]
    exact accept_sound hj 0 ⟨le_rfl, le_rfl⟩
  · rw [change_eq_omitted_of_retained_nonpos h (h3 ▸ hv)]
    exact accept_sound hj t ⟨max_le ht.1 h.omitted, ht.2⟩
  · exact jointVerdict_accept_sound hj h hv hm ht

theorem jointDecision_violation_sound (hj : jointDecision V mlo mhi tlo thi eps = .violation)
    (h : Admissible v t m) (hv : v ≤ V) (hm : m ∈ Icc mlo mhi) (ht : t ∈ Icc tlo thi) :
    eps < |2 * m + t| := by
  unfold jointDecision at hj
  split_ifs at hj with h1 h2 h3
  · rw [change_zero_of_omitted_nonpos h (h2 ▸ ht.2)]
    exact violation_sound hj 0 ⟨le_rfl, le_rfl⟩
  · rw [change_eq_omitted_of_retained_nonpos h (h3 ▸ hv)]
    exact violation_sound hj t ⟨max_le ht.1 h.omitted, ht.2⟩
  · exact jointVerdict_violation_sound hj h hv hm ht

theorem jointDecision_rejected (h : jointDecision V mlo mhi tlo thi eps = .rejected)
    (he : 0 ≤ eps) (hV : 0 ≤ V) (hm : mlo ≤ mhi) (ht : tlo ≤ thi) :
    ¬ ∃ v t m : ℝ, Admissible v t m ∧ v ≤ V ∧ m ∈ Icc mlo mhi ∧ t ∈ Icc tlo thi := by
  have hj : jointVerdict V mlo mhi tlo thi eps = .rejected := by
    unfold jointDecision at h
    split_ifs at h with h1 h2 h3
    · exact h1
    · rcases not_wellFormed_iff.mp (verdict_rejected_iff.mp h) with h4 | h4 <;> linarith
    · obtain ⟨_, _, _, _, hne⟩ := jointVerdict_guard_core h1
      rcases not_wellFormed_iff.mp (verdict_rejected_iff.mp h) with h4 | h4
      · rcases le_or_gt tlo 0 with h5 | h5
        · rw [max_eq_right h5] at h4
          exact absurd (Or.inl h4) hne
        · rw [max_eq_left h5.le] at h4; linarith
      · linarith
    · exact h
  exact jointVerdict_rejected hj he hV hm ht

/-- On `thi = 0` every admissible point of the box has `ΔV = 0`, and the box holds one. -/
theorem jointDecision_omitted_exact (hj : jointDecision V mlo mhi tlo thi eps ≠ .rejected)
    (h0 : thi = 0) :
    jointDecision V mlo mhi tlo thi eps = verdict 0 0 eps ∧
      (∃ m, m ∈ Icc mlo mhi ∧ Admissible V thi m ∧ thi ∈ Icc tlo thi) ∧
      ∀ v t m : ℝ, Admissible v t m → t ≤ thi → 2 * m + t = 0 := by
  have hjv : jointVerdict V mlo mhi tlo thi eps ≠ .rejected := by
    intro h; apply hj; unfold jointDecision; rw [if_pos h]
  refine ⟨?_, jointVerdict_nonempty hjv, fun v t m h ht => change_zero_of_omitted_nonpos h (h0 ▸ ht)⟩
  unfold jointDecision
  rw [if_neg hjv, if_pos h0]

/-- On `V = 0` the decision is the rule on `[max tlo 0, thi]`, each of whose values is the change
of an admissible point of the box. -/
theorem jointDecision_retained_exact (hj : jointDecision V mlo mhi tlo thi eps ≠ .rejected)
    (h0 : V = 0) (hthi : thi ≠ 0) :
    jointDecision V mlo mhi tlo thi eps = verdict (max tlo 0) thi eps ∧
      ∀ y ∈ Icc (max tlo 0) thi, ∃ v t m : ℝ, Admissible v t m ∧ v ≤ V ∧ m ∈ Icc mlo mhi ∧
        t ∈ Icc tlo thi ∧ 2 * m + t = y := by
  have hjv : jointVerdict V mlo mhi tlo thi eps ≠ .rejected := by
    intro h; apply hj; unfold jointDecision; rw [if_pos h]
  obtain ⟨_, _, _, _, hne⟩ := jointVerdict_guard_core hjv
  refine ⟨by unfold jointDecision; rw [if_neg hjv, if_neg hthi, if_pos h0], fun y hy => ?_⟩
  have hlo : mlo ≤ 0 := by
    by_contra hc; push Not at hc
    exact hne (Or.inr (Or.inl ⟨hc, by rw [h0, zero_mul]; nlinarith⟩))
  have hhi : 0 ≤ mhi := by
    by_contra hc; push Not at hc
    exact hne (Or.inr (Or.inr ⟨hc, by rw [h0, zero_mul]; nlinarith⟩))
  have hy0 : 0 ≤ y := (le_max_right _ _).trans hy.1
  exact ⟨0, y, 0, ⟨le_rfl, hy0, by simp⟩, h0 ▸ le_rfl, ⟨hlo, hhi⟩,
    ⟨(le_max_left _ _).trans hy.1, hy.2⟩, by ring⟩

end JointDecision

end
end Navier.Semantics.FreeSurfaceExposureCovariance

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.change_zero_of_omitted_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.change_zero_of_omitted_nonpos

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.change_eq_omitted_of_retained_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.change_eq_omitted_of_retained_nonpos

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.jointDecision_accept_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.jointDecision_accept_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.jointDecision_violation_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.jointDecision_violation_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.jointDecision_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.jointDecision_rejected

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.jointDecision_omitted_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.jointDecision_omitted_exact

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.jointDecision_retained_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.jointDecision_retained_exact
