import Navier.CyclicTail.PeakCompactness

/-!
# The least common norm for the bounded relaxation at rate 1/20

Signed exposure closes the whole family of weighted gains under composition.
Consequently the largest future norm of an input is already a common norm,
with no additional conversion cost for switching.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open ContinuousLinearMap

set_option autoImplicit false
noncomputable section

/-- Normalize a common contracting norm to dominate the original lattice norm. -/
structure PeakGauge (p : Lattice → ℝ) (C : ℝ) : Prop where
  lower : ∀ x, ‖x‖ ≤ p x
  upper : ∀ x, p x ≤ C * ‖x‖
  add : ∀ x y, p (x + y) ≤ p x + p y
  smul : ∀ c : ℝ, ∀ x, p (c • x) = |c| * p x
  contract : ∀ t a : ℝ, 0 ≤ t → |a| ≤ 20 → ∀ x, p (gainMap t a x) ≤ p x

/-- The supremum ranges over both signs and all elapsed times. -/
def orbitGauge (x : Lattice) : ℝ :=
  sSup {v : ℝ | ∃ t a : ℝ, 0 ≤ t ∧ |a| ≤ 20 ∧ ‖gainMap t a x‖ = v}

/-- Even without a terminal contraction, a proposed norm bounds the peak. -/
theorem PeakGauge.peak_le {p : Lattice → ℝ} {C : ℝ} (h : PeakGauge p C) : peak ≤ C := by
  apply csSup_le
  · exact ⟨_, 0, 20, le_rfl, by norm_num, rfl⟩
  rintro _ ⟨t, a, ht, ha, rfl⟩
  obtain ⟨x, hx, _, eq⟩ := gainMap_attained t a
  change ‖gainMap t a‖ ≤ C
  rw [← eq]
  exact (h.lower _).trans ((h.contract t a ht ha x).trans
    ((h.upper x).trans_eq (by rw [hx, mul_one])))

/-- Pointwise minimality only needs domination and contraction. -/
theorem orbitGauge_minimal {p : Lattice → ℝ} (lower : ∀ x, ‖x‖ ≤ p x)
    (contract : ∀ t a : ℝ, 0 ≤ t → |a| ≤ 20 → ∀ x, p (gainMap t a x) ≤ p x)
    (x : Lattice) : orbitGauge x ≤ p x := by
  apply csSup_le
  · exact ⟨_, 0, 20, le_rfl, by norm_num, rfl⟩
  rintro _ ⟨t, a, ht, ha, rfl⟩
  exact (lower _).trans (contract t a ht ha x)

private theorem gain_mul {t a s b c : ℝ} (h : (t + s) * c = t * a + s * b) :
    gainMap t a * gainMap s b = gainMap (t + s) c := by
  simp only [gainMap, exposureFlow_const, smul_mul_assoc, mul_smul_comm, smul_smul,
    exposureFlow_add, h, add_div, Real.exp_add]
  rw [mul_comm (Real.exp (t / 20))]

/-- The effective amplitude is a time average, even after a change of sign. -/
theorem gainMap_compose {t a s b : ℝ} (ht : 0 ≤ t) (ha : |a| ≤ 20)
    (hs : 0 ≤ s) (hb : |b| ≤ 20) :
    ∃ c : ℝ, |c| ≤ 20 ∧ gainMap t a * gainMap s b = gainMap (t + s) c := by
  rcases (add_nonneg ht hs).eq_or_lt with he | hp
  · refine ⟨0, by norm_num, gain_mul ?_⟩
    rw [show t = 0 by linarith, show s = 0 by linarith]
    ring
  refine ⟨(t * a + s * b) / (t + s), ?_, gain_mul (mul_div_cancel₀ _ hp.ne')⟩
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg hs]
  linarith only [mul_le_mul_of_nonneg_left ha ht, mul_le_mul_of_nonneg_left hb hs]

private theorem endpoint_dominates (x : Lattice) {t a : ℝ} (ht : 0 ≤ t) (ha : |a| ≤ 20) :
    ∃ b : ℝ, |b| = 20 ∧ ‖gainMap t a x‖ ≤ ‖gainMap (t * |a| / 20) b x‖ := by
  obtain ⟨b, hb, eq⟩ : ∃ b : ℝ, |b| = 20 ∧ t * |a| / 20 * b = t * a := by
    rcases le_total 0 a with h | h
    · exact ⟨20, by norm_num, by rw [abs_of_nonneg h]; ring⟩
    · exact ⟨-20, by norm_num, by rw [abs_of_nonpos h]; ring⟩
  refine ⟨b, hb, ?_⟩
  simp only [gainMap_factor, eq, smul_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_left ha ht])) (norm_nonneg _)

private theorem endpoint_bound (terminal : ‖weightedFlow (7 / 10)‖ < 1)
    (x : Lattice) {b c : ℝ} (hb : |b| = 20)
    (slab : ∀ t ∈ Set.Icc (0 : ℝ) (7 / 10), ‖gainMap t b x‖ ≤ c)
    (t : ℝ) (ht : 0 ≤ t) : ‖gainMap t b x‖ ≤ c := by
  have small : ‖gainMap (7 / 10) b‖ ≤ 1 := by
    refine (family_le (by norm_num : (0 : ℝ) ≤ 7 / 10) hb.le).trans ?_
    rw [hb, show (7 / 10 : ℝ) * 20 / 20 = 7 / 10 by ring]
    exact terminal.le
  obtain ⟨n, hn⟩ := exists_nat_gt (t * 10 / 7)
  induction n generalizing t with
  | zero => norm_num at hn; linarith
  | succ n ih =>
    by_cases hi : t ≤ 7 / 10
    · exact slab t ⟨ht, hi⟩
    have rest := ih (t - 7 / 10) (by linarith) (by push_cast at hn; linarith)
    have step : gainMap (7 / 10) b * gainMap (t - 7 / 10) b = gainMap t b := by
      rw [gain_mul (c := b) (by ring), add_sub_cancel]
    rw [← step, mul_apply_eq_comp]
    exact ((gainMap _ _).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) small).trans rest)

private theorem gain_continuous (x : Lattice) (a : ℝ) :
    Continuous (fun t => ‖gainMap t a x‖) := by
  have exp : Continuous (NormedSpace.exp : (Lattice →L[ℝ] Lattice) → _) :=
    continuous_iff_continuousAt.mpr fun y => (NormedSpace.exp_analytic (𝕂 := ℝ) y).continuousAt
  have op : Continuous (fun t => gainMap t a) :=
    (show Continuous (fun s : ℝ => Real.exp (s / 20)) by fun_prop).smul
      (exp.comp (continuous_id.smul continuous_const))
  exact (op.clm_apply continuous_const).norm

/-- For a fixed input there is an active endpoint branch on the short interval.
No compactness of the unit sphere or uniqueness of a winning time is needed. -/
theorem orbitGauge_attained (terminal : ‖weightedFlow (7 / 10)‖ < 1) (x : Lattice) :
    ∃ t ∈ Set.Icc (0 : ℝ) (7 / 10), ∃ a : ℝ, |a| = 20 ∧ ‖gainMap t a x‖ = orbitGauge x := by
  obtain ⟨t, ht, win⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 7 / 10))
    ((gain_continuous x 20).max (gain_continuous x (-20))).continuousOn
  obtain ⟨a, ha, eq⟩ : ∃ a : ℝ, |a| = 20 ∧
      max ‖gainMap t 20 x‖ ‖gainMap t (-20) x‖ = ‖gainMap t a x‖ := by
    rcases le_total ‖gainMap t 20 x‖ ‖gainMap t (-20) x‖ with h | h
    · exact ⟨-20, by norm_num, max_eq_right h⟩
    · exact ⟨20, by norm_num, max_eq_left h⟩
  refine ⟨t, ht, a, ha, Eq.symm (IsGreatest.csSup_eq ?_)⟩
  refine ⟨⟨t, a, ht.1, ha.le, rfl⟩, ?_⟩
  rintro _ ⟨s, b, hs, hb, rfl⟩
  obtain ⟨d, hd, le⟩ := endpoint_dominates x hs hb
  refine le.trans (endpoint_bound terminal x hd ?_ _ (by positivity))
  intro u hu
  refine le_trans ?_ ((win hu).trans_eq eq)
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 20)).mp hd with rfl | rfl
  · exact le_max_left ..
  · exact le_max_right ..

theorem gainMap_le_orbitGauge (terminal : ‖weightedFlow (7 / 10)‖ < 1)
    {t a : ℝ} (ht : 0 ≤ t) (ha : |a| ≤ 20) (x : Lattice) :
    ‖gainMap t a x‖ ≤ orbitGauge x := by
  obtain ⟨_, _, _, bound⟩ := peak_of_terminal terminal
  refine le_csSup ⟨peak * ‖x‖, ?_⟩ ⟨t, a, ht, ha, rfl⟩
  rintro _ ⟨s, b, hs, hb, rfl⟩
  exact ((gainMap s b).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (family_bound bound hs hb) (norm_nonneg x))

/-- A fixed countable family recovers the exact squared norm by supremum.
Absolute time lets the density argument include the initial endpoint. -/
theorem orbitGauge_countable (terminal : ‖weightedFlow (7 / 10)‖ < 1) :
    ∃ F : ℚ × Bool → Lattice →L[ℝ] Lattice, ∀ x,
      IsLUB (Set.range fun i => ‖F i x‖ ^ 2) (orbitGauge x ^ 2) := by
  let F (i : ℚ × Bool) := gainMap |(i.1 : ℝ)| (if i.2 then 20 else -20)
  refine ⟨F, fun x => ⟨?_, ?_⟩⟩
  · rintro _ ⟨⟨q, b⟩, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (gainMap_le_orbitGauge terminal
      (abs_nonneg (q : ℝ)) (a := if b then 20 else -20) (by cases b <;> norm_num) x) 2
  · intro c hc
    obtain ⟨t, ht, a, ha, active⟩ := orbitGauge_attained terminal x
    obtain ⟨b, rfl⟩ : ∃ b : Bool, a = if b then 20 else -20 := by
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 20)).mp ha with eq | eq
      · exact ⟨true, eq⟩
      · exact ⟨false, eq⟩
    let f (s : ℝ) := ‖gainMap |s| (if b then 20 else -20) x‖ ^ 2
    have cont : Continuous f := ((gain_continuous x _).comp continuous_abs).pow 2
    by_contra! lt
    have high : t ∈ {s | c < f s} := by
      change c < f t
      simpa only [f, abs_of_nonneg ht.1, active] using lt
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open
      (isOpen_lt continuous_const cont) ⟨t, high⟩
    exact (show c < f q from hq).not_ge (hc ⟨(q, b), rfl⟩)

/-- The full transient peak is the optimal conversion factor among common norms. -/
theorem orbitGauge_spec (terminal : ‖weightedFlow (7 / 10)‖ < 1) : PeakGauge orbitGauge peak := by
  have le := fun {t a} => @gainMap_le_orbitGauge terminal t a
  have att := orbitGauge_attained terminal
  constructor
  · intro x
    simpa [gainMap] using le (le_refl 0) (by norm_num : |(20 : ℝ)| ≤ 20) x
  · intro x
    obtain ⟨_, _, _, bound⟩ := peak_of_terminal terminal
    obtain ⟨t, ht, a, ha, eq⟩ := att x
    rw [← eq]
    exact ((gainMap t a).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (family_bound bound ht.1 ha.le) (norm_nonneg x))
  · intro x y
    obtain ⟨t, ht, a, ha, eq⟩ := att (x + y)
    rw [← eq, map_add]
    exact (norm_add_le _ _).trans (add_le_add (le ht.1 ha.le x) (le ht.1 ha.le y))
  · intro c x
    apply le_antisymm
    · obtain ⟨t, ht, a, ha, eq⟩ := att (c • x)
      rw [← eq, map_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (le ht.1 ha.le x) (abs_nonneg c)
    · obtain ⟨t, ht, a, ha, eq⟩ := att x
      rw [← eq, ← Real.norm_eq_abs, ← norm_smul, ← map_smul]
      exact le ht.1 ha.le _
  · intro s b hs hb x
    obtain ⟨t, ht, a, ha, eq⟩ := att (gainMap s b x)
    obtain ⟨c, hc, comp⟩ := gainMap_compose ht.1 ha.le hs hb
    rw [← eq, ← mul_apply_eq_comp, comp]
    exact le (add_nonneg ht.1 hs) hc x

end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakGauge.peak_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakGauge.peak_le

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.orbitGauge_minimal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.orbitGauge_minimal

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.gainMap_compose' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.gainMap_compose

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.orbitGauge_attained' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.orbitGauge_attained

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.gainMap_le_orbitGauge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.gainMap_le_orbitGauge

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.orbitGauge_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.orbitGauge_spec

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.orbitGauge_countable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.orbitGauge_countable
