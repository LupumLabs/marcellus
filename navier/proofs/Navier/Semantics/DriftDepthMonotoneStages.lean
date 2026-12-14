import Navier.Semantics.DriftDepthMonotone

/-! Inheritance of the reserved envelope through smooth absorbing slab stages. -/

namespace Navier.Semantics.DriftDepthMonotone

open Set

set_option autoImplicit false

/-- A smooth stage with a common profile and budget. The data for the source
and diffusivity belong to this stage, including their left traces at its end. -/
structure SmoothStage (h a b : ℝ) (Q : ℝ → ℝ) (W U : ℝ → ℝ → ℝ)
    (q : ℝ → ℝ) (Uy Uyy K Ky : ℝ → ℝ → ℝ) : Prop where
  ordered : a < b
  contQ : ContinuousOn Q (Icc a b)
  contW : ContinuousOn (fun p : ℝ × ℝ => W p.1 p.2) (Icc a b ×ˢ Icc 0 h)
  contU : ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2) (Icc a b ×ˢ Icc 0 h)
  mass : ∀ t ∈ Icc a b, ∀ y ∈ Icc 0 h, 0 ≤ W t y ∧ W t y ≤ Q t
  surface : ∀ t ∈ Icc a b, W t 0 = 0
  bed : ∀ t ∈ Icc a b, U t h = 0
  positiveU : ∀ t ∈ Icc a b, ∀ y ∈ Icc 0 h, 0 ≤ U t y
  positiveQ : ∀ t ∈ Ioc a b, 0 ≤ q t
  positiveK : ∀ t ∈ Ioc a b, ∀ y ∈ Ioo 0 h, 0 ≤ K t y
  monotoneK : ∀ t ∈ Ioc a b, ∀ y ∈ Ioo 0 h, 0 ≤ Ky t y
  timeQ : ∀ t ∈ Ioc a b, HasDerivWithinAt Q (q t) (Icc a t) t
  timeW : ∀ t ∈ Ioc a b, ∀ y ∈ Ioo 0 h,
    HasDerivWithinAt (fun s => W s y) (q t + K t y * Uy t y) (Icc a t) t
  timeU : ∀ t ∈ Ioc a b, ∀ y ∈ Ioo 0 h,
    HasDerivWithinAt (fun s => U s y) (Ky t y * Uy t y + K t y * Uyy t y) (Icc a t) t
  depthW : ∀ t ∈ Ioc a b, ∀ y ∈ Ioo 0 h, HasDerivAt (W t) (U t y) y
  depthU : ∀ t ∈ Ioc a b, ∀ y ∈ Ioo 0 h, HasDerivAt (U t) (Uy t y) y
  depthUy : ∀ t ∈ Ioc a b, ∀ y ∈ Ioo 0 h, HasDerivAt (Uy t) (Uyy t y) y

namespace SmoothStage

variable {h a b : ℝ} {Q q : ℝ → ℝ} {W U Uy Uyy K Ky : ℝ → ℝ → ℝ}

private theorem translatedWithin {f : ℝ → ℝ} {a t d : ℝ}
    (at_t : HasDerivWithinAt f d (Icc a (a + t)) (a + t)) :
    HasDerivWithinAt (fun s => f (a + s)) d (Icc 0 t) t := by
  have translated := (hasDerivWithinAt_id t (Icc 0 t)).const_add a
  have maps : MapsTo (fun s => a + s) (Icc 0 t) (Icc a (a + t)) := fun s hs =>
    ⟨le_add_of_nonneg_right hs.1, add_le_add_right hs.2 _⟩
  exact (at_t.comp t translated maps).congr_deriv (mul_one d)

/-- A smooth stage preserves the reserved inequality inherited at its left endpoint. -/
theorem preserve (stage : SmoothStage h a b Q W U q Uy Uyy K Ky) (depth : 0 < h)
    {reserve : ℝ} (reserve_pos : 0 < reserve)
    (initial : ReservedEnvelope h (Q a + reserve) (W a) (U a)) :
    ∀ t ∈ Icc a b, ReservedEnvelope h (Q t + reserve) (W t) (U t) := by
  let tr (s : ℝ) := a + s
  have continuous_tr : Continuous tr := continuous_const.add continuous_id
  have timeClosed : MapsTo tr (Icc 0 (b - a)) (Icc a b) := fun s hs =>
    ⟨le_add_of_nonneg_right hs.1, by dsimp only [tr]; linarith [hs.2]⟩
  have timeOpen : MapsTo tr (Ioc 0 (b - a)) (Ioc a b) := fun s hs =>
    ⟨lt_add_of_pos_right _ hs.1, (timeClosed ⟨hs.1.le, hs.2⟩).2⟩
  have mapRect : MapsTo (fun p : ℝ × ℝ => (tr p.1, p.2))
      (Icc 0 (b - a) ×ˢ Icc 0 h) (Icc a b ×ˢ Icc 0 h) := fun _ hp => ⟨timeClosed hp.1, hp.2⟩
  have contRect : Continuous (fun p : ℝ × ℝ => (tr p.1, p.2)) :=
    (continuous_tr.comp continuous_fst).prodMk continuous_snd
  have shifted := preserve_reserved_envelope
    (Q := fun s => Q (tr s)) (q := fun s => q (tr s))
    (W := fun s => W (tr s)) (U := fun s => U (tr s))
    (Uy := fun s => Uy (tr s)) (Uyy := fun s => Uyy (tr s))
    (K := fun s => K (tr s)) (Ky := fun s => Ky (tr s)) (T := b - a)
    depth reserve reserve_pos
    (stage.contQ.comp continuous_tr.continuousOn timeClosed)
    (stage.contW.comp contRect.continuousOn mapRect) (stage.contU.comp contRect.continuousOn mapRect)
    (fun _ hs => stage.mass _ (timeClosed hs))
    (fun _ hs => stage.surface _ (timeClosed hs)) (fun _ hs => stage.bed _ (timeClosed hs))
    (show ReservedEnvelope h (Q (tr 0) + reserve) (W (tr 0)) (U (tr 0)) from by simpa only [tr, add_zero] using initial)
    (fun _ hs => stage.positiveU _ (timeClosed hs)) (fun _ hs => stage.positiveQ _ (timeOpen hs))
    (fun _ hs => stage.positiveK _ (timeOpen hs)) (fun _ hs => stage.monotoneK _ (timeOpen hs))
    (fun _ hs => translatedWithin (stage.timeQ _ (timeOpen hs)))
    (fun _ hs y hy => translatedWithin (stage.timeW _ (timeOpen hs) y hy))
    (fun _ hs y hy => translatedWithin (stage.timeU _ (timeOpen hs) y hy))
    (fun _ hs => stage.depthW _ (timeOpen hs)) (fun _ hs => stage.depthU _ (timeOpen hs))
    (fun _ hs => stage.depthUy _ (timeOpen hs))
  intro t ht
  have hs : t - a ∈ Icc 0 (b - a) := ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 _⟩
  have eq : tr (t - a) = t := by dsimp only [tr]; ring
  simpa only [eq] using shifted (t - a) hs

/-- The exact shear moment follows at each time with closed profile data and depth derivative. -/
theorem profileMoment_le (stage : SmoothStage h a b Q W U q Uy Uyy K Ky) (depth : 0 < h)
    {t : ℝ} (time : t ∈ Ioc a b)
    (reserved : ∀ reserve, 0 < reserve → ReservedEnvelope h (Q t + reserve) (W t) (U t)) :
    DriftShearBound.profileMoment h (U t) ≤ (Q t) ^ 2 / Real.pi := by
  have ht : t ∈ Icc a b := ⟨time.1.le, time.2⟩
  have mass0 := stage.mass t ht 0 ⟨le_rfl, depth.le⟩
  have cW : ContinuousOn (W t) (Icc 0 h) :=
    stage.contW.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy => ⟨ht, hy⟩
  have cU : ContinuousOn (U t) (Icc 0 h) :=
    stage.contU.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy => ⟨ht, hy⟩
  exact profileMoment_le_sq_div_pi depth.le (mass0.1.trans mass0.2) cW cU
    (stage.surface t ht) (stage.mass t ht) (stage.positiveU t ht) (stage.depthW t time)
    (fun reserve reserve_pos => reserved reserve reserve_pos)

end SmoothStage

/-- The exact partition nodes and the common inherited profile and mass budget. -/
structure SmoothStages (h : ℝ) (n : ℕ) (node : ℕ → ℝ) (Q : ℝ → ℝ)
    (W U : ℝ → ℝ → ℝ) : Prop where
  stage : ∀ i < n, ∃ (q : ℝ → ℝ) (Uy Uyy K Ky : ℝ → ℝ → ℝ),
    SmoothStage h (node i) (node (i + 1)) Q W U q Uy Uyy K Ky

namespace SmoothStages

variable {h : ℝ} {n : ℕ} {node : ℕ → ℝ} {Qtime : ℝ → ℝ} {W U : ℝ → ℝ → ℝ}

/-- Every closed stage inherits the same reserved inequality from its predecessor. -/
theorem preserve (chain : SmoothStages h n node Qtime W U) (depth : 0 < h)
    {reserve : ℝ} (reserve_pos : 0 < reserve)
    (initial : ReservedEnvelope h (Qtime (node 0) + reserve) (W (node 0)) (U (node 0))) :
    ∀ i < n, ∀ t ∈ Icc (node i) (node (i + 1)),
      ReservedEnvelope h (Qtime t + reserve) (W t) (U t) := by
  intro i
  induction i with
  | zero =>
    intro within
    obtain ⟨q, Uy, Uyy, K, Ky, stage⟩ := chain.stage 0 within
    exact stage.preserve depth reserve_pos initial
  | succ i ih =>
    intro within
    obtain ⟨q₀, Uy₀, Uyy₀, K₀, Ky₀, previous⟩ := chain.stage i (Nat.lt_of_succ_lt within)
    obtain ⟨q, Uy, Uyy, K, Ky, stage⟩ := chain.stage (i + 1) within
    exact stage.preserve depth reserve_pos (ih (Nat.lt_of_succ_lt within) _ (right_mem_Icc.mpr previous.ordered.le))

/-- The bound holds at each represented time after the initial point, including switches. -/
theorem profileMoment_le (chain : SmoothStages h n node Qtime W U) (depth : 0 < h)
    (initial : ∀ reserve, 0 < reserve →
      ReservedEnvelope h (Qtime (node 0) + reserve) (W (node 0)) (U (node 0))) :
    ∀ i < n, ∀ t ∈ Ioc (node i) (node (i + 1)),
      DriftShearBound.profileMoment h (U t) ≤ (Qtime t) ^ 2 / Real.pi := by
  intro i hi t ht
  obtain ⟨q, Uy, Uyy, K, Ky, stage⟩ := chain.stage i hi
  exact stage.profileMoment_le depth ht (fun reserve reserve_pos =>
    chain.preserve depth reserve_pos (initial reserve reserve_pos) i hi t ⟨ht.1.le, ht.2⟩)

private theorem mem_stage {node : ℕ → ℝ} {t : ℝ} {n : ℕ} (time : t ∈ Ioc (node 0) (node n)) :
    ∃ i < n, t ∈ Ioc (node i) (node (i + 1)) := by
  induction n with
  | zero => exact (time.1.not_ge time.2).elim
  | succ n ih =>
    by_cases before : t ≤ node n
    · obtain ⟨i, hi, within⟩ := ih ⟨time.1, before⟩
      exact ⟨i, Nat.lt_succ_of_lt hi, within⟩
    · exact ⟨n, Nat.lt_succ_self n, ⟨lt_of_not_ge before, time.2⟩⟩

/-- The physical moment on the entire closed finite schedule starting at rest. -/
theorem profileMoment_le_from_rest (chain : SmoothStages h n node Qtime W U) (depth : 0 < h)
    (rest : ∀ y ∈ Icc 0 h, U (node 0) y = 0) :
    ∀ t ∈ Icc (node 0) (node n), DriftShearBound.profileMoment h (U t) ≤ (Qtime t) ^ 2 / Real.pi := by
  intro t ht
  rcases ht.1.eq_or_lt with zero | after
  · subst t
    unfold DriftShearBound.profileMoment
    have integrand : EqOn (fun y => y * U (node 0) y ^ 2) (fun _ => 0) (uIcc 0 h) := by
      rw [uIcc_of_le depth.le]
      intro y hy
      simp [rest y hy]
    rw [intervalIntegral.integral_congr integrand, intervalIntegral.integral_zero]
    positivity
  · obtain ⟨i, hi, within⟩ := mem_stage (n := n) ⟨after, ht.2⟩
    obtain ⟨q, Uy, Uyy, K, Ky, first⟩ := chain.stage 0 (lt_of_le_of_lt (Nat.zero_le i) hi)
    exact chain.profileMoment_le depth
      (fun reserve reserve_pos => reservedEnvelope_of_rest reserve_pos rest
        (first.mass _ (left_mem_Icc.mpr first.ordered.le))) i hi t within

end SmoothStages

end Navier.Semantics.DriftDepthMonotone

/-- info: 'Navier.Semantics.DriftDepthMonotone.SmoothStage.preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.SmoothStage.preserve

/-- info: 'Navier.Semantics.DriftDepthMonotone.SmoothStages.preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.SmoothStages.preserve

/-- info: 'Navier.Semantics.DriftDepthMonotone.SmoothStages.profileMoment_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.SmoothStages.profileMoment_le

/-- info: 'Navier.Semantics.DriftDepthMonotone.SmoothStages.profileMoment_le_from_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftDepthMonotone.SmoothStages.profileMoment_le_from_rest
