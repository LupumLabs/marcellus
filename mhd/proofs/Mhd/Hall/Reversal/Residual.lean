import Mhd.Hall.Reversal.CellLift

/-!
# A posteriori bounds from spatial residuals

The trial flux and field have common endpoint values on adjacent intervals.
Only their values have to match. Derivatives and material may jump at the
cuts. Each local residual budget already includes the interval length.
-/

namespace Mhd.HallReversal.CellLift

open MeasureTheory Set Filter

noncomputable section

/-- A finite partition with matching traces. The last three indices bound
the integrated flux residual, constitutive residual and squared trial error. -/
inductive Chain (θ ε ν : ℝ) (K : ℝ → ℝ) (f e : ℝ → ℂ) :
    ℝ → ℝ → ℂ → ℂ → ℂ → ℂ → ℝ → ℝ → ℝ → Prop where
  | leaf {a b Rp Rj G : ℝ} (hab : a < b) (P J : ℝ → ℂ)
      (hP : Differentiable ℝ P) (hJ : Differentiable ℝ J)
      (hdP : Continuous (deriv P)) (hdJ : Continuous (deriv J))
      (hp : ∀ s ∈ Ioo a b, (b - a) * ‖covariant θ P s + ε * f s‖ ≤ Rp)
      (hj : ∀ s ∈ Ioo a b, (b - a) * ‖material ν K s * covariant θ J s - P s‖ ≤ Rj)
      (hg : (∫ s in a..b, ‖J s - e s‖ ^ 2) ≤ G) :
      Chain θ ε ν K f e a b (P a) (J a) (P b) (J b) Rp Rj G
  | join {a b c : ℝ} {pa ja pb jb pc jc : ℂ} {Rp Rj G Sp Sj H : ℝ}
      (left : Chain θ ε ν K f e a b pa ja pb jb Rp Rj G)
      (right : Chain θ ε ν K f e b c pb jb pc jc Sp Sj H) :
      Chain θ ε ν K f e a c pa ja pc jc (Rp + Sp) (Rj + Sj) (G + H)

/-- Periodic seam correction plus one traversal of the cell. -/
def stabilityFactor (θ : ℝ) := 1 + 1 / (2 * Real.sin (θ / 2))

variable {θ ε ν a b Rp Rj G : ℝ} {K : ℝ → ℝ} {f e p j : ℝ → ℂ}
  {pa ja pb jb : ℂ}

theorem Chain.bounds (hc : Chain θ ε ν K f e a b pa ja pb jb Rp Rj G) :
    a < b ∧ 0 ≤ Rp ∧ 0 ≤ Rj ∧ 0 ≤ G := by
  induction hc with
  | leaf hab P J _ _ _ _ hp hj hg =>
    obtain ⟨s, hsa, hsb⟩ := exists_between hab
    exact ⟨hab, (mul_nonneg (sub_nonneg.mpr hab.le) (norm_nonneg _)).trans (hp s ⟨hsa, hsb⟩),
      (mul_nonneg (sub_nonneg.mpr hab.le) (norm_nonneg _)).trans (hj s ⟨hsa, hsb⟩),
      (intervalIntegral.integral_nonneg_of_forall hab.le (fun _ ↦ sq_nonneg _)).trans hg⟩
  | join _ _ h₁ h₂ =>
    exact ⟨h₁.1.trans h₂.1, add_nonneg h₁.2.1 h₂.2.1, add_nonneg h₁.2.2.1 h₂.2.2.1,
      add_nonneg h₁.2.2.2 h₂.2.2.2⟩

/-- Gauged trial error at a trace. -/
private def err (θ : ℝ) (u : ℝ → ℂ) (a : ℝ) (v : ℂ) := gauge θ a * (v - u a)

private theorem err_norm (θ : ℝ) (u : ℝ → ℂ) (a : ℝ) (v : ℂ) :
    ‖err θ u a v‖ = ‖v - u a‖ := by rw [err, norm_mul, gauge_norm, one_mul]

private theorem err_bound {u : ℝ → ℂ} {v w : ℂ} {R A : ℝ}
    (h : ‖err θ u b w - err θ u a v‖ ≤ R) (ha : ‖v - u a‖ + R ≤ A) :
    ‖w - u b‖ ≤ A := by
  rw [← err_norm θ]
  refine (norm_le_norm_add_norm_sub' _ (err θ u a v)).trans ?_
  rw [err_norm]
  exact (add_le_add_right h _).trans ha

/-- Integrate the gauged residual up to any point, ignoring both endpoints
when using the pointwise estimate. -/
private theorem err_increment {u g V : ℝ → ℂ} {R : ℝ}
    (hu : Solves θ u g) (hab : a < b) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hV : Differentiable ℝ V) (hdV : Continuous (deriv V))
    (hR : ∀ s ∈ Ioo a b, (b - a) * ‖covariant θ V s - g s‖ ≤ R)
    (x : ℝ) (hx : x ∈ Icc a b) :
    ‖err θ u x (V x) - err θ u a (V a)‖ ≤ R := by
  have hm : x ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
  have hg : IntervalIntegrable (fun t ↦ gauge θ t * g t) volume a x := by
    apply (hu.integrable.continuousOn_mul (gauge_continuous θ).continuousOn).mono_set
    rw [uIcc_of_le zero_le_one]
    exact uIcc_subset_Icc ha hm
  have hc : Continuous (covariant θ V) := hdV.add (continuous_const.mul hV.continuous)
  have hv : IntervalIntegrable (fun s ↦ gauge θ s * covariant θ V s) volume a x :=
    ((gauge_continuous θ).mul hc).intervalIntegrable _ _
  have hinc : (∫ s in a..x, gauge θ s * covariant θ V s) =
      gauge θ x * V x - gauge θ a * V a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ gauge θ t * V t) (fun t _ ↦ ?_) hv
    apply ((gauge_deriv θ t).mul (hV t).hasDerivAt).congr_deriv
    unfold covariant
    ring
  have he : err θ u x (V x) - err θ u a (V a) =
      ∫ s in a..x, gauge θ s * covariant θ V s - gauge θ s * g s := by
    rw [intervalIntegral.integral_sub hv hg, hinc, ← hu.increment _ ha _ hm]
    unfold err
    ring
  obtain ⟨s, hs, hs'⟩ := exists_between hab
  have hlen := sub_pos.mpr hab
  have hpos := (mul_nonneg hlen.le (norm_nonneg _)).trans (hR s ⟨hs, hs'⟩)
  rw [he]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := R / (b - a)) ?_).trans ?_
  · filter_upwards [show ∀ᵐ t : ℝ, t ≠ x by simp [ae_iff]] with t ht
    rw [uIoc_of_le hx.1]
    intro h
    rw [← mul_sub, norm_mul, gauge_norm, one_mul, le_div_iff₀ hlen, mul_comm]
    exact hR t ⟨h.1, (lt_of_le_of_ne h.2 ht).trans_le hx.2⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub hx.2 (le_refl a))
      (div_nonneg hpos hlen.le)).trans (div_mul_cancel₀ _ hlen.ne').le


private theorem field_residual {P J : ℝ → ℂ} {A s : ℝ}
    (hab : a < b) (hν : 0 < ν)
    (hJ : (b - a) * ‖material ν K s * covariant θ J s - P s‖ ≤ Rj)
    (hP : ‖P s - p s‖ ≤ A) :
    (b - a) * ‖covariant θ J s - reciprocal ν K s * p s‖ ≤ (Rj + (b - a) * A) / ν := by
  have he : material ν K s * (covariant θ J s - reciprocal ν K s * p s) =
      material ν K s * covariant θ J s - p s := by
    rw [mul_sub, ← mul_assoc (material ν K s) (reciprocal ν K s), material_reciprocal hν, one_mul]
  have hl := sub_nonneg.mpr hab.le
  rw [le_div_iff₀ hν, mul_assoc, mul_comm _ ν]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (material_norm ν K s) (norm_nonneg _)) hl).trans ?_
  rw [← norm_mul, he]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ (P s) _) hl).trans ?_
  rw [mul_add]
  exact add_le_add hJ (mul_le_mul_of_nonneg_left hP hl)

private theorem integrable_error {g : ℝ → ℂ} (hj : Solves θ j g) (he : Continuous e)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun s ↦ ‖j s - e s‖ ^ 2) volume a b := by
  have hc := hj.ac.continuousOn
  rw [uIcc_of_le zero_le_one] at hc
  exact (((hc.mono (uIcc_subset_Icc ha hb)).sub he.continuousOn).norm.pow 2).intervalIntegrable

/-- A free scalar weight lets the estimates add over intervals before
taking the square root, even if the trial has zero integrated error. -/
private theorem weighted_error {J : ℝ → ℂ} {D t : ℝ}
    (hab : a < b) (hD : 0 ≤ D) (ht : 0 ≤ t)
    (hi : IntervalIntegrable (fun s ↦ ‖j s - e s‖ ^ 2) volume a b)
    (hJ : Continuous J) (he : Continuous e)
    (hj : ∀ s ∈ Icc a b, ‖J s - j s‖ ≤ D)
    (hg : (∫ s in a..b, ‖J s - e s‖ ^ 2) ≤ G) :
    t * (∫ s in a..b, ‖j s - e s‖ ^ 2) ≤ (t + D) * (G + (b - a) * (t * D)) := by
  have hI : IntervalIntegrable (fun s ↦ ‖J s - e s‖ ^ 2) volume a b :=
    ((hJ.sub he).norm.pow 2).intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on hab.le (hi.const_mul t)
    ((hI.add (intervalIntegrable_const (c := t * D))).const_mul (t + D)) (by
      intro s hs
      have hle : ‖j s - e s‖ ≤ D + ‖J s - e s‖ := by
        refine (norm_sub_le_norm_sub_add_norm_sub _ (J s) _).trans ?_
        rw [norm_sub_rev (j s)]
        exact add_le_add_left (hj s hs) _
      have hs' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) ht
      linarith only [hs', mul_nonneg hD (sq_nonneg (t - ‖J s - e s‖))])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hI intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_left hg _) (add_nonneg ht hD))

private theorem join_increments {x y z : ℂ} {r s : ℝ}
    (h : ‖y - x‖ ≤ r) (k : ‖z - y‖ ≤ s) : ‖z - x‖ ≤ r + s := by
  rw [add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub z y x).trans (add_le_add k h)

/-- The first bound controls the change in flux error. A uniform allowance
for flux error then controls the change in field error. With a uniform field
allowance the last inequality compares the integrated errors. -/
private theorem Chain.estimate (hc : Chain θ ε ν K f e a b pa ja pb jb Rp Rj G)
    (hν : 0 < ν) (he : Continuous e) (hp : Solves θ p (fun s ↦ -(ε : ℂ) * f s))
    (hj : Solves θ j (fun s ↦ reciprocal ν K s * p s))
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ‖err θ p b pb - err θ p a pa‖ ≤ Rp ∧
    ∀ A : ℝ, ‖pa - p a‖ + Rp ≤ A →
      ‖err θ j b jb - err θ j a ja‖ ≤ (Rj + (b - a) * A) / ν ∧
      ∀ D : ℝ, ‖ja - j a‖ + (Rj + (b - a) * A) / ν ≤ D →
        ∀ t : ℝ, 0 ≤ t →
          t * (∫ s in a..b, ‖j s - e s‖ ^ 2) ≤ (t + D) * (G + (b - a) * (t * D)) := by
  induction hc with
  | @leaf a b Rp Rj G hab P J hP hJ hdP hdJ hRp hRj hG =>
    have incP := err_increment hp hab ha hb hP hdP (R := Rp) (by
      intro s hs
      simpa only [neg_mul, sub_neg_eq_add] using hRp s hs)
    refine ⟨incP b (right_mem_Icc.mpr hab.le), fun A hA ↦ ?_⟩
    have incJ := err_increment hj hab ha hb hJ hdJ (R := (Rj + (b - a) * A) / ν) (by
      intro s hs
      exact field_residual hab hν (hRj s hs)
        (err_bound (incP s ⟨hs.1.le, hs.2.le⟩) hA))
    have h := incJ b (right_mem_Icc.mpr hab.le)
    refine ⟨h, fun D hD t ht ↦ ?_⟩
    have h0 := (norm_nonneg _).trans (err_bound h hD)
    exact weighted_error hab h0 ht (integrable_error hj he ha hb) hJ.continuous he
      (fun s hs ↦ err_bound (incJ s hs) hD) hG
  | @join a b c pa ja pb jb pc jc Rp Rj G Sp Sj H left right ih₁ ih₂ =>
    have hm : b ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans left.bounds.1.le, right.bounds.1.le.trans hb.2⟩
    obtain ⟨hp₁, hj₁⟩ := ih₁ ha hm
    obtain ⟨hp₂, hj₂⟩ := ih₂ hm hb
    refine ⟨join_increments hp₁ hp₂, fun A hA ↦ ?_⟩
    have hA₁ : ‖pa - p a‖ + Rp ≤ A := by linarith only [hA, right.bounds.2.1]
    have hA₂ : ‖pb - p b‖ + Sp ≤ A := by
      have h := err_bound hp₁ (le_refl _)
      linarith only [hA, h]
    obtain ⟨hj₁, hg₁⟩ := hj₁ A hA₁
    obtain ⟨hj₂, hg₂⟩ := hj₂ A hA₂
    rw [show (Rj + Sj + (c - a) * A) / ν =
      (Rj + (b - a) * A) / ν + (Sj + (c - b) * A) / ν by ring]
    refine ⟨join_increments hj₁ hj₂, fun D hD t ht ↦ ?_⟩
    have hD₁ : ‖ja - j a‖ + (Rj + (b - a) * A) / ν ≤ D := by
      linarith only [hD, (norm_nonneg _).trans hj₂]
    have hD₂ : ‖jb - j b‖ + (Sj + (c - b) * A) / ν ≤ D := by
      have h := err_bound hj₁ (le_refl _)
      linarith only [hD, h]
    rw [← intervalIntegral.integral_add_adjacent_intervals (integrable_error hj he ha hm)
      (integrable_error hj he hm hb), mul_add]
    exact (add_le_add (hg₁ D hD₁ t ht) (hg₂ D hD₂ t ht)).trans_eq (by ring)

private theorem seam_bound {u : ℝ → ℂ} {v : ℂ} {R : ℝ}
    (hθ : θ ∈ Ioo 0 Real.pi) (hu : u 1 = u 0)
    (h : ‖err θ u 1 v - err θ u 0 v‖ ≤ R) :
    ‖v - u 0‖ + R ≤ stabilityFactor θ * R := by
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr (phase_ne_one hθ))
  rw [err, err, hu, gauge_zero, ← sub_mul, norm_mul] at h
  rw [stabilityFactor, ← phase_distance hθ, add_mul, one_mul, add_comm, one_div]
  exact add_le_add_right ((le_inv_mul_iff₀ hd).mpr h) _

private theorem square_bound {D G X : ℝ} (hD : 0 ≤ D) (hX : 0 ≤ X)
    (h : ∀ t : ℝ, 0 ≤ t → t * X ≤ (t + D) * (G + t * D)) :
    X ≤ (Real.sqrt G + D) ^ 2 := by
  refine (Real.sqrt_le_iff.mp (show Real.sqrt X ≤ Real.sqrt G + D from ?_)).2
  rcases le_or_gt (Real.sqrt X) D with hs | hs
  · exact hs.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have hw := h (Real.sqrt X - D) (sub_nonneg.mpr hs.le)
  rw [sub_add_cancel] at hw
  have hsq : (Real.sqrt X - D) ^ 2 ≤ G := by
    apply le_of_mul_le_mul_left _ (hD.trans_lt hs)
    conv_lhs at hw => rhs; rw [← Real.sq_sqrt hX]
    linarith only [hw]
  exact sub_le_iff_le_add.mp (Real.le_sqrt_of_sq_le hsq)

/-- A periodic trial certificate bounds the exact lift column on the whole
cell. The material need only be measurable, with no regularity at the cuts. -/
theorem Chain.stability (hc : Chain θ ε ν K f e 0 1 pa ja pa ja Rp Rj G)
    (hθ : θ ∈ Ioo 0 Real.pi) (hν : 0 < ν) (hK : Measurable K)
    (hf : Continuous f) (he : Continuous e) :
    (∫ s in (0 : ℝ)..1, ‖lift θ ε (reciprocal ν K) f s - e s‖ ^ 2) ≤
      (Real.sqrt G + stabilityFactor θ * (Rj + stabilityFactor θ * Rp) / ν) ^ 2 := by
  have hm : Measurable (reciprocal ν K) := by
    unfold reciprocal material
    fun_prop
  have hρ : IntervalIntegrable (reciprocal ν K) volume 0 1 := by
    have h₂ : MemLp (reciprocal ν K) 2 cell := MemLp.of_bound hm.aestronglyMeasurable _
      (Eventually.of_forall (reciprocal_bound hν K))
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (h₂.integrable (by norm_num))
  obtain ⟨hj, hp⟩ := lift_solves hθ hρ (hf.intervalIntegrable 0 1) ε
  have hj' : Solves θ (lift θ ε (reciprocal ν K) f)
      (fun s ↦ reciprocal ν K s * signedFlux θ ε f s) := by
    simpa only [signedFlux, mul_left_comm (reciprocal ν K _) (-(ε : ℂ))] using hj
  obtain ⟨h₁, h₂⟩ := hc.estimate hν he hp hj' (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  obtain ⟨h₃, h₄⟩ := h₂ _ (seam_bound hθ hp.seam h₁)
  have h₅ := seam_bound hθ hj.seam h₃
  have hD := (add_nonneg (norm_nonneg _) ((norm_nonneg _).trans h₃)).trans h₅
  have hw := h₄ _ h₅
  simp only [sub_zero, one_mul, ← mul_div_assoc (stabilityFactor θ)] at hD hw
  exact square_bound hD
    (intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ ↦ sq_nonneg _)) hw

end

end Mhd.HallReversal.CellLift
