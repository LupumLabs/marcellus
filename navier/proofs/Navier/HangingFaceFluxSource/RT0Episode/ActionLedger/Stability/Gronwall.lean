import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.Family

/-! # An `L²` Gronwall bound

Scalar core of the controlled ODE of L21. Let `h ≥ 0`, `a ≥ 0`, let `g, f ≥ 0` be continuous on
`[0, h]`, and `g ≤ f + a ∫₀ᵗ g` there. Then `∫₀ʰ g² ≤ e^{2ah} ∫₀ʰ f²`. With `g = |d'|` continuous,
`f = (|d'| - a ∫₀ᵗ |d'|)⁺ ≤ |d' + T d|` (`|T| ≤ a`, `d(0) = 0`, so `|d(t)| ≤ ∫₀ᵗ |d'|`), it
yields `‖d'‖₂ ≤ e^{ah} ‖d' + T d‖₂` whenever `|d' + T d|` is square integrable.

Proof without Young's convolution inequality: `e^{-at} ∫₀ᵗ g ≤ ∫₀ᵗ e^{-as} f` by monotonicity,
then Cauchy and Schwarz give `a² (∫₀ᵗ g)² ≤ a (e^{2at} - 1) F/2`, `F = ∫₀ʰ f²`, whose integral is
`F (e^{2ah} - 1 - 2ah)/4`. Splitting `(f + aW)² ≤ e^{ah} f² + e^{ah}/(e^{ah} - 1) a²W²` closes
with `e^{2ah} - 1 - 2ah ≤ 4 (e^{ah} - 1)²`.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability

noncomputable section

/-- Cauchy and Schwarz from a nonnegative quadratic. -/
theorem sq_le_of_quadratic {A B X : ℝ} (hA : 0 ≤ A) (h : ∀ l : ℝ, 0 ≤ l ^ 2 * A - 2 * l * X + B) :
    X ^ 2 ≤ A * B := by
  rcases hA.lt_or_eq with hA | hA
  · have := h (X / A)
    have e : (X / A) ^ 2 * A - 2 * (X / A) * X + B = B - X ^ 2 / A := by field_simp; ring
    rw [e, sub_nonneg, div_le_iff₀ hA] at this
    linarith
  · subst hA
    by_cases hX : X = 0
    · simp [hX]
    · have := h ((B + 1) / (2 * X))
      have e : ((B + 1) / (2 * X)) ^ 2 * 0 - 2 * ((B + 1) / (2 * X)) * X + B = -1 := by
        field_simp
        ring
      linarith

/-- Cauchy and Schwarz for interval integrals of continuous functions. -/
theorem integral_mul_sq_le {φ ψ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ : ContinuousOn φ (Icc a b)) (hψ : ContinuousOn ψ (Icc a b)) :
    (∫ t in a..b, φ t * ψ t) ^ 2 ≤ (∫ t in a..b, φ t ^ 2) * ∫ t in a..b, ψ t ^ 2 := by
  have u : uIcc a b = Icc a b := uIcc_of_le hab
  have i₁ : IntervalIntegrable (fun t => φ t ^ 2) volume a b := by
    rw [← u] at hφ; exact (hφ.pow 2).intervalIntegrable
  have i₂ : IntervalIntegrable (fun t => ψ t ^ 2) volume a b := by
    rw [← u] at hψ; exact (hψ.pow 2).intervalIntegrable
  have i₃ : IntervalIntegrable (fun t => φ t * ψ t) volume a b := by
    rw [← u] at hφ hψ; exact (hφ.mul hψ).intervalIntegrable
  refine sq_le_of_quadratic (intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _)
    fun l => ?_
  have nn : 0 ≤ ∫ t in a..b, (l * φ t - ψ t) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
  have e : (fun t => (l * φ t - ψ t) ^ 2) =
      fun t => (l ^ 2 * φ t ^ 2 - 2 * l * (φ t * ψ t)) + ψ t ^ 2 := by
    funext t; ring
  rw [e, intervalIntegral.integral_add ((i₁.const_mul _).sub (i₃.const_mul _)) i₂,
    intervalIntegral.integral_sub (i₁.const_mul _) (i₃.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at nn
  linarith

/-- The closing inequality `e^{2x} - 1 - 2x ≤ 4 (e^x - 1)²` for `x ≥ 0`. -/
theorem exp_closing {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (2 * x) - 1 - 2 * x ≤ 4 * (Real.exp x - 1) ^ 2 := by
  set E := Real.exp x with hE
  have E1 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp hx
  have e2 : Real.exp (2 * x) = E ^ 2 := by rw [hE, ← Real.exp_nat_mul]; norm_num
  have inv : 1 - x ≤ E⁻¹ := by
    rw [hE, ← Real.exp_neg]
    linarith [Real.add_one_le_exp (-x)]
  have Epos : 0 < E := by linarith
  have key : 0 ≤ (E - 1) ^ 2 * (3 * E - 2) := mul_nonneg (sq_nonneg _) (by linarith)
  have xb : 1 - E⁻¹ ≤ x := by linarith
  have : 0 ≤ 3 * E ^ 2 - 8 * E + 7 - 2 * E⁻¹ := by
    have e : 3 * E ^ 2 - 8 * E + 7 - 2 * E⁻¹ = (E - 1) ^ 2 * (3 * E - 2) / E := by
      field_simp
      ring
    rw [e]
    exact div_nonneg key Epos.le
  rw [e2]
  nlinarith

theorem hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun u => Real.exp (c * u)) (c * Real.exp (c * t)) t :=
  ((hasDerivAt_id' t).const_mul c).exp.congr_deriv (by ring)

/-- Antiderivative bookkeeping for `∫₀ᵗ e^{-2as} = (1 - e^{-2at})/(2a)`. -/
theorem integral_exp_neg {a t : ℝ} (ha : 0 < a) :
    ∫ s in (0 : ℝ)..t, Real.exp (-a * s) ^ 2 = (1 - Real.exp (-(2 * a) * t)) / (2 * a) := by
  have d (s : ℝ) : HasDerivAt (fun u => -Real.exp (-(2 * a) * u) / (2 * a))
      (Real.exp (-a * s) ^ 2) s := by
    have h := (hasDerivAt_exp_mul (-(2 * a)) s).neg.div_const (2 * a)
    refine h.congr_deriv ?_
    rw [← Real.exp_nat_mul]
    field_simp
    ring_nf
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s)
    ((by fun_prop : Continuous fun s => Real.exp (-a * s) ^ 2).intervalIntegrable _ _)]
  rw [mul_zero, Real.exp_zero]
  ring

theorem integral_exp_sub_one {a h : ℝ} (ha : 0 < a) :
    ∫ t in (0 : ℝ)..h, (Real.exp (2 * a * t) - 1) = (Real.exp (2 * a * h) - 1) / (2 * a) - h := by
  have d (s : ℝ) : HasDerivAt (fun u => Real.exp (2 * a * u) / (2 * a) - u)
      (Real.exp (2 * a * s) - 1) s := by
    have h := ((hasDerivAt_exp_mul (2 * a) s).div_const (2 * a)).sub (hasDerivAt_id' s)
    refine h.congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s)
    ((by fun_prop : Continuous fun s => Real.exp (2 * a * s) - 1).intervalIntegrable _ _)]
  rw [mul_zero, Real.exp_zero]
  ring

/-- S1 (L21, scalar form). -/
theorem l2_gronwall {g f : ℝ → ℝ} {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (cg : ContinuousOn g (Icc 0 h)) (cf : ContinuousOn f (Icc 0 h))
    (g0 : ∀ t ∈ Icc 0 h, 0 ≤ g t) (f0 : ∀ t ∈ Icc 0 h, 0 ≤ f t)
    (hgf : ∀ t ∈ Icc 0 h, g t ≤ f t + a * ∫ s in (0 : ℝ)..t, g s) :
    ∫ t in (0 : ℝ)..h, g t ^ 2 ≤ Real.exp (2 * a * h) * ∫ t in (0 : ℝ)..h, f t ^ 2 := by
  have u : uIcc 0 h = Icc 0 h := uIcc_of_le hh
  set W : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, g s with hW
  set F := ∫ t in (0 : ℝ)..h, f t ^ 2 with hF
  have ig : IntervalIntegrable (fun t => g t ^ 2) volume 0 h := by
    rw [← u] at cg; exact (cg.pow 2).intervalIntegrable
  have iF : IntervalIntegrable (fun t => f t ^ 2) volume 0 h := by
    rw [← u] at cf; exact (cf.pow 2).intervalIntegrable
  have F0 : 0 ≤ F := intervalIntegral.integral_nonneg hh fun t _ => sq_nonneg _
  have sub {t : ℝ} (ht : t ∈ Icc 0 h) : Icc 0 t ⊆ Icc 0 h := Icc_subset_Icc le_rfl ht.2
  have W0 {t : ℝ} (ht : t ∈ Icc 0 h) : 0 ≤ W t :=
    intervalIntegral.integral_nonneg ht.1 fun s hs => g0 s (sub ht hs)
  -- Degenerate cases.
  rcases ha.lt_or_eq with ha | ha
  swap
  · subst ha
    simp only [mul_zero, zero_mul, Real.exp_zero, one_mul]
    refine intervalIntegral.integral_mono_on hh ig iF fun t ht => ?_
    have := hgf t ht
    simp only [zero_mul, add_zero] at this
    exact pow_le_pow_left₀ (g0 t ht) this 2
  rcases hh.lt_or_eq with hh' | hh'
  swap
  · subst hh'
    rw [intervalIntegral.integral_same]
    exact mul_nonneg (Real.exp_pos _).le F0
  -- Continuity and derivatives of the primitives.
  have cW : ContinuousOn W (Icc 0 h) := by
    rw [← u]
    exact intervalIntegral.continuousOn_primitive_interval (by rw [u]; exact cg.integrableOn_Icc)
  have expf : ContinuousOn (fun s => Real.exp (-a * s) * f s) (Icc 0 h) :=
    (by fun_prop : Continuous fun s => Real.exp (-a * s)).continuousOn.mul cf
  set X : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, Real.exp (-a * s) * f s with hX
  have cX : ContinuousOn X (Icc 0 h) := by
    rw [← u]
    exact intervalIntegral.continuousOn_primitive_interval (by rw [u]; exact expf.integrableOn_Icc)
  have dPrim {k : ℝ → ℝ} (ck : ContinuousOn k (Icc 0 h)) {t : ℝ} (ht : t ∈ Ioo 0 h) :
      HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, k s) (k t) t := by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
    · exact (ck.mono (by rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc le_rfl ht.2.le))
        |>.intervalIntegrable
    · exact (ck.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    · exact ck.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have dE (t : ℝ) : HasDerivAt (fun u => Real.exp (-a * u)) (Real.exp (-a * t) * -a) t :=
    (hasDerivAt_exp_mul (-a) t).congr_deriv (by ring)
  -- Step A: `e^{-at} W(t) ≤ X(t)`.
  have stepA : ∀ t ∈ Icc 0 h, Real.exp (-a * t) * W t ≤ X t := by
    set Φ : ℝ → ℝ := fun t => X t - Real.exp (-a * t) * W t
    have dΦ : ∀ t ∈ Ioo 0 h, HasDerivAt Φ
        (Real.exp (-a * t) * f t - (Real.exp (-a * t) * -a * W t +
          Real.exp (-a * t) * g t)) t := fun t ht =>
      (dPrim expf ht).sub ((dE t).mul (dPrim cg ht))
    have mono : MonotoneOn Φ (Icc 0 h) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 h)
        (cX.sub ((by fun_prop : Continuous fun s => Real.exp (-a * s)).continuousOn.mul cW))
        ?_ ?_
      · rw [interior_Icc]
        exact fun t ht => (dΦ t ht).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        rw [(dΦ t ht).deriv]
        have := hgf t (Ioo_subset_Icc_self ht)
        change g t ≤ f t + a * W t at this
        have pe := Real.exp_pos (-a * t)
        nlinarith [mul_le_mul_of_nonneg_left this pe.le]
    intro t ht
    have := mono ⟨le_rfl, hh⟩ ht ht.1
    simp only [Φ, X, W, intervalIntegral.integral_same, mul_zero, sub_zero] at this
    linarith
  -- Step B and C: `a² W(t)² ≤ a (e^{2at} - 1) F/2`.
  have stepC : ∀ t ∈ Icc 0 h, a ^ 2 * W t ^ 2 ≤ a * (Real.exp (2 * a * t) - 1) / 2 * F := by
    intro t ht
    have cs := integral_mul_sq_le ht.1
      ((by fun_prop : Continuous fun s => Real.exp (-a * s)).continuousOn (s := Icc 0 t))
      (cf.mono (sub ht))
    rw [integral_exp_neg ha] at cs
    have Ft : ∫ s in (0 : ℝ)..t, f s ^ 2 ≤ F :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (.of_forall fun _ => sq_nonneg _) iF
    have q0 : 0 ≤ (1 - Real.exp (-(2 * a) * t)) / (2 * a) := by
      apply div_nonneg _ (by positivity)
      rw [sub_nonneg, Real.exp_le_one_iff]
      nlinarith [ht.1]
    have Xb : X t ^ 2 ≤ (1 - Real.exp (-(2 * a) * t)) / (2 * a) * F :=
      cs.trans (mul_le_mul_of_nonneg_left Ft q0)
    have WA := stepA t ht
    have pe := Real.exp_pos (a * t)
    have inv : Real.exp (-a * t) * Real.exp (a * t) = 1 := by
      rw [← Real.exp_add]; simp
    have Wle : W t ≤ Real.exp (a * t) * X t := by
      have := mul_le_mul_of_nonneg_left WA pe.le
      rwa [← mul_assoc, mul_comm (Real.exp (a * t)), inv, one_mul] at this
    have Wsq : W t ^ 2 ≤ Real.exp (a * t) ^ 2 * X t ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (W0 ht) Wle 2
    have e2 : Real.exp (a * t) ^ 2 = Real.exp (2 * a * t) := by
      rw [← Real.exp_nat_mul]; ring_nf
    have e3 : Real.exp (2 * a * t) * Real.exp (-(2 * a) * t) = 1 := by
      rw [← Real.exp_add]; simp
    have : W t ^ 2 ≤ (Real.exp (2 * a * t) - 1) / (2 * a) * F := by
      calc W t ^ 2 ≤ Real.exp (2 * a * t) * X t ^ 2 := by rw [← e2]; exact Wsq
        _ ≤ Real.exp (2 * a * t) * ((1 - Real.exp (-(2 * a) * t)) / (2 * a) * F) :=
            mul_le_mul_of_nonneg_left Xb (Real.exp_pos _).le
        _ = (Real.exp (2 * a * t) - 1) / (2 * a) * F := by
            rw [show Real.exp (2 * a * t) * ((1 - Real.exp (-(2 * a) * t)) / (2 * a) * F) =
              (Real.exp (2 * a * t) - Real.exp (2 * a * t) * Real.exp (-(2 * a) * t)) / (2 * a) * F
              by ring, e3]
    calc a ^ 2 * W t ^ 2 ≤ a ^ 2 * ((Real.exp (2 * a * t) - 1) / (2 * a) * F) :=
          mul_le_mul_of_nonneg_left this (sq_nonneg a)
      _ = a * (Real.exp (2 * a * t) - 1) / 2 * F := by field_simp
  -- Step D: integrate.
  have iW : IntervalIntegrable (fun t => a ^ 2 * W t ^ 2) volume 0 h := by
    rw [← u] at cW; exact (continuousOn_const.mul (cW.pow 2)).intervalIntegrable
  have stepD : ∫ t in (0 : ℝ)..h, a ^ 2 * W t ^ 2 ≤
      F * (Real.exp (2 * a * h) - 1 - 2 * a * h) / 4 := by
    have m := intervalIntegral.integral_mono_on hh iW
      ((by fun_prop : Continuous fun t => a * (Real.exp (2 * a * t) - 1) / 2 * F)
        |>.intervalIntegrable _ _) stepC
    have e : ∫ t in (0 : ℝ)..h, a * (Real.exp (2 * a * t) - 1) / 2 * F =
        a / 2 * F * ∫ t in (0 : ℝ)..h, (Real.exp (2 * a * t) - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext t; ring
    rw [e, integral_exp_sub_one ha] at m
    calc _ ≤ _ := m
      _ = F * (Real.exp (2 * a * h) - 1 - 2 * a * h) / 4 := by field_simp; ring
  -- Step E: split the square.
  set E := Real.exp (a * h) with hE
  have E1 : 1 < E := by rw [hE]; exact Real.one_lt_exp_iff.2 (by positivity)
  set η := E - 1 with hη
  have η0 : 0 < η := by linarith
  have split : ∀ t ∈ Icc 0 h, g t ^ 2 ≤ (1 + η) * f t ^ 2 + (1 + 1 / η) * (a ^ 2 * W t ^ 2) := by
    intro t ht
    have le := hgf t ht
    have s1 : g t ^ 2 ≤ (f t + a * W t) ^ 2 := pow_le_pow_left₀ (g0 t ht) le 2
    have amgm : 2 * (f t * (a * W t)) ≤ η * f t ^ 2 + (a * W t) ^ 2 / η := by
      have e : η * f t ^ 2 + (a * W t) ^ 2 / η - 2 * (f t * (a * W t)) =
          (η * f t - a * W t) ^ 2 / η := by
        field_simp
        ring
      have := div_nonneg (sq_nonneg (η * f t - a * W t)) η0.le
      linarith
    have e : (1 + 1 / η) * (a ^ 2 * W t ^ 2) = (a * W t) ^ 2 + (a * W t) ^ 2 / η := by ring
    rw [e]
    nlinarith
  have total : ∫ t in (0 : ℝ)..h, g t ^ 2 ≤
      (1 + η) * F + (1 + 1 / η) * (F * (Real.exp (2 * a * h) - 1 - 2 * a * h) / 4) := by
    have m := intervalIntegral.integral_mono_on hh ig
      ((iF.const_mul (1 + η)).add (iW.const_mul (1 + 1 / η))) split
    rw [intervalIntegral.integral_add (iF.const_mul _) (iW.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at m
    have k : 0 ≤ 1 + 1 / η := by positivity
    linarith [mul_le_mul_of_nonneg_left stepD k]
  have close := exp_closing (x := a * h) (by positivity)
  have e2 : Real.exp (2 * a * h) = E ^ 2 := by
    rw [hE, ← Real.exp_nat_mul]; ring_nf
  have e2' : Real.exp (2 * (a * h)) = E ^ 2 := by rw [← e2]; ring_nf
  rw [e2'] at close
  rw [e2]
  refine total.trans ?_
  rw [e2]
  -- `(1 + η) F + (1 + 1/η) F B ≤ E² F` with `B ≤ (E - 1)²`.
  have B0 : E ^ 2 - 1 - 2 * a * h ≤ 4 * η ^ 2 := by rw [hη]; linarith
  have : (1 + 1 / η) * (F * (E ^ 2 - 1 - 2 * a * h) / 4) ≤ (1 + 1 / η) * (F * η ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  have e : (1 + η) * F + (1 + 1 / η) * (F * η ^ 2) = E ^ 2 * F := by
    have h1 : (1 + 1 / η) * (F * η ^ 2) = F * η ^ 2 + F * η := by
      field_simp
    rw [h1, hη]
    ring
  linarith

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability
