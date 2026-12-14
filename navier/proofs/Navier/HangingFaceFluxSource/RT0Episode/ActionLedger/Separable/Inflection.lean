import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable

/-! # Inflections of flattened faces

Let `a = P₁/Q₁` and `c = P₂/Q₂` on `[0, 1]` with positive polynomials. The face `x₂ = k x₁ + b`
flattens to the curve `x ↦ (F_a(x), F_c(kx + b))` with slope `φ(x) = k √(c(kx + b)/a(x))` over
`u = F_a(x)`. Then `φ' = k N(x)/(2 a √a √c Q₁² Q₂(kx + b)²)` with the curvature polynomial
`N = k W₂(kX + b) P₁Q₁ - W₁ (P₂Q₂)(kX + b)`, `Wⱼ = Pⱼ'Qⱼ - PⱼQⱼ'`. Where `kN > 0` the flattened face
`u ↦ F_c(kψ(u) + b)`, `ψ = F_a⁻¹`, is strictly convex; where `kN < 0` strictly concave; for `k = 0`
or `N = 0` affine. If `deg Pⱼ, deg Qⱼ ≤ nⱼ` then `deg Wⱼ ≤ 2nⱼ - 2` (the top coefficient cancels)
and `deg N ≤ 2n₁ + 2n₂ - 2`, so the face has at most `1 + (2n₁ + 2n₂ - 2)` pieces of constant
convexity, subtraction truncated at zero.
A displayed coefficient `a₀ + Σⱼ αⱼ/(pⱼ + qⱼ x)` is `P/Q` with `deg P, deg Q ≤ #j`.
-/

open Polynomial MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable

noncomputable section

/-! ## Degrees -/

/-- `P'Q - PQ'`, the numerator of `(P/Q)'`. -/
def wronski (P Q : ℝ[X]) : ℝ[X] := derivative P * Q - P * derivative Q

theorem wronski_eq_zero {P Q : ℝ[X]} (hP : P.natDegree ≤ 0) (hQ : Q.natDegree ≤ 0) :
    wronski P Q = 0 := by
  rw [wronski, eq_C_of_natDegree_le_zero hP, eq_C_of_natDegree_le_zero hQ]
  simp

/-- `deg (P'Q - PQ') ≤ 2n - 2` when `deg P, deg Q ≤ n`: the top coefficient cancels. -/
theorem wronski_natDegree_le {P Q : ℝ[X]} {n : ℕ} (hP : P.natDegree ≤ n)
    (hQ : Q.natDegree ≤ n) : (wronski P Q).natDegree ≤ 2 * n - 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [wronski_eq_zero hP hQ, natDegree_zero]
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  have dP : (derivative P).natDegree ≤ n - 1 :=
    (natDegree_derivative_le P).trans (Nat.sub_le_sub_right hP 1)
  have dQ : (derivative Q).natDegree ≤ n - 1 :=
    (natDegree_derivative_le Q).trans (Nat.sub_le_sub_right hQ 1)
  simp only [wronski, coeff_sub]
  rcases (show N = 2 * n - 1 ∨ 2 * n - 1 < N by omega) with rfl | hN'
  · have h₁ := coeff_mul_add_eq_of_natDegree_le dP hQ
    have h₂ := coeff_mul_add_eq_of_natDegree_le hP dQ
    rw [show n - 1 + n = 2 * n - 1 by omega] at h₁
    rw [show n + (n - 1) = 2 * n - 1 by omega] at h₂
    rw [h₁, h₂, coeff_derivative, coeff_derivative, show n - 1 + 1 = n by omega]
    ring
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le_of_le dP hQ).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le_of_le hP dQ).trans_lt (by omega)),
      sub_zero]

/-- The curvature numerator of the flattened face `x₂ = k x₁ + b`. -/
def curvature (P₁ Q₁ P₂ Q₂ : ℝ[X]) (k b : ℝ) : ℝ[X] :=
  C k * (wronski P₂ Q₂).comp (C k * X + C b) * (P₁ * Q₁) -
    wronski P₁ Q₁ * (P₂ * Q₂).comp (C k * X + C b)

private theorem comp_linear_le (p : ℝ[X]) (k b : ℝ) :
    (p.comp (C k * X + C b)).natDegree ≤ p.natDegree := by
  have h : (C k * X + C b).natDegree ≤ 1 := natDegree_linear_le
  calc (p.comp (C k * X + C b)).natDegree ≤ p.natDegree * (C k * X + C b).natDegree :=
        natDegree_comp_le
    _ ≤ p.natDegree * 1 := Nat.mul_le_mul_left _ h
    _ = p.natDegree := mul_one _

/-- Headline (degree of the curvature numerator). If `deg Pⱼ, deg Qⱼ ≤ nⱼ`, then the curvature
numerator of every face has degree at most `2n₁ + 2n₂ - 2`. -/
theorem curvature_natDegree_le {P₁ Q₁ P₂ Q₂ : ℝ[X]} {n₁ n₂ : ℕ} (hP₁ : P₁.natDegree ≤ n₁)
    (hQ₁ : Q₁.natDegree ≤ n₁) (hP₂ : P₂.natDegree ≤ n₂) (hQ₂ : Q₂.natDegree ≤ n₂) (k b : ℝ) :
    (curvature P₁ Q₁ P₂ Q₂ k b).natDegree ≤ 2 * n₁ + 2 * n₂ - 2 := by
  have w₁ := wronski_natDegree_le hP₁ hQ₁
  have w₂ := wronski_natDegree_le hP₂ hQ₂
  have pq₁ : (P₁ * Q₁).natDegree ≤ 2 * n₁ := by
    have := natDegree_mul_le_of_le hP₁ hQ₁
    omega
  have pq₂ : ((P₂ * Q₂).comp (C k * X + C b)).natDegree ≤ 2 * n₂ := by
    have := natDegree_mul_le_of_le hP₂ hQ₂
    exact (comp_linear_le _ k b).trans (by omega)
  have first : (C k * (wronski P₂ Q₂).comp (C k * X + C b) * (P₁ * Q₁)).natDegree ≤
      2 * n₁ + 2 * n₂ - 2 := by
    rcases Nat.eq_zero_or_pos n₂ with h | h
    · subst h
      rw [wronski_eq_zero hP₂ hQ₂, zero_comp, mul_zero, zero_mul, natDegree_zero]
      exact Nat.zero_le _
    · refine (natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans
        ((comp_linear_le _ k b).trans w₂)) pq₁).trans ?_
      omega
  have second : (wronski P₁ Q₁ * (P₂ * Q₂).comp (C k * X + C b)).natDegree ≤
      2 * n₁ + 2 * n₂ - 2 := by
    rcases Nat.eq_zero_or_pos n₁ with h | h
    · subst h
      rw [wronski_eq_zero hP₁ hQ₁, zero_mul, natDegree_zero]
      exact Nat.zero_le _
    · refine (natDegree_mul_le_of_le w₁ pq₂).trans ?_
      omega
  exact (natDegree_sub_le _ _).trans (max_le first second)

/-! ## The slope of a flattened face -/

theorem ratio_hasDerivAt (P Q : ℝ[X]) {x : ℝ} (hQ : Q.eval x ≠ 0) :
    HasDerivAt (fun x => P.eval x / Q.eval x) ((wronski P Q).eval x / Q.eval x ^ 2) x := by
  have h := (P.hasDerivAt x).div (Q.hasDerivAt x) hQ
  have e : (wronski P Q).eval x =
      (derivative P).eval x * Q.eval x - P.eval x * (derivative Q).eval x := by
    simp [wronski]
  rw [e]
  exact h

/-- Headline (slope of a flattened face). Let `a = P₁/Q₁` and `c = P₂/Q₂` on `[0, 1]` with positive
polynomials. At `x ∈ (0, 1)` with `kx + b ∈ (0, 1)` the slope `φ(x) = k √c(kx + b)/√a(x)` of the
flattened face `x₂ = k x₁ + b` has derivative `k N(x)/(2 a √a √c Q₁(x)² Q₂(kx + b)²)`, `N` the
curvature numerator. -/
theorem face_slope_hasDerivAt {a c : ℝ → ℝ} {P₁ Q₁ P₂ Q₂ : ℝ[X]} {k b x : ℝ}
    (ha : ∀ x ∈ Icc (0 : ℝ) 1, a x = P₁.eval x / Q₁.eval x)
    (hc : ∀ y ∈ Icc (0 : ℝ) 1, c y = P₂.eval y / Q₂.eval y)
    (pos₁ : ∀ x ∈ Icc (0 : ℝ) 1, 0 < P₁.eval x ∧ 0 < Q₁.eval x)
    (pos₂ : ∀ y ∈ Icc (0 : ℝ) 1, 0 < P₂.eval y ∧ 0 < Q₂.eval y)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : k * x + b ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => k * Real.sqrt (c (k * x + b)) / Real.sqrt (a x))
      (k * (curvature P₁ Q₁ P₂ Q₂ k b).eval x / (2 * a x * Real.sqrt (a x) *
        Real.sqrt (c (k * x + b)) * Q₁.eval x ^ 2 * Q₂.eval (k * x + b) ^ 2)) x := by
  obtain ⟨p₁, q₁⟩ := pos₁ x (Ioo_subset_Icc_self hx)
  obtain ⟨p₂, q₂⟩ := pos₂ _ (Ioo_subset_Icc_self hy)
  have hA := ratio_hasDerivAt P₁ Q₁ q₁.ne'
  have hC := ratio_hasDerivAt P₂ Q₂ q₂.ne'
  have hlin : HasDerivAt (fun x => k * x + b) k x :=
    (((hasDerivAt_id x).const_mul k).add_const b).congr_deriv (mul_one k)
  have hCk := hC.comp x hlin
  have Apos : 0 < P₁.eval x / Q₁.eval x := div_pos p₁ q₁
  have Cpos : 0 < P₂.eval (k * x + b) / Q₂.eval (k * x + b) := div_pos p₂ q₂
  have sA := hA.sqrt Apos.ne'
  have sC := hCk.sqrt Cpos.ne'
  have quot := (sC.const_mul k).div sA (Real.sqrt_pos.2 Apos).ne'
  have ev : (fun x => k * Real.sqrt (c (k * x + b)) / Real.sqrt (a x)) =ᶠ[𝓝 x]
      fun x => k * Real.sqrt (P₂.eval (k * x + b) / Q₂.eval (k * x + b)) /
        Real.sqrt (P₁.eval x / Q₁.eval x) := by
    have near_x : ∀ᶠ z in 𝓝 x, z ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhds hx.1 hx.2
    have near_y : ∀ᶠ z in 𝓝 x, k * z + b ∈ Ioo (0 : ℝ) 1 :=
      hlin.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hy.1 hy.2)
    filter_upwards [near_x, near_y] with z hz hzy
    rw [ha z (Ioo_subset_Icc_self hz), hc _ (Ioo_subset_Icc_self hzy)]
  refine (quot.congr_of_eventuallyEq ev).congr_deriv ?_
  rw [ha x (Ioo_subset_Icc_self hx), hc _ (Ioo_subset_Icc_self hy)]
  simp only [curvature, eval_sub, eval_mul, eval_C, eval_comp, eval_add, eval_X,
    Function.comp_apply]
  set sa := Real.sqrt (P₁.eval x / Q₁.eval x) with hsa
  set sc := Real.sqrt (P₂.eval (k * x + b) / Q₂.eval (k * x + b)) with hsc
  have sa2 : sa ^ 2 = P₁.eval x / Q₁.eval x := Real.sq_sqrt Apos.le
  have sc2 : sc ^ 2 = P₂.eval (k * x + b) / Q₂.eval (k * x + b) := Real.sq_sqrt Cpos.le
  have sap : 0 < sa := Real.sqrt_pos.2 Apos
  have scp : 0 < sc := Real.sqrt_pos.2 Cpos
  field_simp
  rw [sa2, sc2]
  field_simp

theorem ratio_continuousOn {f : ℝ → ℝ} {P Q : ℝ[X]}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x = P.eval x / Q.eval x)
    (pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < P.eval x ∧ 0 < Q.eval x) : ContinuousOn f (Icc 0 1) :=
  (P.continuous.continuousOn.div Q.continuous.continuousOn fun x hx => (pos x hx).2.ne').congr hf

/-! ## Convexity of a flattened face -/

/-- The geometry of the flattened face `u ↦ F_c(kψ(u) + b)` over `[F_a(x₀), F_a(x₁)]`: it is
continuous, `ψ` is strictly increasing onto `[x₀, x₁]`, and on the open interval the face has
derivative `φ(ψ(u))` and `ψ` has derivative `1/√a(ψ(u))`. -/
theorem face_geometry {a c : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 1))
    (hc : ContinuousOn c (Icc 0 1)) (pa : ∀ x ∈ Icc (0 : ℝ) 1, 0 < a x)
    (pc : ∀ x ∈ Icc (0 : ℝ) 1, 0 < c x) {ψ : ℝ → ℝ}
    (hψ : ∀ u ∈ Icc (0 : ℝ) (∫ y in (0 : ℝ)..1, Real.sqrt (a y)),
      ψ u ∈ Icc (0 : ℝ) 1 ∧ ∫ y in (0 : ℝ)..ψ u, Real.sqrt (a y) = u)
    {k b x₀ x₁ : ℝ} (hx : x₀ ≤ x₁)
    (edge : ∀ x ∈ Icc x₀ x₁, x ∈ Icc (0 : ℝ) 1 ∧ k * x + b ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun u => ∫ y in (0 : ℝ)..k * ψ u + b, Real.sqrt (c y))
        (Icc (∫ y in (0 : ℝ)..x₀, Real.sqrt (a y)) (∫ y in (0 : ℝ)..x₁, Real.sqrt (a y))) ∧
      StrictMonoOn ψ
        (Icc (∫ y in (0 : ℝ)..x₀, Real.sqrt (a y)) (∫ y in (0 : ℝ)..x₁, Real.sqrt (a y))) ∧
      (∀ u ∈ Ioo (∫ y in (0 : ℝ)..x₀, Real.sqrt (a y)) (∫ y in (0 : ℝ)..x₁, Real.sqrt (a y)),
        ψ u ∈ Ioo x₀ x₁ ∧
        HasDerivAt (fun u => ∫ y in (0 : ℝ)..k * ψ u + b, Real.sqrt (c y))
          (k * Real.sqrt (c (k * ψ u + b)) / Real.sqrt (a (ψ u))) u ∧
        HasDerivAt ψ (Real.sqrt (a (ψ u)))⁻¹ u) := by
  have Pa := positive_sqrt ha pa
  have Pc := positive_sqrt hc pc
  have m₀ := (edge x₀ ⟨le_rfl, hx⟩).1
  have m₁ := (edge x₁ ⟨hx, le_rfl⟩).1
  have e₀ : (∫ y in (0 : ℝ)..x₀, Real.sqrt (a y)) = flat a x₀ := (flat_eq m₀).symm
  have e₁ : (∫ y in (0 : ℝ)..x₁, Real.sqrt (a y)) = flat a x₁ := (flat_eq m₁).symm
  rw [e₀, e₁]
  have z : flat a 0 = 0 := prim_self _ _ _
  have one : flat a 1 = ∫ y in (0 : ℝ)..1, Real.sqrt (a y) := flat_eq ⟨zero_le_one, le_rfl⟩
  -- On `[F_a(x₀), F_a(x₁)]` the given inverse is `Pa.iso.symm`.
  have sub (u : ℝ) (hu : u ∈ Icc (flat a x₀) (flat a x₁)) :
      u ∈ Icc (0 : ℝ) (∫ y in (0 : ℝ)..1, Real.sqrt (a y)) := by
    rw [← one]
    exact ⟨(le_of_eq z.symm).trans ((Pa.strictMono.monotone m₀.1).trans hu.1),
      hu.2.trans (Pa.strictMono.monotone m₁.2)⟩
  have same (u : ℝ) (hu : u ∈ Icc (flat a x₀) (flat a x₁)) : ψ u = Pa.iso.symm u := by
    obtain ⟨hm, he⟩ := hψ u (sub u hu)
    apply Pa.strictMono.injective
    change flat a _ = flat a _
    rw [flat_eq hm, he]
    exact (Pa.prim_symm u).symm
  have range (u : ℝ) (hu : u ∈ Icc (flat a x₀) (flat a x₁)) : Pa.iso.symm u ∈ Icc x₀ x₁ :=
    ⟨(le_of_eq (Pa.symm_prim x₀).symm).trans (Pa.iso.symm.monotone hu.1),
      (Pa.iso.symm.monotone hu.2).trans (le_of_eq (Pa.symm_prim x₁))⟩
  have hval (u : ℝ) (hu : u ∈ Icc (flat a x₀) (flat a x₁)) :
      (∫ y in (0 : ℝ)..k * ψ u + b, Real.sqrt (c y)) = flat c (k * Pa.iso.symm u + b) := by
    rw [same u hu]
    exact (flat_eq (edge _ (range u hu)).2).symm
  have cont : Continuous fun u => flat c (k * Pa.iso.symm u + b) :=
    Pc.continuous.comp ((continuous_const.mul Pa.iso.symm.continuous).add continuous_const)
  refine ⟨cont.continuousOn.congr hval, fun u hu u' hu' huu => ?_, fun u hu => ?_⟩
  · rw [same u hu, same u' hu']
    exact Pa.iso.symm.strictMono huu
  · have hu' := Ioo_subset_Icc_self hu
    have strict : Pa.iso.symm u ∈ Ioo x₀ x₁ :=
      ⟨lt_of_eq_of_lt (Pa.symm_prim x₀).symm (Pa.iso.symm.strictMono hu.1),
        lt_of_lt_of_eq (Pa.iso.symm.strictMono hu.2) (Pa.symm_prim x₁)⟩
    refine ⟨by rw [same u hu']; exact strict, ?_⟩
    have ev : (fun u => flat c (k * Pa.iso.symm u + b)) =ᶠ[𝓝 u]
        fun u => ∫ y in (0 : ℝ)..k * ψ u + b, Real.sqrt (c y) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun v hv =>
        (hval v (Ioo_subset_Icc_self hv)).symm
    have inner : HasDerivAt (fun u => k * Pa.iso.symm u + b)
        (k * (freeze 0 1 (fun x => Real.sqrt (a x)) (Pa.iso.symm u))⁻¹) u :=
      ((Pa.symm_hasDerivAt u).const_mul k).add_const b
    have d := ((Pc.hasDerivAt (k * Pa.iso.symm u + b)).comp u inner).congr_of_eventuallyEq ev.symm
    have r := range u hu'
    refine ⟨d.congr_deriv ?_, ?_⟩
    · rw [freeze_eq (edge _ r).2, freeze_eq (edge _ r).1, same u hu']
      field_simp
    · have evψ : Pa.iso.symm =ᶠ[𝓝 u] ψ :=
        Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun v hv =>
          (same v (Ioo_subset_Icc_self hv)).symm
      have dψ := (Pa.symm_hasDerivAt u).congr_of_eventuallyEq evψ.symm
      rw [freeze_eq (edge _ r).1, ← same u hu'] at dψ
      exact dψ

/-- Headline (convexity of a flattened face). Let `a = P₁/Q₁`, `c = P₂/Q₂` on `[0, 1]` with
positive polynomials, `ψ` invert `F_a = ∫₀ √a` on `[0, F_a(1)]`, and let `x ∈ [x₀, x₁]` and
`kx + b` lie in `[0, 1]`. Over `[F_a(x₀), F_a(x₁)]` the flattened face `u ↦ F_c(kψ(u) + b)` is
strictly convex if `k N > 0` on `(x₀, x₁)`, strictly concave if `k N < 0` there, and affine if
`k N = 0` there, `N` the curvature numerator. -/
theorem face_convexity {a c : ℝ → ℝ} {P₁ Q₁ P₂ Q₂ : ℝ[X]}
    (ha : ∀ x ∈ Icc (0 : ℝ) 1, a x = P₁.eval x / Q₁.eval x)
    (hc : ∀ y ∈ Icc (0 : ℝ) 1, c y = P₂.eval y / Q₂.eval y)
    (pos₁ : ∀ x ∈ Icc (0 : ℝ) 1, 0 < P₁.eval x ∧ 0 < Q₁.eval x)
    (pos₂ : ∀ y ∈ Icc (0 : ℝ) 1, 0 < P₂.eval y ∧ 0 < Q₂.eval y) {ψ : ℝ → ℝ}
    (hψ : ∀ u ∈ Icc (0 : ℝ) (∫ y in (0 : ℝ)..1, Real.sqrt (a y)),
      ψ u ∈ Icc (0 : ℝ) 1 ∧ ∫ y in (0 : ℝ)..ψ u, Real.sqrt (a y) = u)
    {k b x₀ x₁ : ℝ} (hx : x₀ < x₁)
    (edge : ∀ x ∈ Icc x₀ x₁, x ∈ Icc (0 : ℝ) 1 ∧ k * x + b ∈ Icc (0 : ℝ) 1) :
    ((∀ x ∈ Ioo x₀ x₁, 0 < k * (curvature P₁ Q₁ P₂ Q₂ k b).eval x) →
      StrictConvexOn ℝ (Icc (∫ y in (0 : ℝ)..x₀, Real.sqrt (a y))
        (∫ y in (0 : ℝ)..x₁, Real.sqrt (a y))) fun u => ∫ y in (0 : ℝ)..k * ψ u + b,
          Real.sqrt (c y)) ∧
    ((∀ x ∈ Ioo x₀ x₁, k * (curvature P₁ Q₁ P₂ Q₂ k b).eval x < 0) →
      StrictConcaveOn ℝ (Icc (∫ y in (0 : ℝ)..x₀, Real.sqrt (a y))
        (∫ y in (0 : ℝ)..x₁, Real.sqrt (a y))) fun u => ∫ y in (0 : ℝ)..k * ψ u + b,
          Real.sqrt (c y)) ∧
    ((∀ x ∈ Ioo x₀ x₁, k * (curvature P₁ Q₁ P₂ Q₂ k b).eval x = 0) →
      ConvexOn ℝ (Icc (∫ y in (0 : ℝ)..x₀, Real.sqrt (a y))
        (∫ y in (0 : ℝ)..x₁, Real.sqrt (a y))) (fun u => ∫ y in (0 : ℝ)..k * ψ u + b,
          Real.sqrt (c y)) ∧
      ConcaveOn ℝ (Icc (∫ y in (0 : ℝ)..x₀, Real.sqrt (a y))
        (∫ y in (0 : ℝ)..x₁, Real.sqrt (a y))) fun u => ∫ y in (0 : ℝ)..k * ψ u + b,
          Real.sqrt (c y)) := by
  have cA := ratio_continuousOn ha pos₁
  have cC := ratio_continuousOn hc pos₂
  have pA (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 < a x := by
    rw [ha x hx]; exact div_pos (pos₁ x hx).1 (pos₁ x hx).2
  have pC (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : 0 < c y := by
    rw [hc y hy]; exact div_pos (pos₂ y hy).1 (pos₂ y hy).2
  obtain ⟨hcont, hmono, hder⟩ := face_geometry cA cC pA pC hψ hx.le edge
  set φ : ℝ → ℝ := fun x => k * Real.sqrt (c (k * x + b)) / Real.sqrt (a x) with hφ
  set I := Icc (∫ y in (0 : ℝ)..x₀, Real.sqrt (a y)) (∫ y in (0 : ℝ)..x₁, Real.sqrt (a y))
  have hI : interior I = Ioo (∫ y in (0 : ℝ)..x₀, Real.sqrt (a y))
      (∫ y in (0 : ℝ)..x₁, Real.sqrt (a y)) := interior_Icc
  -- The slope `φ` is continuous on `[x₀, x₁]`.
  have φcont : ContinuousOn φ (Icc x₀ x₁) := by
    refine ContinuousOn.div (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
      (cC.comp (continuousOn_const.mul continuousOn_id |>.add continuousOn_const)
        fun x hx => (edge x hx).2))) (Real.continuous_sqrt.comp_continuousOn
      (cA.mono fun x hx => (edge x hx).1)) fun x hx => (Real.sqrt_pos.2 (pA x (edge x hx).1)).ne'
  -- Interior points of the edge are interior points of `[0, 1]` in both coordinates.
  have inside (x : ℝ) (hxI : x ∈ Ioo x₀ x₁) (hk : k ≠ 0) :
      x ∈ Ioo (0 : ℝ) 1 ∧ k * x + b ∈ Ioo (0 : ℝ) 1 := by
    have l₀ := edge x₀ ⟨le_rfl, hx.le⟩
    have l₁ := edge x₁ ⟨hx.le, le_rfl⟩
    refine ⟨⟨l₀.1.1.trans_lt hxI.1, hxI.2.trans_le l₁.1.2⟩, ?_⟩
    rcases lt_or_gt_of_ne hk with hk | hk
    · constructor <;> nlinarith [l₀.2.1, l₀.2.2, l₁.2.1, l₁.2.2, hxI.1, hxI.2]
    · constructor <;> nlinarith [l₀.2.1, l₀.2.2, l₁.2.1, l₁.2.2, hxI.1, hxI.2]
  have dφ (x : ℝ) (hxI : x ∈ Ioo x₀ x₁) (hk : k ≠ 0) :
      HasDerivAt φ (k * (curvature P₁ Q₁ P₂ Q₂ k b).eval x / (2 * a x * Real.sqrt (a x) *
        Real.sqrt (c (k * x + b)) * Q₁.eval x ^ 2 * Q₂.eval (k * x + b) ^ 2)) x :=
    face_slope_hasDerivAt ha hc pos₁ pos₂ (inside x hxI hk).1 (inside x hxI hk).2
  have den (x : ℝ) (hxI : x ∈ Ioo x₀ x₁) : 0 < 2 * a x * Real.sqrt (a x) *
      Real.sqrt (c (k * x + b)) * Q₁.eval x ^ 2 * Q₂.eval (k * x + b) ^ 2 := by
    have e := edge x (Ioo_subset_Icc_self hxI)
    have := pA x e.1
    have := Real.sqrt_pos.2 (pA x e.1)
    have := Real.sqrt_pos.2 (pC _ e.2)
    have := (pos₁ x e.1).2
    have := (pos₂ _ e.2).2
    positivity
  -- `deriv h = φ ∘ ψ` on the interior.
  have dh (u : ℝ) (hu : u ∈ interior I) :
      deriv (fun u => ∫ y in (0 : ℝ)..k * ψ u + b, Real.sqrt (c y)) u = φ (ψ u) := by
    rw [hI] at hu
    exact (hder u hu).2.1.deriv
  have ψin (u : ℝ) (hu : u ∈ interior I) : ψ u ∈ Ioo x₀ x₁ := by
    rw [hI] at hu
    exact (hder u hu).1
  have ψmono : StrictMonoOn ψ (interior I) := hmono.mono interior_subset
  refine ⟨fun hpos => ?_, fun hneg => ?_, fun hzero => ?_⟩
  · have hk : k ≠ 0 := by
      rintro rfl
      have := hpos ((x₀ + x₁) / 2) ⟨by linarith, by linarith⟩
      simp at this
    have φmono : StrictMonoOn φ (Icc x₀ x₁) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) φcont fun x hxI => ?_
      rw [interior_Icc] at hxI
      rw [(dφ x hxI hk).deriv]
      exact div_pos (hpos x hxI) (den x hxI)
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc _ _) hcont fun u hu u' hu' huu => ?_
    rw [dh u hu, dh u' hu']
    exact φmono (Ioo_subset_Icc_self (ψin u hu)) (Ioo_subset_Icc_self (ψin u' hu'))
      (ψmono hu hu' huu)
  · have hk : k ≠ 0 := by
      rintro rfl
      have := hneg ((x₀ + x₁) / 2) ⟨by linarith, by linarith⟩
      simp at this
    have φanti : StrictAntiOn φ (Icc x₀ x₁) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) φcont fun x hxI => ?_
      rw [interior_Icc] at hxI
      rw [(dφ x hxI hk).deriv]
      exact div_neg_of_neg_of_pos (hneg x hxI) (den x hxI)
    refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc _ _) hcont fun u hu u' hu' huu => ?_
    rw [dh u hu, dh u' hu']
    exact φanti (Ioo_subset_Icc_self (ψin u hu)) (Ioo_subset_Icc_self (ψin u' hu'))
      (ψmono hu hu' huu)
  · -- `φ` is constant on `[x₀, x₁]`.
    have dz (x : ℝ) (hxI : x ∈ interior (Icc x₀ x₁)) : deriv φ x = 0 := by
      rw [interior_Icc] at hxI
      by_cases hk : k = 0
      · have : φ = fun _ => 0 := by
          funext y
          simp [hφ, hk]
        rw [this, deriv_const]
      · rw [(dφ x hxI hk).deriv, hzero x hxI, zero_div]
    have up := monotoneOn_of_deriv_nonneg (convex_Icc x₀ x₁) φcont
      (fun x hxI => by
        rw [interior_Icc] at hxI
        by_cases hk : k = 0
        · have : φ = fun _ => 0 := by
            funext y
            simp [hφ, hk]
          rw [this]
          exact differentiableAt_const _ |>.differentiableWithinAt
        · exact (dφ x hxI hk).differentiableAt.differentiableWithinAt)
      fun x hxI => (dz x hxI).ge
    have down := antitoneOn_of_deriv_nonpos (convex_Icc x₀ x₁) φcont
      (fun x hxI => by
        rw [interior_Icc] at hxI
        by_cases hk : k = 0
        · have : φ = fun _ => 0 := by
            funext y
            simp [hφ, hk]
          rw [this]
          exact differentiableAt_const _ |>.differentiableWithinAt
        · exact (dφ x hxI hk).differentiableAt.differentiableWithinAt)
      fun x hxI => (dz x hxI).le
    have flat_φ (x y : ℝ) (hx' : x ∈ Icc x₀ x₁) (hy : y ∈ Icc x₀ x₁) : φ x = φ y := by
      rcases le_total x y with h | h
      · exact le_antisymm (up hx' hy h) (down hx' hy h)
      · exact le_antisymm (down hy hx' h) (up hy hx' h)
    have diff : DifferentiableOn ℝ (fun u => ∫ y in (0 : ℝ)..k * ψ u + b, Real.sqrt (c y))
        (interior I) := fun u hu => by
      rw [hI] at hu
      exact (hder u hu).2.1.differentiableAt.differentiableWithinAt
    have same (u u' : ℝ) (hu : u ∈ interior I) (hu' : u' ∈ interior I) :
        deriv (fun u => ∫ y in (0 : ℝ)..k * ψ u + b, Real.sqrt (c y)) u =
          deriv (fun u => ∫ y in (0 : ℝ)..k * ψ u + b, Real.sqrt (c y)) u' := by
      rw [dh u hu, dh u' hu']
      exact flat_φ _ _ (Ioo_subset_Icc_self (ψin u hu)) (Ioo_subset_Icc_self (ψin u' hu'))
    exact ⟨MonotoneOn.convexOn_of_deriv (convex_Icc _ _) hcont diff
        fun u hu u' hu' _ => (same u u' hu hu').le,
      AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) hcont diff
        fun u hu u' hu' _ => (same u u' hu hu').ge⟩

/-! ## Counting pieces -/

/-- A polynomial without roots in an open interval keeps a strict sign there. -/
theorem sign_of_no_root {N : ℝ[X]} {x₀ x₁ : ℝ} (h : ∀ x ∈ Ioo x₀ x₁, N.eval x ≠ 0) :
    (∀ x ∈ Ioo x₀ x₁, 0 < N.eval x) ∨ ∀ x ∈ Ioo x₀ x₁, N.eval x < 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨⟨x, hx, nx⟩, ⟨x', hx', nx'⟩⟩ := hne
  have lt : N.eval x < 0 := lt_of_le_of_ne nx (h x hx)
  have gt : 0 < N.eval x' := lt_of_le_of_ne nx' (h x' hx').symm
  obtain ⟨z, hz, ez⟩ := isPreconnected_Ioo.intermediate_value hx hx'
    N.continuous.continuousOn ⟨lt.le, gt.le⟩
  exact h z hz ez

/-- Headline (pieces of a flattened face). Under the hypotheses of `face_convexity` on an edge
`[e₀, e₁]`, there is a finite set `R` of roots of the curvature numerator `N`, with at most
`deg N` elements, such that on every subinterval `[x₀, x₁]` free of `R` the flattened face is
strictly convex, strictly concave or affine over `[F_a(x₀), F_a(x₁)]`. -/
theorem face_pieces {a c : ℝ → ℝ} {P₁ Q₁ P₂ Q₂ : ℝ[X]}
    (ha : ∀ x ∈ Icc (0 : ℝ) 1, a x = P₁.eval x / Q₁.eval x)
    (hc : ∀ y ∈ Icc (0 : ℝ) 1, c y = P₂.eval y / Q₂.eval y)
    (pos₁ : ∀ x ∈ Icc (0 : ℝ) 1, 0 < P₁.eval x ∧ 0 < Q₁.eval x)
    (pos₂ : ∀ y ∈ Icc (0 : ℝ) 1, 0 < P₂.eval y ∧ 0 < Q₂.eval y) {ψ : ℝ → ℝ}
    (hψ : ∀ u ∈ Icc (0 : ℝ) (∫ y in (0 : ℝ)..1, Real.sqrt (a y)),
      ψ u ∈ Icc (0 : ℝ) 1 ∧ ∫ y in (0 : ℝ)..ψ u, Real.sqrt (a y) = u)
    {k b e₀ e₁ : ℝ} (edge : ∀ x ∈ Icc e₀ e₁, x ∈ Icc (0 : ℝ) 1 ∧ k * x + b ∈ Icc (0 : ℝ) 1) :
    ∃ R : Finset ℝ, R.card ≤ (curvature P₁ Q₁ P₂ Q₂ k b).natDegree ∧
      (∀ r ∈ R, (curvature P₁ Q₁ P₂ Q₂ k b).eval r = 0) ∧
      ∀ x₀ x₁, e₀ ≤ x₀ → x₀ < x₁ → x₁ ≤ e₁ → (∀ r ∈ R, r ∉ Ioo x₀ x₁) →
        StrictConvexOn ℝ (Icc (∫ y in (0 : ℝ)..x₀, Real.sqrt (a y))
          (∫ y in (0 : ℝ)..x₁, Real.sqrt (a y))) (fun u => ∫ y in (0 : ℝ)..k * ψ u + b,
            Real.sqrt (c y)) ∨
        StrictConcaveOn ℝ (Icc (∫ y in (0 : ℝ)..x₀, Real.sqrt (a y))
          (∫ y in (0 : ℝ)..x₁, Real.sqrt (a y))) (fun u => ∫ y in (0 : ℝ)..k * ψ u + b,
            Real.sqrt (c y)) ∨
        (ConvexOn ℝ (Icc (∫ y in (0 : ℝ)..x₀, Real.sqrt (a y))
          (∫ y in (0 : ℝ)..x₁, Real.sqrt (a y))) (fun u => ∫ y in (0 : ℝ)..k * ψ u + b,
            Real.sqrt (c y)) ∧
          ConcaveOn ℝ (Icc (∫ y in (0 : ℝ)..x₀, Real.sqrt (a y))
          (∫ y in (0 : ℝ)..x₁, Real.sqrt (a y))) (fun u => ∫ y in (0 : ℝ)..k * ψ u + b,
            Real.sqrt (c y))) := by
  have conv (x₀ x₁ : ℝ) (h₀ : e₀ ≤ x₀) (hx : x₀ < x₁) (h₁ : x₁ ≤ e₁) :=
    face_convexity ha hc pos₁ pos₂ hψ (k := k) (b := b) hx
      fun x hx' => edge x ⟨h₀.trans hx'.1, hx'.2.trans h₁⟩
  set N := curvature P₁ Q₁ P₂ Q₂ k b
  by_cases deg : k = 0 ∨ N = 0
  · refine ⟨∅, by simp, by simp, fun x₀ x₁ h₀ hx h₁ _ => Or.inr (Or.inr ?_)⟩
    refine (conv x₀ x₁ h₀ hx h₁).2.2 fun x _ => ?_
    rcases deg with h | h
    · rw [h, zero_mul]
    · rw [h, eval_zero, mul_zero]
  · push Not at deg
    obtain ⟨hk, hN⟩ := deg
    refine ⟨N.roots.toFinset, (Multiset.toFinset_card_le _).trans (card_roots' N),
      fun r hr => ?_, fun x₀ x₁ h₀ hx h₁ hR => ?_⟩
    · rw [Multiset.mem_toFinset, mem_roots hN] at hr
      exact hr
    · have nz (x : ℝ) (hxI : x ∈ Ioo x₀ x₁) : N.eval x ≠ 0 := fun hz =>
        hR x (by rw [Multiset.mem_toFinset, mem_roots hN]; exact hz) hxI
      rcases sign_of_no_root nz with hp | hn <;> rcases lt_or_gt_of_ne hk with hk' | hk'
      · exact Or.inr (Or.inl ((conv x₀ x₁ h₀ hx h₁).2.1 fun x hxI =>
          mul_neg_of_neg_of_pos hk' (hp x hxI)))
      · exact Or.inl ((conv x₀ x₁ h₀ hx h₁).1 fun x hxI => mul_pos hk' (hp x hxI))
      · exact Or.inl ((conv x₀ x₁ h₀ hx h₁).1 fun x hxI => mul_pos_of_neg_of_neg hk' (hn x hxI))
      · exact Or.inr (Or.inl ((conv x₀ x₁ h₀ hx h₁).2.1 fun x hxI =>
          mul_neg_of_pos_of_neg hk' (hn x hxI)))

/-! ## Displayed coefficients -/

/-- A displayed coefficient `a₀ + Σⱼ αⱼ/(pⱼ + qⱼ x)` is `P/Q` with `deg P, deg Q ≤ #j` and
`Q = Πⱼ (pⱼ + qⱼ x)`. -/
theorem displayed_rational {J : Type*} [Fintype J] [DecidableEq J] (a₀ : ℝ) (α p q : J → ℝ) :
    ∃ P Q : ℝ[X], P.natDegree ≤ Fintype.card J ∧ Q.natDegree ≤ Fintype.card J ∧
      ∀ x, (∀ j, p j + q j * x ≠ 0) → Q.eval x = ∏ j, (p j + q j * x) ∧
        P.eval x = (a₀ + ∑ j, α j / (p j + q j * x)) * Q.eval x := by
  set ℓ : J → ℝ[X] := fun j => C (q j) * X + C (p j)
  have hℓ (j : J) : (ℓ j).natDegree ≤ 1 := natDegree_linear_le
  have eℓ (j : J) (x : ℝ) : (ℓ j).eval x = p j + q j * x := by
    simp only [ℓ, eval_add, eval_mul, eval_C, eval_X]
    ring
  set Q := ∏ j, ℓ j
  set P := C a₀ * Q + ∑ j, C (α j) * ∏ i ∈ Finset.univ.erase j, ℓ i
  have prod_le (s : Finset J) : (∏ i ∈ s, ℓ i).natDegree ≤ s.card :=
    le_trans (natDegree_prod_le s ℓ) (by simpa using Finset.sum_le_sum fun i (_ : i ∈ s) => hℓ i)
  refine ⟨P, Q, ?_, prod_le _, fun x hx => ⟨?_, ?_⟩⟩
  · refine natDegree_add_le_of_degree_le ?_ ?_
    · exact (natDegree_C_mul_le _ _).trans (prod_le _)
    · refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans
        ((prod_le _).trans ?_)
      exact (Finset.card_erase_le).trans le_rfl
  · simp only [Q, eval_prod, eℓ]
  · have eQ : Q.eval x = ∏ j, (p j + q j * x) := by simp only [Q, eval_prod, eℓ]
    simp only [P, eval_add, eval_mul, eval_C, eval_finsetSum, eval_prod, eℓ]
    rw [eQ, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun i => p i + q i * x) (Finset.mem_univ j),
      ← mul_assoc, div_mul_cancel₀ _ (hx j)]

/-- Headline (inflections of flattened faces, displayed metrics). Let
`a(x) = a₀ + Σⱼ αⱼ/(pⱼ + qⱼ x)` with `n₁` summands and `c(y) = c₀ + Σᵢ γᵢ/(p'ᵢ + q'ᵢ y)` with `n₂`
summands be positive on `[0, 1]`, with denominators positive there; let `ψ` invert `F_a = ∫₀ √a` on
`[0, F_a(1)]`, and let `x ∈ [e₀, e₁]` and `kx + b` lie in `[0, 1]`. Then at most
`2n₁ + 2n₂ - 2` points cut `[e₀, e₁]` into pieces over which the flattened face
`u ↦ F_c(kψ(u) + b)` is strictly convex, strictly concave or affine. -/
theorem displayed_face_pieces {J K : Type*} [Fintype J] [Fintype K] (a₀ c₀ : ℝ)
    (α p q : J → ℝ) (γ p' q' : K → ℝ) (hp : ∀ j, ∀ x ∈ Icc (0 : ℝ) 1, 0 < p j + q j * x)
    (hp' : ∀ i, ∀ y ∈ Icc (0 : ℝ) 1, 0 < p' i + q' i * y)
    (pa : ∀ x ∈ Icc (0 : ℝ) 1, 0 < a₀ + ∑ j, α j / (p j + q j * x))
    (pc : ∀ y ∈ Icc (0 : ℝ) 1, 0 < c₀ + ∑ i, γ i / (p' i + q' i * y)) {ψ : ℝ → ℝ}
    (hψ : ∀ u ∈ Icc (0 : ℝ) (∫ y in (0 : ℝ)..1, Real.sqrt (a₀ + ∑ j, α j / (p j + q j * y))),
      ψ u ∈ Icc (0 : ℝ) 1 ∧ ∫ y in (0 : ℝ)..ψ u, Real.sqrt (a₀ + ∑ j, α j / (p j + q j * y)) = u)
    {k b e₀ e₁ : ℝ} (edge : ∀ x ∈ Icc e₀ e₁, x ∈ Icc (0 : ℝ) 1 ∧ k * x + b ∈ Icc (0 : ℝ) 1) :
    ∃ R : Finset ℝ, R.card ≤ 2 * Fintype.card J + 2 * Fintype.card K - 2 ∧
      ∀ x₀ x₁, e₀ ≤ x₀ → x₀ < x₁ → x₁ ≤ e₁ → (∀ r ∈ R, r ∉ Ioo x₀ x₁) →
        StrictConvexOn ℝ (Icc (∫ y in (0 : ℝ)..x₀, Real.sqrt (a₀ + ∑ j, α j / (p j + q j * y)))
          (∫ y in (0 : ℝ)..x₁, Real.sqrt (a₀ + ∑ j, α j / (p j + q j * y))))
          (fun u => ∫ y in (0 : ℝ)..k * ψ u + b, Real.sqrt (c₀ + ∑ i, γ i / (p' i + q' i * y))) ∨
        StrictConcaveOn ℝ (Icc (∫ y in (0 : ℝ)..x₀, Real.sqrt (a₀ + ∑ j, α j / (p j + q j * y)))
          (∫ y in (0 : ℝ)..x₁, Real.sqrt (a₀ + ∑ j, α j / (p j + q j * y))))
          (fun u => ∫ y in (0 : ℝ)..k * ψ u + b, Real.sqrt (c₀ + ∑ i, γ i / (p' i + q' i * y))) ∨
        (ConvexOn ℝ (Icc (∫ y in (0 : ℝ)..x₀, Real.sqrt (a₀ + ∑ j, α j / (p j + q j * y)))
          (∫ y in (0 : ℝ)..x₁, Real.sqrt (a₀ + ∑ j, α j / (p j + q j * y))))
          (fun u => ∫ y in (0 : ℝ)..k * ψ u + b, Real.sqrt (c₀ + ∑ i, γ i / (p' i + q' i * y))) ∧
        ConcaveOn ℝ (Icc (∫ y in (0 : ℝ)..x₀, Real.sqrt (a₀ + ∑ j, α j / (p j + q j * y)))
          (∫ y in (0 : ℝ)..x₁, Real.sqrt (a₀ + ∑ j, α j / (p j + q j * y))))
          (fun u => ∫ y in (0 : ℝ)..k * ψ u + b,
            Real.sqrt (c₀ + ∑ i, γ i / (p' i + q' i * y)))) := by
  classical
  obtain ⟨P₁, Q₁, dP₁, dQ₁, e₁⟩ := displayed_rational a₀ α p q
  obtain ⟨P₂, Q₂, dP₂, dQ₂, e₂⟩ := displayed_rational c₀ γ p' q'
  have form (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      0 < Q₁.eval x ∧ P₁.eval x = (a₀ + ∑ j, α j / (p j + q j * x)) * Q₁.eval x := by
    obtain ⟨hQ, hP⟩ := e₁ x fun j => (hp j x hx).ne'
    exact ⟨hQ ▸ Finset.prod_pos fun j _ => hp j x hx, hP⟩
  have form' (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      0 < Q₂.eval y ∧ P₂.eval y = (c₀ + ∑ i, γ i / (p' i + q' i * y)) * Q₂.eval y := by
    obtain ⟨hQ, hP⟩ := e₂ y fun i => (hp' i y hy).ne'
    exact ⟨hQ ▸ Finset.prod_pos fun i _ => hp' i y hy, hP⟩
  obtain ⟨R, hcard, -, hR⟩ := face_pieces (a := fun x => a₀ + ∑ j, α j / (p j + q j * x))
    (c := fun y => c₀ + ∑ i, γ i / (p' i + q' i * y)) (P₁ := P₁) (Q₁ := Q₁) (P₂ := P₂)
    (Q₂ := Q₂)
    (fun x hx => by rw [(form x hx).2, mul_div_cancel_right₀ _ (form x hx).1.ne'])
    (fun y hy => by rw [(form' y hy).2, mul_div_cancel_right₀ _ (form' y hy).1.ne'])
    (fun x hx => ⟨by rw [(form x hx).2]; exact mul_pos (pa x hx) (form x hx).1, (form x hx).1⟩)
    (fun y hy => ⟨by rw [(form' y hy).2]; exact mul_pos (pc y hy) (form' y hy).1, (form' y hy).1⟩)
    hψ edge
  exact ⟨R, hcard.trans (curvature_natDegree_le dP₁ dQ₁ dP₂ dQ₂ k b), hR⟩

end

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.wronski_natDegree_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wronski_natDegree_le

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.curvature_natDegree_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms curvature_natDegree_le

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.face_slope_hasDerivAt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms face_slope_hasDerivAt

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.face_convexity'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms face_convexity

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.face_pieces'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms face_pieces

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.displayed_rational'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms displayed_rational

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.displayed_face_pieces'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms displayed_face_pieces

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable
