import Max.Hypotheses.Electrostatics.CurveJetForm

/-! # Positivity on weight variations and the projective inflection test

Assume nonzero charges with at most three negative entries, full affine
span and finite dimension at least three. Consider a regular, twice
differentiable exceptional arc at a point of nonpositive potential.
If no sphere contains all sites and that point, the fourth moment
vanishes precisely when the second weight derivative lies in the span
of the weight and its first derivative.
-/

namespace Max.Hypotheses.Electrostatics.CurveJet

open scoped Topology

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι]

private theorem sum_square {u b f c : ι → ℝ} (hb : ∑ i, u i * b i = 0)
    (hb2 : ∑ i, u i * b i ^ 2 = 0)
    (hf : ∑ i, u i * f i = 0) (hc : ∑ i, u i * c i = 0)
    (hfb : ∑ i, u i * f i * b i = 0) (hbc : ∑ i, u i * b i * c i = 0)
    (hfc : ∑ i, u i * f i * c i = 0) (A B C D : ℝ) :
    ∑ i, u i * (A + B * b i + C * f i + D * c i) ^ 2 =
      A ^ 2 * (∑ i, u i) + C ^ 2 * (∑ i, u i * f i ^ 2) + D ^ 2 * (∑ i, u i * c i ^ 2) := by
  calc
    _ = A ^ 2 * (∑ i, u i) + C ^ 2 * (∑ i, u i * f i ^ 2) + D ^ 2 * (∑ i, u i * c i ^ 2) +
        (2*A*B) * (∑ i, u i * b i) + B^2 * (∑ i, u i * b i ^ 2) +
        (2*A*C) * (∑ i, u i * f i) + (2*A*D) * (∑ i, u i * c i) +
        (2*B*C) * (∑ i, u i * f i * b i) + (2*B*D) * (∑ i, u i * b i * c i) +
        (2*C*D) * (∑ i, u i * f i * c i) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by simp only [hb, hb2, hf, hc, hfb, hbc, hfc, mul_zero, add_zero]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {γ : ℝ → V} {t : ℝ} {x : V}

/-- A variation with components `weight p q x i * f i` preserving the
potential and the field to first order at fixed x. -/
def Variation (p : ι → V) (q : ι → ℝ) (x : V) (f : ι → ℝ) : Prop :=
  (∑ i, mass p q x i * f i) = 0 ∧
  ∀ z : V, (∑ i, mass p q x i * f i * rate p x z i) = 0

theorem Arc.rate_variation (h : Arc p q γ t) :
    Variation p q (γ t) (rate p (γ t) (deriv γ t)) := by
  refine ⟨h.vanishing.1, fun z => ?_⟩
  exact (h.test (rate p (γ t) z) z 0 (by intro i; rw [rate, add_zero])).2.1

/-- Negative or zero signed norm forces a variation to be affine in the
logarithmic rates. This applies to arbitrary variations, not just jets. -/
theorem Arc.variation_rigidity [FiniteDimensional ℝ V] (h : Arc p q γ t)
    (active : ∀ i, q i ≠ 0) (few : Fintype.card {i // q i < 0} ≤ 3)
    (level : Kelvin.potential p q (γ t) ≤ 0) (dim : 3 ≤ Module.finrank ℝ V)
    (span : affineSpan ℝ (Set.range p) = ⊤) (off : OffSphere p (γ t))
    (reg : deriv γ t ≠ 0) {f : ι → ℝ} (hf : Variation p q (γ t) f)
    (le : ∑ i, mass p q (γ t) i * f i ^ 2 ≤ 0) :
    ∃ a b : ℝ, ∀ i, f i = a + b * rate p (γ t) (deriv γ t) i := by
  have he := (Filter.Eventually.self_of_nhds h).1
  obtain ⟨_, w, _, hw⟩ := jacobian_indefinite he active few level dim span off
  rw [form_eq_jacobian he] at hw
  have neg : form p q (γ t) w < 0 := by linarith
  let u := mass p q (γ t)
  let b := rate p (γ t) (deriv γ t)
  let c := rate p (γ t) w
  obtain ⟨A, B, C, D, nz, hn⟩ := relation_on_negative ((negative_count he).le.trans few) b f c
  have gram := sum_square h.vanishing.1 h.vanishing.2.1 hf.1 (mean_rate he w)
    (hf.2 _) (h.rate_variation.2 w) (hf.2 w) A B C D
  have hA : A ^ 2 * (∑ i, u i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg A) level
  have hC := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg C) le
  have hD := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg D) neg.le
  have all := zero_of_signed_square (mass_ne_zero he active) _ hn
    (gram.le.trans (add_nonpos (add_nonpos hA hC) hD))
  have hd : D = 0 := by
    by_contra d
    have lt := add_neg_of_nonpos_of_neg (add_nonpos hA hC)
      (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero d) neg)
    have e : ∑ i, u i * (A + B * b i + C * f i + D * c i) ^ 2 = 0 := by simp [all]
    exact (gram.trans_lt lt).ne e
  simp only [hd, zero_mul, add_zero] at all
  have hc : C ≠ 0 := by
    intro hC'
    have eq (i : ι) : A + rate p (γ t) (B • deriv γ t) i = 0 := by
      simpa only [hC', zero_mul, add_zero, b, rate, real_inner_smul_right, mul_div_assoc]
        using all i
    obtain ⟨ha, hb⟩ := off.independent span he.1.1 eq
    have hB := (smul_eq_zero.mp hb).resolve_right reg
    simp [ha, hB, hC', hd] at nz
  refine ⟨-A / C, -B / C, fun i => ?_⟩
  change f i = -A / C + -B / C * b i
  field_simp
  linear_combination all i


/-- Every variation affine in the rate has zero signed norm. -/
theorem Variation.null_of_affine {f : ι → ℝ} (hf : Variation p q x f)
    (v : V) {a b : ℝ} (eq : ∀ i, f i = a + b * rate p x v i) :
    ∑ i, mass p q x i * f i ^ 2 = 0 := by
  calc
    _ = a * (∑ i, mass p q x i * f i) + b * (∑ i, mass p q x i * f i * rate p x v i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [eq i]
      ring
    _ = 0 := by rw [hf.1, hf.2 v, mul_zero, mul_zero, add_zero]

/-- The second weight derivative divided by minus three times the weight. -/
def jet (p : ι → V) (x v a : V) (i : ι) : ℝ :=
  bend p x v a i - 5 * rate p x v i ^ 2

theorem Arc.weight_derivatives (h : Arc p q γ t) (i : ι) :
    deriv (fun s => weight p q (γ s) i) t =
      -3 * weight p q (γ t) i * rate p (γ t) (deriv γ t) i ∧
    deriv (deriv (fun s => weight p q (γ s) i)) t =
      -3 * weight p q (γ t) i * jet p (γ t) (deriv γ t) (deriv (deriv γ) t) i := by
  have localEq : deriv (fun s => weight p q (γ s) i) =ᶠ[𝓝 t]
      fun s => -3 * weight p q (γ s) i * rate p (γ s) (deriv γ s) i :=
    Filter.Eventually.mono h fun _ hs =>
      (hasDerivAt_weight hs.2.1 i (hs.1.1.1 i)).deriv
  obtain ⟨he, hd, ha⟩ := Filter.Eventually.self_of_nhds h
  refine ⟨localEq.self_of_nhds, ?_⟩
  rw [localEq.deriv_eq, (((hasDerivAt_weight (q := q) hd i (he.1.1 i)).const_mul (-3)).fun_mul
    (hasDerivAt_rate hd ha i (he.1.1 i))).deriv, jet]
  ring

theorem Arc.jet_variation (h : Arc p q γ t) :
    Variation p q (γ t) (jet p (γ t) (deriv γ t) (deriv (deriv γ) t)) := by
  constructor
  · unfold jet
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [show (∑ i, mass p q (γ t) i * (5 * rate p (γ t) (deriv γ t) i ^ 2)) =
        5 * ∑ i, mass p q (γ t) i * rate p (γ t) (deriv γ t) i ^ 2 by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring]
    rw [h.moments.mean, h.moments.second, mul_zero, sub_zero]
  · intro z
    exact (h.test (rate p (γ t) z) z 0 (by intro i; rw [rate, add_zero])).2.2

/-- The signed squared norm of the second normalized weight derivative
is determined by the tangent alone. -/
theorem Arc.jet_norm (h : Arc p q γ t) :
    ∑ i, mass p q (γ t) i * jet p (γ t) (deriv γ t) (deriv (deriv γ) t) i ^ 2 =
      40 / 3 * fourth (mass p q (γ t)) (rate p (γ t) (deriv γ t)) := by
  have hg := h.moments.gram 0 0 1 (-5)
  norm_num [jet, sub_eq_add_neg, neg_mul] at hg ⊢
  exact hg


/-- An exact projective inflection test. The tangent-only fourth moment
vanishes precisely when the second physical weight derivative lies in
the span of the weight and its first derivative. -/
theorem Arc.fourth_eq_zero_iff_weight_jet [FiniteDimensional ℝ V] (h : Arc p q γ t)
    (active : ∀ i, q i ≠ 0) (few : Fintype.card {i // q i < 0} ≤ 3)
    (level : Kelvin.potential p q (γ t) ≤ 0) (dim : 3 ≤ Module.finrank ℝ V)
    (span : affineSpan ℝ (Set.range p) = ⊤) (off : OffSphere p (γ t))
    (reg : deriv γ t ≠ 0) :
    fourth (mass p q (γ t)) (rate p (γ t) (deriv γ t)) = 0 ↔
      ∃ A B : ℝ, ∀ i, deriv (deriv (fun s => weight p q (γ s) i)) t =
        A * weight p q (γ t) i + B * deriv (fun s => weight p q (γ s) i) t := by
  constructor
  · intro hz
    have le := h.jet_norm.le
    rw [hz, mul_zero] at le
    obtain ⟨a, b, eq⟩ := h.variation_rigidity active few level dim span off reg
      h.jet_variation le
    refine ⟨-3 * a, b, fun i => ?_⟩
    rw [(h.weight_derivatives i).1, (h.weight_derivatives i).2, eq]
    ring
  · rintro ⟨A, B, eq⟩
    have aff (i : ι) : jet p (γ t) (deriv γ t) (deriv (deriv γ) t) i =
        -A / 3 + B * rate p (γ t) (deriv γ t) i := by
      have e := eq i
      rw [(h.weight_derivatives i).1, (h.weight_derivatives i).2] at e
      have hw : weight p q (γ t) i ≠ 0 :=
        div_ne_zero (active i) (pow_ne_zero 3
          (dist_ne_zero.mpr ((Filter.Eventually.self_of_nhds h).1.1.1 i)))
      apply mul_left_cancel₀ hw
      linear_combination -1 / 3 * e
    have hz := h.jet_variation.null_of_affine (deriv γ t) aff
    rw [h.jet_norm] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

end
end Max.Hypotheses.Electrostatics.CurveJet
