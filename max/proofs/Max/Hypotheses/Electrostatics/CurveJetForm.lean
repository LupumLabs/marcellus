import Max.Hypotheses.Electrostatics.CurveJetSign
import Max.Hypotheses.Electrostatics.SpanningSites

/-! # Spatial derivatives and the sign of the Coulomb moment form

Assume nonzero charges with at most three negative entries, full affine
span and finite dimension at least three. At an exceptional point of
nonpositive potential, if no sphere contains the sites and the point,
the field Jacobian takes both signs as a quadratic form.
-/

namespace Max.Hypotheses.Electrostatics.CurveJet

open AffineSubspace
open scoped Pointwise

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {x : V}

/-- No sphere contains both the sites and the field point. -/
def OffSphere (p : ι → V) (x : V) : Prop :=
  ¬ ∃ c : V, ∀ i, dist c (p i) = dist c x

/-- A constant logarithmic rate in a nonzero direction forces a sphere
through the observation point and all the sites, or a failure of span. -/
theorem OffSphere.independent (off : OffSphere p x)
    (span : affineSpan ℝ (Set.range p) = ⊤) (away : ∀ i, x ≠ p i)
    {A : ℝ} {v : V} (eq : ∀ i, A + rate p x v i = 0) : A = 0 ∧ v = 0 := by
  have e (i : ι) : A * dist x (p i) ^ 2 + inner ℝ (x - p i) v = 0 := by
    have h := eq i
    rw [rate] at h
    have hn := dist_ne_zero.mpr (away i)
    field_simp at h
    simpa using h
  by_cases ha : A = 0
  · refine ⟨ha, ?_⟩
    have hz (i : ι) : inner ℝ (x - p i) v = 0 := by simpa [ha] using e i
    have h : vectorSpan ℝ (Set.range p) ≤ (ℝ ∙ v)ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      change inner ℝ (p i - p j) v = 0
      rw [← sub_sub_sub_cancel_left (p j) (p i) x, inner_sub_left, hz, hz, sub_self]
    rw [← direction_affineSpan, span, direction_top] at h
    exact inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_left.mp
      (h (Submodule.mem_top : v ∈ (⊤ : Submodule ℝ V))))
  exfalso
  apply off
  refine ⟨(2 * A)⁻¹ • v + x, fun i => ?_⟩
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_right, add_sub_assoc, norm_add_sq_real,
    real_inner_smul_left, real_inner_comm, ← dist_eq_norm]
  field_simp
  linear_combination e i

variable [Fintype ι]

/-- Signed second moment of the logarithmic rates. -/
def form (p : ι → V) (q : ι → ℝ) (x v : V) : ℝ :=
  ∑ i, mass p q x i * rate p x v i ^ 2

theorem form_eq_jacobian (he : Exceptional p q x) (v : V) :
    inner ℝ (jacobian p q x v) v = -3 * form p q x v := by
  rw [jacobian_apply, sum_inner, form, Finset.mul_sum]
  have e : ∑ i, weight p q x i * inner ℝ v v = 0 := by rw [← Finset.sum_mul, he.2, zero_mul]
  conv_rhs => rw [← zero_add (∑ _, _), ← e]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, mass, rate, weight]
  have hn := dist_ne_zero.mpr (he.1.1 i)
  field_simp
  ring

theorem form_trace {κ : Type*} [Fintype κ] (he : Exceptional p q x)
    (e : OrthonormalBasis κ ℝ V) : ∑ j, form p q x (e j) = 0 := by
  unfold form
  rw [Finset.sum_comm, ← he.2]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mass, rate, div_pow, ← Finset.mul_sum, ← Finset.sum_div,
    e.sum_sq_inner_left, ← dist_eq_norm, weight]
  have hn := dist_ne_zero.mpr (he.1.1 i)
  field_simp


theorem mean_rate_of_equilibrium (he : Equilibrium p q x) (v : V) :
    ∑ i, mass p q x i * rate p x v i = 0 := by
  have e := congrArg (fun z => inner ℝ z v) he.2
  simp only [field, sum_inner, real_inner_smul_left, inner_zero_left] at e
  refine (Finset.sum_congr rfl ?_).trans e
  intro i _
  rw [mass, rate, weight]
  have hn := dist_ne_zero.mpr (he.1 i)
  field_simp

theorem mean_rate (he : Exceptional p q x) (v : V) :
    ∑ i, mass p q x i * rate p x v i = 0 :=
  mean_rate_of_equilibrium he.1 v

/-- If a signed covariance of the inverted sites were nonpositive, a
linear test vanishing on the negative sites would vanish everywhere. -/
theorem exists_form_pos (he : Exceptional p q x) (active : ∀ i, q i ≠ 0)
    (few : Fintype.card {i // q i < 0} ≤ 3) (level : Kelvin.potential p q x ≤ 0)
    (dim : 3 ≤ Module.finrank ℝ V) (span : affineSpan ℝ (Set.range p) = ⊤)
    (off : OffSphere p x) : ∃ v, 0 < form p q x v := by
  obtain ⟨e, he'⟩ := exists_linearIndependent_of_le_finrank dim
  obtain ⟨A, B, C, D, nz, hn⟩ := relation_on_negative ((negative_count he).le.trans few)
    (rate p x (e 0)) (rate p x (e 1)) (rate p x (e 2))
  let v := B • e 0 + C • e 1 + D • e 2
  have neg (i : ι) (hi : mass p q x i < 0) : A + rate p x v i = 0 := by
    simp only [v, rate, inner_add_right, real_inner_smul_right, add_div, mul_div_assoc,
      ← add_assoc]
    exact hn i hi
  refine ⟨v, lt_of_not_ge fun hv => ?_⟩
  have hq : ∑ i, mass p q x i * (A + rate p x v i) ^ 2 ≤ 0 := by
    calc
      _ = A ^ 2 * (∑ i, mass p q x i) + 2*A * (∑ i, mass p q x i * rate p x v i) +
            form p q x v := by
        simp only [form, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 0 := by
        rw [mean_rate he, mul_zero, add_zero]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg A) level) hv
  have hz := zero_of_signed_square (mass_ne_zero he active) _ neg hq
  obtain ⟨ha, hzero⟩ := off.independent span he.1.1 hz
  have vanish := Fintype.linearIndependent_iff.mp he' ![B, C, D] (by
    rw [Fin.sum_univ_three]
    exact hzero)
  have hb : B = 0 := vanish 0
  have hc : C = 0 := vanish 1
  have hd : D = 0 := vanish 2
  simp [ha, hb, hc, hd] at nz


private theorem exists_form_neg_of_pos [FiniteDimensional ℝ V] (he : Exceptional p q x)
    {v : V} (pos : 0 < form p q x v) : ∃ w, form p q x w < 0 := by
  by_contra! h
  let e := stdOrthonormalBasis ℝ V
  have zero := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (fun j _ => h (e j))).mp (form_trace he e)
  have combine (w z : V) (hw : form p q x w = 0) (hz : form p q x z = 0) :
      form p q x (w + z) = 0 := by
    have id : form p q x (w + z) + form p q x (w - z) =
        2 * form p q x w + 2 * form p q x z := by
      simp only [form, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [rate, rate, rate, rate, inner_add_right, inner_sub_right]
      ring
    linarith [h (w + z), h (w - z)]
  have all (s : Finset (Fin (Module.finrank ℝ V))) :
      form p q x (∑ j ∈ s, (e.repr v) j • e j) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp [form, rate]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      apply combine _ _ _ ih
      calc
        _ = (e.repr v) a ^ 2 * form p q x (e a) := by
          rw [form, form, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [rate, rate, real_inner_smul_right]
          ring
        _ = 0 := by rw [zero a (Finset.mem_univ a), mul_zero]
  exact pos.ne' (by simpa only [e.sum_repr] using all Finset.univ)

/-- In particular, the spatial derivative cannot vanish. This obstruction
does not assume that the exceptional point belongs to a curve. -/
theorem jacobian_indefinite [FiniteDimensional ℝ V] (he : Exceptional p q x)
    (active : ∀ i, q i ≠ 0) (few : Fintype.card {i // q i < 0} ≤ 3)
    (level : Kelvin.potential p q x ≤ 0) (dim : 3 ≤ Module.finrank ℝ V)
    (span : affineSpan ℝ (Set.range p) = ⊤) (off : OffSphere p x) :
    ∃ v w : V, inner ℝ (jacobian p q x v) v < 0 ∧ 0 < inner ℝ (jacobian p q x w) w := by
  obtain ⟨v, hv⟩ := exists_form_pos he active few level dim span off
  obtain ⟨w, hw⟩ := exists_form_neg_of_pos he hv
  refine ⟨v, w, ?_, ?_⟩ <;> rw [form_eq_jacobian he] <;> linarith

end
end Max.Hypotheses.Electrostatics.CurveJet
