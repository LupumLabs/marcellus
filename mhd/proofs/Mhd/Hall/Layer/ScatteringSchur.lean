import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Exact Schur elimination for the resonant carrier

The space `P` carries the selected waves and `Q` carries the entire complement.
The two off-diagonal blocks are adjoints. A lower norm bound suffices for
the complementary inverse, even when the complementary form is indefinite.
-/

noncomputable section

namespace Mhd.HallLayer.ScatteringSchur

open scoped InnerProduct InnerProductSpace

variable {P Q : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  (A : P →L[ℂ] P) (B : P →L[ℂ] Q) (C : Q ≃L[ℂ] Q)

def full : P × Q →L[ℂ] P × Q :=
  let p := ContinuousLinearMap.fst ℂ P Q
  let q := ContinuousLinearMap.snd ℂ P Q
  (A.comp p + (B†).comp q).prod (B.comp p + C.toContinuousLinearMap.comp q)

def feedback : P →L[ℂ] P := B† ∘L C.symm.toContinuousLinearMap ∘L B

def schur : P →L[ℂ] P := A - feedback B C

def leakage : P →L[ℂ] Q := -(C.symm.toContinuousLinearMap ∘L B)

def lift : P →L[ℂ] P × Q := (ContinuousLinearMap.id ℂ P).prod (leakage B C)

theorem full_lift (w : P) : full A B C (lift B C w) = (schur A B C w, 0) := by
  change (A w + (B†) (-C.symm (B w)), B w + C (-C.symm (B w))) =
    (A w - (B†) (C.symm (B w)), 0)
  rw [map_neg, map_neg, C.apply_symm_apply, add_neg_cancel, sub_eq_add_neg]

theorem kernel_iff (w : P) (q : Q) :
    full A B C (w, q) = 0 ↔ schur A B C w = 0 ∧ q = leakage B C w := by
  constructor
  · intro hx
    have hq : B w + C q = 0 := congrArg Prod.snd hx
    have he : q = leakage B C w := by
      apply C.injective
      change C q = C (-C.symm (B w))
      rw [map_neg, C.apply_symm_apply]
      exact eq_neg_of_add_eq_zero_left (by rw [add_comm, hq])
    refine ⟨?_, he⟩
    rw [he] at hx
    change full A B C (lift B C w) = 0 at hx
    rw [full_lift] at hx
    exact congrArg Prod.fst hx
  · rintro ⟨hw, rfl⟩
    change full A B C (lift B C w) = 0
    rw [full_lift, hw]
    rfl

/-- Linear equivalence preserves the entire kernel, including its multiplicity. -/
def kernelEquiv : (schur A B C).ker ≃ₗ[ℂ] (full A B C).ker where
  toFun w := ⟨lift B C w, (kernel_iff A B C w _).mpr ⟨w.property, rfl⟩⟩
  invFun x := ⟨x.val.1, ((kernel_iff A B C x.val.1 x.val.2).mp x.property).1⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext rfl
    ((kernel_iff A B C x.val.1 x.val.2).mp x.property).2.symm)
  map_add' x y := Subtype.ext (map_add (lift B C) x.val y.val)
  map_smul' z x := Subtype.ext (map_smul (lift B C) z x.val)

variable {J G : ℝ}

/-- A self-adjoint block separated from zero has closed and dense range. -/
theorem invertible_of_gap (D : Q →L[ℂ] Q) (hD : D.toLinearMap.IsSymmetric)
    (hG : 0 < G) (gap : ∀ q, G * ‖q‖ ≤ ‖D q‖) :
    ∃ C : Q ≃L[ℂ] Q, C.toContinuousLinearMap = D := by
  have anti : AntilipschitzWith G⁻¹.toNNReal D := by
    apply D.antilipschitz_of_bound
    intro q
    rw [Real.coe_toNNReal _ (by positivity), le_inv_mul_iff₀ hG]
    exact gap q
  have ker : D.ker = ⊥ := LinearMap.ker_eq_bot.mpr anti.injective
  have closed : IsClosed (D.range : Set Q) := anti.isClosed_range D.uniformContinuous
  haveI := closed.completeSpace_coe
  have top : D.range = ⊤ := by
    rw [← D.range.orthogonal_orthogonal, hD.orthogonal_range, ker, Submodule.bot_orthogonal_eq_top]
  exact ⟨ContinuousLinearEquiv.ofBijective D ker top, rfl⟩

omit [CompleteSpace Q] in
theorem inverse_bound (hG : 0 < G) (gap : ∀ q, G * ‖q‖ ≤ ‖C q‖) :
    ‖C.symm.toContinuousLinearMap‖ ≤ G⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro q
  rw [le_inv_mul_iff₀ hG]
  simpa using gap (C.symm q)

omit [CompleteSpace P] [CompleteSpace Q] in
theorem leakage_bound (hG : 0 < G) (gap : ∀ q, G * ‖q‖ ≤ ‖C q‖)
    (coupling : ‖B‖ ≤ J) (w : P) :
    ‖leakage B C w‖ ≤ J * ‖w‖ / G := by
  change ‖-C.symm (B w)‖ ≤ _
  rw [norm_neg, div_eq_inv_mul]
  exact (C.symm.toContinuousLinearMap.le_of_opNorm_le (inverse_bound C hG gap) _).trans
    (mul_le_mul_of_nonneg_left (B.le_of_opNorm_le coupling w) (by positivity))

theorem feedback_bound (hG : 0 < G) (gap : ∀ q, G * ‖q‖ ≤ ‖C q‖)
    (coupling : ‖B‖ ≤ J) : ‖feedback B C‖ ≤ J ^ 2 / G := by
  have hJ := (norm_nonneg _).trans coupling
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have ha : ‖B†‖ ≤ J := by rw [ContinuousLinearMap.adjoint.norm_map]; exact coupling
  have hq := leakage_bound B C hG gap coupling w
  change ‖-C.symm (B w)‖ ≤ _ at hq
  rw [norm_neg] at hq
  refine ((B†).le_of_opNorm_le ha (C.symm (B w))).trans ?_
  exact (mul_le_mul_of_nonneg_left hq hJ).trans_eq (by ring)

omit [CompleteSpace Q] in
/-- The shifted complementary block may have spectrum on both sides of zero. -/
theorem window_gap (D V : Q →L[ℂ] Q) {Δ H U ε u : ℝ}
    (gap : ∀ q, Δ * ‖q‖ ≤ ‖D q‖) (hV : ‖V‖ ≤ 2)
    (hε : |ε| ≤ H) (hu : |u| ≤ U) (q : Q) :
    (Δ - H - 2 * U) * ‖q‖ ≤ ‖D q - ε • q + u • V q‖ := by
  have e : ‖ε • q‖ ≤ H * ‖q‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hε (norm_nonneg _)
  have v : ‖u • V q‖ ≤ U * (2 * ‖q‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hu (V.le_of_opNorm_le hV q) (norm_nonneg _) ((abs_nonneg _).trans hu)
  have h := norm_sub_norm_le (D q - ε • q) (-(u • V q))
  rw [norm_neg, sub_neg_eq_add] at h
  linarith only [gap q, norm_sub_norm_le (D q) (ε • q), h, e, v]

omit [CompleteSpace P] [CompleteSpace Q] in
/-- A contractive projection retains the sparse carrier gain. -/
theorem localized_coupling {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {m N : ℕ} (V : P →L[ℂ] H) (proj : H →L[ℂ] Q)
    (hp : ∀ x, ‖proj x‖ ≤ ‖x‖)
    (sparse : ∀ w, ‖V w‖ ^ 2 ≤ 32 * m / N * ‖w‖ ^ 2)
    {u U : ℝ} (hu : |u| ≤ U) : ‖u • (proj ∘L V)‖ ≤ U * √(32 * m / N) := by
  have hU := (abs_nonneg _).trans hu
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have h : ‖V w‖ ≤ √(32 * m / N) * ‖w‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact sparse w
  rw [smul_apply, ContinuousLinearMap.comp_apply, norm_smul,
    Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul hu ((hp _).trans h) (norm_nonneg _) hU

/-- With all blocks equal to the identity, both bounds are attained at
`J = G = 1`. Dropping the complementary wave removes a genuine null vector. -/
theorem sharp :
    let I := ContinuousLinearMap.id ℂ ℂ
    let C := ContinuousLinearEquiv.refl ℂ ℂ
    ‖I‖ = 1 ∧ ‖feedback I C‖ = 1 ∧ ‖leakage I C 1‖ = 1 ∧
      full I I C (1, -1) = 0 ∧ I (1 : ℂ) ≠ 0 := by
  dsimp only
  have e : feedback (ContinuousLinearMap.id ℂ ℂ) (ContinuousLinearEquiv.refl ℂ ℂ) =
      ContinuousLinearMap.id ℂ ℂ := by
    rw [feedback, ContinuousLinearMap.adjoint_id]
    rfl
  rw [e, ContinuousLinearMap.norm_id]
  simp [leakage, full, Prod.ext_iff]

/-- Pair the two components using their Hilbert inner products. -/
def test (x : P × Q) : P × Q →L[ℝ] ℝ :=
  Complex.reCLM.comp (((innerSL ℂ x.1).comp (ContinuousLinearMap.fst ℂ P Q) +
    (innerSL ℂ x.2).comp (ContinuousLinearMap.snd ℂ P Q)).restrictScalars ℝ)

private theorem cancel (hC : C.toContinuousLinearMap.toLinearMap.IsSymmetric)
    (w : P) (r : Q) : test (lift B C w) (full A B C (0, r)) = 0 := by
  have hc : ⟪-C.symm (B w), C r⟫_ℂ = ⟪C (-C.symm (B w)), r⟫_ℂ :=
    (hC _ _).symm
  change (⟪w, A 0 + (B†) r⟫_ℂ + ⟪-C.symm (B w), B 0 + C r⟫_ℂ).re = 0
  rw [map_zero, map_zero, zero_add, zero_add, hc, map_neg, C.apply_symm_apply,
    B.adjoint_inner_right, inner_neg_left, add_neg_cancel, Complex.zero_re]

section Family

variable (a : ℝ → P →L[ℂ] P) (b : ℝ → P →L[ℂ] Q) (c : ℝ → Q ≃L[ℂ] Q)

private theorem leakage_differentiable {s : ℝ} (w : P)
    (hF : DifferentiableAt ℝ (fun t ↦ (full (a t) (b t) (c t)).restrictScalars ℝ) s) :
    DifferentiableAt ℝ (fun t ↦ leakage (b t) (c t) w) s := by
  let u (t : ℝ) := ((c t).restrictScalars ℝ).toUnit
  have hd : DifferentiableAt ℝ (fun t ↦ (u t : Q →L[ℝ] Q)) s := by
    have h := (differentiableAt_const (ContinuousLinearMap.snd ℝ P Q)).clm_comp
      (hF.clm_comp (differentiableAt_const (ContinuousLinearMap.inr ℝ P Q)))
    convert! h using 1
    ext t q
    change c t q = b t 0 + c t q
    rw [map_zero, zero_add]
  have hb : DifferentiableAt ℝ (fun t ↦ b t w) s := by
    convert! (hF.clm_apply (differentiableAt_const (w, (0 : Q)))).snd using 1
    funext t
    change b t w = b t w + c t 0
    rw [map_zero, add_zero]
  have hr := hd.inverse (u s).isUnit
  simp only [Ring.inverse_unit] at hr
  exact (hr.clm_apply hb).neg

/-- The derivative of the complementary lift drops out when tested against
the lifted vector at the base point. -/
theorem schur_deriv {s : ℝ} {F' : P × Q →L[ℝ] P × Q} (w : P)
    (hc : (c s).toContinuousLinearMap.toLinearMap.IsSymmetric)
    (hF : HasDerivAt (fun t ↦ (full (a t) (b t) (c t)).restrictScalars ℝ) F' s) :
    HasDerivAt (fun t ↦ (⟪w, schur (a t) (b t) (c t) w⟫_ℂ).re)
      (test (lift (b s) (c s) w) (F' (lift (b s) (c s) w))) s := by
  let z := lift (b s) (c s) w
  have hq := leakage_differentiable a b c (s := s) w hF.hasFDerivAt.differentiableAt
  have hd := hF.clm_apply ((hasDerivAt_const s w).prodMk hq.hasDerivAt)
  have ht := (test z).hasFDerivAt.comp_hasDerivAt s hd
  rw [map_add, ContinuousLinearMap.coe_restrictScalars', cancel _ _ _ hc, add_zero] at ht
  apply ht.congr_of_eventuallyEq
  refine Filter.Eventually.of_forall fun t ↦ ?_
  change _ = test z (full (a t) (b t) (c t) (lift (b t) (c t) w))
  rw [full_lift]
  change _ = (⟪w, schur (a t) (b t) (c t) w⟫_ℂ + ⟪z.2, (0 : Q)⟫_ℂ).re
  rw [inner_zero_right, add_zero]

/-- Negative full derivative forces strict decrease on every fixed nonzero
carrier vector throughout a convex spectral window. -/
theorem schur_strictAntiOn {I : Set ℝ} (hI : Convex ℝ I)
    (hc : ∀ s ∈ I, (c s).toContinuousLinearMap.toLinearMap.IsSymmetric)
    (F' : ℝ → P × Q →L[ℝ] P × Q)
    (hF : ∀ s ∈ I, HasDerivAt (fun t ↦ (full (a t) (b t) (c t)).restrictScalars ℝ) (F' s) s)
    (neg : ∀ s ∈ I, ∀ x ≠ 0, test x (F' s x) < 0) {w : P} (hw : w ≠ 0) :
    StrictAntiOn (fun t ↦ (⟪w, schur (a t) (b t) (c t) w⟫_ℂ).re) I := by
  have hd (s : ℝ) (hs : s ∈ I) := schur_deriv a b c w (hc s hs) (hF s hs)
  apply strictAntiOn_of_deriv_neg hI (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
  intro s hs
  have h := interior_subset hs
  rw [(hd s h).deriv]
  exact neg s h _ (fun he ↦ hw (congrArg Prod.fst he))

end Family

end Mhd.HallLayer.ScatteringSchur
