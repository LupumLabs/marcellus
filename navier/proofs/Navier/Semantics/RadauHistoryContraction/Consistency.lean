import Navier.Semantics.RadauHistoryContraction.Coupled

/-! Local consistency at the two Radau nodes. The Taylor jets are taken at the
accepted initial time of each substep. A common nonnegative envelope `K` can
cover the entire macro window, including the second fine start. -/

namespace Navier.Semantics.RadauHistoryContraction

set_option autoImplicit false

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def statePolynomial (x f g k : E) (u : ℝ) : E :=
  x + u • f + (u^2/2) • g + (u^3/6) • k

def fieldPolynomial (f g k : E) (u : ℝ) : E :=
  f + u • g + (u^2/2) • k

/-- Sampled bounds from the cubic Taylor formula for the exact state and the
quadratic Taylor formula for its derivative. The local offsets are `s/3` and `s`. -/
structure LocalTaylor (s K : ℝ) (x f g k z₁ z₂ f₁ f₂ : E) : Prop where
  third : ‖k‖ ≤ 27*K
  stateFirst : ‖z₁ - statePolynomial x f g k (s/3)‖ ≤ (81*(s/3)^4/24)*K
  stateEnd : ‖z₂ - statePolynomial x f g k s‖ ≤ (81*s^4/24)*K
  fieldFirst : ‖f₁ - fieldPolynomial f g k (s/3)‖ ≤ (81*(s/3)^3/6)*K
  fieldEnd : ‖f₂ - fieldPolynomial f g k s‖ ≤ (81*s^3/6)*K

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

theorem LocalTaylor.fst {s K : ℝ} {x f g k z₁ z₂ f₁ f₂ : E × E'}
    (a : LocalTaylor s K x f g k z₁ z₂ f₁ f₂) :
    LocalTaylor s K x.1 f.1 g.1 k.1 z₁.1 z₂.1 f₁.1 f₂.1 :=
  ⟨(le_max_left _ _).trans a.third, (le_max_left _ _).trans a.stateFirst,
    (le_max_left _ _).trans a.stateEnd, (le_max_left _ _).trans a.fieldFirst,
    (le_max_left _ _).trans a.fieldEnd⟩

theorem LocalTaylor.snd {s K : ℝ} {x f g k z₁ z₂ f₁ f₂ : E × E'}
    (a : LocalTaylor s K x f g k z₁ z₂ f₁ f₂) :
    LocalTaylor s K x.2 f.2 g.2 k.2 z₁.2 z₂.2 f₁.2 f₂.2 :=
  ⟨(le_max_right _ _).trans a.third, (le_max_right _ _).trans a.stateFirst,
    (le_max_right _ _).trans a.stateEnd, (le_max_right _ _).trans a.fieldFirst,
    (le_max_right _ _).trans a.fieldEnd⟩

open ContinuousLinearMap (fst snd)

def localTableau (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : E × E →L[ℝ] E × E :=
  ((5/12 : ℝ) • fst ℝ E E + (-1/12 : ℝ) • snd ℝ E E).prod
    ((3/4 : ℝ) • fst ℝ E E + (1/4 : ℝ) • snd ℝ E E)

def stageOperator (s : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E × E →L[ℝ] E × E :=
  ContinuousLinearMap.id ℝ _ + (2*s) • localTableau E

/-- The explicit inverse of the damped stage system for the two independent
right-hand sides. -/
def stageInverse (s : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E × E →L[ℝ] E × E :=
  (((3+3*s/2)/denominator s) • fst ℝ E E + (s/(2*denominator s)) • snd ℝ E E).prod
    ((-9*s/(2*denominator s)) • fst ℝ E E + ((3+5*s/2)/denominator s) • snd ℝ E E)

private theorem operator_apply (s : ℝ) (v : E × E) :
    stageOperator s E v =
      (v.1 + (2*s) • ((5/12 : ℝ) • v.1 + (-1/12 : ℝ) • v.2),
       v.2 + (2*s) • ((3/4 : ℝ) • v.1 + (1/4 : ℝ) • v.2)) := rfl

private theorem inverse_apply (s : ℝ) (v : E × E) :
    stageInverse s E v =
      (((3+3*s/2)/denominator s) • v.1 + (s/(2*denominator s)) • v.2,
       (-9*s/(2*denominator s)) • v.1 + ((3+5*s/2)/denominator s) • v.2) := rfl

theorem stageInverse_right {s : ℝ} (hs : 0 ≤ s) (v : E × E) :
    stageOperator s E (stageInverse s E v) = v := by
  have hd := (denominator_pos hs).ne'
  simp only [operator_apply, inverse_apply]
  apply Prod.ext <;> dsimp only <;>
    match_scalars <;> field_simp [hd] <;> unfold denominator <;> ring

theorem stageInverse_left {s : ℝ} (hs : 0 ≤ s) (v : E × E) :
    stageInverse s E (stageOperator s E v) = v := by
  have hd := (denominator_pos hs).ne'
  simp only [operator_apply, inverse_apply]
  apply Prod.ext <;> dsimp only <;>
    match_scalars <;> field_simp [hd] <;> unfold denominator <;> ring

private theorem scaled_norm (c : ℝ) (v : E) : ‖c • v‖ = |c| * ‖v‖ := by
  rw [norm_smul, Real.norm_eq_abs]

private theorem row_norm (a b : ℝ) (u v : E) : ‖a • u + b • v‖ ≤ |a| * ‖u‖ + |b| * ‖v‖ :=
  (norm_add_le _ _).trans_eq (by rw [scaled_norm, scaled_norm])

theorem tableau_bound (v : E × E) : ‖localTableau E v‖ ≤ ‖v‖ := by
  have row (a b : ℝ) (hab : |a|+|b| ≤ 1) : ‖a • v.1 + b • v.2‖ ≤ ‖v‖ := by
    calc
      _ ≤ |a| * ‖v.1‖ + |b| * ‖v.2‖ := row_norm _ _ _ _
      _ ≤ |a| * ‖v‖ + |b| * ‖v‖ := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
      _ ≤ _ := by rw [← add_mul]; simpa only [one_mul] using mul_le_mul_of_nonneg_right hab (norm_nonneg v)
  exact max_le (row _ _ (by norm_num)) (row _ _ (by norm_num))

theorem stageOperator_lower {s : ℝ} (hs : 0 ≤ s) (small : s ≤ 1/1024) (v : E × E) :
    ‖v‖ ≤ (512/511)*‖stageOperator s E v‖ := by
  have he : v = stageOperator s E v - (2*s) • localTableau E v := by
    change v = v + (2*s) • localTableau E v - (2*s) • localTableau E v
    abel
  have hsum : ‖v‖ ≤ ‖stageOperator s E v‖ + 2*s*‖v‖ := calc
    _ = ‖stageOperator s E v - (2*s) • localTableau E v‖ := congrArg norm he
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_right (by
      rw [scaled_norm, abs_of_nonneg (show 0 ≤ 2*s by positivity)]
      exact mul_le_mul_of_nonneg_left (tableau_bound v) (by positivity)) _)
  linarith only [hsum, mul_le_mul_of_nonneg_right small (norm_nonneg v)]

theorem stageInverse_norm {s : ℝ} (hs : 0 ≤ s) (small : s ≤ 1/1024) :
    ‖stageInverse s E‖ ≤ 512/511 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun v => by
    simpa only [stageInverse_right hs] using stageOperator_lower hs small (stageInverse s E v))

def stageValues (s : ℝ) (x v₁ v₂ : E) : E × E :=
  (firstStage s x v₁ v₂, localEndpoint s x v₁ v₂)

theorem stageOperator_values {s : ℝ} (hs : 0 ≤ s) (x v₁ v₂ : E) :
    stageOperator s E (stageValues s x v₁ v₂) = (x,x) + s • localTableau E (v₁,v₂) := by
  have solved := (forcedStages_iff hs x v₁ v₂ _ _).2 ⟨rfl,rfl⟩
  apply Prod.ext
  · change firstStage s x v₁ v₂ + (2*s) • ((5/12 : ℝ) • firstStage s x v₁ v₂ +
      (-1/12 : ℝ) • localEndpoint s x v₁ v₂) = x + s • ((5/12 : ℝ) • v₁ + (-1/12 : ℝ) • v₂)
    linear_combination (norm := module) solved.1
  · change localEndpoint s x v₁ v₂ + (2*s) • ((3/4 : ℝ) • firstStage s x v₁ v₂ +
      (1/4 : ℝ) • localEndpoint s x v₁ v₂) = x + s • ((3/4 : ℝ) • v₁ + (1/4 : ℝ) • v₂)
    linear_combination (norm := module) solved.2

/-- Sensitivity of both actual stages to arbitrary changes of initial state and
two (possibly distinct) forcing inputs. The product norm is the stage maximum. -/
theorem local_sensitivity {s : ℝ} (hs : 0 ≤ s) (small : s ≤ 1/1024)
    (x y v₁ v₂ w₁ w₂ : E) :
    ‖stageValues s x v₁ v₂ - stageValues s y w₁ w₂‖ ≤
      (512/511)*(‖x-y‖ + s*‖(v₁,v₂)-(w₁,w₂)‖) := by
  have he : stageOperator s E (stageValues s x v₁ v₂ - stageValues s y w₁ w₂) =
      (x-y,x-y) + s • (localTableau E ((v₁,v₂)-(w₁,w₂))) := by
    rw [map_sub, stageOperator_values hs, stageOperator_values hs, map_sub, smul_sub]
    change (x,x) + _ - ((y,y) + _) = (x,x) - (y,y) + (_ - _)
    abel
  apply (stageOperator_lower hs small _).trans
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (norm_add_le _ _).trans
  rw [scaled_norm, abs_of_nonneg hs, Prod.norm_def, max_self]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (tableau_bound ((v₁,v₂)-(w₁,w₂))) hs) _

/-- Endpoint sensitivity retains the physical damping and the nonnegative
constant-input mass. This is used when the accepted midpoint starts the second solve. -/
theorem endpoint_sensitivity {s : ℝ} (hs : 0 ≤ s) (small : s ≤ 1/64)
    (x y v₁ v₂ w₁ w₂ : E) :
    ‖localEndpoint s x v₁ v₂ - localEndpoint s y w₁ w₂‖ ≤
      rho s*‖x-y‖ + mass s*‖(v₁,v₂)-(w₁,w₂)‖ := by
  obtain ⟨hr, _, _, h₁,h₂,_,_⟩ := local_weights hs small
  have he : localEndpoint s x v₁ v₂ - localEndpoint s y w₁ w₂ =
      rho s • (x-y) + (q₁ s • (v₁-w₁) + q₂ s • (v₂-w₂)) := by unfold localEndpoint; module
  rw [he, mass_eq_sum hs, add_mul]
  apply (norm_add_le _ _).trans
  rw [scaled_norm, abs_of_nonneg hr]
  apply add_le_add_right
  apply (row_norm _ _ _ _).trans
  rw [abs_of_nonneg h₁, abs_of_nonneg h₂]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h₁)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) h₂)

/-- A history perturbation of size `D` supplies forcing errors at most `5D/4`.
The accepted endpoint still moves by at most `D` because `rho = 1-2*mass`. -/
theorem endpoint_history_sensitivity {s D : ℝ} (hs : 0 ≤ s) (small : s ≤ 1/64)
    {x y v₁ v₂ w₁ w₂ : E} (state : ‖x-y‖ ≤ D) (waves : ‖(v₁,v₂)-(w₁,w₂)‖ ≤ (5/4)*D) :
    ‖localEndpoint s x v₁ v₂ - localEndpoint s y w₁ w₂‖ ≤ D := by
  obtain ⟨hr,_,_,h₁,h₂,_,_⟩ := local_weights hs small
  have hm : 0 ≤ mass s := by rw [mass_eq_sum hs]; exact add_nonneg h₁ h₂
  have hc : rho s + (5/4)*mass s ≤ 1 := by rw [rho_eq hs]; linarith
  calc
    _ ≤ rho s*‖x-y‖ + mass s*‖(v₁,v₂)-(w₁,w₂)‖ := endpoint_sensitivity hs small _ _ _ _ _ _
    _ ≤ rho s*D + mass s*((5/4)*D) :=
      add_le_add (mul_le_mul_of_nonneg_left state hr) (mul_le_mul_of_nonneg_left waves hm)
    _ = (rho s + (5/4)*mass s)*D := by ring
    _ ≤ D := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc ((norm_nonneg _).trans state)

/-- Signed residual of one row after inserting exact reference samples. -/
def rowResidual (s a b : ℝ) (x z f₁ f₂ : E) : E :=
  z - (x + s • (a • f₁ + b • f₂))

def stageResidual (s : ℝ) (x : E) (z F : E × E) : E × E :=
  z - ((x,x) + s • localTableau E F)

/-- The first row has a cubic residual. The endpoint row integrates all
quadratic derivative polynomials exactly at its original weights. -/
theorem polynomial_residuals (s : ℝ) (x f g k : E) :
    rowResidual s (5/12) (-1/12) x (statePolynomial x f g k (s/3))
      (fieldPolynomial f g k (s/3)) (fieldPolynomial f g k s) = (2*s^3/81) • k ∧
    rowResidual s (3/4) (1/4) x (statePolynomial x f g k s)
      (fieldPolynomial f g k (s/3)) (fieldPolynomial f g k s) = 0 := by
  constructor <;> unfold rowResidual statePolynomial fieldPolynomial <;> module

private theorem row_remainder {s : ℝ} (hs : 0 ≤ s) (a b : ℝ)
    (x z f₁ f₂ zP p₁ p₂ : E) {C D R₁ R₂ : ℝ}
    (hp : ‖rowResidual s a b x zP p₁ p₂‖ ≤ C) (hz : ‖z-zP‖ ≤ D)
    (hf₁ : ‖f₁-p₁‖ ≤ R₁) (hf₂ : ‖f₂-p₂‖ ≤ R₂) :
    ‖rowResidual s a b x z f₁ f₂‖ ≤ C+D+s*(|a| * R₁+|b| * R₂) := by
  have he : rowResidual s a b x z f₁ f₂ =
      rowResidual s a b x zP p₁ p₂ + (z-zP) - s • (a • (f₁-p₁) + b • (f₂-p₂)) := by
    unfold rowResidual
    module
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [scaled_norm, abs_of_nonneg hs]
  exact add_le_add ((norm_add_le _ _).trans (add_le_add hp hz))
    (mul_le_mul_of_nonneg_left ((row_norm _ _ _ _).trans
      (add_le_add (mul_le_mul_of_nonneg_left hf₁ (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hf₂ (abs_nonneg _)))) hs)

/-- With state fourth derivative bounded by `81*K`, the endpoint quadrature
residual is at most `57/8*K*s^4`. Both estimates use the actual two node remainders. -/
theorem LocalTaylor.tableau_remainders {s K : ℝ} {x f g k z₁ z₂ f₁ f₂ : E}
    (jet : LocalTaylor s K x f g k z₁ z₂ f₁ f₂) (hs : 0 ≤ s) :
    ‖(stageResidual s x (z₁,z₂) (f₁,f₂)).1‖ ≤ (2/3)*K*s^3 + (11/8)*K*s^4 ∧
    ‖(stageResidual s x (z₁,z₂) (f₁,f₂)).2‖ ≤ (57/8)*K*s^4 := by
  obtain ⟨hc,he⟩ := polynomial_residuals s x f g k
  have hcoef : 0 ≤ 2*s^3/81 := by positivity
  have hp : ‖rowResidual s (5/12) (-1/12) x (statePolynomial x f g k (s/3))
      (fieldPolynomial f g k (s/3)) (fieldPolynomial f g k s)‖ ≤ (2*s^3/81)*(27*K) := by
    rw [hc, scaled_norm, abs_of_nonneg hcoef]
    exact mul_le_mul_of_nonneg_left jet.third hcoef
  have hz : ‖rowResidual s (3/4) (1/4) x (statePolynomial x f g k s)
      (fieldPolynomial f g k (s/3)) (fieldPolynomial f g k s)‖ ≤ 0 := by rw [he, norm_zero]
  constructor
  · apply (row_remainder hs _ _ _ _ _ _ _ _ _ hp jet.stateFirst jet.fieldFirst jet.fieldEnd).trans_eq
    norm_num
    ring
  · apply (row_remainder hs _ _ _ _ _ _ _ _ _ hz jet.stateEnd jet.fieldFirst jet.fieldEnd).trans_eq
    norm_num
    ring

theorem LocalTaylor.residual_bounds {s K : ℝ} {x f g k z₁ z₂ f₁ f₂ : E}
    (jet : LocalTaylor s K x f g k z₁ z₂ f₁ f₂) (hs : 0 ≤ s) (small : s ≤ 1)
    (hK : 0 ≤ K) :
    ‖stageResidual s x (z₁,z₂) (f₁,f₂)‖ ≤ 9*K*s^3 ∧
    ‖(stageResidual s x (z₁,z₂) (f₁,f₂)).2‖ ≤ 8*K*s^4 := by
  obtain ⟨h₁,h₂⟩ := jet.tableau_remainders hs
  have hscale := mul_le_mul_of_nonneg_right small (show 0 ≤ K*s^3 by positivity)
  have h3 : 0 ≤ K*s^3 := by positivity
  have h4 : 0 ≤ K*s^4 := by positivity
  exact ⟨max_le (h₁.trans (by nlinarith only [hscale,h3]))
    (h₂.trans (by nlinarith only [hscale,h3])), h₂.trans (by nlinarith only [h4])⟩

/-- Stage perturbations from arbitrary reference samples and derivatives.
The forcing error compares the perturbed vector field at the exact states. -/
theorem stage_error_of_residual {s : ℝ} (hs : 0 ≤ s) (small : s ≤ 1/1024)
    (x v₁ v₂ : E) (z F : E × E) :
    ‖stageValues s x v₁ v₂ - z‖ ≤ (512/511)*
      (s*‖(-2 : ℝ) • z + (v₁,v₂) - F‖ + ‖stageResidual s x z F‖) := by
  have he : stageOperator s E (stageValues s x v₁ v₂ - z) =
      s • localTableau E ((-2 : ℝ) • z + (v₁,v₂) - F) - stageResidual s x z F := by
    rw [map_sub, stageOperator_values hs]
    change (x,x) + _ - (z + (2*s) • localTableau E z) = _
    simp only [stageResidual, map_sub, map_add, map_smul]
    module
  apply (stageOperator_lower hs small _).trans
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (norm_sub_le _ _).trans
  rw [scaled_norm, abs_of_nonneg hs]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (tableau_bound _) hs) _

/-- Endpoint perturbations use the quadrature residual of the stiffly accurate
last row, even when the first-stage residual is one order larger. -/
theorem endpoint_error_of_residual {s : ℝ} (hs : 0 ≤ s) (x v₁ v₂ : E) (z F : E × E) :
    ‖localEndpoint s x v₁ v₂ - z.2‖ ≤
      s*(2*‖stageValues s x v₁ v₂ - z‖ + ‖(-2 : ℝ) • z + (v₁,v₂) - F‖) +
      ‖(stageResidual s x z F).2‖ := by
  let Z := stageValues s x v₁ v₂
  let W := (-2 : ℝ) • z + (v₁,v₂) - F
  have hZ : Z + (2*s) • localTableau E Z = (x,x) + s • localTableau E (v₁,v₂) :=
    stageOperator_values hs _ _ _
  have he : Z-z = s • localTableau E ((-2 : ℝ) • (Z-z) + W) - stageResidual s x z F := by
    simp only [W, stageResidual, map_add, map_sub, map_smul]
    linear_combination (norm := module) hZ
  have component := congrArg Prod.snd he
  change Z.2 - z.2 = s • (localTableau E ((-2 : ℝ) • (Z-z) + W)).2 - (stageResidual s x z F).2 at component
  change ‖Z.2-z.2‖ ≤ s*(2*‖Z-z‖ + ‖W‖) + _
  rw [component]
  apply (norm_sub_le _ _).trans
  rw [scaled_norm, abs_of_nonneg hs]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ hs
  apply (le_max_right _ _).trans (le_trans (tableau_bound _) _)
  apply (norm_add_le _ _).trans_eq
  rw [scaled_norm]
  norm_num

/-- Local estimates for any common input-error envelope `ε`, in both individual
forcing samples of the accepted damped solve. -/
theorem LocalTaylor.solve_bounds {s K : ℝ} {x f g k z₁ z₂ f₁ f₂ : E}
    (jet : LocalTaylor s K x f g k z₁ z₂ f₁ f₂) (hs : 0 ≤ s) (small : s ≤ 1/1024)
    (hK : 0 ≤ K) (v₁ v₂ : E) {ε : ℝ}
    (e₁ : ‖(-2 : ℝ) • z₁ + v₁ - f₁‖ ≤ ε) (e₂ : ‖(-2 : ℝ) • z₂ + v₂ - f₂‖ ≤ ε) :
    ‖stageValues s x v₁ v₂ - (z₁,z₂)‖ ≤ (512/511)*(s*ε + 9*K*s^3) ∧
    ‖localEndpoint s x v₁ v₂ - z₂‖ ≤
      s*(2*‖stageValues s x v₁ v₂ - (z₁,z₂)‖ + ε) + 8*K*s^4 := by
  have hε : ‖(-2 : ℝ) • (z₁,z₂) + (v₁,v₂) - (f₁,f₂)‖ ≤ ε := max_le e₁ e₂
  obtain ⟨r,e⟩ := jet.residual_bounds hs (by linarith) hK
  exact ⟨(stage_error_of_residual hs small _ _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hε hs) r) (by norm_num)),
    (endpoint_error_of_residual hs _ _ _ _ _).trans
      (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right hε _) hs) e)⟩

/-- Coarse local defect with exact-history forcing errors of size `28*K*h^3`. -/
theorem coarse_consistency {h K : ℝ} (hh : 0 ≤ h) (small : h ≤ 1/1024) (hK : 0 ≤ K)
    {x f g k z₁ z₂ f₁ f₂ : E} (jet : LocalTaylor h K x f g k z₁ z₂ f₁ f₂) (v₁ v₂ : E)
    (e₁ : ‖(-2 : ℝ) • z₁ + v₁ - f₁‖ ≤ 28*K*h^3)
    (e₂ : ‖(-2 : ℝ) • z₂ + v₂ - f₂‖ ≤ 28*K*h^3) :
    ‖stageValues h x v₁ v₂ - (z₁,z₂)‖ ≤ 10*K*h^3 ∧
    ‖localEndpoint h x v₁ v₂ - z₂‖ ≤ 56*K*h^4 := by
  obtain ⟨s,e⟩ := jet.solve_bounds hh small hK v₁ v₂ e₁ e₂
  have coefficient : (512/511)*(28*h+9) ≤ 10 := by linarith
  have stage : ‖stageValues h x v₁ v₂ - (z₁,z₂)‖ ≤ 10*K*h^3 := s.trans (by
    calc
      _ = ((512/511)*(28*h+9))*(K*h^3) := by ring
      _ ≤ 10*(K*h^3) := mul_le_mul_of_nonneg_right coefficient (by positivity)
      _ = _ := by ring)
  exact ⟨stage, e.trans ((add_le_add_left (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left stage (by norm_num : (0 : ℝ) ≤ 2)) _) hh) _).trans_eq
    (by ring))⟩

/-- Half-step local defect with the same frozen forcing envelope, whose scale
is the macro step `h`. The reference jet is based at this half-step's own start. -/
theorem half_consistency {h K : ℝ} (hh : 0 ≤ h) (small : h ≤ 1/1024) (hK : 0 ≤ K)
    {x f g k z₁ z₂ f₁ f₂ : E} (jet : LocalTaylor (h/2) K x f g k z₁ z₂ f₁ f₂) (v₁ v₂ : E)
    (e₁ : ‖(-2 : ℝ) • z₁ + v₁ - f₁‖ ≤ 28*K*h^3)
    (e₂ : ‖(-2 : ℝ) • z₂ + v₂ - f₂‖ ≤ 28*K*h^3) :
    ‖stageValues (h/2) x v₁ v₂ - (z₁,z₂)‖ ≤ 2*K*h^3 ∧
    ‖localEndpoint (h/2) x v₁ v₂ - z₂‖ ≤ 17*K*h^4 := by
  have hs : 0 ≤ h/2 := by linarith
  obtain ⟨s,e⟩ := jet.solve_bounds hs (by linarith) hK v₁ v₂ e₁ e₂
  have coefficient : (512/511)*(14*h+9/8) ≤ 2 := by linarith
  have stage : ‖stageValues (h/2) x v₁ v₂ - (z₁,z₂)‖ ≤ 2*K*h^3 := s.trans (by
    calc
      _ = ((512/511)*(14*h+9/8))*(K*h^3) := by ring
      _ ≤ 2*(K*h^3) := mul_le_mul_of_nonneg_right coefficient (by positivity)
      _ = _ := by ring)
  refine ⟨stage, e.trans ((add_le_add_left (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left stage (by norm_num : (0 : ℝ) ≤ 2)) _) hs) _).trans ?_)⟩
  nlinarith only [show 0 ≤ K*h^4 by positivity]

/-- The first endpoint defect enters the second solve at its actual starting
state. The same second pair of frozen inputs is used for both midpoint states. -/
theorem two_half_endpoint_error {h K : ℝ} (hh : 0 ≤ h) (small : h ≤ 1/1024)
    {x midpoint y v₁ v₂ v₃ v₄ : E}
    (first : ‖localEndpoint (h/2) x v₁ v₂ - midpoint‖ ≤ 17*K*h^4)
    (second : ‖localEndpoint (h/2) midpoint v₃ v₄ - y‖ ≤ 17*K*h^4) :
    ‖localEndpoint (h/2) (localEndpoint (h/2) x v₁ v₂) v₃ v₄ - y‖ ≤ 34*K*h^4 := by
  let m := localEndpoint (h/2) x v₁ v₂
  have hs : 0 ≤ h/2 := by linarith
  have h64 : h/2 ≤ 1/64 := by linarith
  have d := endpoint_sensitivity hs h64 m midpoint v₃ v₄ v₃ v₄
  simp only [sub_self, norm_zero, mul_zero, add_zero] at d
  have hρ := (local_weights hs h64).2.1
  have a : ‖localEndpoint (h/2) m v₃ v₄ - localEndpoint (h/2) midpoint v₃ v₄‖ ≤ 17*K*h^4 :=
    d.trans ((mul_le_mul_of_nonneg_right hρ (norm_nonneg (m-midpoint))).trans
      (by simpa only [one_mul] using first))
  have ht := dist_triangle (localEndpoint (h/2) m v₃ v₄) (localEndpoint (h/2) midpoint v₃ v₄) y
  simp only [dist_eq_norm] at ht
  change ‖localEndpoint (h/2) m v₃ v₄ - y‖ ≤ _
  linarith only [ht,a,second]

variable {L R P : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Local estimates at the three declared starts yield a macro defect in the
block maximum norm, for the six inputs and the composed endpoint of `macroEndpoint`. -/
theorem macroEndpoint_error_of_local (A : Port L P) (B : Port R P) {h K : ℝ}
    (hh : 0 ≤ h) (small : h ≤ 1/1024) (hK : 0 ≤ K) (Y : CoupledHistory L R P)
    (midpoint : R) (target : L × R) :
    let v := fun i => A.input (coarseWave B.output Y i)
    let w := fun j => B.input (fineWave A.output Y j)
    ‖localEndpoint h Y.state.1 (v 0) (v 1) - target.1‖ ≤ 56*K*h^4 →
    ‖localEndpoint (h/2) Y.state.2 (w 0) (w 1) - midpoint‖ ≤ 17*K*h^4 →
    ‖localEndpoint (h/2) midpoint (w 2) (w 3) - target.2‖ ≤ 17*K*h^4 →
    ‖macroEndpoint A B h Y - target‖ ≤ 56*K*h^4 := by
  intro v w hc h₁ h₂
  exact max_le hc ((two_half_endpoint_error hh small h₁ h₂).trans
    (by nlinarith only [show 0 ≤ K*h^4 by positivity]))

end

/-- info: 'Navier.Semantics.RadauHistoryContraction.stageInverse_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stageInverse_norm

/-- info: 'Navier.Semantics.RadauHistoryContraction.local_sensitivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms local_sensitivity

/-- info: 'Navier.Semantics.RadauHistoryContraction.endpoint_history_sensitivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms endpoint_history_sensitivity

/-- info: 'Navier.Semantics.RadauHistoryContraction.LocalTaylor.tableau_remainders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LocalTaylor.tableau_remainders

/-- info: 'Navier.Semantics.RadauHistoryContraction.coarse_consistency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coarse_consistency

/-- info: 'Navier.Semantics.RadauHistoryContraction.half_consistency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms half_consistency

/-- info: 'Navier.Semantics.RadauHistoryContraction.macroEndpoint_error_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms macroEndpoint_error_of_local

end Navier.Semantics.RadauHistoryContraction
