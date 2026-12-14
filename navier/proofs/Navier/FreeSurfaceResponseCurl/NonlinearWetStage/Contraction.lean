import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.Existence
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-! A local a-posteriori check for one frozen-graph quadratic wet Radau step. -/

namespace Navier.FreeSurfaceResponseCurl.NonlinearWetStage

open ReciprocalGraph (EnergyState Stages coupled coupled_work coupled_sub inverseTableau
  inverseTableau_sub radau_passive_stage_bound exact_stages_exists_unique)
open NavierReciprocalGraphDecisionSource (weight weight_words)
open scoped NNReal BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000

noncomputable section

section WeightedNorm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev WeightedStages (E : Type) := PiLp 2 (fun _ : Fin 2 => E)

def weightRoot (j : Fin 2) : ℝ := Real.sqrt (weight j)

theorem weight_pos (j : Fin 2) : 0 < weight j := by
  fin_cases j <;> norm_num [weight_words.1, weight_words.2]

theorem weightRoot_pos (j : Fin 2) : 0 < weightRoot j := Real.sqrt_pos.2 (weight_pos j)

@[simp] theorem weightRoot_last : weightRoot 1 = 1 / 2 := by
  rw [weightRoot, weight_words.2, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem half_le_weightRoot (j : Fin 2) : (1 / 2 : ℝ) ≤ weightRoot j := by
  apply (sq_le_sq₀ (by norm_num) (weightRoot_pos j).le).1
  rw [weightRoot, Real.sq_sqrt (weight_pos j).le]
  have stages : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases stages j with rfl | rfl <;> norm_num [weight_words.1, weight_words.2]

/-- A single upper bound from the smaller Radau weight also suffices. -/
theorem stage_gains_of_uniform {D A R k : ℝ} (duration : 0 ≤ D) (A_nonnegative : 0 ≤ A)
    (radius : 0 ≤ R) (J : Fin 2 → ℝ) (uniform : D * (max (J 0) (J 1) + 4 * A * R) ≤ k) (j : Fin 2) :
    D * (J j + 2 * A * (R / weightRoot j)) ≤ k := by
  have stageRadius : R / weightRoot j ≤ 2 * R := by
    apply (div_le_iff₀ (weightRoot_pos j)).2
    have doubled := mul_le_mul_of_nonneg_left (half_le_weightRoot j) (show 0 ≤ 2 * R by positivity)
    linarith only [doubled]
  have stageJ : J j ≤ max (J 0) (J 1) := by
    have stages : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases stages j with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  calc
    _ ≤ D * (max (J 0) (J 1) + 2 * A * (2 * R)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add stageJ (mul_le_mul_of_nonneg_left stageRadius (by positivity))) duration
    _ = D * (max (J 0) (J 1) + 4 * A * R) := by ring
    _ ≤ k := uniform

/-- Weigh each energy-coordinate stage by the square root of its Radau weight. -/
def weigh (x : Fin 2 → E) : WeightedStages E := WithLp.toLp 2 (fun j => weightRoot j • x j)

def unweigh (x : WeightedStages E) : Fin 2 → E := fun j => (weightRoot j)⁻¹ • x j

@[simp] theorem unweigh_weigh (x : Fin 2 → E) : unweigh (weigh x) = x := by
  funext j
  change (weightRoot j)⁻¹ • (weightRoot j • x j) = x j
  rw [smul_smul, inv_mul_cancel₀ (weightRoot_pos j).ne', one_smul]

@[simp] theorem weigh_unweigh (x : WeightedStages E) : weigh (unweigh x) = x := by
  apply PiLp.ext
  intro j
  change weightRoot j • ((weightRoot j)⁻¹ • x j) = x j
  rw [smul_smul, mul_inv_cancel₀ (weightRoot_pos j).ne', one_smul]

theorem weigh_sub (x y : Fin 2 → E) : weigh (x - y) = weigh x - weigh y := by
  apply PiLp.ext
  intro j
  simpa only [weigh, PiLp.sub_apply, PiLp.toLp_apply, Pi.sub_apply] using smul_sub (weightRoot j) (x j) (y j)

def stageNorm (x : Fin 2 → E) : ℝ := ‖weigh x‖

theorem stageNorm_sq (x : Fin 2 → E) : stageNorm x ^ 2 = ∑ j, weight j * ‖x j‖ ^ 2 := by
  rw [stageNorm, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro j _
  change ‖weightRoot j • x j‖ ^ 2 = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (weightRoot_pos j), mul_pow,
    weightRoot, Real.sq_sqrt (weight_pos j).le]

theorem dist_weigh (x y : Fin 2 → E) : dist (weigh x) (weigh y) = stageNorm (x - y) := by
  rw [dist_eq_norm, stageNorm, weigh_sub]

/-- The component bound costs the reciprocal square root of its weight. -/
theorem stage_le_norm (x : Fin 2 → E) (j : Fin 2) : ‖x j‖ ≤ stageNorm x / weightRoot j := by
  apply (le_div_iff₀ (weightRoot_pos j)).2
  rw [mul_comm]
  simpa only [weigh, stageNorm, PiLp.toLp_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (weightRoot_pos j)] using PiLp.norm_apply_le (weigh x) j

theorem stageNorm_le_mul {x y : Fin 2 → E} {L : ℝ} (L_nonneg : 0 ≤ L)
    (rows : ∀ j, ‖x j‖ ≤ L * ‖y j‖) : stageNorm x ≤ L * stageNorm y := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg L_nonneg (norm_nonneg _))).1
  change stageNorm x ^ 2 ≤ (L * stageNorm y) ^ 2
  rw [mul_pow, stageNorm_sq, stageNorm_sq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have scaled := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg L_nonneg (norm_nonneg _))).2 (rows j)
  rw [mul_pow] at scaled
  convert mul_le_mul_of_nonneg_left scaled (weight_pos j).le using 1; ring

end WeightedNorm

section ClosedBall

variable {X : Type} [MetricSpace X] [CompleteSpace X]

private theorem contraction_on_ball (F : X → X) (c : X) {r β : ℝ} {k : ℝ≥0}
    (radius : 0 ≤ r) (strict : k < 1) (center : dist (F c) c ≤ β)
    (invariant : β ≤ (1 - (k : ℝ)) * r)
    (lip : ∀ {x y}, x ∈ Metric.closedBall c r → y ∈ Metric.closedBall c r →
      dist (F x) (F y) ≤ (k : ℝ) * dist x y) :
    ∃ x ∈ Metric.closedBall c r, F x = x ∧ dist x c ≤ β / (1 - (k : ℝ)) ∧
      (∀ y ∈ Metric.closedBall c r, F y = y → y = x) ∧
      ∀ y ∈ Metric.closedBall c r, dist y x ≤ dist (F y) y / (1 - (k : ℝ)) := by
  let S := Metric.closedBall c r
  have cin : c ∈ S := Metric.mem_closedBall_self radius
  have closed : Set.MapsTo F S S := by
    intro x hx
    change dist (F x) c ≤ r
    calc
      _ ≤ dist (F x) (F c) + dist (F c) c := dist_triangle _ _ _
      _ ≤ (k : ℝ) * dist x c + β := add_le_add (lip hx cin) center
      _ ≤ (k : ℝ) * r + β := add_le_add (mul_le_mul_of_nonneg_left hx k.coe_nonneg) le_rfl
      _ ≤ r := by linarith only [invariant]
  haveI : CompleteSpace S := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  let step : S → S := fun x => ⟨F x.val, closed x.property⟩
  let centerIn : S := ⟨c, cin⟩
  have contraction : ContractingWith k step :=
    ⟨strict, LipschitzWith.of_dist_le_mul fun x y => lip x.property y.property⟩
  obtain ⟨x, fixed, _, _⟩ := contraction.exists_fixedPoint centerIn (edist_ne_top centerIn (step centerIn))
  refine ⟨x.val, x.property, congrArg Subtype.val fixed, ?_, ?_, ?_⟩
  · have error := contraction.dist_le_of_fixedPoint centerIn fixed
    rw [dist_comm] at error
    have stepBound : dist centerIn (step centerIn) ≤ β := by
      change dist c (F c) ≤ β
      rwa [dist_comm]
    exact error.trans (div_le_div_of_nonneg_right stepBound contraction.one_sub_K_pos.le)
  · intro y hy yfixed
    have fixIn : Function.IsFixedPt step (⟨y, hy⟩ : S) := Subtype.ext yfixed
    exact congrArg Subtype.val (contraction.fixedPoint_unique' fixIn fixed)
  · intro y hy
    have bound := contraction.dist_le_of_fixedPoint (⟨y, hy⟩ : S) fixed
    change dist y x.val ≤ dist y (F y) / (1 - (k : ℝ)) at bound
    rwa [dist_comm y (F y)] at bound

end ClosedBall

section Passive

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local notation "Z" => EnergyState V H

/-- Duration-scaled passive operator in kinetic and stiffness coordinates. -/
def passiveRows (K : V →L[ℝ] V) (B : V →L[ℝ] H) (D : ℝ) (x : Fin 2 → Z) : Fin 2 → Z :=
  fun j => inverseTableau x j + D • coupled K B (x j)

theorem passiveRows_sub (K : V →L[ℝ] V) (B : V →L[ℝ] H) (D : ℝ) (x y : Fin 2 → Z) :
    passiveRows K B D (x - y) = passiveRows K B D x - passiveRows K B D y := by
  funext j
  change inverseTableau (fun i => x i - y i) j + D • coupled K B (x j - y j) =
    (inverseTableau x j + D • coupled K B (x j)) - (inverseTableau y j + D • coupled K B (y j))
  rw [inverseTableau_sub, coupled_sub, smul_sub]
  abel

theorem passiveRows_norm (K : V →L[ℝ] V) (viscous : ∀ v, 0 ≤ inner ℝ v (K v))
    (B : V →L[ℝ] H) {D : ℝ} (duration : 0 ≤ D) (x : Fin 2 → Z) :
    stageNorm x ≤ stageNorm (passiveRows K B D x) := by
  let r := passiveRows K B D x
  have row0 : (3 / 2 : ℝ) • x 0 + (1 / 2 : ℝ) • x 1 + D • coupled K B (x 0) = r 0 := by
    simp only [r, passiveRows, inverseTableau, if_true]
  have row1 : (-9 / 2 : ℝ) • x 0 + (5 / 2 : ℝ) • x 1 + D • coupled K B (x 1) = r 1 := by
    simp only [r, passiveRows, inverseTableau, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
  have passive (j : Fin 2) : 0 ≤ inner ℝ (x j) (D • coupled K B (x j)) := by
    rw [real_inner_smul_right, coupled_work]
    exact mul_nonneg duration (viscous _)
  have bound := radau_passive_stage_bound (x 0) (x 1) _ _ _ _ row0 row1 (passive 0) (passive 1)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  change stageNorm x ^ 2 ≤ stageNorm (passiveRows K B D x) ^ 2
  rw [stageNorm_sq, stageNorm_sq]
  simp only [Fin.sum_univ_two, weight_words.1, weight_words.2]
  linarith only [bound, sq_nonneg ‖x 0 - x 1‖]

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ H]

private theorem passive_exists_unique (K : V →L[ℝ] V) (viscous : ∀ v, 0 ≤ inner ℝ v (K v))
    (B : V →L[ℝ] H) {D : ℝ} (duration : 0 < D) (r : Fin 2 → Z) :
    ∃! x, passiveRows K B D x = r := by
  let f : Fin 2 → Z := fun j => D⁻¹ • r j
  have contact (x : Fin 2 → Z) : Stages K B D 0 f x ↔ passiveRows K B D x = r := by
    rw [funext_iff]
    simp only [Stages, passiveRows, sub_zero, f, smul_smul, mul_inv_cancel₀ duration.ne', one_smul]
  obtain ⟨x, good, unique⟩ := exact_stages_exists_unique K viscous B D duration.le 0 f
  exact ⟨x, (contact _).mp good, fun y hy => unique y ((contact _).mpr hy)⟩

def passiveSolve (K : V →L[ℝ] V) (viscous : ∀ v, 0 ≤ inner ℝ v (K v))
    (B : V →L[ℝ] H) {D : ℝ} (duration : 0 < D) (r : Fin 2 → Z) : Fin 2 → Z :=
  Classical.choose (passive_exists_unique K viscous B duration r)

@[simp] theorem passiveRows_solve (K : V →L[ℝ] V) (viscous : ∀ v, 0 ≤ inner ℝ v (K v))
    (B : V →L[ℝ] H) {D : ℝ} (duration : 0 < D) (r : Fin 2 → Z) :
    passiveRows K B D (passiveSolve K viscous B duration r) = r :=
  (Classical.choose_spec (passive_exists_unique K viscous B duration r)).1

@[simp] theorem passiveSolve_rows (K : V →L[ℝ] V) (viscous : ∀ v, 0 ≤ inner ℝ v (K v))
    (B : V →L[ℝ] H) {D : ℝ} (duration : 0 < D) (x : Fin 2 → Z) :
    passiveSolve K viscous B duration (passiveRows K B D x) = x :=
  ((Classical.choose_spec (passive_exists_unique K viscous B duration (passiveRows K B D x))).2 x rfl).symm

/-- The inverse of the duration-scaled passive rows is nonexpansive. -/
theorem passiveSolve_nonexpansive (K : V →L[ℝ] V) (viscous : ∀ v, 0 ≤ inner ℝ v (K v))
    (B : V →L[ℝ] H) {D : ℝ} (duration : 0 < D) (r t : Fin 2 → Z) :
    stageNorm (passiveSolve K viscous B duration r - passiveSolve K viscous B duration t) ≤ stageNorm (r - t) := by
  have bound := passiveRows_norm K viscous B duration.le
    (passiveSolve K viscous B duration r - passiveSolve K viscous B duration t)
  simpa only [passiveRows_sub, passiveRows_solve] using bound

end Passive

section Quadratic

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The linear map of the two cross terms for the quadratic weak force. -/
def jacobian (Q : V →ₗ[ℝ] V →ₗ[ℝ] V) (c : V) : V →ₗ[ℝ] V := Q c + Q.flip c

@[simp] theorem jacobian_apply (Q : V →ₗ[ℝ] V →ₗ[ℝ] V) (c h : V) :
    jacobian Q c h = Q c h + Q h c := rfl

theorem quadratic_hasFDerivAt (Q : V →ₗ[ℝ] V →ₗ[ℝ] V) {A : ℝ}
    (bound : ∀ u v, ‖Q u v‖ ≤ A * ‖u‖ * ‖v‖) (c : V) :
    ∃ J : V →L[ℝ] V, J.toLinearMap = jacobian Q c ∧ HasFDerivAt (fun v => Q v v) J c := by
  let q : V × V → V := fun p => Q p.1 p.2
  have bounded : IsBoundedBilinearMap ℝ q :=
    { add_left := fun _ _ _ => by simp [q, map_add, LinearMap.add_apply]
      add_right := fun _ _ _ => by simp [q, map_add]
      smul_left := fun _ _ _ => by simp [q, map_smul, LinearMap.smul_apply]
      smul_right := fun _ _ _ => by simp [q, map_smul]
      bound := ⟨max A 1, zero_lt_one.trans_le (le_max_right _ _), fun u v =>
        (bound u v).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) (norm_nonneg _))⟩ }
  let diag : V →L[ℝ] V × V := (ContinuousLinearMap.id ℝ V).prod (ContinuousLinearMap.id ℝ V)
  have derivative := (bounded.hasFDerivAt (diag c)).comp c diag.hasFDerivAt
  refine ⟨_, ?_, derivative⟩
  ext h
  simp [diag, q]

/-- The change in the derivative is the sum of the two bilinear cross terms. -/
theorem jacobian_local_bound (Q : V →ₗ[ℝ] V →ₗ[ℝ] V) {A J R : ℝ}
    (A_nonnegative : 0 ≤ A) (bound : ∀ u v, ‖Q u v‖ ≤ A * ‖u‖ * ‖v‖)
    (c : V) (jac : ∀ h, ‖jacobian Q c h‖ ≤ J * ‖h‖) (x h : V)
    (inside : ‖x - c‖ ≤ R) : ‖jacobian Q x h‖ ≤ (J + 2 * A * R) * ‖h‖ := by
  have expand : jacobian Q x h = jacobian Q c h + (Q (x - c) h + Q h (x - c)) := by
    simp only [jacobian_apply, map_sub, LinearMap.sub_apply]
    abel
  rw [expand]
  calc
    _ ≤ ‖jacobian Q c h‖ + (‖Q (x - c) h‖ + ‖Q h (x - c)‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ J * ‖h‖ + (A * R * ‖h‖ + A * ‖h‖ * R) :=
      add_le_add (jac _) (add_le_add
        ((bound _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left inside A_nonnegative) (norm_nonneg _)))
        ((bound _ _).trans (mul_le_mul_of_nonneg_left inside (mul_nonneg A_nonnegative (norm_nonneg _)))))
    _ = _ := by ring

/-- The Lipschitz estimate uses the Jacobian only at the candidate. Both
remaining terms contain one difference and one displacement from the center. -/
theorem quadratic_local_lipschitz (Q : V →ₗ[ℝ] V →ₗ[ℝ] V) {A J R : ℝ}
    (A_nonnegative : 0 ≤ A) (bound : ∀ u v, ‖Q u v‖ ≤ A * ‖u‖ * ‖v‖)
    (c : V) (jac : ∀ h, ‖jacobian Q c h‖ ≤ J * ‖h‖) (x y : V)
    (xCenter : ‖x - c‖ ≤ R) (yCenter : ‖y - c‖ ≤ R) :
    ‖Q x x - Q y y‖ ≤ (J + 2 * A * R) * ‖x - y‖ := by
  have expand : Q x x - Q y y =
      jacobian Q c (x - y) + (Q (x - c) (x - y) + Q (x - y) (y - c)) := by
    simp only [jacobian_apply, map_sub, LinearMap.sub_apply]
    abel
  rw [expand]
  calc
    _ ≤ ‖jacobian Q c (x - y)‖ + (‖Q (x - c) (x - y)‖ + ‖Q (x - y) (y - c)‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ J * ‖x - y‖ + (A * R * ‖x - y‖ + A * ‖x - y‖ * R) := by
      refine add_le_add (jac _) (add_le_add ((bound _ _).trans ?_) ((bound _ _).trans ?_))
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left xCenter A_nonnegative) (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_left yCenter (mul_nonneg A_nonnegative (norm_nonneg _))
    _ = _ := by ring

end Quadratic

section Nonlinear

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local notation "Z" => EnergyState V H

def velocityLoad (v : V) : Z := WithLp.toLp 2 (v, 0)

omit [InnerProductSpace ℝ V] [CompleteSpace V] [InnerProductSpace ℝ H] [CompleteSpace H] in
@[simp] theorem norm_velocityLoad (v : V) : ‖(velocityLoad v : Z)‖ = ‖v‖ := by
  apply le_antisymm
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [velocityLoad]
  · exact WithLp.norm_fst_le (p := 2) V (velocityLoad v : Z)

omit [InnerProductSpace ℝ V] [CompleteSpace V] [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem velocityLoad_sub (u v : V) : velocityLoad (u - v) = (velocityLoad u - velocityLoad v : Z) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> simp [velocityLoad]

def nonlinearRhs (D : ℝ) (old : Z) (f : Fin 2 → Z) (Q : V →ₗ[ℝ] V →ₗ[ℝ] V) (x : Fin 2 → Z) : Fin 2 → Z :=
  fun j => D • (f j - velocityLoad (Q (x j).fst (x j).fst)) + inverseTableau (fun _ => old) j

/-- The original, self-consistent quadratic equation. The weak convection
is subtracted from wind and evaluated at each unknown stage. -/
def NonlinearStages (K : V →L[ℝ] V) (B : V →L[ℝ] H) (D : ℝ) (old : Z) (f : Fin 2 → Z)
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] V) (x : Fin 2 → Z) : Prop :=
  Stages K B D old (fun j => f j - velocityLoad (Q (x j).fst (x j).fst)) x

def residual (K : V →L[ℝ] V) (B : V →L[ℝ] H) (D : ℝ) (old : Z) (f : Fin 2 → Z)
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] V) (c : Fin 2 → Z) : Fin 2 → Z :=
  passiveRows K B D c - nonlinearRhs D old f Q c

theorem raw_residual_row (K : V →L[ℝ] V) (B : V →L[ℝ] H) (D : ℝ) (old : Z) (f : Fin 2 → Z)
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] V) (c : Fin 2 → Z) (j : Fin 2) :
    residual K B D old f Q c j = inverseTableau (fun i => c i - old) j + D • coupled K B (c j) -
      D • (f j - velocityLoad (Q (c j).fst (c j).fst)) := by
  simp only [residual, Pi.sub_apply, passiveRows, nonlinearRhs, inverseTableau_sub]
  abel

theorem nonlinear_iff_rows (K : V →L[ℝ] V) (B : V →L[ℝ] H) (D : ℝ) (old : Z) (f : Fin 2 → Z)
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] V) (x : Fin 2 → Z) :
    NonlinearStages K B D old f Q x ↔ passiveRows K B D x = nonlinearRhs D old f Q x := by
  rw [funext_iff]
  unfold NonlinearStages Stages
  apply forall_congr'
  intro j
  rw [inverseTableau_sub, sub_add_eq_add_sub, sub_eq_iff_eq_add]
  rfl

omit [CompleteSpace V] [CompleteSpace H] in
private theorem nonlinearRhs_diff_norm (D : ℝ) (nonnegative : 0 ≤ D) (old : Z) (f : Fin 2 → Z)
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] V) (x y : Fin 2 → Z) (j : Fin 2) :
    ‖nonlinearRhs D old f Q x j - nonlinearRhs D old f Q y j‖ =
      D * ‖Q (x j).fst (x j).fst - Q (y j).fst (y j).fst‖ := by
  have diff : nonlinearRhs D old f Q x j - nonlinearRhs D old f Q y j =
      D • (velocityLoad (Q (y j).fst (y j).fst - Q (x j).fst (x j).fst) : Z) := by
    simp only [nonlinearRhs, velocityLoad_sub, smul_sub]
    abel
  rw [diff, norm_smul, Real.norm_eq_abs, abs_of_nonneg nonnegative, norm_velocityLoad, norm_sub_rev]

omit [CompleteSpace V] [CompleteSpace H] in
/-- The endpoint is the last stage. Its own weight gives the factor of two. -/
theorem endpoint_readout_bound {x y : Fin 2 → Z} {δ : ℝ} (bound : stageNorm (x - y) ≤ δ) :
    ‖x 1 - y 1‖ ≤ 2 * δ ∧ ∀ observer : H, |inner ℝ observer (x 1 - y 1).snd| ≤ 2 * ‖observer‖ * δ := by
  have endpoint : ‖x 1 - y 1‖ ≤ 2 * δ := by
    have last := stage_le_norm (x - y) 1
    rw [weightRoot_last] at last
    change ‖x 1 - y 1‖ ≤ _ at last
    linarith only [last, bound]
  refine ⟨endpoint, fun observer => ?_⟩
  calc
    _ ≤ ‖observer‖ * ‖(x 1 - y 1).snd‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖observer‖ * ‖x 1 - y 1‖ := mul_le_mul_of_nonneg_left
      (WithLp.norm_snd_le (p := 2) V _) (norm_nonneg _)
    _ ≤ ‖observer‖ * (2 * δ) := mul_le_mul_of_nonneg_left endpoint (norm_nonneg _)
    _ = _ := by ring

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ H]

/-- A residual and row-wise velocity Jacobian witness certify a unique
solution in the stated weighted ball. The endpoint is the last Radau stage. -/
theorem certify_local_step (K : V →L[ℝ] V) (viscous : ∀ v, 0 ≤ inner ℝ v (K v)) (B : V →L[ℝ] H)
    {D : ℝ} (duration : 0 < D) (old : Z) (f : Fin 2 → Z) (Q : V →ₗ[ℝ] V →ₗ[ℝ] V) (c : Fin 2 → Z)
    {r β A : ℝ} (J : Fin 2 → ℝ) {k : ℝ≥0}
    (radius : 0 ≤ r) (defect : stageNorm (residual K B D old f Q c) ≤ β)
    (A_nonnegative : 0 ≤ A) (quadratic : ∀ u v, ‖Q u v‖ ≤ A * ‖u‖ * ‖v‖)
    (J_bound : ∀ j v, ‖jacobian Q (c j).fst v‖ ≤ J j * ‖v‖)
    (gain : ∀ j, D * (J j + 2 * A * (r / weightRoot j)) ≤ (k : ℝ))
    (contracting : k < 1) (invariant : β ≤ (1 - (k : ℝ)) * r) :
    ∃ x, NonlinearStages K B D old f Q x ∧ stageNorm (x - c) ≤ r ∧
      stageNorm (x - c) ≤ β / (1 - (k : ℝ)) ∧ ‖x 1 - c 1‖ ≤ 2 * (β / (1 - (k : ℝ))) ∧
      (∀ observer : H, |inner ℝ observer (x 1 - c 1).snd| ≤ 2 * ‖observer‖ * (β / (1 - (k : ℝ)))) ∧
      (∀ y, stageNorm (y - c) ≤ r → NonlinearStages K B D old f Q y → y = x) ∧
    (∀ y, stageNorm (y - c) ≤ r → ∀ {βFinal : ℝ}, stageNorm (residual K B D old f Q y) ≤ βFinal →
      stageNorm (y - x) ≤ βFinal / (1 - (k : ℝ)) ∧ ‖y 1 - x 1‖ ≤ 2 * (βFinal / (1 - (k : ℝ))) ∧
      ∀ observer : H, |inner ℝ observer (y 1 - x 1).snd| ≤ 2 * ‖observer‖ * (βFinal / (1 - (k : ℝ)))) := by
  let F : WeightedStages Z → WeightedStages Z := fun x =>
    weigh (passiveSolve K viscous B duration (nonlinearRhs D old f Q (unweigh x)))
  have fixed_iff (x : Fin 2 → Z) : F (weigh x) = weigh x ↔ NonlinearStages K B D old f Q x := by
    rw [nonlinear_iff_rows]
    constructor
    · intro fixed
      have eq := congrArg unweigh fixed
      simp only [F, unweigh_weigh] at eq
      exact (congrArg (passiveRows K B D) eq.symm).trans (passiveRows_solve K viscous B duration _)
    · intro rows
      dsimp only [F]
      rw [unweigh_weigh, ← rows, passiveSolve_rows]
  have correction (y : Fin 2 → Z) : dist (F (weigh y)) (weigh y) ≤ stageNorm (residual K B D old f Q y) := by
    rw [dist_comm]
    simp only [F, unweigh_weigh, dist_weigh]
    have nonexpansive := passiveSolve_nonexpansive K viscous B duration
      (passiveRows K B D y) (nonlinearRhs D old f Q y)
    simpa only [passiveSolve_rows, residual] using nonexpansive
  have center := (correction c).trans defect
  have centerRadius (z : WeightedStages Z) (inside : dist z (weigh c) ≤ r) (j : Fin 2) :
      ‖(unweigh z j).fst - (c j).fst‖ ≤ r / weightRoot j := by
    have whole : stageNorm (unweigh z - c) ≤ r := by
      rwa [← dist_weigh, weigh_unweigh]
    calc
      _ ≤ ‖(unweigh z - c) j‖ := WithLp.norm_fst_le (p := 2) V _
      _ ≤ stageNorm (unweigh z - c) / weightRoot j := stage_le_norm _ _
      _ ≤ _ := div_le_div_of_nonneg_right whole (weightRoot_pos j).le
  have lip {x y : WeightedStages Z} (hx : x ∈ Metric.closedBall (weigh c) r)
      (hy : y ∈ Metric.closedBall (weigh c) r) : dist (F x) (F y) ≤ (k : ℝ) * dist x y := by
    let a := unweigh x
    let b := unweigh y
    have row (j : Fin 2) : ‖(nonlinearRhs D old f Q a - nonlinearRhs D old f Q b) j‖ ≤
        (k : ℝ) * ‖(a - b) j‖ := by
      rw [Pi.sub_apply, nonlinearRhs_diff_norm D duration.le]
      have variation := quadratic_local_lipschitz Q A_nonnegative quadratic (c j).fst (J_bound j)
        (a j).fst (b j).fst (centerRadius x hx j) (centerRadius y hy j)
      calc
        _ ≤ D * ((J j + 2 * A * (r / weightRoot j)) * ‖(a j).fst - (b j).fst‖) :=
          mul_le_mul_of_nonneg_left variation duration.le
        _ = (D * (J j + 2 * A * (r / weightRoot j))) * ‖(a j).fst - (b j).fst‖ := by ring
        _ ≤ _ := mul_le_mul (gain j) (WithLp.norm_fst_le (p := 2) V ((a - b) j)) (norm_nonneg _) k.coe_nonneg
    have next := (passiveSolve_nonexpansive K viscous B duration _ _).trans (stageNorm_le_mul k.coe_nonneg row)
    have base : dist x y = stageNorm (a - b) := by
      rw [← weigh_unweigh x, ← weigh_unweigh y, dist_weigh]
    simpa only [F, dist_weigh, base] using next
  obtain ⟨point, inBall, fixed, error, unique, posterior⟩ :=
    contraction_on_ball F (weigh c) radius contracting center invariant lip
  let x := unweigh point
  have pointEq : weigh x = point := weigh_unweigh point
  have distance : dist point (weigh c) = stageNorm (x - c) := by rw [← pointEq, dist_weigh]
  have localRadius : stageNorm (x - c) ≤ r := distance ▸ inBall
  have errorRadius : stageNorm (x - c) ≤ β / (1 - (k : ℝ)) := distance ▸ error
  obtain ⟨endpoint, readout⟩ := endpoint_readout_bound errorRadius
  have weighInside {y : Fin 2 → Z} (hy : stageNorm (y - c) ≤ r) : weigh y ∈ Metric.closedBall (weigh c) r := by
    simpa only [Metric.mem_closedBall, dist_weigh] using hy
  refine ⟨x, (fixed_iff x).mp (by rw [pointEq, fixed]), localRadius, errorRadius, endpoint, readout, ?_, ?_⟩
  · intro y hy ysolves
    have same := unique (weigh y) (weighInside hy) ((fixed_iff _).mpr ysolves)
    simpa only [x, unweigh_weigh] using congrArg unweigh same
  · intro y hy βFinal measured
    have distanceBound := posterior (weigh y) (weighInside hy)
    rw [← pointEq, dist_weigh] at distanceBound
    have denominator : 0 ≤ 1 - (k : ℝ) := by
      apply sub_nonneg.mpr
      exact_mod_cast contracting.le
    have finalError := distanceBound.trans (div_le_div_of_nonneg_right ((correction y).trans measured) denominator)
    exact ⟨finalError, endpoint_readout_bound finalError⟩

end Nonlinear
end
end Navier.FreeSurfaceResponseCurl.NonlinearWetStage
