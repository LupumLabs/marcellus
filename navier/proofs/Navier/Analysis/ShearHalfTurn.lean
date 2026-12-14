import Navier.Analysis.ShearFourierBranch

/-!
# Signed amplitudes on the shear branch

Negate a half-period translation in y. This fixes the detector and
reverses the sign of each quadratic interaction.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set Filter Topology
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {T : ℝ}

private def signY (k : K) : ℝ := if k.1 % 2 = 0 then -1 else 1

private theorem signY_norm (k : K) : ‖signY k‖ = 1 := by
  unfold signY
  split <;> simp

private theorem signY_neg (k : K) : signY (-k) = signY k := by
  simp only [signY, Prod.fst_neg]
  split_ifs <;> first | rfl | omega

private theorem signY_mul (k l : K) : signY l * signY (k-l) = -signY k := by
  simp only [signY, Prod.fst_sub]
  split_ifs <;> first | norm_num1; done | omega

private def turn : Series T →ₗ[ℝ] Series T :=
  assemble (fun k => signY k • lp.evalₗ (fun _ : K => Path T) 1 k) fun x => by
    change Summable fun k => ‖signY k • x k‖
    simpa only [norm_smul, signY_norm, one_mul] using
      (show Summable fun k => ‖x k‖ from series_summable x)

private theorem turn_apply (x : Series T) (k : K) : turn x k = signY k • x k := rfl

private theorem turn_coeff (x : Series T) (k : K) :
    coeff k (turn x) = signY k • coeff k x := smul_comm (wt k)⁻¹ (signY k) (x k)

private theorem turn_norm (x : Series T) : ‖turn x‖ = ‖x‖ := by
  simp only [← tsum_norm, turn_apply, norm_smul, signY_norm, one_mul]

def halfTurn : Trajectory T →ₗ[ℝ] Trajectory T :=
  (turn.comp (domain T).subtype).codRestrict (domain T) fun x => by
    change turn x.val ∈ domain T
    constructor
    · intro k t
      simp only [turn_apply, ContinuousMap.smul_apply, map_smul, x.property.1 k t, signY_neg]
    · intro k t
      simp only [turn_apply, ContinuousMap.smul_apply, map_smul, x.property.2 k t]

theorem halfTurn_norm (x : Trajectory T) : ‖halfTurn x‖ = ‖x‖ := turn_norm x.val

theorem halfTurn_reading (x : Trajectory T) (t) :
    coeff (1,1) (halfTurn x).val t = coeff (1,1) x.val t := by
  change coeff (1,1) (turn x.val) t = _
  simp [turn_coeff, signY]

private theorem turn_source (b : Bool) (x y : Series T) :
    source b (turn x) (turn y) = -turn (source b x y) := by
  apply lp.ext
  funext k
  apply ContinuousMap.ext
  intro t
  change source b (turn x) (turn y) k t = -(signY k • source b x y k t)
  cases b <;> simp only [source, Bool.false_eq_true, ↓reduceIte, B_apply, A_apply,
    ← neg_smul]
  · rw [← (B_summable x y k t).of_norm.tsum_const_smul]
    apply tsum_congr
    intro l
    rw [turn_coeff, turn_coeff, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
      ← signY_mul k l, mul_smul]
    unfold signY
    split_ifs <;> simp
  · rw [← (A_summable x y k t).of_norm.tsum_const_smul]
    apply tsum_congr
    intro l
    rw [turn_coeff, turn_coeff, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
      ← signY_mul k l, mul_smul]
    unfold signY
    split_ifs <;> simp

variable (hT : T ∈ Icc (0.598 : ℝ) 0.7)

private theorem turn_response (b : Bool) (x : Series T) :
    response hT b (turn x) = turn (response hT b x) := by
  apply lp.ext
  funext k
  change wt k • heatForce hT b k (turn x k) = signY k • (wt k • heatForce hT b k (x k))
  rw [turn_apply, map_smul, smul_comm]

private theorem turn_shift (b : Bool) (x : Series T) :
    shift b (decode (turn x)) = turn (shift b (decode x)) := by
  apply lp.ext
  funext k
  apply ContinuousMap.ext
  intro t
  simp only [turn_apply, ContinuousMap.smul_apply, shift_apply, decode_apply, turn_coeff,
    map_smul, signY, Prod.fst_add, Prod.fst_sub, sub_zero, add_zero, smul_add]

private theorem turn_resolve (b : Bool) (x : Series T) :
    resolve hT b (turn x) = turn (resolve hT b x) := by
  rw [resolve_eq, turn_shift, turn_response, resolve_eq, map_add]

theorem turn_interaction (b : Bool) (x y : Trajectory T) :
    interaction hT b (halfTurn x) (halfTurn y) = -halfTurn (interaction hT b x y) := by
  have hp (z : Series T) : pressure (turn z) = turn (pressure z) := by
    apply lp.ext
    funext k
    apply ContinuousMap.ext
    intro t
    simp only [turn_apply, ContinuousMap.smul_apply, pressure_apply, map_smul]
  apply Subtype.ext
  change duhamel hT b (source b (turn x.val) (turn y.val)) =
    -turn (duhamel hT b (source b x.val y.val))
  rw [turn_source, map_neg]
  simp only [duhamel, LinearMap.comp_apply, hp, turn_response, turn_resolve]

theorem turn_seed : halfTurn (seed hT).p = (seed hT).p := by
  apply Subtype.ext
  change turn (detectorPath hT) = detectorPath hT
  apply lp.ext
  funext k
  rw [turn_apply]
  by_cases hk : k.1 % 2 = 0
  · rw [detectorPath_off hT (by omega) (by omega), smul_zero]
  simp [signY, hk]

theorem turn_launch (x : Trajectory T) :
    (seed hT).launch (halfTurn x) = halfTurn ((seed hT).launch x) := by
  have ht : ‖(seed hT).trace (halfTurn x)‖ = ‖(seed hT).trace x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖readout _ (turn x.val)‖^2 = ‖readout _ x.val‖^2
    simp only [readout_sq, turn_coeff, ContinuousMap.smul_apply, norm_smul, signY_norm, one_mul]
  have hf : (seed hT).free (halfTurn x) = halfTurn ((seed hT).free x) := by
    apply Subtype.ext
    change linear hT false (turn x.val) = turn (linear hT false x.val)
    simp only [linear, LinearMap.comp_apply, ← turn_resolve]
    congr 1
    apply lp.ext
    funext k
    change heatFree hT false k (turn x.val k _) = signY k • heatFree hT false k (x.val k _)
    rw [turn_apply, ContinuousMap.smul_apply, map_smul]
  rw [Propagation.launch, ht, hf, Propagation.launch, map_smul]

theorem turn_solves {ε : ℝ} {z : Trajectory T × Trajectory T}
    (sol : (system hT).Solves ε z) :
    (system hT).Solves (-ε) (halfTurn z.1, halfTurn z.2) := by
  have w := congrArg halfTurn sol.1
  have p := congrArg halfTurn sol.2
  simp only [MildSystem.Solves, system, map_add, map_smul, turn_interaction, turn_launch,
    turn_seed, neg_smul, smul_neg, neg_neg] at w p ⊢
  exact ⟨w,p⟩

theorem turn_mem {z : Trajectory T × Trajectory T} (hz : (system hT).InRealBall z) :
    (system hT).InRealBall (halfTurn z.1, halfTurn z.2) := by
  have hw : halfTurn ((seed hT).launch (seed hT).p) = (seed hT).launch (seed hT).p := by
    rw [← turn_launch, turn_seed]
  have dd (x y : Trajectory T) (hy : halfTurn y = y) : ‖halfTurn x - y‖ = ‖x-y‖ := by
    simpa only [map_sub, hy] using halfTurn_norm (x-y)
  exact ⟨(dd _ _ hw).le.trans hz.1, (dd _ _ (turn_seed hT)).le.trans hz.2⟩

end
end Navier.Shear.Nonlinear.Fourier


/-- info: 'Navier.Shear.Nonlinear.Fourier.turn_solves' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.turn_solves

/-- info: 'Navier.Shear.Nonlinear.Fourier.turn_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.turn_mem
