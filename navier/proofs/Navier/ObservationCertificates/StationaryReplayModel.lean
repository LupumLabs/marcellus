import Navier.ObservationCertificates.ResidualOrbit

/-! The interpretation of exact stationary replay words. Positive scales are
shared within each operand family. Cross products verify every comparison at
the scale of the original law. -/

open scoped BigOperators

namespace Navier.ObservationCertificates.StationaryReplay

open ProjectedRate ResidualMemory ResidualOrbit StationaryKernel

noncomputable section

variable {n : ℕ}

/-- Integer transition and mass words over the entire admitted support. -/
structure LawWords (n : ℕ) where
  transition : Fin n → Fin n → ℤ
  mass : Fin n → ℤ
  transitionScale : ℤ
  massScale : ℤ

namespace LawWords

def forward (law : LawWords n) (x : Fin n → ℤ) (i : Fin n) : ℤ :=
  ∑ j, law.transition i j * x j

def backward (law : LawWords n) (x : Fin n → ℤ) (i : Fin n) : ℤ :=
  ∑ j, law.mass j * law.transition j i * x j

def pair (law : LawWords n) (x y : Fin n → ℤ) : ℤ :=
  ∑ i, law.mass i * x i * y i

structure Valid (law : LawWords n) : Prop where
  transitionScale_pos : 0 < law.transitionScale
  massScale_pos : 0 < law.massScale
  transition_nonneg : ∀ i j, 0 ≤ law.transition i j
  mass_pos : ∀ i, 0 < law.mass i
  total : ∑ i, law.mass i = law.massScale
  row : ∀ i, law.forward (fun _ => 1) i = law.transitionScale
  stationarity : ∀ i, law.backward (fun _ => 1) i = law.mass i * law.transitionScale

/-- Interpret the admitted words as a finite stochastic law. -/
def kernel (law : LawWords n) (valid : law.Valid) : StationaryKernel (Fin n) where
  transition i j := (law.transition i j : ℝ) / law.transitionScale
  weight i := (law.mass i : ℝ) / law.massScale
  transition_nonneg i j := div_nonneg (by exact_mod_cast valid.transition_nonneg i j)
    (by exact_mod_cast valid.transitionScale_pos.le)
  weight_nonneg i := div_nonneg (by exact_mod_cast (valid.mass_pos i).le)
    (by exact_mod_cast valid.massScale_pos.le)
  row_sum i := by
    have hi : ∑ j, law.transition i j = law.transitionScale := by
      simpa [forward] using valid.row i
    rw [← Finset.sum_div, ← Int.cast_sum, hi,
      div_self (Int.cast_ne_zero.mpr valid.transitionScale_pos.ne')]
  weight_sum := by
    rw [← Finset.sum_div, ← Int.cast_sum, valid.total,
      div_self (Int.cast_ne_zero.mpr valid.massScale_pos.ne')]
  stationary i := by
    have hi : ∑ j, law.mass j * law.transition j i = law.mass i * law.transitionScale := by
      simpa [backward] using valid.stationarity i
    simp_rw [div_mul_div_comm, ← Int.cast_mul]
    rw [← Finset.sum_div, ← Int.cast_sum, hi, Int.cast_mul, Int.cast_mul]
    have hp : (law.transitionScale : ℝ) ≠ 0 :=
      Int.cast_ne_zero.mpr valid.transitionScale_pos.ne'
    field_simp

theorem kernel_weight_pos (law : LawWords n) (valid : law.Valid) (i : Fin n) :
    0 < (law.kernel valid).weight i :=
  div_pos (Int.cast_pos.mpr (valid.mass_pos i)) (Int.cast_pos.mpr valid.massScale_pos)

end LawWords

private def backwardKernel {S : Type*} [Fintype S] (K : StationaryKernel S)
    (positive : ∀ i, 0 < K.weight i) : StationaryKernel S where
  transition i j := K.weight j * K.transition j i / K.weight i
  weight := K.weight
  transition_nonneg i j := div_nonneg (mul_nonneg (K.weight_nonneg j) (K.transition_nonneg j i))
    (positive i).le
  weight_nonneg := K.weight_nonneg
  row_sum i := by rw [← Finset.sum_div, K.stationary, div_self (positive i).ne']
  weight_sum := K.weight_sum
  stationary i := by
    simp_rw [← mul_div_assoc, mul_div_cancel_left₀ _ (positive _).ne']
    rw [← Finset.mul_sum, K.row_sum, mul_one]

/-- A strictly positive stationary support determines the unique weighted adjoint. -/
def LawWords.adjoint (law : LawWords n) (valid : law.Valid) :
    StationaryAdjoint (law.kernel valid) := by
  let K := law.kernel valid
  let B := backwardKernel K (law.kernel_weight_pos valid)
  exact adjointOfFlux K B rfl fun i j => by
    change K.weight i * K.transition i j =
      K.weight j * (K.weight i * K.transition i j / K.weight j)
    have hj : K.weight j ≠ 0 := (law.kernel_weight_pos valid j).ne'
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hj]

/-- Read a vector of signed words at its common positive denominator. -/
def decode (scale : ℤ) (words : Fin n → ℤ) : Fin n → ℝ :=
  fun i => (words i : ℝ) / scale

theorem LawWords.action_eq {law : LawWords n} (valid : law.Valid) {scale : ℤ}
    {x y : Fin n → ℤ} (check : ∀ i, law.forward x i = law.transitionScale * y i) :
    action (law.kernel valid) (decode scale x) = decode scale y := by
  funext i
  change (∑ j, (law.transition i j : ℝ) / law.transitionScale * ((x j : ℝ) / scale)) =
    (y i : ℝ) / scale
  simp_rw [div_mul_div_comm, ← Int.cast_mul]
  rw [← Finset.sum_div, ← Int.cast_sum]
  change (law.forward x i : ℝ) / _ = _
  rw [check i, Int.cast_mul, Int.cast_mul]
  exact mul_div_mul_left _ _ (show (law.transitionScale : ℝ) ≠ 0 from
    Int.cast_ne_zero.mpr valid.transitionScale_pos.ne')

theorem LawWords.backward_eq {law : LawWords n} (valid : law.Valid) {scale : ℤ}
    {x y : Fin n → ℤ} (check : ∀ i, law.backward x i = law.mass i * law.transitionScale * y i) :
    action (law.adjoint valid).backward (decode scale x) = decode scale y := by
  funext i
  let D := (law.mass i : ℝ) * law.transitionScale
  have hD : D ≠ 0 := (mul_pos (Int.cast_pos.mpr (valid.mass_pos i))
    (Int.cast_pos.mpr valid.transitionScale_pos)).ne'
  have flux (j : Fin n) :
      (law.adjoint valid).backward.transition i j =
        ((law.mass j : ℝ) * law.transition j i) / D := by
    change ((law.mass j : ℝ) / law.massScale *
        ((law.transition j i : ℝ) / law.transitionScale)) /
        ((law.mass i : ℝ) / law.massScale) = _
    dsimp [D]
    have hm : (law.massScale : ℝ) ≠ 0 := Int.cast_ne_zero.mpr valid.massScale_pos.ne'
    have hp : (law.transitionScale : ℝ) ≠ 0 :=
      Int.cast_ne_zero.mpr valid.transitionScale_pos.ne'
    have hi : (law.mass i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (valid.mass_pos i).ne'
    field_simp
  simp only [action, rowMean, flux, decode, div_mul_div_comm, ← Int.cast_mul]
  rw [← Finset.sum_div, ← Int.cast_sum]
  change (law.backward x i : ℝ) / (D * scale) = _
  rw [check i, Int.cast_mul, Int.cast_mul]
  exact mul_div_mul_left _ _ hD

theorem LawWords.pair_decode (law : LawWords n) (valid : law.Valid) (scale : ℤ)
    (x y : Fin n → ℤ) :
    pairing (law.kernel valid) (decode scale x) (decode scale y) =
      (law.pair x y : ℝ) / ((law.massScale : ℝ) * scale * scale) := by
  change (∑ i, ((law.mass i : ℝ) / law.massScale) * (((x i : ℝ) / scale) *
      ((y i : ℝ) / scale))) = _
  simp_rw [← mul_assoc, div_mul_div_comm, ← Int.cast_mul]
  rw [← Finset.sum_div, ← Int.cast_sum, pair]

/-- The checked trajectories store states at both endpoints of every block. -/
structure OrbitWords (n entry period generators : ℕ) where
  scale : ℤ
  coefficientScale : ℤ
  residual : Fin n → ℤ
  primal : Fin n → ℤ
  dual : Fin n → ℤ
  prefixRows : Fin (entry + 1) → Fin n → ℤ
  trace : Fin generators → Fin (period + 1) → Fin n → ℤ
  height : Fin generators → ℤ
  entryWeights : Fin generators → ℤ
  blockWeights : Fin generators → Fin generators → ℤ

namespace OrbitWords

variable {entry period generators : ℕ}

def combination (weights values : Fin generators → ℤ) : ℤ :=
  ∑ j, weights j * values j

def threshold (law : LawWords n) (orbit : OrbitWords n entry period generators) : ℤ :=
  law.pair orbit.dual (orbit.prefixRows 0)

structure Valid (law : LawWords n) (orbit : OrbitWords n entry period generators) : Prop where
  scale_pos : 0 < orbit.scale
  coefficientScale_pos : 0 < orbit.coefficientScale
  period_pos : 0 < period
  primal : ∀ i, law.forward orbit.primal i = law.transitionScale * orbit.prefixRows 0 i
  residual : ∀ i, orbit.residual i = orbit.primal i - orbit.prefixRows 0 i
  dual : ∀ i, law.backward orbit.dual i =
    law.mass i * law.transitionScale * (orbit.dual i - orbit.residual i)
  prefixSteps : ∀ (j : Fin entry) i, law.forward (orbit.prefixRows j.castSucc) i =
    law.transitionScale * orbit.prefixRows j.succ i
  trace : ∀ k (j : Fin period) i, law.forward (orbit.trace k j.castSucc) i =
    law.transitionScale * orbit.trace k j.succ i
  entry_nonneg : ∀ k, 0 ≤ orbit.entryWeights k
  block_nonneg : ∀ k j, 0 ≤ orbit.blockWeights k j
  entryEq : ∀ i, combination orbit.entryWeights (fun k => orbit.trace k 0 i) =
    orbit.coefficientScale * orbit.prefixRows (Fin.last entry) i
  entry_height : combination orbit.entryWeights orbit.height =
    orbit.coefficientScale * orbit.scale
  block : ∀ k i, combination (orbit.blockWeights k) (fun j => orbit.trace j 0 i) =
    orbit.coefficientScale * orbit.trace k (Fin.last period) i
  block_height : ∀ k, combination (orbit.blockWeights k) orbit.height =
    orbit.coefficientScale * orbit.height k
  early : ∀ j : Fin (entry + 1), 0 < j.val → j.val < entry →
    law.pair orbit.dual (orbit.prefixRows j) ≤ orbit.threshold law
  phases : ∀ k (j : Fin period), law.pair orbit.dual (orbit.trace k j.castSucc) *
    orbit.scale ≤ orbit.threshold law * orbit.height k

/-- Adjacent checked full-source actions determine every point of a trace. -/
private theorem trace_power {law : LawWords n} (valid : law.Valid) (scale : ℤ)
    {steps : ℕ} (trace : Fin (steps + 1) → Fin n → ℤ)
    (checks : ∀ (j : Fin steps) i, law.forward (trace j.castSucc) i =
      law.transitionScale * trace j.succ i)
    (j : Fin (steps + 1)) :
    decode scale (trace j) = power (law.kernel valid) j.val (decode scale (trace 0)) := by
  suffices aux : ∀ (k : ℕ) (hk : k < steps + 1),
      decode scale (trace ⟨k, hk⟩) = power (law.kernel valid) k (decode scale (trace 0)) by
    exact aux j.val j.isLt
  intro k
  induction k with
  | zero => intro hk; rfl
  | succ k ih =>
    intro hk
    let prev : Fin steps := ⟨k, by omega⟩
    have action_eq := law.action_eq valid (scale := scale) (checks prev)
    change action (law.kernel valid) (decode scale (trace ⟨k, by omega⟩)) =
      decode scale (trace ⟨k + 1, hk⟩) at action_eq
    rw [← action_eq, ih (by omega), power]

private theorem decode_sub (scale : ℤ) (x y : Fin n → ℤ) :
    decode scale (fun i => x i - y i) = decode scale x - decode scale y := by
  ext i
  simp only [decode, Pi.sub_apply, Int.cast_sub, sub_div]

private theorem combo_decode {scale coefficientScale value : ℤ}
    (positive : 0 < coefficientScale) (weights words : Fin generators → ℤ)
    (check : combination weights words = coefficientScale * value) :
    (∑ j, ((weights j : ℝ) / coefficientScale) * ((words j : ℝ) / scale)) =
      (value : ℝ) / scale := by
  simp_rw [div_mul_div_comm, ← Int.cast_mul]
  rw [← Finset.sum_div, ← Int.cast_sum]
  change (combination weights words : ℝ) / _ = _
  rw [check, Int.cast_mul, Int.cast_mul]
  exact mul_div_mul_left _ _ (show (coefficientScale : ℝ) ≠ 0 from
    Int.cast_ne_zero.mpr positive.ne')

private theorem decoded_primal {law : LawWords n} (admitted : law.Valid)
    {orbit : OrbitWords n entry period generators} (valid : orbit.Valid law) :
    (law.kernel admitted).IsPoissonWitness (decode orbit.scale orbit.residual)
      (decode orbit.scale orbit.primal) := by
  intro i
  have step := congrFun (law.action_eq admitted (scale := orbit.scale) valid.primal) i
  change (orbit.residual i : ℝ) / orbit.scale =
    (orbit.primal i : ℝ) / orbit.scale - action (law.kernel admitted) (decode orbit.scale orbit.primal) i
  rw [step, decode, valid.residual, Int.cast_sub, sub_div]

private theorem decoded_dual {law : LawWords n} (admitted : law.Valid)
    {orbit : OrbitWords n entry period generators} (valid : orbit.Valid law) :
    (law.adjoint admitted).backward.IsPoissonWitness (decode orbit.scale orbit.residual)
      (decode orbit.scale orbit.dual) := by
  have step := law.backward_eq admitted (scale := orbit.scale) valid.dual
  rw [decode_sub] at step
  intro i
  change decode orbit.scale orbit.residual i =
    decode orbit.scale orbit.dual i - action (law.adjoint admitted).backward (decode orbit.scale orbit.dual) i
  rw [step, Pi.sub_apply, sub_sub_cancel]

/-- Accepted integer comparisons yield an all-horizon variance-rate budget. -/
theorem all_horizons {law : LawWords n} (admitted : law.Valid)
    {orbit : OrbitWords n entry period generators} (valid : orbit.Valid law) :
    ∀ k, 0 < k → normalizedVariance (law.kernel admitted) (decode orbit.scale orbit.residual) k ≤
      (law.kernel admitted).varianceRate (decode orbit.scale orbit.primal) := by
  let K := law.kernel admitted
  let x : (Fin n → ℤ) → Fin n → ℝ := decode orbit.scale
  let z := x (orbit.prefixRows 0)
  let w := x orbit.primal
  let v := x orbit.dual
  let T := sourceAction K
  let coefficient (a : ℤ) := (a : ℝ) / orbit.coefficientScale
  let U (g : Fin generators) : (Fin n → ℝ) × ℝ :=
    (x (orbit.trace g 0), (orbit.height g : ℝ) / orbit.scale)
  have init : action K w = z := law.action_eq admitted valid.primal
  have prefixAction (j : Fin (entry + 1)) : x (orbit.prefixRows j) = power K j.val z :=
    trace_power admitted orbit.scale orbit.prefixRows valid.prefixSteps j
  have generatorAction (g : Fin generators) (j : Fin (period + 1)) :
      x (orbit.trace g j) = power K j.val (x (orbit.trace g 0)) :=
    trace_power admitted orbit.scale (orbit.trace g) (valid.trace g) j
  have hs : (0 : ℝ) < orbit.scale := Int.cast_pos.mpr valid.scale_pos
  have hden : 0 < (law.massScale : ℝ) * orbit.scale * orbit.scale :=
    mul_pos (mul_pos (Int.cast_pos.mpr admitted.massScale_pos) hs) hs
  refine budget_of_block_orbit (I := Fin generators) (entryTime := entry) K (law.adjoint admitted)
    (decoded_primal admitted valid) (decoded_dual admitted valid)
    LinearMap.id T z (fun _ => rfl) init valid.period_pos ?_ ?_
  · intro k positive before
    let j : Fin (entry + 1) := ⟨k, by omega⟩
    rw [init, ← prefixAction j, law.pair_decode, law.pair_decode]
    exact div_le_div_of_nonneg_right (by exact_mod_cast valid.early j positive before) hden.le
  · refine {
      generators := U
      entryCoefficients := fun g => coefficient (orbit.entryWeights g)
      blockCoefficients := fun g j => coefficient (orbit.blockWeights g j)
      entry_nonneg := fun g => div_nonneg (by exact_mod_cast valid.entry_nonneg g)
        (by exact_mod_cast valid.coefficientScale_pos.le)
      block_nonneg := fun g j => div_nonneg (by exact_mod_cast valid.block_nonneg g j)
        (by exact_mod_cast valid.coefficientScale_pos.le)
      entry_eq := ?_
      block_eq := ?_
      residue_safe := ?_ }
    · change ((augment (sourceAction K)) ^ entry) (z, 1) = _
      have atEntry : x (orbit.prefixRows (Fin.last entry)) = power K entry z :=
        prefixAction (Fin.last entry)
      rw [augment_pow_apply, sourceAction_pow_apply, ← atEntry]
      apply Prod.ext
      · funext i
        simpa [ResidualOrbit.combination, U, coefficient, decode, x, Prod.fst_sum,
          Finset.sum_apply, Pi.smul_apply] using
          (combo_decode (scale := orbit.scale) valid.coefficientScale_pos orbit.entryWeights _
            (valid.entryEq i)).symm
      · simpa [ResidualOrbit.combination, U, coefficient, Prod.snd_sum, div_self hs.ne'] using
          (combo_decode (scale := orbit.scale) valid.coefficientScale_pos orbit.entryWeights _
            valid.entry_height).symm
    · intro g
      change ((augment (sourceAction K)) ^ period) (U g) = _
      change ((augment (sourceAction K)) ^ period)
        (x (orbit.trace g 0), (orbit.height g : ℝ) / orbit.scale) = _
      have atBlock : x (orbit.trace g (Fin.last period)) =
          power K period (x (orbit.trace g 0)) := generatorAction g (Fin.last period)
      rw [augment_pow_apply, sourceAction_pow_apply, ← atBlock]
      apply Prod.ext
      · funext i
        simpa [ResidualOrbit.combination, U, coefficient, decode, x, Prod.fst_sum,
          Finset.sum_apply, Pi.smul_apply] using
          (combo_decode (scale := orbit.scale) valid.coefficientScale_pos (orbit.blockWeights g) _
            (valid.block g i)).symm
      · simpa [ResidualOrbit.combination, U, coefficient, Prod.snd_sum] using
          (combo_decode (scale := orbit.scale) valid.coefficientScale_pos (orbit.blockWeights g) _
            (valid.block_height g)).symm
    · intro j g
      change signedOutput K LinearMap.id v (pairing K v (action K w))
        (((augment (sourceAction K)) ^ (j : ℕ))
          (x (orbit.trace g 0), (orbit.height g : ℝ) / orbit.scale)) ≤ 0
      have atPhase : x (orbit.trace g j.castSucc) =
          power K j.val (x (orbit.trace g 0)) := generatorAction g j.castSucc
      rw [augment_pow_apply, sourceAction_pow_apply, ← atPhase,
        signedOutput_apply, LinearMap.id_apply, init, sub_nonpos]
      rw [law.pair_decode, law.pair_decode]
      let D := (law.massScale : ℝ) * orbit.scale * orbit.scale
      change (law.pair orbit.dual (orbit.trace g j.castSucc) : ℝ) / D ≤
        ((orbit.threshold law : ℝ) / D) * ((orbit.height g : ℝ) / orbit.scale)
      rw [← mul_div_mul_right _ D hs.ne', div_mul_div_comm]
      exact div_le_div_of_nonneg_right (by exact_mod_cast valid.phases g j) (mul_pos hden hs).le

/-- The exact rate returned by the checker retains its two denominator factors. -/
theorem rate_eq {law : LawWords n} (admitted : law.Valid)
    {orbit : OrbitWords n entry period generators} (valid : orbit.Valid law) :
    (law.kernel admitted).varianceRate (decode orbit.scale orbit.primal) =
      ((law.pair orbit.primal orbit.primal -
        law.pair (orbit.prefixRows 0) (orbit.prefixRows 0) : ℤ) : ℝ) /
        ((law.massScale : ℝ) * orbit.scale * orbit.scale) := by
  have hseed := law.action_eq admitted (scale := orbit.scale) valid.primal
  simp only [varianceRate_eq, pow_two]
  change pairing (law.kernel admitted) (decode orbit.scale orbit.primal)
      (decode orbit.scale orbit.primal) -
    pairing (law.kernel admitted) (action (law.kernel admitted) (decode orbit.scale orbit.primal))
      (action (law.kernel admitted) (decode orbit.scale orbit.primal)) = _
  rw [hseed, law.pair_decode, law.pair_decode, Int.cast_sub, sub_div]

end OrbitWords

end

end Navier.ObservationCertificates.StationaryReplay
