import Navier.Channel3.Certificate.WallProjection

/-! The two actual stage formulas in counted weighted coordinates. -/

open Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.StageAlgebra

open FaceTable PressureGraph
noncomputable section

inductive Method where
  | backwardEuler | radau
  deriving DecidableEq

abbrev count : Method → Nat | .backwardEuler => 1 | .radau => 2
abbrev Stages (method : Method) (grid : ChannelLayout3) := Fin (count method) → Faces grid → ℝ
abbrev Pressures (method : Method) (grid : ChannelLayout3) := Fin (count method) → Cells grid → ℝ

def weight (method : Method) (stage : Fin (count method)) : ℝ :=
  match method with | .backwardEuler => 1 | .radau => if stage.val = 0 then 3 / 4 else 1 / 4

def minimumWeight : Method → ℝ | .backwardEuler => 1 | .radau => 1 / 4

theorem weight_positive (method : Method) (stage : Fin (count method)) : 0 < weight method stage := by
  cases method <;> fin_cases stage <;> norm_num [weight]

theorem minimum_positive (method : Method) : 0 < minimumWeight method := by
  cases method <;> norm_num [minimumWeight]

theorem minimum_le (method : Method) (stage : Fin (count method)) : minimumWeight method ≤ weight method stage := by
  cases method <;> fin_cases stage <;> norm_num [minimumWeight, weight]

def weighted (method : Method) (q : Fin (count method) → ℝ) : ℝ := ∑ stage, weight method stage * q stage

theorem be_weighted (q : Fin 1 → ℝ) : weighted .backwardEuler q = q 0 := by
  simp [weighted, weight]

theorem radau_weighted (q : Fin 2 → ℝ) : weighted .radau q = 3 / 4 * q 0 + 1 / 4 * q 1 := by
  simp [weighted, weight, Fin.sum_univ_two]
def stagePair (method : Method) (grid : ChannelLayout3) (u v : Stages method grid) : ℝ :=
  weighted method (fun stage => pair grid (u stage) (v stage))
def stageSquared (method : Method) (grid : ChannelLayout3) (u : Stages method grid) : ℝ :=
  weighted method (fun stage => squaredNorm grid (u stage))
def stageNorm (method : Method) (grid : ChannelLayout3) (u : Stages method grid) : ℝ := Real.sqrt (stageSquared method grid u)

theorem stage_nonnegative (method : Method) (grid : ChannelLayout3) (u : Stages method grid) :
    0 ≤ stageSquared method grid u := by
  exact sum_nonneg (fun stage (_ : stage ∈ (univ : Finset (Fin (count method)))) =>
    mul_nonneg (le_of_lt (weight_positive method stage)) (squared_nonnegative grid (u stage)))

abbrev Vector (method : Method) (grid : ChannelLayout3) := EuclideanSpace ℝ (Fin (count method) × Faces grid)

def pack (method : Method) (grid : ChannelLayout3) (u : Stages method grid) : Vector method grid :=
  WithLp.toLp 2 (fun index => Real.sqrt (weight method index.1) * u index.1 index.2)

def unpack (method : Method) (grid : ChannelLayout3) (u : Vector method grid) : Stages method grid :=
  fun stage face => u (stage, face) / Real.sqrt (weight method stage)

theorem unpack_pack (method : Method) (grid : ChannelLayout3) (u : Stages method grid) :
    unpack method grid (pack method grid u) = u := by
  funext stage face
  change Real.sqrt (weight method stage) * u stage face / Real.sqrt (weight method stage) = _
  have nonzero := ne_of_gt (Real.sqrt_pos.mpr (weight_positive method stage))
  field_simp

theorem pack_unpack (method : Method) (grid : ChannelLayout3) (u : Vector method grid) :
    pack method grid (unpack method grid u) = u := by
  ext index
  change Real.sqrt (weight method index.1) * (u (index.1, index.2) / Real.sqrt (weight method index.1)) = u index
  have nonzero := ne_of_gt (Real.sqrt_pos.mpr (weight_positive method index.1))
  field_simp

def packEquiv (method : Method) (grid : ChannelLayout3) : Stages method grid ≃ₗ[ℝ] Vector method grid where
  toFun := pack method grid
  invFun := unpack method grid
  left_inv := unpack_pack method grid
  right_inv := pack_unpack method grid
  map_add' u v := by
    ext index
    simp only [PiLp.add_apply, pack, PiLp.toLp_apply, Pi.add_apply]
    ring
  map_smul' t u := by
    ext index
    simp only [PiLp.smul_apply, pack, PiLp.toLp_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem pack_squared (method : Method) (grid : ChannelLayout3) (u : Stages method grid) :
    ‖pack method grid u‖ ^ 2 = stageSquared method grid u := by
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ index : Fin (count method) × Faces grid,
    (Real.sqrt (weight method index.1) * u index.1 index.2) ^ 2) = _
  simp only [Fintype.sum_prod_type, mul_pow, Real.sq_sqrt (le_of_lt (weight_positive method _)),
    stageSquared, weighted, squaredNorm, mul_sum]

theorem pack_norm (method : Method) (grid : ChannelLayout3) (u : Stages method grid) :
    ‖pack method grid u‖ = stageNorm method grid u := by
  rw [stageNorm, ← pack_squared, Real.sqrt_sq (norm_nonneg _)]

theorem pack_pair (method : Method) (grid : ChannelLayout3) (u v : Stages method grid) :
    inner ℝ (pack method grid u) (pack method grid v) = stagePair method grid u v := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  change (∑ index : Fin (count method) × Faces grid,
    (Real.sqrt (weight method index.1) * v index.1 index.2) *
      (Real.sqrt (weight method index.1) * u index.1 index.2)) = _
  simp only [Fintype.sum_prod_type, stagePair, weighted, pair, mul_sum]
  apply sum_congr rfl
  intro stage _
  apply sum_congr rfl
  intro face _
  have square := Real.sq_sqrt (le_of_lt (weight_positive method stage))
  calc
    _ = Real.sqrt (weight method stage) ^ 2 * (u stage face * v stage face) := by ring
    _ = _ := by rw [square]

theorem norm_nonnegative (method : Method) (grid : ChannelLayout3) (u : Stages method grid) : 0 ≤ stageNorm method grid u := Real.sqrt_nonneg _

theorem norm_squared (method : Method) (grid : ChannelLayout3) (u : Stages method grid) :
    stageNorm method grid u ^ 2 = stageSquared method grid u := Real.sq_sqrt (stage_nonnegative method grid u)

theorem norm_add (method : Method) (grid : ChannelLayout3) (u v : Stages method grid) :
    stageNorm method grid (u + v) ≤ stageNorm method grid u + stageNorm method grid v := by
  simp only [← pack_norm, ← show ∀ w, packEquiv method grid w = pack method grid w from fun _ => rfl, map_add]
  exact norm_add_le _ _

theorem norm_smul (method : Method) (grid : ChannelLayout3) (t : ℝ) (u : Stages method grid) :
    stageNorm method grid (t • u) = |t| * stageNorm method grid u := by
  have identity := (packEquiv method grid).map_smul t u
  change pack method grid (t • u) = t • pack method grid u at identity
  rw [← pack_norm, identity, _root_.norm_smul, Real.norm_eq_abs, pack_norm]

theorem norm_zero (method : Method) (grid : ChannelLayout3) : stageNorm method grid 0 = 0 := by
  rw [← pack_norm]
  change ‖packEquiv method grid 0‖ = 0
  rw [map_zero, _root_.norm_zero]

theorem stage_cauchy (method : Method) (grid : ChannelLayout3) (u v : Stages method grid) :
    |stagePair method grid u v| ≤ stageNorm method grid u * stageNorm method grid v := by
  rw [← pack_pair, ← pack_norm, ← pack_norm]
  exact abs_real_inner_le_norm _ _

theorem component_squared (method : Method) (grid : ChannelLayout3) (u : Stages method grid)
    (stage : Fin (count method)) : weight method stage * squaredNorm grid (u stage) ≤ stageSquared method grid u :=
  single_le_sum (fun i (_ : i ∈ (univ : Finset (Fin (count method)))) =>
    mul_nonneg (le_of_lt (weight_positive method i)) (squared_nonnegative grid _)) (mem_univ stage)

theorem component_norm (method : Method) (grid : ChannelLayout3) (u : Stages method grid)
    (stage : Fin (count method)) :
    countedNorm grid (u stage) ≤ stageNorm method grid u / Real.sqrt (weight method stage) := by
  have positive := Real.sqrt_pos.mpr (weight_positive method stage)
  apply (le_div_iff₀ positive).mpr
  apply (sq_le_sq₀ (mul_nonneg (counted_nonnegative grid _) positive.le) (norm_nonnegative method grid u)).mp
  rw [mul_pow, counted_squared, Real.sq_sqrt (le_of_lt (weight_positive method stage)), norm_squared]
  simpa only [mul_comm] using component_squared method grid u stage

def stageD (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (c : Axis3 → ℝ≥0) :
    Stages method grid →ₗ[ℝ] (Fin (count method) → Cells grid → ℝ) where
  toFun u stage := divergenceMap grid admitted c (u stage)
  map_add' u v := by funext stage; exact (divergenceMap grid admitted c).map_add _ _
  map_smul' t u := by funext stage; exact (divergenceMap grid admitted c).map_smul t _

def Solenoidal (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (c : Axis3 → ℝ≥0) :
    Submodule ℝ (Vector method grid) :=
  ((stageD method grid admitted c).comp (packEquiv method grid).symm.toLinearMap).ker

theorem solenoidal_iff (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x : Vector method grid) :
    x ∈ Solenoidal method grid admitted c ↔
      ∀ stage, SourceSolenoidal grid admitted c (unpack method grid x stage) := by
  change (fun stage => divergenceMap grid admitted c (unpack method grid x stage)) = 0 ↔ _
  constructor
  · intro zero stage cell
    exact congrFun (congrFun zero stage) cell
  · intro zero
    funext stage cell
    exact zero stage cell

abbrev RootSpace (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (c : Axis3 → ℝ≥0) :=
  Solenoidal method grid admitted c

def decode (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (c : Axis3 → ℝ≥0) :
    RootSpace method grid admitted c →ₗ[ℝ] Stages method grid :=
  (packEquiv method grid).symm.toLinearMap.comp (Solenoidal method grid admitted c).subtype

theorem decode_closed (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x : RootSpace method grid admitted c) (stage : Fin (count method)) :
    SourceSolenoidal grid admitted c (decode method grid admitted c x stage) :=
  (solenoidal_iff method grid admitted c x.val).mp x.property stage

theorem decode_norm (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x : RootSpace method grid admitted c) :
    stageNorm method grid (decode method grid admitted c x) = ‖x‖ := by
  rw [← pack_norm]
  change ‖pack method grid (unpack method grid x.val)‖ = _
  rw [pack_unpack]
  rfl

theorem decode_pair (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x y : RootSpace method grid admitted c) :
    stagePair method grid (decode method grid admitted c x) (decode method grid admitted c y) = inner ℝ x y := by
  rw [← pack_pair]
  change inner ℝ (pack method grid (unpack method grid x.val)) (pack method grid (unpack method grid y.val)) = _
  rw [pack_unpack, pack_unpack]
  rfl

theorem decode_injective (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) : Function.Injective (decode method grid admitted c) := by
  intro x y same
  apply Subtype.ext
  have packed := congrArg (pack method grid) same
  change pack method grid (unpack method grid x.val) = pack method grid (unpack method grid y.val) at packed
  simpa only [pack_unpack] using packed

def liftMap (method : Method) (grid : ChannelLayout3) (A : (Faces grid → ℝ) →ₗ[ℝ] (Faces grid → ℝ)) :
    Stages method grid →ₗ[ℝ] Stages method grid where
  toFun u stage := A (u stage)
  map_add' u v := by funext stage; exact A.map_add _ _
  map_smul' t u := by funext stage; exact A.map_smul t _

theorem norm_le_bounds (method : Method) (grid : ChannelLayout3) (u : Stages method grid)
    (bounds : Fin (count method) → ℝ) (nonnegative : ∀ stage, 0 ≤ bounds stage)
    (check : ∀ stage, countedNorm grid (u stage) ≤ bounds stage) :
    stageNorm method grid u ≤ Real.sqrt (weighted method (fun stage => bounds stage ^ 2)) := by
  apply Real.sqrt_le_sqrt
  unfold stageSquared weighted
  apply sum_le_sum
  intro stage _
  apply mul_le_mul_of_nonneg_left _ (le_of_lt (weight_positive method stage))
  change squaredNorm grid (u stage) ≤ bounds stage ^ 2
  rw [← counted_squared]
  exact (sq_le_sq₀ (counted_nonnegative grid _) (nonnegative stage)).mpr (check stage)

theorem norm_lift_bound (method : Method) (grid : ChannelLayout3)
    (A : (Faces grid → ℝ) →ₗ[ℝ] (Faces grid → ℝ)) (factor : ℝ) (nonnegative : 0 ≤ factor)
    (bound : ∀ u, countedNorm grid (A u) ≤ factor * countedNorm grid u) (u : Stages method grid) :
    stageNorm method grid (liftMap method grid A u) ≤ factor * stageNorm method grid u := by
  apply (sq_le_sq₀ (norm_nonnegative method grid _) (mul_nonneg nonnegative (norm_nonnegative method grid u))).mp
  rw [norm_squared, mul_pow, norm_squared]
  change (∑ stage, weight method stage * squaredNorm grid (A (u stage))) ≤
    factor ^ 2 * ∑ stage, weight method stage * squaredNorm grid (u stage)
  rw [mul_sum]
  apply sum_le_sum
  intro stage _
  have squared := pow_le_pow_left₀ (counted_nonnegative grid (A (u stage))) (bound (u stage)) 2
  rw [mul_pow, counted_squared, counted_squared] at squared
  nlinarith [mul_le_mul_of_nonneg_left squared (le_of_lt (weight_positive method stage))]

theorem norm_stage_bound (method : Method) (grid : ChannelLayout3) (u v : Stages method grid)
    (factor : ℝ) (nonnegative : 0 ≤ factor)
    (bound : ∀ stage, countedNorm grid (v stage) ≤ factor * countedNorm grid (u stage)) :
    stageNorm method grid v ≤ factor * stageNorm method grid u := by
  apply (sq_le_sq₀ (norm_nonnegative method grid _) (mul_nonneg nonnegative (norm_nonnegative method grid u))).mp
  rw [norm_squared, mul_pow, norm_squared]
  change (∑ stage, weight method stage * squaredNorm grid (v stage)) ≤
    factor ^ 2 * ∑ stage, weight method stage * squaredNorm grid (u stage)
  rw [mul_sum]
  apply sum_le_sum
  intro stage _
  have squared := pow_le_pow_left₀ (counted_nonnegative grid (v stage)) (bound stage) 2
  rw [mul_pow, counted_squared, counted_squared] at squared
  nlinarith [mul_le_mul_of_nonneg_left squared (le_of_lt (weight_positive method stage))]

theorem component_minimum (method : Method) (grid : ChannelLayout3) (u : Stages method grid)
    (stage : Fin (count method)) :
    countedNorm grid (u stage) ≤ stageNorm method grid u / Real.sqrt (minimumWeight method) := by
  have first := component_norm method grid u stage
  have roots := Real.sqrt_le_sqrt (minimum_le method stage)
  exact first.trans (div_le_div_of_nonneg_left (norm_nonnegative method grid u)
    (Real.sqrt_pos.mpr (minimum_positive method)) roots)

def project (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) : Stages method grid →ₗ[ℝ] RootSpace method grid admitted c :=
  ((packEquiv method grid).toLinearMap.comp (liftMap method grid (Projection.P grid admitted c positive))).codRestrict
    (Solenoidal method grid admitted c) (fun u =>
      (solenoidal_iff method grid admitted c _).mpr (by
        change ∀ stage, SourceSolenoidal grid admitted c
          (unpack method grid (pack method grid (liftMap method grid (Projection.P grid admitted c positive) u)) stage)
        rw [unpack_pack]
        exact fun stage => Projection.P_source_solenoidal grid admitted c positive (u stage)))

theorem decode_project (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (u : Stages method grid) :
    decode method grid admitted c (project method grid admitted c positive u) =
      liftMap method grid (Projection.P grid admitted c positive) u := unpack_pack method grid _

def timeEntry (method : Method) (dt : ℝ) (i j : Fin (count method)) : ℝ :=
  match method with
  | .backwardEuler => 1 / dt
  | .radau => if i.val = 0 then (if j.val = 0 then 3 else 1) / (2 * dt)
    else (if j.val = 0 then -9 else 5) / (2 * dt)

def timeLinear (method : Method) (grid : ChannelLayout3) (dt : ℝ) : Stages method grid →ₗ[ℝ] Stages method grid where
  toFun u i face := ∑ j, timeEntry method dt i j * u j face
  map_add' u v := by funext stage face; simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' t u := by funext stage face; simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_sum, RingHom.id_apply]

theorem timeLinear_apply (method : Method) (grid : ChannelLayout3) (dt : ℝ) (u : Stages method grid)
    (stage : Fin (count method)) (face : Faces grid) :
    timeLinear method grid dt u stage face = ∑ j, timeEntry method dt stage j * u j face := rfl

theorem be_time (grid : ChannelLayout3) (dt : ℝ) (u : Stages .backwardEuler grid) (face : Faces grid) :
    timeLinear .backwardEuler grid dt u 0 face = (1 / dt) * u 0 face := by
  change (∑ j : Fin 1, (1 / dt) * u j face) = _
  rw [Fin.sum_univ_one]

theorem radau_time_first (grid : ChannelLayout3) (dt : ℝ) (u : Stages .radau grid) (face : Faces grid) :
    timeLinear .radau grid dt u 0 face = (3 * u 0 face + u 1 face) / (2 * dt) := by
  change (∑ j : Fin 2, (if j.val = 0 then 3 else 1) / (2 * dt) * u j face) = _
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
  ring

theorem radau_time_second (grid : ChannelLayout3) (dt : ℝ) (u : Stages .radau grid) (face : Faces grid) :
    timeLinear .radau grid dt u 1 face = (-9 * u 0 face + 5 * u 1 face) / (2 * dt) := by
  change (∑ j : Fin 2, (if j.val = 0 then -9 else 5) / (2 * dt) * u j face) = _
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
  ring

def sourceTerm (method : Method) (grid : ChannelLayout3) (dt : ℝ) (old : Faces grid → ℝ) : Stages method grid :=
  fun i face => match method with
  | .backwardEuler => -old face / dt
  | .radau => if i.val = 0 then -2 * old face / dt else 2 * old face / dt

def derivative (method : Method) (grid : ChannelLayout3) (dt : ℝ) (old : Faces grid → ℝ) (u : Stages method grid) :
    Stages method grid := timeLinear method grid dt u + sourceTerm method grid dt old

theorem be_derivative (grid : ChannelLayout3) (dt : ℝ) (old : Faces grid → ℝ) (u : Stages .backwardEuler grid)
    (face : Faces grid) : derivative .backwardEuler grid dt old u 0 face = (u 0 face - old face) / dt := by
  change timeLinear .backwardEuler grid dt u 0 face + (-old face / dt) = _
  rw [be_time]
  ring

theorem radau_derivative (grid : ChannelLayout3) (dt : ℝ) (old : Faces grid → ℝ) (u : Stages .radau grid)
    (stage : Fin 2) (face : Faces grid) :
    derivative .radau grid dt old u stage face = RadauWork.derivative dt old u stage face := by
  fin_cases stage
  · change timeLinear .radau grid dt u 0 face + (-2 * old face / dt) =
      (3 * u 0 face + u 1 face - 4 * old face) / (2 * dt)
    rw [radau_time_first]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · change timeLinear .radau grid dt u 1 face + 2 * old face / dt =
      (-9 * u 0 face + 5 * u 1 face + 4 * old face) / (2 * dt)
    rw [radau_time_second]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

theorem time_pair_faces (method : Method) (grid : ChannelLayout3) (dt : ℝ) (u : Stages method grid) :
    stagePair method grid u (timeLinear method grid dt u) =
      ∑ face, weighted method (fun stage => u stage face * timeLinear method grid dt u stage face) := by
  simp only [stagePair, weighted, pair, mul_sum]
  exact sum_comm

theorem radau_time_density (grid : ChannelLayout3) (dt : ℝ) (u : Stages .radau grid) (face : Faces grid) :
    weighted .radau (fun stage => u stage face * timeLinear .radau grid dt u stage face) =
      weighted .radau (fun stage => u stage face ^ 2) / dt +
        3 / (8 * dt) * (u 0 face - u 1 face) ^ 2 := by
  rw [radau_weighted, radau_weighted]
  rw [radau_time_first, radau_time_second]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem time_coercivity (method : Method) (grid : ChannelLayout3) (dt : ℝ) (positive : 0 < dt) (u : Stages method grid) :
    (1 / dt) * stageSquared method grid u ≤ stagePair method grid u (timeLinear method grid dt u) := by
  rw [time_pair_faces]
  have squared : stageSquared method grid u = ∑ face, weighted method (fun stage => u stage face ^ 2) := by
    simp only [stageSquared, squaredNorm, weighted, mul_sum]
    exact sum_comm
  rw [squared, mul_sum]
  apply sum_le_sum
  intro face _
  cases method with
  | backwardEuler =>
    rw [be_weighted, be_weighted]
    rw [be_time]
    exact le_of_eq (by ring)
  | radau => rw [radau_time_density]; have nonnegative : 0 ≤ 3 / (8 * dt) * (u 0 face - u 1 face) ^ 2 := by positivity
             simp only [div_eq_mul_inv, one_mul] at *
             nlinarith

theorem timeLinear_stage (method : Method) (grid : ChannelLayout3) (dt : ℝ) (u : Stages method grid)
    (stage : Fin (count method)) : timeLinear method grid dt u stage = ∑ j, timeEntry method dt stage j • u j := by
  funext face
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

theorem time_lift_commute (method : Method) (grid : ChannelLayout3) (dt : ℝ)
    (A : (Faces grid → ℝ) →ₗ[ℝ] (Faces grid → ℝ)) (u : Stages method grid) :
    liftMap method grid A (timeLinear method grid dt u) = timeLinear method grid dt (liftMap method grid A u) := by
  funext stage
  change A (timeLinear method grid dt u stage) = _
  rw [timeLinear_stage, map_sum]
  simp only [map_smul]
  rw [timeLinear_stage]
  rfl

theorem project_norm (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (u : Stages method grid) :
    ‖project method grid admitted c positive u‖ ≤ stageNorm method grid u := by
  rw [← decode_norm, decode_project]
  simpa only [one_mul] using norm_lift_bound method grid (Projection.P grid admitted c positive) 1
    (by norm_num) (fun v => by simpa only [one_mul] using Projection.P_nonincreasing grid admitted c positive v) u

theorem radau_time_square_density (grid : ChannelLayout3) (dt : ℝ) (u : Stages .radau grid) (face : Faces grid) :
    weighted .radau (fun stage => timeLinear .radau grid dt u stage face ^ 2) +
      (3 * u 0 face ^ 2 + 9 / 4 * (u 0 face + u 1 face) ^ 2) / dt ^ 2 =
        (4 / dt) ^ 2 * weighted .radau (fun stage => u stage face ^ 2) := by
  rw [radau_weighted, radau_weighted, radau_time_first, radau_time_second]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem time_norm (method : Method) (grid : ChannelLayout3) (dt : ℝ) (positive : 0 < dt) (u : Stages method grid) :
    stageNorm method grid (timeLinear method grid dt u) ≤ (4 / dt) * stageNorm method grid u := by
  apply (sq_le_sq₀ (norm_nonnegative method grid _) (mul_nonneg (by positivity) (norm_nonnegative method grid u))).mp
  rw [norm_squared, mul_pow, norm_squared]
  have sumSquares (w : Stages method grid) : stageSquared method grid w =
      ∑ face, weighted method (fun stage => w stage face ^ 2) := by
    simp only [stageSquared, squaredNorm, weighted, mul_sum]
    exact sum_comm
  rw [sumSquares, sumSquares, mul_sum]
  apply sum_le_sum
  intro face _
  cases method with
  | backwardEuler =>
    rw [be_weighted, be_weighted, be_time]
    have scalar : (1 / dt : ℝ) ^ 2 ≤ (4 / dt) ^ 2 := by
      simp only [div_pow, one_pow]
      exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg dt)
    nlinarith [mul_le_mul_of_nonneg_right scalar (sq_nonneg (u 0 face))]
  | radau =>
    have exactIdentity := radau_time_square_density grid dt u face
    have extra : 0 ≤ (3 * u 0 face ^ 2 + 9 / 4 * (u 0 face + u 1 face) ^ 2) / dt ^ 2 := by positivity
    linarith

end
end Navier.Channel3.Certificate.StageAlgebra
