import Navier.FreeSurfaceGeometrySource.Arithmetic

/-! Integer corner bounds for successful calls of the actual Q48 product. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Products

open free_surface.geometry Arithmetic

theorem scale_call : fixed.SCALE = ok 281474976710656#i128 := by
  unfold fixed.SCALE
  rfl

theorem primitive_products {first second returned : Interval}
    (called : fixed.Enclosure.mul first second = ok (.Ok returned)) :
    ∃ p00 p01 p10 p11,
      I128.checked_mul first.lower second.lower = some p00 ∧
      I128.checked_mul first.lower second.upper = some p01 ∧
      I128.checked_mul first.upper second.lower = some p10 ∧
      I128.checked_mul first.upper second.upper = some p11 := by
  cases h00 : I128.checked_mul first.lower second.lower with
  | none =>
    simp [fixed.Enclosure.mul, fixed.checked, lift, h00,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
  | some p00 =>
    cases h01 : I128.checked_mul first.lower second.upper with
    | none =>
      simp [fixed.Enclosure.mul, fixed.checked, lift, h00, h01,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
    | some p01 =>
      cases h10 : I128.checked_mul first.upper second.lower with
      | none =>
        simp [fixed.Enclosure.mul, fixed.checked, lift, h00, h01, h10,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
      | some p10 =>
        cases h11 : I128.checked_mul first.upper second.upper with
        | none =>
          simp [fixed.Enclosure.mul, fixed.checked, lift, h00, h01, h10, h11,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
        | some p11 => exact ⟨p00, p01, p10, p11, rfl, rfl, rfl, rfl⟩

structure Bounds (first second returned : Interval) : Prop where
  lower00 : returned.lower.val * 281474976710656 ≤ first.lower.val*second.lower.val
  lower01 : returned.lower.val * 281474976710656 ≤ first.lower.val*second.upper.val
  lower10 : returned.lower.val * 281474976710656 ≤ first.upper.val*second.lower.val
  lower11 : returned.lower.val * 281474976710656 ≤ first.upper.val*second.upper.val
  upper00 : first.lower.val*second.lower.val ≤ returned.upper.val * 281474976710656
  upper01 : first.lower.val*second.upper.val ≤ returned.upper.val * 281474976710656
  upper10 : first.upper.val*second.lower.val ≤ returned.upper.val * 281474976710656
  upper11 : first.upper.val*second.upper.val ≤ returned.upper.val * 281474976710656

theorem bounds_enclose {first second returned : Interval} {x y : ℝ}
    (left : Contains first x) (right : Contains second y)
    (bounds : Bounds first second returned) : Contains returned (x*y) := by
  have corners := rectangle_between
    (a := (first.lower.val : ℝ)) (b := (first.upper.val : ℝ))
    (c := (second.lower.val : ℝ)) (d := (second.upper.val : ℝ))
    (lower := (returned.lower.val : ℝ) * 281474976710656)
    (upper := (returned.upper.val : ℝ) * 281474976710656)
    left.1 left.2 right.1 right.2
    (by exact_mod_cast bounds.lower00) (by exact_mod_cast bounds.lower01)
    (by exact_mod_cast bounds.lower10) (by exact_mod_cast bounds.lower11)
    (by exact_mod_cast bounds.upper00) (by exact_mod_cast bounds.upper01)
    (by exact_mod_cast bounds.upper10) (by exact_mod_cast bounds.upper11)
  unfold Contains
  norm_num [scale] at corners ⊢
  constructor <;> nlinarith [corners.1, corners.2]

theorem product_bounds {first second returned : Interval}
    (called : fixed.Enclosure.mul first second = ok (.Ok returned)) :
    Bounds first second returned := by
  obtain ⟨p00, p01, p10, p11, h00, h01, h10, h11⟩ := primitive_products called
  obtain ⟨low01, lo01Call, lo01Value⟩ := minimum_value p00 p01
  obtain ⟨low10, lo10Call, lo10Value⟩ := minimum_value low01 p10
  obtain ⟨lower, lo11Call, lo11Value⟩ := minimum_value low10 p11
  obtain ⟨high01, hi01Call, hi01Value⟩ := maximum_value p00 p01
  obtain ⟨high10, hi10Call, hi10Value⟩ := maximum_value high01 p10
  obtain ⟨upper, hi11Call, hi11Value⟩ := maximum_value high10 p11
  have reduced := called
  simp [fixed.Enclosure.mul, fixed.checked, lift, h00, h01, h10, h11,
    Array.index_usize, Array.make, lo01Call, lo10Call, lo11Call,
    hi01Call, hi10Call, hi11Call, scale_call,
    core.result.Result.Insts.CoreOpsTry.branch] at reduced
  cases floorCall : fixed.floor_div lower 281474976710656#i128 with
  | fail error => simp [floorCall] at reduced
  | div => simp [floorCall] at reduced
  | ok result =>
    cases result with
    | Err error =>
      simp [floorCall,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at reduced
    | Ok floored =>
      cases ceilCall : fixed.ceil_div upper 281474976710656#i128 with
      | fail error =>
        simp [floorCall, ceilCall] at reduced
      | div =>
        simp [floorCall, ceilCall] at reduced
      | ok result =>
        cases result with
        | Err error =>
          simp [floorCall, ceilCall,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at reduced
        | Ok ceiling =>
          simp [floorCall, ceilCall] at reduced
          cases reduced
          have lowerBound := (floor_bounds floorCall).2.1
          have upperBound := (ceil_bounds ceilCall).2.1
          have value00 := checked_mul_value h00
          have value01 := checked_mul_value h01
          have value10 := checked_mul_value h10
          have value11 := checked_mul_value h11
          norm_num at lowerBound upperBound
          have low00 : lower.val ≤ p00.val := by
            rw [lo11Value, lo10Value, lo01Value]
            exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
          have low01 : lower.val ≤ p01.val := by
            rw [lo11Value, lo10Value, lo01Value]
            exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
          have low10 : lower.val ≤ p10.val := by
            rw [lo11Value, lo10Value]
            exact (min_le_left _ _).trans (min_le_right _ _)
          have low11 : lower.val ≤ p11.val := by
            rw [lo11Value]
            exact min_le_right _ _
          have high00 : p00.val ≤ upper.val := by
            rw [hi11Value, hi10Value, hi01Value]
            exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
          have high01 : p01.val ≤ upper.val := by
            rw [hi11Value, hi10Value, hi01Value]
            exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
          have high10 : p10.val ≤ upper.val := by
            rw [hi11Value, hi10Value]
            exact (le_max_right _ _).trans (le_max_left _ _)
          have high11 : p11.val ≤ upper.val := by
            rw [hi11Value]
            exact le_max_right _ _
          constructor <;> dsimp only <;> omega

theorem mul_encloses {first second returned : Interval} {x y : ℝ}
    (left : Contains first x) (right : Contains second y)
    (called : fixed.Enclosure.mul first second = ok (.Ok returned)) :
    Contains returned (x*y) := bounds_enclose left right (product_bounds called)

#print axioms primitive_products
#print axioms bounds_enclose
#print axioms product_bounds
#print axioms mul_encloses

end Navier.FreeSurfaceGeometrySource.Products
