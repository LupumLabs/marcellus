import Mhd.Generated.RankOneKypWideWitness
import Mhd.Bridges.RankOneKypScalarArithmetic
import Mhd.Bridges.WideWitnessDenominators

/-! Primitive success equations used to interpret the extracted checker over the reals. -/

namespace Mhd.RankOneKypWideWitness

open Aeneas Aeneas.Std Result
open Mhd.Generated.RankOneKypWideWitness.wide_witness
open Mhd.Generated.RankOneKypWideWitness.grid_witness.kernel

/-- Each accepted wide arithmetic operation has its usual real value. The bridge
instantiates these equations from the verified signed-limb integer model. -/
structure Arithmetic where
  val : limbs.Int → ℝ
  from_i128 {a : I128} {z : limbs.Int} : limbs.from_i128 a = ok z → val z = a.val
  neg {a z : limbs.Int} : limbs.neg a = ok z → val z = -val a
  add {a b z : limbs.Int} : limbs.add a b = ok (some z) → val z = val a + val b
  sub {a b z : limbs.Int} : limbs.sub a b = ok (some z) → val z = val a - val b
  mul {a b z : limbs.Int} : limbs.mul a b = ok (some z) → val z = val a * val b
  positive {a : limbs.Int} : limbs.positive a = ok true → 0 < val a

theorem bind_run {α β : Type} {act : Result α} {next : α → Result β} {out : β} :
    (do let a ← act; next a) = ok out ↔ ∃ a, act = ok a ∧ next a = ok out := by
  refine ⟨RankOneKypWitnessArithmetic.bind_eq_ok, ?_⟩
  rintro ⟨a, ha, h⟩
  simpa only [ha, bind_tc_ok] using h

theorem bind_option_ok {α β : Type} {act : Result (Option α)} {next : Option α → Result β}
    {out : β} (hf : next none ≠ ok out) :
    (do let r ← act; next r) = ok out ↔
      ∃ a, act = ok (some a) ∧ next (some a) = ok out := by
  rw [bind_run]
  constructor
  · rintro ⟨_ | a, hr, hs⟩
    · exact (hf hs).elim
    · exact ⟨a, hr, hs⟩
  · rintro ⟨a, hr, hs⟩
    exact ⟨some a, hr, hs⟩

theorem bind_some {α β : Type} {act : Result (Option α)} {next : Option α → Result (Option β)}
    {out : β} (hf : next none = ok none) :
    (do let r ← act; next r) = ok (some out) ↔
      ∃ a, act = ok (some a) ∧ next (some a) = ok (some out) :=
  bind_option_ok (by rw [hf]; simp)

structure Domain (w : Witness) : Prop where
  storage_den : 0 < (w.u_den.val : ℝ)
  skew_den : 0 < (w.skew_den.val : ℝ)
  t_den : 0 < (w.t.den.val : ℝ)
  w_den : 0 < (w.w.den.val : ℝ)
  rho_den : 0 < (w.rho.den.val : ℝ)
  margin_den : 0 < (w.margin.den.val : ℝ)
  t_gap : (w.t.den.val : ℝ) < w.t.num.val
  t_upper : 3 * (w.t.num.val : ℝ) < 4 * w.t.den.val
  w_pos : 0 < (w.w.num.val : ℝ)
  rho_lower : (w.rho.den.val : ℝ) < w.rho.num.val
  rho_upper : 5 * (w.rho.num.val : ℝ) < 7 * w.rho.den.val
  margin_pos : 0 < (w.margin.num.val : ℝ)

end Mhd.RankOneKypWideWitness
