import Mhd.Bridges.HallLayer.Number

/-! Successful grid checks recover the physical step, aspect bounds and flux units. -/

namespace Mhd.LayerCertificate

open Aeneas Aeneas.Std Result
open Aeneas.Std.core.convert.num
open Mhd.Generated.HallBinding

/-- The time-step equality uses the same denominator as the line certificate.
Each face factor includes its transverse area and the common density unit. -/
structure GeometryValid (g : geometry.Grid) (a : geometry.Factors) : Prop where
  dx : 0 < value g.dx
  dy : 0 < value g.dy
  dz : 0 < value g.dz
  duration : 0 < value g.duration
  numerator : 0 < g.numerator.val
  denominator : 0 < g.denominator.val
  aspect : 0 < g.aspect.val
  step : value g.duration * (2 : ℝ) ^ g.material.val * (2 : ℝ) ^ g.density.val /
    (8 * value g.dx ^ 2) = (g.numerator.val : ℝ) / g.denominator.val
  xy : value g.dx ≤ g.aspect.val * value g.dy
  xz : value g.dx ≤ g.aspect.val * value g.dz
  x : value a.x = value g.dy * value g.dz * (2 : ℝ) ^ g.density.val
  y : value a.y = value g.dz * value g.dx * (2 : ℝ) ^ g.density.val
  z : value a.z = value g.dx * value g.dy * (2 : ℝ) ^ g.density.val
  k : value a.k = (2 : ℝ) ^ g.material.val

private theorem bind_some {α β : Type} {r : Result (Option α)}
    {f : Option α → Result (Option β)} {b : β} (hn : f none = ok none) :
    (do let a ← r; f a) = ok (some b) ↔ ∃ a, r = ok (some a) ∧ f (some a) = ok (some b) := by
  cases r with
  | ok a => cases a <;> simp [hn]
  | fail _ | div => simp

private theorem bind_true {β : Type} {r : Result Bool} {s : Result (Option β)} {b : β} :
    (do let a ← r; if a then s else ok none) = ok (some b) ↔ r = ok true ∧ s = ok (some b) := by
  cases r with
  | ok a => cases a <;> simp
  | fail _ | div => simp

private theorem value_pos {x : number.Number} (h : 0 < x.coefficient.val) : 0 < value x := by
  unfold value
  exact mul_pos (by exact_mod_cast h) (zpow_pos (by norm_num) _)

private theorem value_unit (x : I16) :
    value ⟨1#i128, FromI32I16.from x⟩ = (2 : ℝ) ^ x.val := by
  simp only [value, FromI32I16.from_val_eq, show (1#i128).val = 1 by rfl, Int.cast_one, one_mul]

private theorem value_unsigned {t : UScalarTy} (x : UScalar t) (h : x.val < 2 ^ 32) :
    value ⟨UScalar.hcast .I128 x, 0#i32⟩ = (x.val : ℝ) := by
  have hw : (UScalar.hcast .I128 x).val = (x.val : ℤ) := by
    rw [UScalar.hcast_val_eq, show IScalarTy.I128.numBits = 127 + 1 from rfl]
    apply Arith.Int.bmod_pow2_eq_of_inBounds <;> omega
  simp only [value, hw, Int.cast_natCast, show (0#i32).val = 0 by rfl, zpow_zero, mul_one]

private theorem value_numerator (x : I16) :
    value ⟨FromI128I16.from x, 3#i32⟩ = (x.val : ℝ) * 8 := by
  norm_num [value, show (3#i32).val = 3 by rfl]

private theorem guard_passed {α : Type} {p : Prop} [Decidable p]
    {r : Result (Option α)} {a : α} :
    (if p then ok none else r) = ok (some a) ↔ ¬p ∧ r = ok (some a) := by
  split <;> simp_all

private theorem product_spec {x y z w : number.Number}
    (h : geometry.product x y z = ok (some w)) :
    value w = value x * value y * value z := by
  simp (disch := rfl) only [geometry.product, bind_some] at h
  obtain ⟨_, hxy, hw⟩ := h
  rw [mul_spec hw, mul_spec hxy]

theorem geometry_spec {g : geometry.Grid} {a : geometry.Factors}
    (h : geometry.check g = ok (some a)) : GeometryValid g a := by
  simp only [geometry.check, lift, bind_tc_ok, IScalar.le_equiv,
    UScalar.eq_equiv, show (0#i128).val = 0 by rfl, show (0#i16).val = 0 by rfl,
    show (0#u32).val = 0 by rfl, show (0#u8).val = 0 by rfl] at h
  simp (disch := rfl) only [↓guard_passed, not_le, ↓bind_some, ↓bind_true,
    ok.injEq, Option.some.injEq] at h
  obtain ⟨hdx, hdy, hdz, ht, hp, hq, ha, _, hkf, _, hl, _, hr, hlr, hrl,
    _, hyb, _, hzb, hxy, hxz, _, hx, _, hy, _, hz, rfl⟩ := h
  have dx := value_pos hdx
  have q := Nat.pos_of_ne_zero hq
  have va := value_unsigned g.aspect (show g.aspect.val < 2 ^ 32 by
    have h8 : g.aspect.val < 2 ^ 8 := g.aspect.hmax
    omega)
  refine ⟨dx, value_pos hdy, value_pos hdz, value_pos ht, hp, q, Nat.pos_of_ne_zero ha,
    ?_, ?_, ?_, ?_, ?_, ?_, value_unit _⟩
  · have he := le_antisymm (le_spec hlr) (le_spec hrl)
    rw [mul_spec hl, product_spec hkf, product_spec hr, value_unit, value_unit,
      value_unsigned g.denominator g.denominator.hmax, value_numerator] at he
    rw [div_eq_div_iff (by positivity) (by positivity), he]
    ring
  · simpa only [mul_spec hyb, va] using le_spec hxy
  · simpa only [mul_spec hzb, va] using le_spec hxz
  · simpa only [value_unit] using product_spec hx
  · simpa only [value_unit] using product_spec hy
  · simpa only [value_unit] using product_spec hz

end Mhd.LayerCertificate
