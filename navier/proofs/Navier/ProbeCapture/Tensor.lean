import Navier.ProbeCapture.Blend

/-! Convex tensor weights and the range of separately rounded interpolation.
The first coordinate changes fastest in the corner array. -/

namespace Navier.ProbeCapture

open Aeneas Aeneas.Std Result WP NavierProbeCapture interpolate
open Navier.ExactSumCapture (Storage realValue)

set_option autoImplicit false
noncomputable section

abbrev W := AxisWeight U64

def low : W → ℝ
  | .FromLow t => 1 - decoded t
  | .FromHigh t => decoded t

def high : W → ℝ
  | .FromLow t => decoded t
  | .FromHigh t => 1 - decoded t

def weights (x : W) := [low x, high x]

def product (xs ys : List ℝ) := ys.flatMap fun y => xs.map (· * y)

def coefficients (x y : W) (z : Option W) :=
  let xy := product (weights x) (weights y)
  match z with
  | none => xy
  | some w => product xy (weights w)

def Convex (xs : List ℝ) := (∀ x ∈ xs, 0 ≤ x) ∧ xs.sum = 1

theorem weights_convex {x : W} (hx : Valid x) : Convex (weights x) := by
  cases x <;> simp [Valid, ScaledWeight, Convex, weights, low, high] at hx ⊢ <;>
    constructor <;> linarith

private theorem product_convex {xs ys : List ℝ} (hx : Convex xs) (hy : Convex ys) :
    Convex (product xs ys) := by
  constructor
  · intro p mem
    obtain ⟨y, my, mp⟩ := List.mem_flatMap.mp mem
    obtain ⟨x, mx, rfl⟩ := List.mem_map.mp mp
    exact mul_nonneg (hx.1 x mx) (hy.1 y my)
  · have eq (zs : List ℝ) : (product xs zs).sum = zs.sum := by
      induction zs with
      | nil => rfl
      | cons z zs ih =>
        have block : (xs.map (· * z)).sum = z := by
          have scale (vs : List ℝ) : (vs.map (· * z)).sum = vs.sum * z := by
            induction vs with
            | nil => simp
            | cons v vs step => simp only [List.map_cons, List.sum_cons, step, add_mul]
          rw [scale, hx.2, one_mul]
        simp only [product, List.flatMap_cons, List.sum_append, block, List.sum_cons] at ih ⊢
        rw [ih]
    exact (eq ys).trans hy.2

theorem coefficients_convex {x y : W} {z : Option W} (hx : Valid x) (hy : Valid y)
    (hz : ∀ w ∈ z, Valid w) : Convex (coefficients x y z) := by
  have xy := product_convex (weights_convex hx) (weights_convex hy)
  cases z with
  | none => exact xy
  | some w => exact product_convex xy (weights_convex (hz w rfl))

abbrev callback (s : Storage) := fun p : U64 × U64 × U64 => blend s p.1 p.2.1 p.2.2

theorem axis_spec {lo hi : ℝ} {p : Prop} {a b : U64} {x : W} (s : Storage) (hx : Valid x)
    (ha : Inside lo hi (p ∧ low x ≠ 0) a) (hb : Inside lo hi (p ∧ high x ≠ 0) b) :
    axis cp (BuiltinFn _ _) x a b (callback s) ⦃ w => Inside lo hi p w ⦄ := by
  cases x with
  | FromLow t =>
    simp only [low, high, sub_ne_zero, ne_comm (a := (1:ℝ))] at ha hb
    exact blend_spec s hx ha hb
  | FromHigh t =>
    simp only [low, high, sub_ne_zero, ne_comm (a := (1:ℝ))] at ha hb
    exact blend_spec s hx hb ha

def Plane (lo hi : ℝ) (p : Prop) (x y : W) (a b c d : U64) : Prop :=
  Inside lo hi ((p ∧ low y ≠ 0) ∧ low x ≠ 0) a ∧
  Inside lo hi ((p ∧ low y ≠ 0) ∧ high x ≠ 0) b ∧
  Inside lo hi ((p ∧ high y ≠ 0) ∧ low x ≠ 0) c ∧
  Inside lo hi ((p ∧ high y ≠ 0) ∧ high x ≠ 0) d

theorem plane_spec {lo hi : ℝ} {p : Prop} {a b c d : U64} {x y : W} (s : Storage)
    (hx : Valid x) (hy : Valid y) (corners : Plane lo hi p x y a b c d) :
    plane cp (BuiltinFn _ _) x y (Std.Array.make 4#usize [a,b,c,d]) (callback s)
      ⦃ w => Inside lo hi p w ⦄ := by
  obtain ⟨ha, hb, hc, hd⟩ := corners
  obtain ⟨u, lhs, hu⟩ := spec_imp_exists (axis_spec s hx ha hb)
  obtain ⟨v, rhs, hv⟩ := spec_imp_exists (axis_spec s hx hc hd)
  change (do
    let u ← axis cp (BuiltinFn _ _) x a b (callback s)
    let v ← axis cp (BuiltinFn _ _) x c d (callback s)
    axis cp (BuiltinFn _ _) y u v (callback s)) ⦃ w => Inside lo hi p w ⦄
  simp only [lhs, rhs, bind_tc_ok]
  exact axis_spec s hy hu hv

def Corners (lo hi : ℝ) (x y : W) (a b c d e f g h : U64) : Option W → Prop
  | none => Plane lo hi True x y a b c d
  | some z => Plane lo hi (True ∧ low z ≠ 0) x y a b c d ∧
      Plane lo hi (True ∧ high z ≠ 0) x y e f g h

theorem tensor_spec {lo hi : ℝ} {a b c d e f g h : U64} {x y : W} {z : Option W}
    (s : Storage) (hx : Valid x) (hy : Valid y) (hz : ∀ w ∈ z, Valid w)
    (corners : Corners lo hi x y a b c d e f g h z) :
    tensor cp (BuiltinFn _ _) x y z (Std.Array.make 8#usize [a,b,c,d,e,f,g,h]) (callback s)
      ⦃ w => Finite w ∧ lo ≤ realValue w ∧ realValue w ≤ hi ⦄ := by
  suffices result : tensor cp (BuiltinFn _ _) x y z
      (Std.Array.make 8#usize [a,b,c,d,e,f,g,h]) (callback s) ⦃ w => Inside lo hi True w ⦄ by
    simpa only [Inside, true_implies] using result
  cases z with
  | none =>
    obtain ⟨u, lhs, hu⟩ := spec_imp_exists (plane_spec s hx hy
      (show Plane lo hi True x y a b c d from corners))
    change (do
      let v ← plane cp (BuiltinFn _ _) x y (Std.Array.make 4#usize [a,b,c,d]) (callback s)
      ok v) ⦃ w => Inside lo hi True w ⦄
    rw [lhs, bind_tc_ok, spec_ok]
    exact hu
  | some z =>
    rw [Corners] at corners
    obtain ⟨u, lhs, hu⟩ := spec_imp_exists (plane_spec s hx hy corners.1)
    obtain ⟨v, rhs, hv⟩ := spec_imp_exists (plane_spec s hx hy corners.2)
    change (do
      let u ← plane cp (BuiltinFn _ _) x y (Std.Array.make 4#usize [a,b,c,d]) (callback s)
      let v ← plane cp (BuiltinFn _ _) x y (Std.Array.make 4#usize [e,f,g,h]) (callback s)
      axis cp (BuiltinFn _ _) z u v (callback s)) ⦃ w => Inside lo hi True w ⦄
    simp only [lhs, rhs, bind_tc_ok]
    exact axis_spec s (hz z rfl) hu hv

end
/-- info: 'Navier.ProbeCapture.coefficients_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coefficients_convex

/-- info: 'Navier.ProbeCapture.tensor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tensor_spec

end Navier.ProbeCapture
