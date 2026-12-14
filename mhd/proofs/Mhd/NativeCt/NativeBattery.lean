import Mhd.NativeCt.NativeCt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Native constrained-transport pressure battery

Use normalized thermodynamic coordinates `x = n^(2/3)` and `s = p/n^(5/3)`,
in units of elementary charge. Each oriented edge follows a straight segment
in `(x, s)`. The pressure one-form is affine along that segment, so its
integral is the endpoint average of the two pullbacks. The integer cochain
stores four times this circulation.
-/

namespace Mhd.NativeBattery

open Mhd.NativeCt
open Mhd.HallAdjoint.Periodic (Wraps cartesian)

@[ext] structure State where
  x : ℚ
  s : ℚ

def pressureForm (a : State) (dx ds : ℚ) : ℚ := (5 / 2) * a.s * dx + a.x * ds

/-- For positive manufactured states, `z` is the positive cube root of
density and `z^5` is the normalization of the pressure. -/
theorem manufactured_coordinates (z s : ℚ) (hz : 0 < z) (hs : 0 < s) :
    0 < z ^ 3 ∧ 0 < s * z ^ 5 ∧ 0 < z ^ 2 ∧
      (z ^ 2) ^ 3 = (z ^ 3) ^ 2 ∧ s * z ^ 5 / z ^ 5 = s := by
  refine ⟨by positivity, by positivity, by positivity, by ring, ?_⟩
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ hz.ne')

/-- With `n = z^3` and `p = s z^5`, divide the pressure differential by
density and substitute `dx = 2 z dz`. -/
theorem pressure_form (z s dz ds : ℚ) (hz : 0 < z) :
    (z ^ 5 * ds + 5 * s * z ^ 4 * dz) / z ^ 3 =
      pressureForm ⟨z ^ 2, s⟩ (2 * z * dz) ds := by
  apply (div_eq_iff (pow_ne_zero _ hz.ne')).2
  unfold pressureForm
  ring

/-- Oriented straight-segment integral of `(5/2) s dx + x ds`. -/
def edge (a b : State) : ℚ :=
  let dx := b.x - a.x
  let ds := b.s - a.s
  (pressureForm a dx ds + pressureForm b dx ds) / 2

theorem edge_reverse (a b : State) : edge b a = -edge a b := by
  unfold edge pressureForm
  ring

theorem edge_scale (a b : State) (xUnit sUnit : ℚ) :
    edge ⟨xUnit * a.x, sUnit * a.s⟩ ⟨xUnit * b.x, sUnit * b.s⟩ =
      xUnit * sUnit * edge a b := by
  unfold edge pressureForm
  ring

theorem edge_constant_entropy (a b : State) (same : a.s = b.s) :
    edge a b = (5 / 2) * b.s * b.x - (5 / 2) * a.s * a.x := by
  unfold edge pressureForm
  rw [same]
  ring

def along (a b : State) (t : ℚ) : State :=
  ⟨a.x + t * (b.x - a.x), a.s + t * (b.s - a.s)⟩

theorem pressure_form_affine (a b : State) (t : ℚ) :
    let dx := b.x - a.x
    let ds := b.s - a.s
    pressureForm (along a b t) dx ds =
      (1 - t) * pressureForm a dx ds + t * pressureForm b dx ds := by
  unfold pressureForm along
  ring

theorem straight_subdivision (a b : State) (t : ℚ) :
    edge a (along a b t) + edge (along a b t) b = edge a b := by
  unfold edge pressureForm along
  ring

/-- Replacing the chord by two legs changes the circulation by a signed
multiple of their oriented area. -/
theorem bend_defect (a m b : State) :
    edge a m + edge m b - edge a b =
      -(3 / 4) * ((m.x - a.x) * (b.s - a.s) - (b.x - a.x) * (m.s - a.s)) := by
  unfold edge pressureForm
  ring

private theorem coordinate_parameter {a m b : ℚ}
    (hne : b - a ≠ 0) (h : (m - a) * (m - b) ≤ 0) :
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ a + t * (b - a) = m := by
  let t := (m - a) / (b - a)
  have ht : a + t * (b - a) = m := by
    dsimp only [t]
    rw [div_mul_cancel₀ _ hne]
    ring
  have hp : t * (t - 1) * (b - a) ^ 2 ≤ 0 := calc
    _ = ((a + t * (b - a)) - a) * ((a + t * (b - a)) - b) := by ring
    _ ≤ 0 := ht ▸ h
  have hunit := nonpos_of_mul_nonpos_left hp (sq_pos_of_ne_zero hne)
  have hbounds := (sub_mul_sub_nonpos_iff t (zero_le_one : (0 : ℚ) ≤ 1)).1 (by simpa using hunit)
  exact ⟨t, hbounds.1, hbounds.2, ht⟩

/-- The determinant and both coordinate products describe a point on the
closed segment, including the case of coincident endpoints. -/
theorem exists_segment_parameter (a m b : State)
    (det : (m.x - a.x) * (b.s - a.s) = (b.x - a.x) * (m.s - a.s))
    (inX : (m.x - a.x) * (m.x - b.x) ≤ 0)
    (inS : (m.s - a.s) * (m.s - b.s) ≤ 0) :
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ m = along a b t := by
  by_cases xEq : b.x = a.x
  · have ⟨ax, xa⟩ := (sub_mul_sub_nonpos_iff m.x (le_refl a.x)).1 (by simpa only [xEq] using inX)
    have mx : m.x = a.x := xa.antisymm ax
    by_cases sEq : b.s = a.s
    · have ⟨as, sa⟩ := (sub_mul_sub_nonpos_iff m.s (le_refl a.s)).1 (by simpa only [sEq] using inS)
      refine ⟨0, le_refl _, zero_le_one, State.ext ?_ ?_⟩
      · simpa [along] using mx
      · simpa [along] using sa.antisymm as
    · obtain ⟨t, ht₀, ht₁, ht⟩ := coordinate_parameter (sub_ne_zero.mpr sEq) inS
      refine ⟨t, ht₀, ht₁, State.ext ?_ ht.symm⟩
      simpa [along, xEq] using mx
  · have dx := sub_ne_zero.mpr xEq
    obtain ⟨t, ht₀, ht₁, hx⟩ := coordinate_parameter dx inX
    have hy : t * (b.s - a.s) = m.s - a.s := by
      apply mul_right_cancel₀ dx
      calc
        _ = (a.x + t * (b.x - a.x) - a.x) * (b.s - a.s) := by ring
        _ = (m.x - a.x) * (b.s - a.s) := by rw [hx]
        _ = _ := det.trans (mul_comm _ _)
    have hs : a.s + t * (b.s - a.s) = m.s := by rw [hy]; ring
    exact ⟨t, ht₀, ht₁, State.ext hx.symm hs.symm⟩

def edgeQuarters (x₀ s₀ x₁ s₁ : ℤ) : ℤ :=
  5 * (s₀ + s₁) * (x₁ - x₀) + 2 * (x₀ + x₁) * (s₁ - s₀)

theorem edgeQuarters_value (x₀ s₀ x₁ s₁ : ℤ) :
    (edgeQuarters x₀ s₀ x₁ s₁ : ℚ) = 4 * edge ⟨x₀, s₀⟩ ⟨x₁, s₁⟩ := by
  push_cast [edgeQuarters]
  unfold edge pressureForm
  ring

theorem edgeQuarters_reverse (x₀ s₀ x₁ s₁ : ℤ) :
    edgeQuarters x₁ s₁ x₀ s₀ = -edgeQuarters x₀ s₀ x₁ s₁ := by
  unfold edgeQuarters
  ring

variable {Site : Type*}

/-- Four times the pressure circulation on the positive native edges. -/
def edgeField (w : Wraps Site) (x s : Site → ℤ) : NativeCt.Field Site :=
  let step (shift : Equiv.Perm Site) (v : Site) := edgeQuarters (x v) (s v) (x (shift v)) (s (shift v))
  Field.ofComponents (step w.x) (step w.y) (step w.z)

theorem constant_entropy_gradient (w : Wraps Site) (x : Site → ℤ) (s : ℤ) :
    edgeField w x (fun _ ↦ s) = grad w (fun v ↦ 10 * s * x v) := by
  funext v
  simp only [edgeField, grad, Field.ofComponents, edgeQuarters, d, sub_self, mul_zero, add_zero,
    Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem constant_entropy_zero (w : Wraps Site) (x : Site → ℤ) (s : ℤ) :
    curl w (edgeField w x (fun _ ↦ s)) = 0 := by
  rw [constant_entropy_gradient, curl_grad]

theorem source_divergence_zero (w : Wraps Site) (x s : Site → ℤ) :
    div w (curl w (edgeField w x s)) = 0 := div_curl _ _

theorem source_work [Fintype Site] (w : Wraps Site) (metric : Triple)
    (b : NativeCt.Field Site) (x s : Site → ℤ) :
    pair (hodge metric b) (curl w (edgeField w x s)) =
      pair (current w metric b) (edgeField w x s) := curl_adjoint w _ _

abbrev Cube := Fin 3 × Fin 3 × Fin 3
def cube : Wraps Cube := cartesian 3 3 3
def rectangleX (v : Cube) : ℤ := if v.1 = 1 then 4 else 1
def rectangleS (v : Cube) : ℤ := if v.2.1 = 1 then 2 else 1

/-- The positive `z`-face has circulation `-18/4` in pressure units. -/
theorem native_rectangle :
    Field.z (curl cube (edgeField cube rectangleX rectangleS)) (0, 0, 0) = -18 := by
  decide +kernel

/-- info: 'Mhd.NativeBattery.manufactured_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms manufactured_coordinates

/-- info: 'Mhd.NativeBattery.pressure_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pressure_form

/-- info: 'Mhd.NativeBattery.pressure_form_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pressure_form_affine

/-- info: 'Mhd.NativeBattery.edge_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edge_reverse

/-- info: 'Mhd.NativeBattery.edge_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edge_scale

/-- info: 'Mhd.NativeBattery.edge_constant_entropy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edge_constant_entropy

/-- info: 'Mhd.NativeBattery.straight_subdivision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms straight_subdivision

/-- info: 'Mhd.NativeBattery.bend_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bend_defect

/-- info: 'Mhd.NativeBattery.exists_segment_parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_segment_parameter

/-- info: 'Mhd.NativeBattery.edgeQuarters_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edgeQuarters_value

/-- info: 'Mhd.NativeBattery.edgeQuarters_reverse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edgeQuarters_reverse

/-- info: 'Mhd.NativeBattery.constant_entropy_gradient' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms constant_entropy_gradient

/-- info: 'Mhd.NativeBattery.constant_entropy_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms constant_entropy_zero

/-- info: 'Mhd.NativeBattery.source_divergence_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_divergence_zero

/-- info: 'Mhd.NativeBattery.source_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_work

/-- info: 'Mhd.NativeBattery.native_rectangle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_rectangle

end Mhd.NativeBattery
