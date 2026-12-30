import Navier.StaggeredCapture.Walls
import Mathlib.Tactic.Positivity

/-! A lower link joins two cells, or separates the lower and upper walls
at a cyclic seam. Distinct wall values and signed inward fluxes are allowed. -/

namespace Navier.StaggeredCapture

open Aeneas Aeneas.Std Result WP NavierStaggeredCapture

set_option autoImplicit false
noncomputable section

/-- The slice selected for a prescribed flux is in bounds and contains
precisely the cells of that plane, even on a partial slab. -/
theorem at_wall_spec (fixed : Option Usize) (width plane : Usize)
    (fits : fixed = none → plane.val < width.val) :
    stencil.at_wall fixed width plane ⦃ r =>
      r.start.val ≤ r.end.val ∧ r.end.val ≤ width.val ∧
        ∀ j : ℕ, j < width.val → (r.start.val ≤ j ∧ j < r.end.val ↔
          (fixed.map UScalar.val).getD j = plane.val) ⦄ := by
  cases fixed with
  | none =>
    have lt := fits rfl
    obtain ⟨stop, add, eq⟩ := spec_imp_exists (Usize.add_spec
      (x := plane) (y := 1#usize) (by scalar_tac))
    change stop.val = plane.val + 1 at eq
    simp only [stencil.at_wall, add, bind_tc_ok, spec_ok]
    exact ⟨by omega, by omega, fun j _ => by change _ ↔ j = plane.val; omega⟩
  | some i =>
    by_cases same : i = plane
    · subst i
      simp [stencil.at_wall]
    · have neq : i.val ≠ plane.val := by scalar_tac
      simp [stencil.at_wall, same, neq]

def fromByte : core.convert.From ℝ U8 := ⟨fun n => ok (n.val : ℝ)⟩

/-- An insulated scalar and a tangential free-slip component both use
`insulated`. The normal component is a fixed face, never a mirror. -/
inductive Side
  | insulated
  | held (w : ℝ)
  | flux (q : ℝ)

namespace Side

def fixed : Side → Option ℝ
  | held w => some w
  | _ => none

def ghost (s : Side) (x : ℝ) : ℝ :=
  match s with
  | held w => 2 * w - x
  | _ => x

theorem ghost_spec (s : Side) (x : ℝ) :
    stencil.ghost fromByte subReal mulReal x s.fixed = ok (s.ghost x) := by
  cases s with
  | held w =>
    change ok (((2 : ℕ) : ℝ) * w - x) = ok (2 * w - x)
    rw [Nat.cast_ofNat]
  | _ => rfl

def source (s : Side) (g : ℝ) : ℝ :=
  match s with
  | flux q => q * g
  | _ => 0

/-- Inward flux per unit area, as in `wall_flux`. -/
def inward (s : Side) (k g x : ℝ) : ℝ :=
  match s with
  | held w => k * (2 * g * (w - x))
  | flux q => q
  | insulated => 0

def power (s : Side) (k g x : ℝ) : ℝ :=
  match s with
  | held w => k * g ^ 2 * w * (s.ghost x - x)
  | flux q => q * g * x
  | insulated => 0

def loss (s : Side) (k g x : ℝ) : ℝ :=
  k * g ^ 2 / 2 * (s.ghost x - x) ^ 2

theorem inward_rate (s : Side) (k g x : ℝ) :
    k * g ^ 2 * (s.ghost x - x) + s.source g = g * s.inward k g x := by
  cases s <;> simp [ghost, source, inward] <;> ring

theorem work (s : Side) (k g x : ℝ) :
    x * (k * g ^ 2 * (s.ghost x - x) + s.source g) =
      s.power k g x - s.loss k g x := by
  cases s <;> simp [ghost, source, power, loss] <;> ring

end Side

/-- The right endpoint owns the lower link. At a cut, the left endpoint
is beside the upper wall and the right endpoint beside the lower one. -/
inductive Link
  | pair
  | walls (lower upper : Side)

namespace Link

def down (e : Link) (x y : ℝ) : ℝ :=
  match e with
  | pair => x
  | walls lo _ => lo.ghost y

def up (e : Link) (x y : ℝ) : ℝ :=
  match e with
  | pair => y
  | walls _ hi => hi.ghost x

def lowerSource (e : Link) (g : ℝ) : ℝ :=
  match e with
  | pair => 0
  | walls lo _ => lo.source g

def upperSource (e : Link) (g : ℝ) : ℝ :=
  match e with
  | pair => 0
  | walls _ hi => hi.source g

def rightRate (e : Link) (k g x y : ℝ) : ℝ :=
  k * g ^ 2 * (e.down x y - y) + e.lowerSource g

def leftRate (e : Link) (k g x y : ℝ) : ℝ :=
  k * g ^ 2 * (e.up x y - x) + e.upperSource g

def mass (e : Link) (k g x y : ℝ) : ℝ :=
  match e with
  | pair => 0
  | walls lo hi => g * (lo.inward k g y + hi.inward k g x)

def power (e : Link) (k g x y : ℝ) : ℝ :=
  match e with
  | pair => 0
  | walls lo hi => lo.power k g y + hi.power k g x

def loss (e : Link) (k g x y : ℝ) : ℝ :=
  match e with
  | pair => k * g ^ 2 * (y - x) ^ 2
  | walls lo hi => lo.loss k g y + hi.loss k g x

theorem conserves (e : Link) (k g x y : ℝ) :
    e.rightRate k g x y + e.leftRate k g x y = e.mass k g x y := by
  cases e <;>
    simp only [rightRate, leftRate, down, up, lowerSource, upperSource, mass, Side.inward_rate] <;>
    ring

theorem balance (e : Link) (k g x y : ℝ) :
    y * e.rightRate k g x y + x * e.leftRate k g x y =
      e.power k g x y - e.loss k g x y := by
  cases e <;>
    simp only [rightRate, leftRate, down, up, lowerSource, upperSource, power, loss, Side.work] <;>
    ring

theorem loss_nonneg (e : Link) (k g x y : ℝ) (hk : 0 ≤ k) : 0 ≤ e.loss k g x y := by
  cases e <;> simp only [loss, Side.loss] <;> positivity

/-- The captured second difference plus separate wall injections on this
axis, split into contributions from the two adjacent links. -/
theorem diffusion_spec (low high : Link) (k g down u up : ℝ) :
    ∃ d, stencil.diffusion copyReal addReal subReal mulReal (k * (g * g))
      ⟨[low.down down u, u, high.up u up], by rfl⟩ = ok d ∧
      d + low.lowerSource g + high.upperSource g =
        low.rightRate k g down u + high.leftRate k g u up := by
  refine ⟨_, rfl, ?_⟩
  unfold rightRate leftRate
  ring

end Link
end
end Navier.StaggeredCapture
