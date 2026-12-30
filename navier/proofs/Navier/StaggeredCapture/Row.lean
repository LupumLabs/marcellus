import Navier.StaggeredCapture.Funs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! Exact-arithmetic interpretation of the expressions in `stencil.rs`. No
claim about roundoff or about indexing Rust slices is needed here. -/

namespace Navier.StaggeredCapture

open Aeneas Aeneas.Std Result NavierStaggeredCapture

set_option autoImplicit false
noncomputable section

def copyReal : core.marker.Copy ℝ := ⟨{ clone := ok }⟩
def addReal : core.ops.arith.Add ℝ ℝ ℝ := ⟨fun x y => ok (x + y)⟩
def subReal : core.ops.arith.Sub ℝ ℝ ℝ := ⟨fun x y => ok (x - y)⟩
def mulReal : core.ops.arith.Mul ℝ ℝ ℝ := ⟨fun x y => ok (x * y)⟩

def difference (g lo hi : ℝ) := g * (hi - lo)

theorem difference_spec (g lo hi : ℝ) :
    stencil.difference subReal mulReal g lo hi = ok (difference g lo hi) := by
  rfl

def flux (g v₀ v₁ x y : ℝ) : ℝ := g * ((v₀ + v₁) / 2) * ((x + y) / 2)

/-- Two adjacent calls share a flux, including the case of scalar transport
where the two carrier samples coincide. -/
theorem convection_spec (g down u up l₀ l₁ h₀ h₁ : ℝ) :
    stencil.convection copyReal addReal subReal mulReal
      ⟨[down, u, up], by rfl⟩ ⟨[l₀, l₁], by rfl⟩ ⟨[h₀, h₁], by rfl⟩
      (1/4 * g) =
      ok (flux g l₀ l₁ down u - flux g h₀ h₁ u up) := by
  change ok ((1/4 * g) * ((l₀ + l₁) * (down + u) - (h₀ + h₁) * (u + up))) = _
  congr 1
  unfold flux
  ring

end

end Navier.StaggeredCapture
