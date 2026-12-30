import Max.Hypotheses.PolyMax.Scratch.SignSpread.PolarRegular
import Max.Hypotheses.PolyMax.Conditioned.Estimate
import Max.Hypotheses.PolyMax.Conditioned.Approximation

/-! # A homogeneous test in three spatial coordinates

Use independent inverse fifth powers as formal inputs. The two radial
force constraints and the Jacobian at the demanded charge are linear
in those inputs. After squaring, one polynomial of degree six in
the inputs tests both defects relative to their natural scales.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.EventModel

open Finset Electrostatics

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace

abbrev Axis := Fin 3
abbrev Mat := Matrix Axis Axis ℝ

variable {n : ℕ}

def r2 (x a : Space) := dist x a ^ 2

def tidal (x a : Space) (u v : Axis) :=
  r2 x a * (if u = v then 1 else 0) - 3 * (x - a) u * (x - a) v

def massTerm (x a b : Space) := r2 x b * (r2 x a + r2 x b)

def forceTerm (x a b : Space) (u : Axis) :=
  r2 x b * (r2 x a * (x - b) u - ⟪x - a,x - b⟫ * (x - a) u)

def jacTerm (x a b : Space) (u v : Axis) :=
  r2 x a ^ 2 * tidal x b u v - r2 x b * ⟪x - a,x - b⟫ * tidal x a u v

def exactInput (p : Fin n → Space) (x : Space) := fun j => (dist x (p j)^5)⁻¹

variable (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) (w : Fin n → ℝ)

def mass := ∑ j, |q j| * w j * massTerm x (p i) (p j)

def residual (u : Axis) := ∑ j, q j * w j * forceTerm x (p i) (p j) u

def matrix : Mat := Matrix.of fun u v => ∑ j, q j * w j * jacTerm x (p i) (p j) u v

def defect :=
  r2 x (p i)^5 * mass p q i x w ^ 4 * (∑ u, residual p q i x w u ^ 2) +
    (matrix p q i x w).det ^ 2

def score (δ : ℝ) :=
  δ^2 * r2 x (p i)^6 * mass p q i x w ^ 6 - defect p q i x w

theorem scale (c δ : ℝ) : score p q i x (fun j => c*w j) δ = c^6 * score p q i x w δ := by
  have m : mass p q i x (fun j => c*w j) = c * mass p q i x w := by
    rw [mass,mass,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have r (u : Axis) : residual p q i x (fun j => c*w j) u = c * residual p q i x w u := by
    rw [residual,residual,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have k : matrix p q i x (fun j => c*w j) = c • matrix p q i x w := by
    ext a b
    simp only [matrix,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [score,defect,m,k,r,Matrix.det_smul,Fintype.card_fin,Axis,mul_pow,
    ← Finset.mul_sum]
  ring

theorem positive (off : ∀ j, x ≠ p j) (live : q i ≠ 0) :
    0 < mass p q i x (exactInput p x) := by
  apply sum_pos'
  · intro j _
    unfold massTerm r2 exactInput
    positivity
  refine ⟨i,mem_univ _,?_⟩
  have pos := dist_pos.mpr (off i)
  unfold massTerm r2 exactInput
  positivity

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.EventModel
