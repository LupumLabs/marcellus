import Mhd.Bridges.RankOneKypMomentForm

/-! Compile integral B9 test directions into forms on the eight coordinates. -/

namespace Mhd.RankOneKypMomentCover

open RankOneKypMomentRigidity Continuation Moments
open Bernstein Matrix

/-- Integer directions for the five kinds of dual test. -/
inductive Contraction
  | minusG₁
  | g₂
  | self (a : Dual.PencilId) (v : Fin 3 × Fin 3 → ℤ)
  | mixed (v : Fin 3 × Fin 3 → ℤ)
  | y (a : Dual.PencilId) (v : Fin 3 → ℤ)

namespace Contraction

noncomputable def test : Contraction → Dual.Test
  | .minusG₁ => .minusG₁
  | .g₂ => .g₂
  | .self a v => .self a (fun i => v i)
  | .mixed v => .mixed (fun i => v i)
  | .y a v => .y a (fun i => v i)

/-- Scale both pencils by five to clear the denominator in the middle entry.
Index zero selects unit speed and index one selects the upper speed. -/
private def left (k : Fin 4) : Pencil Lin :=
  block ((20 : ℤ) • (atom k 3 - atom k 4) - (5 : ℤ) • atom 0 0)
    ((10 : ℤ) • atom k 6) ((7 : ℤ) • atom 0 0 - (20 : ℤ) • atom k 5)
    ((5 : ℤ) • atom 0 3) ((-5 : ℤ) • atom 0 2) ((5 : ℤ) • atom 3 0)

private def right (k : Fin 4) : Pencil Lin :=
  block ((20 : ℤ) • atom k 4 - (5 : ℤ) • atom 0 0)
    ((10 : ℤ) • atom k 7) ((7 : ℤ) • atom 0 0 - (20 : ℤ) • (atom k 3 - atom k 5))
    ((5 : ℤ) • atom 2 3) ((-5 : ℤ) • atom 0 2) ((5 : ℤ) • atom 3 0)

def pencil : Dual.PencilId → Pencil Lin
  | .lower14 => left 0
  | .lower23 => right 0
  | .upper14 => left 1
  | .upper23 => right 1

def contract {ι : Type*} [Fintype ι] (v : ι → ℤ) (a b : ι → ι → Lin) : Form :=
  ∑ i, ∑ j, (v i * v j) • product (a i j) (b i j)

def pair (a b : Dual.PencilId) (v : Fin 3 × Fin 3 → ℤ) : Form :=
  contract v (fun i j => pencil a i.1 j.1) (fun i j => pencil b i.2 j.2)

/-- The last two terms encode the factor `-(1-t²)` on the Z product. -/
private def moment (x k y h p : Fin 8) : Form :=
  product (atom 0 x) (atom 0 x + atom 0 k + (atom 2 y + atom 2 h)) -
    product (atom 0 3) (atom 0 p) + product (atom 2 3) (atom 2 p)

/-- The symmetric product contributes a factor of two and the pencil scales
contribute a factor of 25. The scalar tests use the same normalization. -/
def form : Contraction → Form
  | .minusG₁ => (-25 : ℤ) • moment 1 7 2 6 4
  | .g₂ => (25 : ℤ) • moment 2 6 1 7 5
  | .self a v => pair a a v
  | .mixed v => pair .lower14 .lower23 v
  | .y a v => contract v (fun _ _ => (5 : ℤ) • atom 0 2) (pencil a)

private theorem value_block (a e b u v w : Lin) (ρ t : ℝ) (x : Fin 8 → ℝ) (i j : Fin 3) :
    value (block a e b u v w i j) ρ t x =
      block (value a ρ t x) (value e ρ t x) (value b ρ t x)
        (value u ρ t x) (value v ρ t x) (value w ρ t x) i j := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem scale_block (a e b u v w : ℝ) (i j : Fin 3) :
    5 * block a e b u v w i j = block (5*a) (5*e) (5*b) (5*u) (5*v) (5*w) i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Homogeneous pencils in order (u,X,Y,Z,P,B,H,K). The coordinate u may vanish. -/
noncomputable def matrix (ρ t : ℝ) (x : Fin 8 → ℝ) : Dual.PencilId → Pencil ℝ :=
  let w := pivot ceiling ρ * x 0
  let l (r : ℝ) := block (4*r*(x 3-x 4)-x 0) (2*r*x 6) (7/5*x 0-4*r*x 5) (x 3) (-x 2) w
  let b (r : ℝ) := block (4*r*x 4-x 0) (2*r*x 7) (7/5*x 0-4*r*(x 3-x 5)) (t*x 3) (-x 2) w
  fun a => match a with
  | .lower14 => l 1
  | .lower23 => b 1
  | .upper14 => l ρ
  | .upper23 => b ρ

noncomputable def homogeneous (ρ t : ℝ) (x : Fin 8 → ℝ) : Contraction → ℝ
  | .minusG₁ => -(x 1*(x 1+x 7+t*(x 2+x 6)) - (1-t^2)*x 3*x 4)
  | .g₂ => x 2*(x 2+x 6+t*(x 1+x 7)) - (1-t^2)*x 3*x 5
  | .self a v =>
    let u := fun i => (v i : ℝ)
    star u ⬝ᵥ tensor (matrix ρ t x a) (matrix ρ t x a) *ᵥ u
  | .mixed v =>
    let u := fun i => (v i : ℝ)
    star u ⬝ᵥ tensor (matrix ρ t x .lower14) (matrix ρ t x .lower23) *ᵥ u
  | .y a v =>
    let u := fun i => (v i : ℝ)
    star u ⬝ᵥ (x 2 • matrix ρ t x a) *ᵥ u

private theorem value_pencil (a : Dual.PencilId) (ρ t : ℝ) (x : Fin 8 → ℝ) (i j : Fin 3) :
    value (pencil a i j) ρ t x = 5 * matrix ρ t x a i j := by
  have eq {a e b u v w a' e' b' u' v' w' : ℝ} (ha : a = a') (he : e = e') (hb : b = b')
      (hu : u = u') (hv : v = v') (hw : w = w') :
      block a e b u v w i j = block a' e' b' u' v' w' i j := by rw [ha, he, hb, hu, hv, hw]
  cases a <;>
    simp only [pencil, left, right, matrix, value_block, scale_block, value_sub, value_smul,
      value_atom] <;>
    simp [Bernstein.scalar] <;>
    apply eq <;> ring

private theorem eval_contract {ι : Type*} [Fintype ι] (v : ι → ℤ) (a b : ι → ι → Lin)
    (ρ t : ℝ) (x : Fin 8 → ℝ) (M : Matrix ι ι ℝ)
    (h : ∀ i j, value (a i j) ρ t x * value (b i j) ρ t x = 25 * M i j) :
    eval (contract v a b) ρ t x =
      50 * (star (fun i => (v i : ℝ)) ⬝ᵥ M *ᵥ (fun i => (v i : ℝ))) := by
  simp only [contract, eval_sum, eval_smul, eval_product, Int.cast_mul, mulVec, dotProduct,
    Pi.star_apply, star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc (2 : ℝ), h]
  ring

private theorem eval_pair (a b : Dual.PencilId) (v : Fin 3 × Fin 3 → ℤ) (ρ t : ℝ)
    (x : Fin 8 → ℝ) :
    eval (pair a b v) ρ t x =
      50 * (star (fun i => (v i : ℝ)) ⬝ᵥ tensor (matrix ρ t x a)
        (matrix ρ t x b) *ᵥ (fun i => (v i : ℝ))) := by
  refine eval_contract v (fun i j => pencil a i.1 j.1) (fun i j => pencil b i.2 j.2)
    ρ t x _ ?_
  intro i j
  rw [value_pencil, value_pencil, tensor, of_apply, Real.inner_apply]
  ring

theorem eval_homogeneous (r : Contraction) (ρ t : ℝ) (x : Fin 8 → ℝ) :
    eval r.form ρ t x = 50 * homogeneous ρ t x r := by
  cases r with
  | minusG₁ | g₂ =>
    simp only [form, moment, homogeneous, eval_smul, eval_add, eval_sub, eval_product,
      value_add, value_atom]
    simp [Bernstein.scalar]
    ring
  | self a v => exact eval_pair a a v ρ t x
  | mixed v => exact eval_pair .lower14 .lower23 v ρ t x
  | y a v =>
    rw [form, homogeneous]
    refine eval_contract v (fun _ _ => (5 : ℤ) • atom 0 2) (pencil a) ρ t x _ ?_
    intro i j
    rw [value_pencil, value_smul, value_atom, Matrix.smul_apply, smul_eq_mul]
    simp [Bernstein.scalar]
    ring

theorem eval_form (r : Contraction) (ρ t : ℝ) (p : Point ℝ) :
    eval r.form ρ t p.vec = 50 * r.test.eval (pointMass p) (pivot ceiling ρ) ρ t := by
  have hm (a : Dual.PencilId) :
      matrix ρ t p.vec a = a.eval (pointMass p) (pivot ceiling ρ) ρ t := by
    cases a <;> simp [matrix, Point.vec, Dual.PencilId.eval, L14, L23, pointMass, smul_eq_mul]
  have hy (a : Pencil ℝ) : p.Y • a = withY (pointMass p) a := by
    ext i j
    simp [withY, pointMass, mul_comm]
  rw [eval_homogeneous]
  cases r <;> simp only [homogeneous, test, Dual.Test.eval, hm]
  · simp [Moments.g₁, Point.vec, pointMass]; ring
  · simp [Moments.g₂, Point.vec, pointMass]; ring
  · rfl
  · rw [show p.vec 2 = p.Y from rfl, hy]

end Contraction
end Mhd.RankOneKypMomentCover
