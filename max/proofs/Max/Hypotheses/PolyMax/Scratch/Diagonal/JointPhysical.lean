import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBlocks

/-! # A degree-six power expansion of the actual spatial determinant

Specialize the checked rational-path identity to a constant path.
The resulting multivariate expression has one term per ordered triple
of sites. Signs are preserved even at repeated radii.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPhysical

open Electrostatics Resolution Resolution.HeightApolloniusJet JointPolynomial
open Finset Matrix MvPolynomial
open JointBlocks

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Point}

def fixed (x : Point) : Curve.Coordinates := fun i => Polynomial.C (x i)

theorem point (x : Point) : Curve.rational (fixed x) 1 0 = vec x := by
  ext i
  rw [Curve.rational_one,Curve.path_apply,fixed,Polynomial.eval_C]
  rfl

theorem squared (x : Point) (p : Fin n → Space) (i : Fin n) :
    (Curve.square (fixed x) 1 p i).eval 0 = eval x (square (p i)) := by
  rw [Curve.square_eval (by simp),point,radius]
  simp

theorem product (x : Point) (p : Fin n → Space) (v : Row n) :
    (Discriminant.product (Curve.square (fixed x) 1 p) v).eval 0 = eval x (base p v) := by
  simp only [Discriminant.eval_product,base,map_prod,squared]

theorem mixed (x : Point) (p : Fin n → Space) (q : Fin n → ℝ) (v : Row n) :
    (Discriminant.mixed (Discriminant.block p q (fixed x) 1) v).eval 0 =
      eval x (top p q v) := by
  let M := Matrix.of fun i j : Fin 3 => Discriminant.block p q (fixed x) 1 (v i) i j
  change (Polynomial.evalRingHom (0:ℝ)) M.det = eval x (block p q v).det
  rw [RingHom.map_det,RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Polynomial.coe_evalRingHom,M,
    Matrix.of_apply,Discriminant.block,Polynomial.eval_mul,Polynomial.eval_sub,
    Polynomial.eval_C,squared,Curve.offset,fixed,mul_one,block,
    map_mul,map_sub,eval_C,delta,eval_X]

def test (p : Fin n → Space) (q : Fin n → ℝ) (x : Point) : ℝ :=
  ∑ v : Row n, eval x (top p q v) * eval x (base p v) ^ (-(5:ℝ)/2)

theorem det (q : Fin n → ℝ) (off : ∀ i, vec x ≠ p i) :
    (fderiv ℝ (field p q) (vec x)).det = test p q x := by
  have e := Discriminant.expansion (a := fixed x) (b := 1) (t := 0) (p := p)
    (by simp) (by rwa [point]) q
  rw [point,Polynomial.eval_one,abs_one,one_pow,inv_one,one_mul] at e
  simpa only [test,mixed,product,Row] using e

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPhysical
