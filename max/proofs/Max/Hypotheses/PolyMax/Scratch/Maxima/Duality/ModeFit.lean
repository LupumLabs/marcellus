import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeGeneric

/-! # Reconstructing the two quadratics

Once the gradient coefficients m and n are chosen, an explicit Hermite
interpolation recovers every remaining coefficient. The formulas here
use two-by-two scalar elimination only. The value and derivative at
both ends are verified in each block, before testing nonnegativity.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeFit

open ModeHermite ModeContact ModeChord Angular

set_option autoImplicit false
noncomputable section

/-- Coefficients of the quadratic ax² + 2bx + c. -/
structure Coeff where
  a : ℝ
  b : ℝ
  c : ℝ

/-- Recover a quadratic from one value and two derivatives. -/
def fit (p r U I J : ℝ) : Coeff :=
  let a := (J - I) / (2 * (r - p))
  let b := I / 2 - a * p
  ⟨a,b,U - a * p ^ 2 - 2 * b * p⟩

def tang (m n p q x : ℝ) := drift p * x + scale p * load m n p q

def block (m n p q r s x y : ℝ) :=
  fit p r (scale p * x) (tang m n p q x) (tang m n r s y)

def build (m n p q r s x y : ℝ) : Weights :=
  let A := block m n p q r s x y
  let B := block m n q p s r (-cost m n p q - x) (-cost m n r s - y)
  ⟨m,n,A.a,A.b,A.c,B.a,B.b,B.c⟩

/-- The candidate with no free block values. -/
def candidate (m n p q r s : ℝ) : Weights :=
  build m n p q r s (first m n p q r s) (last m n p q r s)

variable {m n p q r s x y U I J a b c : ℝ} {W : Weights}

theorem correct (ne : p ≠ r) :
    let f := fit p r U I J
    quad f.a f.b f.c p = U ∧ dquad f.a f.b p = I ∧ dquad f.a f.b r = J := by
  have := sub_ne_zero.mpr ne.symm
  dsimp only [fit,quad,dquad]
  refine ⟨by ring, by ring, ?_⟩
  field_simp
  ring

theorem recover (ne : p ≠ r) (a b c : ℝ) :
    fit p r (quad a b c p) (dquad a b p) (dquad a b r) = ⟨a,b,c⟩ := by
  have := sub_ne_zero.mpr ne.symm
  have e : (dquad a b r - dquad a b p) / (2 * (r - p)) = a := by
    unfold dquad
    field_simp
    ring
  dsimp only [fit]
  rw [e]
  unfold dquad quad
  congr 1 <;> ring

/-- The fourth interpolation datum follows from the single scalar equation. -/
theorem block_ok (ne : p ≠ r)
    (eq : entry p r * x - entry r p * y = rhs m n p q r s) :
    let f := block m n p q r s x y
    blockValue f.a f.b f.c p = x ∧ blockValue f.a f.b f.c r = y ∧
      dquad f.a f.b p = tang m n p q x ∧ dquad f.a f.b r = tang m n r s y := by
  let f := block m n p q r s x y
  obtain ⟨h,u,v⟩ := correct (U := scale p * x) (I := tang m n p q x)
    (J := tang m n r s y) ne
  refine ⟨mul_left_cancel₀ (pow_ne_zero 5 (radius_pos' p).ne')
    ((scaled f.a f.b f.c p).trans h),?_,u,v⟩
  apply mul_left_cancel₀ (show scale r ≠ 0 from pow_ne_zero 5 (radius_pos' r).ne')
  rw [scaled]
  have k := trapezoid f.a f.b f.c p r
  change dquad f.a f.b p = _ at u
  change dquad f.a f.b r = _ at v
  change quad f.a f.b f.c p = _ at h
  rw [u,v,h] at k
  unfold tang at k
  unfold entry rhs at eq
  change quad f.a f.b f.c r = scale r * y
  linear_combination (eq - k) / 2

theorem solved (m n : ℝ) (nz : det p q r s ≠ 0) :
    Values m n p q r s (first m n p q r s) (last m n p q r s) := by
  constructor <;> unfold first last <;> field_simp <;> unfold det <;> ring

theorem hits (pr : p ≠ r) (qs : q ≠ s) (h : Values m n p q r s x y) :
    Touch (build m n p q r s x y) p q ∧ Touch (build m n p q r s x y) r s := by
  have k : entry q s * (-cost m n p q - x) - entry s q * (-cost m n r s - y) =
      rhs m n q p s r := by
    have eq := h.second
    unfold rhs₂ at eq
    linear_combination -eq
  obtain ⟨a,b,c,d⟩ := block_ok pr h.first
  obtain ⟨i,j,u,v⟩ := block_ok qs k
  let W := build m n p q r s x y
  change left W p = x at a
  change left W r = y at b
  change right W q = _ at i
  change right W s = _ at j
  change dquad W.a W.b p = _ at c
  change dquad W.a W.b r = _ at d
  change dquad W.u W.v q = _ at u
  change dquad W.u W.v s = _ at v
  change Touch W p q ∧ Touch W r s
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · rw [a,i]
    change x + (-cost m n p q - x) = -cost m n p q
    ring
  · rw [a]; exact c
  · rw [i]; exact u
  · rw [b,j]
    change y + (-cost m n r s - y) = -cost m n r s
    ring
  · rw [b]; exact d
  rw [j]; exact v

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeFit
