import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeFormula
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustMinors

/-! # A necessary test for quadratic circle multipliers

Keep both coefficients of the denominator, including the two limit cases.
The contacts fix the numerator at the two marked radii and at radius one.
The test at the origin is a consequence of the open-ray tests.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeShift

open Angular Schur TrustMinors ModeChord

set_option autoImplicit false
noncomputable section

/-- Numerator coefficients in order of increasing degree. -/
structure Coeff where
  i : ℝ
  j : ℝ
  k : ℝ

def poly (P : Coeff) (t : ℝ) := P.i + P.j * t + P.k * t ^ 2

/-- A common factor D and the numerator H of the circle multiplier. -/
def matrix (W : Weights) (t D H : ℝ) : Block where
  x := D * (W.a + t ^ 5 * W.u) + t ^ 2 * H
  y := D * (W.c + t ^ 5 * W.w) + t ^ 2 * H
  z := D * (-W.b + t ^ 5 * W.v)
  p := -D * (W.m + W.a + t ^ 3 * (W.m + W.u))
  q := D * (W.n + W.b - t ^ 3 * (W.n + W.v))
  c := D * ((2 * W.m + W.a) + t * (2 * W.m + W.u)) - H

def Pass (W : Weights) (a b : ℝ) (P : Coeff) : Prop :=
  ∀ t > 0, PSD (matrix W t (a + b * t) (poly P t))

variable {a b t x y p q r s D H : ℝ} {W : Weights} {P : Coeff}

theorem conventional (S : Shift) (W : Weights) :
    Pass W S.s 1 ⟨S.i,S.j,S.k⟩ ↔ ∀ t > 0, PSD (block W S t) := by
  simp only [Pass,one_mul,add_comm S.s]
  rfl

theorem endpoint (h : Pass W a b P) : PSD (matrix W 0 a P.i) := by
  intro x y z
  have hc : Continuous (fun t => form (matrix W t (a+b*t) (poly P t)) x y z) := by
    unfold form matrix poly
    dsimp only
    fun_prop
  have he := closure_minimal (s := Set.Ioi (0 : ℝ)) (t :=
    {t | 0 ≤ form (matrix W t (a+b*t) (poly P t)) x y z})
    (fun t ht => h t ht x y z) (isClosed_le continuous_const hc)
  rw [closure_Ioi] at he
  simpa [poly] using he (Set.self_mem_Ici (a := (0 : ℝ)))

/-- At any zero the bottom row must vanish on the contact vector. -/
theorem row {B : Block} (h : PSD B) (hit : form B x y t = 0) :
    B.p * x + B.q * y + B.c * t = 0 := by
  have k : Binary (form B x y t) (B.p*x+B.q*y+B.c*t) B.c := by
    intro u v
    convert h (u*x) (u*y) (u*t+v) using 1
    unfold form
    ring
  have e := (binary_iff.mp k).2.2
  rw [hit,zero_mul] at e
  exact sq_eq_zero_iff.mp (le_antisymm e (sq_nonneg _))

theorem one (h : Pass W a b P) : poly P 1 = (a+b) * (2 * W.m) := by
  have u := h 1 (by norm_num)
  have v := row u (x := 1) (y := 0) (t := 1) (by unfold form matrix; dsimp; ring)
  simp only [matrix] at v
  linear_combination -v

def swap (W : Weights) : Weights := ⟨W.m,W.n,W.u,W.v,W.w,W.a,W.b,W.c⟩

def rev (P : Coeff) : Coeff := ⟨P.k,P.j,P.i⟩

theorem reverse (h : Pass W a b P) : Pass (swap W) b a (rev P) := by
  intro t ht x y z
  have u := h (1/t) (by positivity) x (-y) (z/t^2)
  apply (mul_nonneg (pow_nonneg ht.le 6) u).trans_eq
  unfold form matrix swap poly rev
  dsimp only
  field_simp
  ring

theorem exchanged (h : Support W p q r s) : Support (swap W) q p s r :=
  have eq (x y : ℝ) : kernel (swap W) x y = kernel W y x := by
    unfold kernel left right chord force swap
    dsimp only
    rw [show x-y = -(y-x) by ring,div_neg]
    ring
  ⟨fun z => by
    apply h.ne
    simp only [vector,swap,funext_iff,Fin.forall_fin_succ,Pi.zero_apply,
      Matrix.cons_val_zero,Matrix.cons_val_succ] at z ⊢
    tauto,
    (eq ..).trans h.first, (eq ..).trans h.second, fun x y ne => by
      rw [eq]
      exact h.all y x ne.symm⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeShift
