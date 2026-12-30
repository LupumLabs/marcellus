import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.NormNum
import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Transport

/-! # Arithmetic for a specialization in characteristic 97 -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four


set_option autoImplicit false
section

/-- Four coefficients of a polynomial in a root of ζ⁴ = 5.
All negative tests use an explicit multiplicative inverse. -/
structure Digit where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
deriving DecidableEq, Repr

namespace Digit

instance (n : ℕ) : OfNat Digit n := ⟨⟨n%97,0,0,0⟩⟩

instance : Add Digit := ⟨fun x y =>
  ⟨(x.a+y.a)%97,(x.b+y.b)%97,(x.c+y.c)%97,(x.d+y.d)%97⟩⟩

instance : Sub Digit := ⟨fun x y =>
  ⟨(x.a+96*y.a)%97,(x.b+96*y.b)%97,(x.c+96*y.c)%97,(x.d+96*y.d)%97⟩⟩

def times (x y : Digit) : Digit :=
  ⟨(x.a*y.a + 5*(x.b*y.d+x.c*y.c+x.d*y.b))%97,
   (x.a*y.b+x.b*y.a+5*(x.c*y.d+x.d*y.c))%97,
   (x.a*y.c+x.b*y.b+x.c*y.a+5*x.d*y.d)%97,
   (x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a)%97⟩

instance : Mul Digit := ⟨times⟩

def inverse (x : Digit) : Digit :=
  let y := (⟨x.a,(96*x.b)%97,x.c,(96*x.d)%97⟩ : Digit)
  let z := x * y
  let u := y * (⟨z.a,0,(96*z.c)%97,0⟩ : Digit)
  (⟨((x*u).a ^ 95)%97,0,0,0⟩ : Digit) * u

def ok (x : Digit) : Bool := decide (x * inverse x = 1)

variable {K : Type} [CommRing K] [CharP K 97] {ζ : K}

def val (ζ : K) (x : Digit) : K :=
  x.a + x.b*ζ + x.c*ζ^2 + x.d*ζ^3

theorem cast_mod (n : ℕ) : ((n%97 : ℕ) : K) = n := (CharP.cast_eq_mod K 97 n).symm

theorem n97 : (97:K) = 0 := by
  exact_mod_cast CharP.cast_eq_zero K 97

theorem cast_sub (x y : ℕ) : ((x+96*y : ℕ) : K) = (x : K)-y := by
  push_cast
  linear_combination (y:K) * (n97 (K := K))

theorem add (ζ : K) (x y : Digit) : val ζ (x+y) = val ζ x + val ζ y := by
  change val ζ ⟨(x.a+y.a)%97,(x.b+y.b)%97,(x.c+y.c)%97,(x.d+y.d)%97⟩ = _
  simp only [val,cast_mod,Nat.cast_add]
  ring

theorem sub (ζ : K) (x y : Digit) : val ζ (x-y) = val ζ x - val ζ y := by
  change val ζ ⟨(x.a+96*y.a)%97,(x.b+96*y.b)%97,(x.c+96*y.c)%97,(x.d+96*y.d)%97⟩ = _
  simp only [val,cast_mod,cast_sub]
  ring

theorem mul (h : ζ^4 = 5) (x y : Digit) : val ζ (x*y) = val ζ x * val ζ y := by
  change val ζ (times x y) = _
  simp only [val,times,cast_mod,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linear_combination -((x.b:K)*y.d+x.c*y.c+x.d*y.b+(x.c*y.d+x.d*y.c)*ζ+x.d*y.d*ζ^2) * h

theorem transport (h : ζ^4 = 5) : Preserves (val ζ) := ⟨add ζ,sub ζ,mul h⟩

omit [CharP K 97] in
@[simp] theorem zero (ζ : K) : val ζ 0 = 0 := by
  change val ζ ⟨0,0,0,0⟩ = 0
  simp [val]

omit [CharP K 97] in
@[simp] theorem one (ζ : K) : val ζ 1 = 1 := by
  change val ζ ⟨1,0,0,0⟩ = 1
  simp [val]

theorem inv (h : ζ^4 = 5) {x : Digit} (hx : ok x) : val ζ x * val ζ (inverse x) = 1 := by
  rw [← mul h,show x * inverse x = 1 from of_decide_eq_true hx,one]

theorem ne [Nontrivial K] (h : ζ^4 = 5) {x : Digit} (hx : ok x) : val ζ x ≠ 0 :=
  left_ne_zero_of_mul_eq_one (inv h hx)

end Digit

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
