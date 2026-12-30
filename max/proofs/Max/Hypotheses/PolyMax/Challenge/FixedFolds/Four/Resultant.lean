import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # A quadratic and a monic quartic

Three steps of pseudo-division leave a linear equation for the second
variable. Substitution in the quadratic gives an eliminant. We can keep
all extraneous factors, since the reversed chart removes them.
-/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four


set_option autoImplicit false
section

variable {R : Type}

structure System (R : Type) where
  A : R
  B : R
  C : R
  f₃ : R
  f₂ : R
  f₁ : R
  f₀ : R

structure Row (R : Type) where
  L : R
  N : R
  E : R

section Op

variable [Add R] [Sub R] [Mul R]

def System.row (S : System R) : Row R :=
  let u := S.A * S.f₃ - S.B
  let v := S.A * (S.A * S.f₂ - S.C) - S.B * u
  let L := S.A * (S.A * (S.A * S.f₁) - S.C * u) - S.B * v
  let N := S.A * (S.A * (S.A * S.f₀)) - S.C * v
  ⟨L,N,S.A * N * N - S.B * N * L + S.C * L * L⟩

def sys (a b c d h : R) : System R :=
  let t := a + b + b
  let n := c + c + d
  let three (u : R) := u + u + u
  let A := three (a * b - a * a) - c - d - d
  let B := three (three (a*c)) - a*c + a*d - three (b*c+b*d) - b*c - b*c - b*d
  let C := (d-c)*n + (d-c)*n
  let f₃ := t+t
  let f₂ := t*t - n - n + three (h * (d-three (a*b)))
  let f₁ := three (h * (d*t + three (b*c))) - t*n - t*n
  let f₀ := n*n - three (h*d*n)
  ⟨A,B,C,f₃,f₂,f₁,f₀⟩

def chart (p q s a b t : R) : System R :=
  let r := t*t*t
  sys a (r*b) (p-r*s) (r*s-r*r*q) (t*t)

def eliminant (p q s a b t : R) : Row R := (chart p q s a b t).row

end Op

variable [CommRing R]

def System.quad (S : System R) (k : R) := (S.A * k + S.B) * k + S.C

def System.quartic (S : System R) (k : R) :=
  (((k + S.f₃)*k + S.f₂)*k + S.f₁)*k + S.f₀

theorem System.zero {S : System R} {k : R} (g : S.quad k = 0) (f : S.quartic k = 0) :
    S.row.L * k + S.row.N = 0 ∧ S.row.E = 0 := by
  have lin : S.row.L * k + S.row.N = 0 := by
    simp only [quad] at g
    simp only [quartic] at f
    simp only [row]
    linear_combination S.A^3 * f -
      (S.A^2*k^2 + S.A*(S.A*S.f₃-S.B)*k +
        (S.A*(S.A*S.f₂-S.C)-S.B*(S.A*S.f₃-S.B))) * g
  refine ⟨lin,?_⟩
  change S.A*S.row.N*S.row.N - S.B*S.row.N*S.row.L + S.C*S.row.L*S.row.L = 0
  unfold quad at g
  linear_combination S.row.L^2 * g +
    (S.A * (S.row.N - S.row.L*k) - S.B*S.row.L) * lin

theorem sys_quad (a b c d h k : R) :
    (sys a b c d h).quad k =
      (-3*a^2 + 3*a*b - c - 2*d)*k^2 +
        (8*a*c+a*d-5*b*c-4*b*d)*k - 2*(c-d)*(2*c+d) := by
  simp only [System.quad,sys]
  ring

theorem sys_quartic (a b c d h k : R) :
    (sys a b c d h).quartic k =
      (2*c+d-(a+2*b)*k-k^2)^2 - 3*h*(d*(2*c+d-(a+2*b)*k-k^2)-3*b*k*(c-a*k)) := by
  simp only [System.quartic,sys]
  ring

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
