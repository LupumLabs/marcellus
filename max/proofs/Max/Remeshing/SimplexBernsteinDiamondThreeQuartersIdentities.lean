import Max.Remeshing.SimplexBernsteinDiamondIdentities
import Max.Remeshing.SimplexBernsteinDiamondThreeQuartersData

/-!
# Identities among the diamond order polynomials of the interval `[-3/4, 3/4]`

Kernel checks that the literal polynomials of `Max.SimplexBernsteinDiamondThreeQuartersData` are
the stated expressions in the cross Gram `G(s, t)` of `Max.SimplexBernsteinDiamondData` (read
through `gramAt` and `gramDiag`) and the frame `U_a = [u_a, v_a]`: `(1 - a^2) v_a = R(G_a u_a)`
with `R(x, y) = (-y, x)`, `(1 + s) (1 - t)` times entry `(i, j)` of the literal cross polynomial
is entry `(i, j)` of `U_sᵀ G(s, t) U_t`, the off-diagonal entries are `t - s` times their literal
quotients, and `u_aᵀ G_a u_a` is `1 - a^2` times the literal form `frameUK` and `v_aᵀ G_a v_a` is
`(1 - a^2) d_a / 1152` times it, with `d_a = a^6 + 4 a^4 + 3 a^2 + 8` (`loadScale`). Each check
computes the expression with `mul`, `sub`, `liftS`, `liftT`, `diagonal` and `mulAffine` and tests
the difference with `zeroTable`. Lean checks these identities, not the integrals behind the moment
data.
-/

namespace Max.SimplexBernsteinDiamondThreeQuartersData

open Max.SimplexBernstein
open Max.SimplexBernsteinDiamondData (gramAt gramDiag gap loadScale)

set_option autoImplicit false

/-- `frameU0`, `frameU1` for `i = 0` and `k = 0`, `k ≠ 0`, and `frameV0`, `frameV1` for `i ≠ 0` and
`k = 0`, `k ≠ 0`: for `k, i < 2`, entry `(k, i)` of `U_a`. -/
def frameAt : ℕ → ℕ → List ℚ
  | 0, 0 => frameU0
  | _, 0 => frameU1
  | 0, _ => frameV0
  | _, _ => frameV1

/-- The coefficients `(1, 1, 0)` of the multiplier `1 + s` for `mulAffine`. -/
def lowerGap : ℚ × ℚ × ℚ := (1, 1, 0)

/-- The coefficients `(1, 0, -1)` of the multiplier `1 - t` for `mulAffine`. -/
def upperGap : ℚ × ℚ × ℚ := (1, 0, -1)

/-- The coefficients of `1 - a^2`. -/
def oneSubSq : List ℚ := [1, 0, -1]

/-- `∑ k l < 2` of `U_s[k, i] G_kl(s, t) U_t[l, j]` through `frameAt` and `gramAt`; for
`i, j < 2` entry `(i, j)` of `U_sᵀ G(s, t) U_t`. -/
def crossExpr (i j : ℕ) : List (List ℚ) :=
  sumTables ([0, 1].flatMap fun k => [0, 1].map fun l =>
    mul (mul (liftS (frameAt k i)) (gramAt k l)) (liftT (frameAt l j)))

/-- Through `frameAt` and `gramDiag`, for `i < 2` entry `(i, i)` of `U_aᵀ G_a U_a` read in the first
variable. -/
def frameGramExpr (i : ℕ) : List (List ℚ) :=
  sumTables ([0, 1].flatMap fun k => [0, 1].map fun l =>
    mul (mul (liftS (frameAt k i)) (gramDiag k l)) (liftS (frameAt l i)))

theorem frameV0_identity :
    zeroTable (add (mul (liftS oneSubSq) (liftS frameV0))
      (add (mul (gramDiag 1 0) (liftS frameU0)) (mul (gramDiag 1 1) (liftS frameU1)))) = true := by
  decide +kernel

theorem frameV1_identity :
    zeroTable (sub (mul (liftS oneSubSq) (liftS frameV1))
      (add (mul (gramDiag 0 0) (liftS frameU0)) (mul (gramDiag 0 1) (liftS frameU1)))) = true := by
  decide +kernel

theorem cross00_identity :
    zeroTable (sub (mulAffine lowerGap (mulAffine upperGap cross00)) (crossExpr 0 0)) = true := by
  decide +kernel
theorem cross01_identity :
    zeroTable (sub (mulAffine lowerGap (mulAffine upperGap cross01)) (crossExpr 0 1)) = true := by
  decide +kernel
theorem cross10_identity :
    zeroTable (sub (mulAffine lowerGap (mulAffine upperGap cross10)) (crossExpr 1 0)) = true := by
  decide +kernel
theorem cross11_identity :
    zeroTable (sub (mulAffine lowerGap (mulAffine upperGap cross11)) (crossExpr 1 1)) = true := by
  decide +kernel

theorem cross01_quotient : zeroTable (sub (mulAffine gap cross01Quotient) cross01) = true := by
  decide +kernel
theorem cross10_quotient : zeroTable (sub (mulAffine gap cross10Quotient) cross10) = true := by
  decide +kernel

theorem frameUGram_identity :
    zeroTable (sub (frameGramExpr 0) (mul (liftS oneSubSq) (liftS frameUK))) = true := by
  decide +kernel
theorem frameVGram_identity :
    zeroTable (sub (frameGramExpr 1)
      (smul (1 / 1152) (mul (liftS oneSubSq) (mul (liftS loadScale) (liftS frameUK))))) =
      true := by
  decide +kernel

end Max.SimplexBernsteinDiamondThreeQuartersData
