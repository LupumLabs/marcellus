import Max.Remeshing.SimplexBernsteinDiamondData
import Max.Remeshing.SimplexBernsteinPoly

/-!
# Identities among the diamond order polynomials

Kernel checks that the literal polynomials of `Max.SimplexBernsteinDiamondData` are the stated
expressions in the moment data, the cross Gram `G(s, t)`, the frame `U_a = [u_a, v_a]` and the
fields `h_a`, `h_a^-`. Each check computes the expression with `mul`, `sub`, `liftS`, `liftT` and
`diagonal` and tests the difference with `zeroTable`. Lean checks these identities, not the
integrals behind the moment data.
-/

namespace Max.SimplexBernsteinDiamondData

open Max.SimplexBernstein

set_option autoImplicit false

/-- Row `k`, entry `l` of `momentTable`, the coefficients of entry `(k, l)` of `M(a)`; `[]` when an
index is out of range. -/
def momentAt (k l : ℕ) : List ℚ := (momentTable.getD k []).getD l []

/-- Row `p`, entry `q` of `momentInverseTable`, entry `(p, q)` of `M(-1)⁻¹`; `0` when an index is
out of range. -/
def momentInverseAt (p q : ℕ) : ℚ := (momentInverseTable.getD p []).getD q 0

/-- The polynomial `s`. -/
def varS : List (List ℚ) := [[], [1]]

/-- The polynomial `t`. -/
def varT : List (List ℚ) := [[0, 1]]

/-- `M(t)_kl - ∑ p q, M(s)_kp M(-1)⁻¹_pq M(t)_ql` over `p, q < 3`, read through `momentAt` and
`momentInverseAt`; for `k, l < 3` it is entry `(k, l)` of `M(t) - M(s) M(-1)⁻¹ M(t)`. -/
def middle (k l : ℕ) : List (List ℚ) :=
  sub (liftT (momentAt k l)) (sumTables ([0, 1, 2].flatMap fun p => [0, 1, 2].map fun q =>
    smul (momentInverseAt p q) (mul (liftS (momentAt k p)) (liftT (momentAt q l)))))

/-- Entry `(0, 0)` of `N_sᵀ (M(t) - M(s) M(-1)⁻¹ M(t)) N_t`. -/
def gramExpr00 : List (List ℚ) :=
  sumTables [middle 0 0, smul (-1) (mul varS (middle 1 0)), smul (-1) (mul varT (middle 0 1)),
    mul (mul varS varT) (middle 1 1)]

/-- Entry `(0, 1)` of `N_sᵀ (M(t) - M(s) M(-1)⁻¹ M(t)) N_t`. -/
def gramExpr01 : List (List ℚ) := sub (middle 0 2) (mul varS (middle 1 2))

/-- Entry `(1, 0)` of `N_sᵀ (M(t) - M(s) M(-1)⁻¹ M(t)) N_t`. -/
def gramExpr10 : List (List ℚ) := sub (middle 2 0) (mul varT (middle 2 1))

/-- Entry `(1, 1)` of `N_sᵀ (M(t) - M(s) M(-1)⁻¹ M(t)) N_t`. -/
def gramExpr11 : List (List ℚ) := middle 2 2

/-- `gram00` for `(0, 0)`, `gram01` for `i = 0` and `j ≠ 0`, `gram10` for `i ≠ 0` and `j = 0`, and
`gram11` otherwise. -/
def gramAt : ℕ → ℕ → List (List ℚ)
  | 0, 0 => gram00
  | 0, _ => gram01
  | _, 0 => gram10
  | _, _ => gram11

/-- `liftS (diagonal (gramAt i j))`: for `i, j < 2`, entry `(i, j)` of `G_a` read in the first
variable. -/
def gramDiag (i j : ℕ) : List (List ℚ) := liftS (diagonal (gramAt i j))

/-- `frameU0`, `frameU1` for `i = 0` and `k = 0`, `k ≠ 0`, and `frameV0`, `frameV1` for `i ≠ 0` and
`k = 0`, `k ≠ 0`: for `k, i < 2`, entry `(k, i)` of `U_a`. -/
def frameAt : ℕ → ℕ → List ℚ
  | 0, 0 => frameU0
  | _, 0 => frameU1
  | 0, _ => frameV0
  | _, _ => frameV1

/-- `weight0` for `k = 0` and `weight1` otherwise. -/
def weightAt : ℕ → List ℚ
  | 0 => weight0
  | _ => weight1

/-- `weightMinus0` for `k = 0` and `weightMinus1` otherwise. -/
def weightMinusAt : ℕ → List ℚ
  | 0 => weightMinus0
  | _ => weightMinus1

/-- `∑ k l < 2` of `U_s[k, i] G_kl(s, t) U_t[l, j]` through `frameAt` and `gramAt`; for
`i, j < 2` entry `(i, j)` of `U_sᵀ G(s, t) U_t`. -/
def crossExpr (i j : ℕ) : List (List ℚ) :=
  sumTables ([0, 1].flatMap fun k => [0, 1].map fun l =>
    mul (mul (liftS (frameAt k i)) (gramAt k l)) (liftT (frameAt l j)))

/-- Through `frameAt`, `gramAt` and `w`, for `i < 2` entry `i` of `U_tᵀ (G_t k_t - G(s, t)ᵀ k_s)`
with `k` read from `w`. -/
def forwardExpr (w : ℕ → List ℚ) (i : ℕ) : List (List ℚ) :=
  sumTables ([0, 1].map fun k => mul (liftT (frameAt k i))
    (sub (sumTables ([0, 1].map fun l => mul (liftT (diagonal (gramAt k l))) (liftT (w l))))
      (sumTables ([0, 1].map fun l => mul (gramAt l k) (liftS (w l))))))

/-- Through `frameAt`, `gramAt` and `w`, for `i < 2` entry `i` of `U_sᵀ (G_s k_s - G(s, t) k_t)`
with `k` read from `w`. -/
def reverseExpr (w : ℕ → List ℚ) (i : ℕ) : List (List ℚ) :=
  sumTables ([0, 1].map fun k => mul (liftS (frameAt k i))
    (sub (sumTables ([0, 1].map fun l => mul (gramDiag k l) (liftS (w l))))
      (sumTables ([0, 1].map fun l => mul (gramAt k l) (liftT (w l))))))

/-- Through `frameAt`, `gramDiag` and `w`, for `i < 2` entry `i` of `U_aᵀ G_a k_a` read in the first
variable. -/
def startExpr (w : ℕ → List ℚ) (i : ℕ) : List (List ℚ) :=
  sumTables ([0, 1].map fun k => mul (liftS (frameAt k i))
    (sumTables ([0, 1].map fun l => mul (gramDiag k l) (liftS (w l)))))

/-- Through `frameAt` and `gramDiag`, for `i < 2` entry `(i, i)` of `U_aᵀ G_a U_a` read in the first
variable. -/
def frameGramExpr (i : ℕ) : List (List ℚ) :=
  sumTables ([0, 1].flatMap fun k => [0, 1].map fun l =>
    mul (mul (liftS (frameAt k i)) (gramDiag k l)) (liftS (frameAt l i)))

/-- The coefficients `(0, -1, 1)` of the multiplier `t - s` for `mulAffine`. -/
def gap : ℚ × ℚ × ℚ := (0, -1, 1)

theorem gram00_identity : zeroTable (sub gram00 gramExpr00) = true := by decide +kernel
theorem gram01_identity : zeroTable (sub gram01 gramExpr01) = true := by decide +kernel
theorem gram10_identity : zeroTable (sub gram10 gramExpr10) = true := by decide +kernel
theorem gram11_identity : zeroTable (sub gram11 gramExpr11) = true := by decide +kernel

theorem gramDiag_symm : zeroTable (sub (gramDiag 0 1) (gramDiag 1 0)) = true := by
  decide +kernel

theorem frameV0_identity :
    zeroTable (add (liftS frameV0)
      (add (mul (gramDiag 1 0) (liftS frameU0)) (mul (gramDiag 1 1) (liftS frameU1)))) = true := by
  decide +kernel

theorem frameV1_identity :
    zeroTable (sub (liftS frameV1)
      (add (mul (gramDiag 0 0) (liftS frameU0)) (mul (gramDiag 0 1) (liftS frameU1)))) = true := by
  decide +kernel

theorem cross00_identity : zeroTable (sub cross00 (crossExpr 0 0)) = true := by decide +kernel
theorem cross01_identity : zeroTable (sub cross01 (crossExpr 0 1)) = true := by decide +kernel
theorem cross10_identity : zeroTable (sub cross10 (crossExpr 1 0)) = true := by decide +kernel
theorem cross11_identity : zeroTable (sub cross11 (crossExpr 1 1)) = true := by decide +kernel

theorem cross01_quotient : zeroTable (sub (mulAffine gap cross01Quotient) cross01) = true := by
  decide +kernel
theorem cross10_quotient : zeroTable (sub (mulAffine gap cross10Quotient) cross10) = true := by
  decide +kernel

theorem frameUGram_identity : zeroTable (sub (liftS frameUGram) (frameGramExpr 0)) = true := by
  decide +kernel
theorem frameVGram_identity : zeroTable (sub (liftS frameVGram) (frameGramExpr 1)) = true := by
  decide +kernel

theorem start0_identity : zeroTable (sub (liftS start0) (startExpr weightAt 0)) = true := by
  decide +kernel
theorem start1_identity : zeroTable (sub (liftS start1) (startExpr weightAt 1)) = true := by
  decide +kernel
theorem startMinus0_identity :
    zeroTable (sub (liftS startMinus0) (startExpr weightMinusAt 0)) = true := by decide +kernel
theorem startMinus1_identity :
    zeroTable (sub (liftS startMinus1) (startExpr weightMinusAt 1)) = true := by decide +kernel

/-- The coefficients of `a^6 + 4 a^4 + 3 a^2 + 8`. -/
def loadScale : List ℚ := [8, 0, 3, 0, 4, 0, 1]

/-- The coefficients of `4 (1 - a^2) (9 a^2 + 8)` for `k = 0` and of `-24 (3 a^4 - a^2 + 2)`
otherwise. -/
def loadTarget : ℕ → List ℚ
  | 0 => [32, 0, 4, 0, -36]
  | _ => [-48, 0, 24, 0, -72]

/-- `load0` for `k = 0` and `load1` otherwise. -/
def loadAt : ℕ → List ℚ
  | 0 => load0
  | _ => load1

/-- Through `loadAt`, `gramDiag` and `loadTarget`, for `k < 2` entry `k` of
`12 d_a f_a - G_a (4 (1 - a^2) (9 a^2 + 8), -24 (3 a^4 - a^2 + 2))`. -/
def loadDefect (k : ℕ) : List (List ℚ) :=
  sub (smul 12 (mul (liftS loadScale) (liftS (loadAt k))))
    (sumTables ([0, 1].map fun l => mul (gramDiag k l) (liftS (loadTarget l))))

theorem load0_identity : zeroTable (loadDefect 0) = true := by decide +kernel
theorem load1_identity : zeroTable (loadDefect 1) = true := by decide +kernel

end Max.SimplexBernsteinDiamondData
