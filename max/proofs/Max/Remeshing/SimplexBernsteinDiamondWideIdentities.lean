import Max.Remeshing.SimplexBernsteinDiamondIdentities
import Max.Remeshing.SimplexBernsteinDiamondWideData

/-!
# Identities among the diamond order polynomials of the wider interval

Kernel checks that the literal polynomials of `Max.SimplexBernsteinDiamondWideData` are the stated
expressions in the cross Gram `G(s, t)` of `Max.SimplexBernsteinDiamondData` (read through
`gramAt` and `gramDiag`), the frame `U_a = [u_a, v_a]`, the fields `h_a`, `hp_a` and the
direction `q_a`: `v_a = R(G_a u_a)`, the entries of `U_sᵀ G(s, t) U_t` and the quotients of its
off-diagonal entries by `t - s`, the forms `u_aᵀ G_a u_a`, `v_aᵀ G_a v_a` and `U_aᵀ G_a k_a` for
`k = h` and `k = hp`, the brackets `det[h_a, q_a]` and `det[q_a, hp_a]`, and
`4 q_a = loadTarget`, the vector of the load identity of `Max.SimplexBernsteinDiamondIdentities`.
Each check computes the expression with `mul`, `sub`, `liftS`, `liftT` and `diagonal` and tests the
difference with `zeroTable`. Lean checks these identities, not the integrals behind the moment
data.
-/

namespace Max.SimplexBernsteinDiamondWideData

open Max.SimplexBernstein
open Max.SimplexBernsteinDiamondData (gramAt gramDiag gap loadTarget)

set_option autoImplicit false

/-- `frameU0`, `frameU1` for `i = 0` and `k = 0`, `k ≠ 0`, and `frameV0`, `frameV1` for `i ≠ 0` and
`k = 0`, `k ≠ 0`: for `k, i < 2`, entry `(k, i)` of `U_a`. -/
def frameAt : ℕ → ℕ → List ℚ
  | 0, 0 => frameU0
  | _, 0 => frameU1
  | 0, _ => frameV0
  | _, _ => frameV1

/-- `weightH0` for `k = 0` and `weightH1` otherwise. -/
def weightHAt : ℕ → List ℚ
  | 0 => weightH0
  | _ => weightH1

/-- `weightHp0` for `k = 0` and `weightHp1` otherwise. -/
def weightHpAt : ℕ → List ℚ
  | 0 => weightHp0
  | _ => weightHp1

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

/-- `det[x, y] = x₀ y₁ - x₁ y₀` for vectors of polynomials of one variable, read in the first
variable. -/
def detExpr (x0 x1 y0 y1 : List ℚ) : List (List ℚ) :=
  sub (mul (liftS x0) (liftS y1)) (mul (liftS x1) (liftS y0))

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

theorem startH0_identity : zeroTable (sub (liftS startH0) (startExpr weightHAt 0)) = true := by
  decide +kernel
theorem startH1_identity : zeroTable (sub (liftS startH1) (startExpr weightHAt 1)) = true := by
  decide +kernel
theorem startHp0_identity : zeroTable (sub (liftS startHp0) (startExpr weightHpAt 0)) = true := by
  decide +kernel
theorem startHp1_identity : zeroTable (sub (liftS startHp1) (startExpr weightHpAt 1)) = true := by
  decide +kernel

theorem bracketH_identity :
    zeroTable (sub (liftS bracketH) (detExpr weightH0 weightH1 ghatDir0 ghatDir1)) = true := by
  decide +kernel
theorem bracketHp_identity :
    zeroTable (sub (liftS bracketHp) (detExpr ghatDir0 ghatDir1 weightHp0 weightHp1)) = true := by
  decide +kernel

theorem ghatDir0_identity :
    zeroTable (sub (liftS (loadTarget 0)) (smul 4 (liftS ghatDir0))) = true := by
  decide +kernel
theorem ghatDir1_identity :
    zeroTable (sub (liftS (loadTarget 1)) (smul 4 (liftS ghatDir1))) = true := by
  decide +kernel

end Max.SimplexBernsteinDiamondWideData
