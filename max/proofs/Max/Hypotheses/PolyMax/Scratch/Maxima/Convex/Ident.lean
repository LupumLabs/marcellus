import Mathlib

/-! # Algebraic identities behind the closed forms of the report (triangle-shape coordinates)

The algebra of Theorems B and C of `reports/Convex.txt` (section 11 of the report; verdict
lean-identities of `reports/ConvexCheck.txt`: valid, and the identities are those the proofs
use, with the hypotheses the proofs have): `sum_tau_z` (Step 3 of Theorem B), `e2_single`
((C1)), `e2_sum` and `pair_x` (Steps 5 and 6 of Theorem B), `heron_mixed` (Step 2 of Theorem B),
`tau_tau` and `centre_shape` ((C3)). All by `linear_combination` or `ring`. Written by the
convexity prover of round two (fifteenth session, `lean/Ident.lean` of `max.6uwah8D8`),
recompiled by its checker (`max.7QrDMqtq`); moved here with a namespace and long lines wrapped,
the statements and the proofs unchanged.

x = (x₁,x₂,x₃) = cotangents of the angles of the triangle (a,b,x); y the same for (a,b,p*);
e₂(x) = x₁x₂ + x₂x₃ + x₃x₁ = 1 = e₂(y).  τᵢ = xⱼ + xₖ,  z = x + y,  L = e₂(z).
The normalised edge weights of one far charge are Ēₖ = 3 zᵢzⱼ/(L τₖ) − xₖ; write Nₖ = L τₖ Ēₖ.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.Ident

/-- Σ τₖ zₖ = e₂(z) when e₂(x) = e₂(y) = 1 (z = x + y). -/
theorem sum_tau_z (x1 x2 x3 y1 y2 y3 : ℝ) (hx : x1 * x2 + x2 * x3 + x3 * x1 = 1)
    (hy : y1 * y2 + y2 * y3 + y3 * y1 = 1) :
    (x2 + x3) * (x1 + y1) + (x1 + x3) * (x2 + y2) + (x1 + x2) * (x3 + y3) =
      (x1 + y1) * (x2 + y2) + (x2 + y2) * (x3 + y3) + (x3 + y3) * (x1 + y1) := by
  linear_combination hx - hy

/-- One far charge: Σₖ τₖ Nᵢ Nⱼ = L (9 z₁z₂z₃ − 2 L τ₁τ₂τ₃), i.e.
e₂(Ē) = 9 z₁z₂z₃/(L τ₁τ₂τ₃) − 2. -/
theorem e2_single (x1 x2 x3 z1 z2 z3 L : ℝ) (hx : x1 * x2 + x2 * x3 + x3 * x1 = 1)
    (hL : (x2 + x3) * z1 + (x1 + x3) * z2 + (x1 + x2) * z3 = L)
    (hL2 : z1 * z2 + z2 * z3 + z3 * z1 = L) :
    (x1 + x2) * (3 * z2 * z3 - L * (x2 + x3) * x1) * (3 * z1 * z3 - L * (x1 + x3) * x2) +
      (x2 + x3) * (3 * z1 * z3 - L * (x1 + x3) * x2) * (3 * z1 * z2 - L * (x1 + x2) * x3) +
      (x1 + x3) * (3 * z1 * z2 - L * (x1 + x2) * x3) * (3 * z2 * z3 - L * (x2 + x3) * x1) =
      L * (9 * z1 * z2 * z3 - 2 * L * ((x2 + x3) * (x1 + x3) * (x1 + x2))) := by
  linear_combination (9 * z1 * z2 * z3) * hL -
    (3 * L * ((x2 + x3) * (x1 + x3) * (x1 + x2))) * hL2 +
    (L ^ 2 * ((x2 + x3) * (x1 + x3) * (x1 + x2))) * hx

/-- A sum of far charges, with aₖ = Rₖ/τₖ and S = Σ aₖ τₖ:  e₂(3a − S x) = 9 e₂(a) − 2 S². -/
theorem e2_sum (x1 x2 x3 a1 a2 a3 : ℝ) (hx : x1 * x2 + x2 * x3 + x3 * x1 = 1) :
    (3 * a1 - (a1 * (x2 + x3) + a2 * (x1 + x3) + a3 * (x1 + x2)) * x1) *
        (3 * a2 - (a1 * (x2 + x3) + a2 * (x1 + x3) + a3 * (x1 + x2)) * x2) +
      (3 * a2 - (a1 * (x2 + x3) + a2 * (x1 + x3) + a3 * (x1 + x2)) * x2) *
        (3 * a3 - (a1 * (x2 + x3) + a2 * (x1 + x3) + a3 * (x1 + x2)) * x3) +
      (3 * a3 - (a1 * (x2 + x3) + a2 * (x1 + x3) + a3 * (x1 + x2)) * x3) *
        (3 * a1 - (a1 * (x2 + x3) + a2 * (x1 + x3) + a3 * (x1 + x2)) * x1) =
      9 * (a1 * a2 + a2 * a3 + a3 * a1) -
        2 * (a1 * (x2 + x3) + a2 * (x1 + x3) + a3 * (x1 + x2)) ^ 2 := by
  linear_combination (a1 * (x2 + x3) + a2 * (x1 + x3) + a3 * (x1 + x2)) ^ 2 * hx

/-- The pairing of the form vector with the shape: Σ τₖ (3aₖ − S xₖ) = S, i.e. B(x, Ē) = S/2. -/
theorem pair_x (x1 x2 x3 a1 a2 a3 : ℝ) (hx : x1 * x2 + x2 * x3 + x3 * x1 = 1) :
    (x2 + x3) * (3 * a1 - (a1 * (x2 + x3) + a2 * (x1 + x3) + a3 * (x1 + x2)) * x1) +
      (x1 + x3) * (3 * a2 - (a1 * (x2 + x3) + a2 * (x1 + x3) + a3 * (x1 + x2)) * x2) +
      (x1 + x2) * (3 * a3 - (a1 * (x2 + x3) + a2 * (x1 + x3) + a3 * (x1 + x2)) * x3) =
      a1 * (x2 + x3) + a2 * (x1 + x3) + a3 * (x1 + x2) := by
  linear_combination (-2 * (a1 * (x2 + x3) + a2 * (x1 + x3) + a3 * (x1 + x2))) * hx

/-- The mixed second derivative of the square root of the Heron form:
2 H H₁₂ − H₁ H₂ = 8 t₃ (t₁ + t₂ − t₃). -/
theorem heron_mixed (t1 t2 t3 : ℝ) :
    2 * (2 * (t1 * t2 + t2 * t3 + t3 * t1) - t1 ^ 2 - t2 ^ 2 - t3 ^ 2) * 2 -
      (2 * (t2 + t3 - t1)) * (2 * (t1 + t3 - t2)) = 8 * t3 * (t1 + t2 - t3) := by
  ring

/-- (xₖ + xᵢ)(xₖ + xⱼ) = 1 + xₖ² on the hyperboloid. -/
theorem tau_tau (x1 x2 x3 : ℝ) (hx : x1 * x2 + x2 * x3 + x3 * x1 = 1) :
    (x1 + x2) * (x1 + x3) = 1 + x1 ^ 2 := by
  linear_combination hx

/-- The centre: y = ((1 − xₖ²)/(2xₖ))ₖ = (cot(π − 2Aₖ))ₖ is again a shape, in the form cleared of
denominators. -/
theorem centre_shape (x1 x2 x3 : ℝ) (hx : x1 * x2 + x2 * x3 + x3 * x1 = 1) :
    x3 * (1 - x1 ^ 2) * (1 - x2 ^ 2) + x1 * (1 - x2 ^ 2) * (1 - x3 ^ 2) +
        x2 * (1 - x3 ^ 2) * (1 - x1 ^ 2) =
      4 * x1 * x2 * x3 := by
  linear_combination (x1 * x2 * x3 - (x1 + x2 + x3)) * hx

end Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.Ident
