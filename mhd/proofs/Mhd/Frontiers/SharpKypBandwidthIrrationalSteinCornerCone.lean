import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp KYP Bandwidth Ceilings, Unconditional Irrational-Frame Periodic Stein Bounds,
# Kappa-Free Diagonal Damping, 3D Corner Envelope, Subshock Entropy, and Box Coercivity

Mechanizes six analytical and algebraic results with zero `sorry` and standard axioms only:

1. **Sharp `m`-Tightened Gyroscopic KYP Ceiling & Scaling-Limit Witness**:
   - Matrix-to-scalar subspace Rayleigh-quotient bridge (`kyp_matrix_subspace_trace_ceilings`
     and uniform corollary `kyp_matrix_uniform_rayleigh_ceilings`) deriving the exact
     `(7 - 5 ρ)(m - 1)` Rayleigh-quotient ceilings on symmetric PSD `G_W, G_V` from
     `G_V = ρ G_W + (ρ - 1)(N - J)` under directional trace bounds.
   - Algebraic `tr(N)` elimination yielding BOTH the sharper square-root ceiling and the purely
     rational/integer polynomial gate
     `(35 + 24 δ)(V - W)^2 ≤ 24 δ (V + W)[(7 W - 5 V)(m - 1) + (V + W)]` under the scalar
     Rayleigh/operator-norm and `‖(ρ - 1) J v‖` triangle-inequality premises.
   - Strict dominance over `24 m δ (V + W)^2` for `m ≥ 2, 0 < W < V`, and the `m`-independent
     endpoint floor `δ ≥ 1/24` (`γ(S) ≤ 13/24`) at `5 V = 7 W` (equivalently at fixed `m` as
     `ρ → 7/5⁻`, or along any joint sequence with `(7 - 5 ρ)(m - 1) → 0`; along joint limits
     where `(7 - 5 ρ)(m - 1) → ∞`, the relaxed witness achieves `δ → 0`).
   - Explicit `(2 * m) × (2 * m)` trace-zero relaxed matrix witness
     (`kyp_m_indexed_traceless_commutator_matrix_witness`) proving `H_comm.trace = 0` and
     strict quadratic-form positivity `∀ z ≠ 0, 0 < zᵀ G_W z ∧ 0 < zᵀ G_V z` for
     `G_W = J_basis + H_comm`, `G_V = J_basis + ρ • H_comm`, paired with
     `kyp_m_indexed_witness_eventual_asymptotics` proving the size hypotheses hold for all
     sufficiently large `m ≥ M₀(ρ, ε)` and sandwiching `m * δ(m)` around the exact asymptotic
     constant `35 (√ρ - 1)^2 / (12 (7 - 5 ρ))`.
2. **Unconditional Cubic-Exponent Irrational-Frame Periodic Stein Height Floor**:
   - Integer Fibonacci norm `|u^2 - u v - v^2| ≥ 1` on `ℤ² \ {0}` and golden-ratio eigenvector
     Diophantine floor `|u φ + v|^2 / (1 + φ^2) > 1 / (10 H^2)`.
   - Unconditional periodic Stein midpoint anisotropy derived directly from the `(2k + 1)`-phase
     strict periodic Stein inequalities for `E = [[2, 1], [1, 1]]`, `E⁻¹ = [[1, -1], [-1, 2]]`,
     `F = [[0, 1/2], [-1/2, 0]]`: `w_-ᵀ N_k w_- / (w_+ᵀ N_k w_+) > ((3 + √5) / 2)^(4k) / 4`.
   - Composed unconditional cubic height floor: every factorization `N_k = (1/s) Q D M D Qᵀ`
     with integer `Q, M` of height `≤ H` and arbitrary positive real diagonal `D` obeys
     `((3 + √5) / 2)^(4k) < 320 H^6`, plus exact algebraic verification of the `3-4-5` rotated
     hyperbolic swap matrices.
3. **`κ`-Free Diagonal Damping Floor & Matrix-Level Commutant Edge Survival**:
   - End-to-end implication from the strict `2n × 2n` block diagonal Lyapunov inequality
     `2 η P - (S_Hᵀ P + P S_H) ≻ 0` (`P = diag(X, Y) ≻ 0`, unbounded `κ(P)`) to the vertexwise
     Schur inequalities and the `κ`-free polynomial floor `∃ i, 4 η^4 + 4 (c + deg i) η^2 > deg i`.
   - Matrix-level commutant edge survival: for symmetric `S` (`H = S^2`) and `E` commuting with `S`
     (`‖E‖₂ ≤ a r`), `|(H E)_{ij}| ≤ a r √(H_{ii} H_{jj})`, so `r √(H_{ii} H_{jj}) < 1` preserves
     edge `H_{ij} = -1` in `H (a I + E)`.
   - Exact `2 × 2` eigenpair counterexample (`H = [[3, -1], [-1, 3]]`, `Z = H⁻¹`) verifying
     `κ₂(Z) = 2 < 3 = (Λ + 1)/(Λ - 1)` while `(H Z)_{0,1} = 0`.
4. **Algebraic Two-Sided 3D Corner Stokes Envelope (`1/139 .. 20/3`) & Uniform Cone Iff**:
   - Exact cross-term cancellation `4 a (b / c^2) ≤ 4` and 4-stage bubble-elimination energy bound
     (`≤ 139^2 max(1, a/b^2, b/c^2) ∑ s_i`) across all simplex residual splits.
   - Exact strip upper-bound inequality `(25 / (3 (1 - r s))) [s^2/(r(1-r)) + r^2/(s(1-s))] ≤ (400/9) s^2/r`.
   - Unified two-sided algebraic envelope theorem: any inf-sup function `β₃(a, b, c)` obeying those
     4-stage lower and strip upper bounds satisfies `(1/139) min(1, b/√a, c/√b) ≤ β₃ ≤ (20/3) min(1, b/√a, c/√b)`
     and uniform power-law stability iff `2 p₁ ≤ p₂ ∧ 2 p₂ ≤ p₃` (the PDE Legendre Gram norms and
     Jensen averaging reduction to these bounds are verified symbolically in the companion replay).
5. **Two-Temperature Plasma Sonic Root, `A = 0` Obstruction, `4:1` Resonance, & FTC Subshock Entropy**:
   - Exact downstream sonic denominator `D_+(s) = (s + 3)(19 - 15 s) / (80 s^2)`, exact `A = 0`
     non-connection polynomial factorization, exact `4:1` downstream resonance sign change on `B_*`
     (`C(99/100) = 285561/585640000 > 0`, `C(101/100) = -544653/1171280000 < 0`), exact dual
     `HasDerivAt` identities, and direct FTC/interval-integral proof of strict ion-entropy increase
     `I(u_R, T_j) u_R^(2/3) > I(u_L, T_j) u_L^(2/3)` across every compressive isothermal jump whose
     sonic denominator crosses from negative on `(u_R, u_s)` to positive on `(u_s, u_L)` (the
     physical supersonic-to-subsonic crossing of the upper sonic root `u_{s,+}`).
6. **Conducting-Box Analytical Coercivity `135/16` & Tightened Sublevel Slope Box**:
   - Universal midpoint lower bound `‖Φ(1/2)‖₁ ≥ 5/4` for EVERY `F ∈ ℝ` (including nonsymmetric
     masks), with exact equality `Φ(1/2) = (-1/16, 9/16, 9/16, -1/16)`, `‖Φ(1/2)‖₁ = 5/4` at `F = 1/2`.
   - Universal `‖Ψ(z)‖₁ ≥ max(1, w(z))`, direct `intervalIntegral` proof of the Lipschitz trapezoid
     bound `1 ≤ M (1 - M / L)` for any continuous `L`-Lipschitz unit-integral mask with
     `w(0) = w(1) = 0` and `0 ≤ w ≤ M ≤ L/2`, and conditional scalar coercivity deriving `R ≥ 135/16`
     and the tightened sublevel box `1.211 < M < 2.1`, `L < 6.951` at `r = 10521/1000` from
     `(5/4) L M ≤ R` and `1 ≤ M (1 - M / L)`.
-/

namespace Mhd.Frontiers.SharpKypBandwidthIrrationalSteinCornerCone

open scoped BigOperators
open Matrix

/-! ## Section 1: Sharp `m`-Tightened Gyroscopic KYP Ceiling & `m`-Indexed Witness -/

/-- Exact operator-norm ceilings on `G_W` and `G_V` from orthogonal-subspace trace bounds. -/
theorem kyp_sharp_operator_norm_ceilings
    (m : ℕ) (ρ trN L_W L_V sW sV : ℝ)
    (hρ : 1 < ρ)
    (h_trW : L_W + sW ≤ (2 : ℝ) / 5 * m - trN)
    (h_sW : ρ * sW ≥ (ρ - 1) * ((7 : ℝ) / 5 * ((m : ℝ) - 1) - trN))
    (h_trV : L_V + sV ≤ (2 : ℝ) / 5 * m - trN)
    (h_sV : sV ≥ (ρ - 1) * ((m : ℝ) - 1)) :
    ρ * L_W ≤ ((7 - 5 * ρ) * ((m : ℝ) - 1) + 2 * ρ) / 5 - trN ∧
      L_V ≤ ((7 - 5 * ρ) * ((m : ℝ) - 1) + 2) / 5 - trN := by
  have hρ_pos : 0 < ρ := by linarith
  constructor
  · have h1 : ρ * (L_W + sW) ≤ ρ * ((2 : ℝ) / 5 * m - trN) :=
      mul_le_mul_of_nonneg_left h_trW hρ_pos.le
    linarith
  · linarith

/-- Matrix-to-scalar orthogonal-subspace Rayleigh-quotient bridge: for symmetric PSD `2m × 2m`
matrices `G_W, G_V, N` satisfying the two-frequency congruence identity
`G_V = ρ • G_W + (ρ - 1) • (N - J)` (where `J = diag(-I_m, (7/5) I_m)` on `Fin m ⊕ Fin m`),
derive the exact Rayleigh-quotient ceilings `ρ * (x ⬝ᵥ G_W x) ≤ ((7 - 5 ρ)(m - 1) + 2 ρ) / 5 - trN`
and `x ⬝ᵥ G_V x ≤ ((7 - 5 ρ)(m - 1) + 2) / 5 - trN` for any vector `x` accompanied by `(m - 1)`
unit vectors in `ran(P₂)` and `ran(P₁)` satisfying the directional trace bounds `h_trW, h_trN_W, h_trV`
(which follow from `tr(G_W) = tr(G_V) = (2/5) m - tr(N)` and Gram-Schmidt orthonormalization). -/
theorem kyp_matrix_subspace_trace_ceilings
    (m : ℕ) (hm : 1 ≤ m) (ρ trN : ℝ) (hρ : 1 < ρ)
    (G_W G_V N : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
    (_hGW_symm : G_Wᵀ = G_W) (_hGV_symm : G_Vᵀ = G_V)
    (hGW_psd : ∀ z, 0 ≤ z ⬝ᵥ (G_W *ᵥ z))
    (hGV_psd : ∀ z, 0 ≤ z ⬝ᵥ (G_V *ᵥ z))
    (hN_psd : ∀ z, 0 ≤ z ⬝ᵥ (N *ᵥ z))
    (h_cong : ∀ z, z ⬝ᵥ (G_V *ᵥ z) =
      ρ * (z ⬝ᵥ (G_W *ᵥ z)) + (ρ - 1) * (z ⬝ᵥ (N *ᵥ z) -
        (-∑ i : Fin m, (z (Sum.inl i)) ^ 2 + (7 : ℝ) / 5 * ∑ i : Fin m, (z (Sum.inr i)) ^ 2)))
    (x : Fin m ⊕ Fin m → ℝ)
    (vW : Fin (m - 1) → (Fin m ⊕ Fin m → ℝ))
    (vV : Fin (m - 1) → (Fin m ⊕ Fin m → ℝ))
    (hvW_in_P2 : ∀ j i, vW j (Sum.inl i) = 0)
    (hvW_unit : ∀ j, ∑ i : Fin m, (vW j (Sum.inr i)) ^ 2 = 1)
    (hvV_in_P1 : ∀ j i, vV j (Sum.inr i) = 0)
    (hvV_unit : ∀ j, ∑ i : Fin m, (vV j (Sum.inl i)) ^ 2 = 1)
    (h_trW : x ⬝ᵥ (G_W *ᵥ x) + ∑ j : Fin (m - 1), vW j ⬝ᵥ (G_W *ᵥ vW j) ≤ (2 : ℝ) / 5 * m - trN)
    (h_trN_W : ∑ j : Fin (m - 1), vW j ⬝ᵥ (N *ᵥ vW j) ≤ trN)
    (h_trV : x ⬝ᵥ (G_V *ᵥ x) + ∑ j : Fin (m - 1), vV j ⬝ᵥ (G_V *ᵥ vV j) ≤ (2 : ℝ) / 5 * m - trN) :
    ρ * (x ⬝ᵥ (G_W *ᵥ x)) ≤ ((7 - 5 * ρ) * ((m : ℝ) - 1) + 2 * ρ) / 5 - trN ∧
      x ⬝ᵥ (G_V *ᵥ x) ≤ ((7 - 5 * ρ) * ((m : ℝ) - 1) + 2) / 5 - trN := by
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm, Nat.cast_one]
  have h_sW :
      ρ * (∑ j : Fin (m - 1), vW j ⬝ᵥ (G_W *ᵥ vW j)) ≥
        (ρ - 1) * ((7 : ℝ) / 5 * ((m : ℝ) - 1) - trN) := by
    have h_each : ∀ j : Fin (m - 1),
        (ρ - 1) * ((7 : ℝ) / 5 - vW j ⬝ᵥ (N *ᵥ vW j)) ≤ ρ * (vW j ⬝ᵥ (G_W *ᵥ vW j)) := by
      intro j
      have h0 := hGV_psd (vW j)
      have hc := h_cong (vW j)
      have h_inl : ∑ i : Fin m, (vW j (Sum.inl i)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hvW_in_P2 j i]; ring
      rw [h_inl, hvW_unit j] at hc
      linarith only [h0, hc]
    have h_sum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h_each j
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm1_cast] at h_sum
    have h_sub : (7 : ℝ) / 5 * ((m : ℝ) - 1) - trN ≤
        ((m : ℝ) - 1) * ((7 : ℝ) / 5) - ∑ j : Fin (m - 1), vW j ⬝ᵥ (N *ᵥ vW j) := by
      linarith only [h_trN_W]
    have h_mul := mul_le_mul_of_nonneg_left h_sub (by linarith only [hρ] : 0 ≤ ρ - 1)
    linarith only [h_sum, h_mul]
  have h_sV : ∑ j : Fin (m - 1), vV j ⬝ᵥ (G_V *ᵥ vV j) ≥ (ρ - 1) * ((m : ℝ) - 1) := by
    have h_each : ∀ j : Fin (m - 1), ρ - 1 ≤ vV j ⬝ᵥ (G_V *ᵥ vV j) := by
      intro j
      have h0 := hGW_psd (vV j)
      have hN0 := hN_psd (vV j)
      have hc := h_cong (vV j)
      have h_inr : ∑ i : Fin m, (vV j (Sum.inr i)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hvV_in_P1 j i]; ring
      rw [h_inr, hvV_unit j] at hc
      nlinarith only [h0, hN0, hc, hρ]
    have h_sum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h_each j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm1_cast] at h_sum
    linarith only [h_sum]
  exact kyp_sharp_operator_norm_ceilings m ρ trN
    (x ⬝ᵥ (G_W *ᵥ x)) (x ⬝ᵥ (G_V *ᵥ x))
    (∑ j : Fin (m - 1), vW j ⬝ᵥ (G_W *ᵥ vW j))
    (∑ j : Fin (m - 1), vV j ⬝ᵥ (G_V *ᵥ vV j))
    hρ h_trW h_sW h_trV h_sV

/-- Uniform-over-unit-vectors Rayleigh-quotient ceiling corollary: whenever every unit vector `x`
admits complementary `(m - 1)`-tuples in `ran(P₂)` and `ran(P₁)` obeying the directional trace
bounds against `trN = N.trace`, BOTH `ρ * (x ⬝ᵥ G_W x)` and `x ⬝ᵥ G_V x` obey the uniform
operator-norm ceilings over all unit vectors `x`. -/
theorem kyp_matrix_uniform_rayleigh_ceilings
    (m : ℕ) (hm : 1 ≤ m) (ρ : ℝ) (hρ : 1 < ρ)
    (G_W G_V N : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
    (hGW_symm : G_Wᵀ = G_W) (hGV_symm : G_Vᵀ = G_V)
    (hGW_psd : ∀ z, 0 ≤ z ⬝ᵥ (G_W *ᵥ z))
    (hGV_psd : ∀ z, 0 ≤ z ⬝ᵥ (G_V *ᵥ z))
    (hN_psd : ∀ z, 0 ≤ z ⬝ᵥ (N *ᵥ z))
    (h_cong : ∀ z, z ⬝ᵥ (G_V *ᵥ z) =
      ρ * (z ⬝ᵥ (G_W *ᵥ z)) + (ρ - 1) * (z ⬝ᵥ (N *ᵥ z) -
        (-∑ i : Fin m, (z (Sum.inl i)) ^ 2 + (7 : ℝ) / 5 * ∑ i : Fin m, (z (Sum.inr i)) ^ 2)))
    (h_compl : ∀ x : Fin m ⊕ Fin m → ℝ, x ⬝ᵥ x = 1 →
      ∃ (vW vV : Fin (m - 1) → (Fin m ⊕ Fin m → ℝ)),
        (∀ j i, vW j (Sum.inl i) = 0) ∧
        (∀ j, ∑ i : Fin m, (vW j (Sum.inr i)) ^ 2 = 1) ∧
        (∀ j i, vV j (Sum.inr i) = 0) ∧
        (∀ j, ∑ i : Fin m, (vV j (Sum.inl i)) ^ 2 = 1) ∧
        (x ⬝ᵥ (G_W *ᵥ x) + ∑ j : Fin (m - 1), vW j ⬝ᵥ (G_W *ᵥ vW j) ≤ (2 : ℝ) / 5 * m - N.trace) ∧
        (∑ j : Fin (m - 1), vW j ⬝ᵥ (N *ᵥ vW j) ≤ N.trace) ∧
        (x ⬝ᵥ (G_V *ᵥ x) + ∑ j : Fin (m - 1), vV j ⬝ᵥ (G_V *ᵥ vV j) ≤ (2 : ℝ) / 5 * m - N.trace)) :
    ∀ x : Fin m ⊕ Fin m → ℝ, x ⬝ᵥ x = 1 →
      ρ * (x ⬝ᵥ (G_W *ᵥ x)) ≤ ((7 - 5 * ρ) * ((m : ℝ) - 1) + 2 * ρ) / 5 - N.trace ∧
      x ⬝ᵥ (G_V *ᵥ x) ≤ ((7 - 5 * ρ) * ((m : ℝ) - 1) + 2) / 5 - N.trace := by
  intro x hx
  rcases h_compl x hx with ⟨vW, vV, h1, h2, h3, h4, h5, h6, h7⟩
  exact kyp_matrix_subspace_trace_ceilings m hm ρ N.trace hρ G_W G_V N
    hGW_symm hGV_symm hGW_psd hGV_psd hN_psd h_cong x vW vV h1 h2 h3 h4 h5 h6 h7

/-- Pre-Cauchy-Schwarz sharp square-root joint KYP ceiling with purely algebraic elimination of
`trN`: `(35 + 24 δ)(ρ - 1)^2 ≤ 12 δ (√(ρ ((7 - 5 ρ)(m - 1) + 2 ρ)) + √((7 - 5 ρ)(m - 1) + 2))^2`. -/
theorem kyp_sharp_bandwidth_ceiling_sqrt
    (m : ℕ) (W V δ r s0 trN L_W L_V normJv : ℝ)
    (hW : 0 < W) (hWV : W < V) (hV7 : 5 * V ≤ 7 * W)
    (hr : 0 ≤ r) (hs0 : 0 ≤ s0) (htrN : 0 ≤ trN)
    (hLW0 : 0 ≤ L_W) (hLV0 : 0 ≤ L_V) (hJv0 : 0 ≤ normJv)
    (h_rs : r + s0 = (12 : ℝ) / 5 * δ)
    (h_normJv : normJv ^ 2 = (35 + 24 * δ) / 25)
    (h_LW : (V / W) * L_W ≤ ((7 - 5 * (V / W)) * ((m : ℝ) - 1) + 2 * (V / W)) / 5 - trN)
    (h_LV : L_V ≤ ((7 - 5 * (V / W)) * ((m : ℝ) - 1) + 2) / 5 - trN)
    (h_tri : (V / W - 1) * normJv ≤
      ((V / W) * Real.sqrt L_W + Real.sqrt L_V) * Real.sqrt r +
        (V / W - 1) * Real.sqrt (trN * s0)) :
    let ρ : ℝ := V / W
    (35 + 24 * δ) * (ρ - 1) ^ 2 ≤
      12 * δ * (Real.sqrt (ρ * ((7 - 5 * ρ) * ((m : ℝ) - 1) + 2 * ρ)) +
        Real.sqrt ((7 - 5 * ρ) * ((m : ℝ) - 1) + 2)) ^ 2 := by
  intro ρ
  have hρ_gt : 1 < ρ := by rw [one_lt_div hW]; exact hWV
  have hρ_pos : 0 < ρ := by linarith only [hρ_gt]
  have hρ_le : ρ ≤ 7 / 5 := by rw [div_le_iff₀ hW]; linarith only [hV7]
  set A0 : ℝ := ρ * (((7 - 5 * ρ) * ((m : ℝ) - 1) + 2 * ρ) / 5)
  set B0 : ℝ := ((7 - 5 * ρ) * ((m : ℝ) - 1) + 2) / 5
  have h_A_le : ρ ^ 2 * L_W ≤ A0 - ρ * trN := by
    have h1 := mul_le_mul_of_nonneg_left h_LW hρ_pos.le
    dsimp [A0]; linarith only [h1]
  have h_B_le : L_V ≤ B0 - trN := h_LV
  have h_A_nn : 0 ≤ A0 - ρ * trN := by
    have hnn : 0 ≤ ρ ^ 2 * L_W := by positivity
    linarith only [hnn, h_A_le]
  have h_B_nn : 0 ≤ B0 - trN := by linarith only [hLV0, h_B_le]
  have h_A0_nn : 0 ≤ A0 := by nlinarith only [h_A_nn, hρ_pos, htrN]
  have h_B0_nn : 0 ≤ B0 := by linarith only [h_B_nn, htrN]
  -- Algebraic monotonicity in `trN`: `(√(A0 - ρ t) + √(B0 - t))^2 + (ρ - 1)^2 t ≤ (√A0 + √B0)^2`
  have h_sqrt_A : ρ * Real.sqrt L_W ≤ Real.sqrt (A0 - ρ * trN) := by
    have h1 : ρ * Real.sqrt L_W = Real.sqrt (ρ ^ 2 * L_W) := by
      rw [Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ_pos.le]
    rw [h1]
    exact Real.sqrt_le_sqrt h_A_le
  have h_sqrt_B : Real.sqrt L_V ≤ Real.sqrt (B0 - trN) := Real.sqrt_le_sqrt h_B_le
  have h_sq_sub :
      (ρ * Real.sqrt L_W + Real.sqrt L_V) ^ 2 ≤
        (Real.sqrt (A0 - ρ * trN) + Real.sqrt (B0 - trN)) ^ 2 := by
    have hnn : 0 ≤ ρ * Real.sqrt L_W + Real.sqrt L_V := by positivity
    exact pow_le_pow_left₀ hnn (add_le_add h_sqrt_A h_sqrt_B) 2
  have h_trN_elim :
      (Real.sqrt (A0 - ρ * trN) + Real.sqrt (B0 - trN)) ^ 2 + (ρ - 1) ^ 2 * trN ≤
        (Real.sqrt A0 + Real.sqrt B0) ^ 2 := by
    have h_s1 : Real.sqrt (A0 - ρ * trN) ^ 2 = A0 - ρ * trN := Real.sq_sqrt h_A_nn
    have h_s2 : Real.sqrt (B0 - trN) ^ 2 = B0 - trN := Real.sq_sqrt h_B_nn
    have h_s3 : Real.sqrt A0 ^ 2 = A0 := Real.sq_sqrt h_A0_nn
    have h_s4 : Real.sqrt B0 ^ 2 = B0 := Real.sq_sqrt h_B0_nn
    have h_cross :
        Real.sqrt (A0 - ρ * trN) * Real.sqrt (B0 - trN) ≤ Real.sqrt A0 * Real.sqrt B0 :=
      mul_le_mul (Real.sqrt_le_sqrt (by nlinarith only [hρ_pos, htrN]))
        (Real.sqrt_le_sqrt (by linarith only [htrN])) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h_coeff : (ρ - 1) ^ 2 ≤ ρ + 1 := by nlinarith only [hρ_gt, hρ_le]
    have h_lin : ((ρ - 1) ^ 2 - (ρ + 1)) * trN ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith only [h_coeff]) htrN
    have h_expand :
        (Real.sqrt A0 + Real.sqrt B0) ^ 2 -
          ((Real.sqrt (A0 - ρ * trN) + Real.sqrt (B0 - trN)) ^ 2 + (ρ - 1) ^ 2 * trN) =
          (ρ + 1 - (ρ - 1) ^ 2) * trN +
            2 * (Real.sqrt A0 * Real.sqrt B0 - Real.sqrt (A0 - ρ * trN) * Real.sqrt (B0 - trN)) := by
      rw [add_sq, add_sq, h_s1, h_s2, h_s3, h_s4]
      ring
    linarith only [h_expand, h_lin, h_cross]
  -- 2D Cauchy-Schwarz on `(r, s0)`
  have h_cs_rs :
      ((ρ * Real.sqrt L_W + Real.sqrt L_V) * Real.sqrt r +
          (ρ - 1) * Real.sqrt (trN * s0)) ^ 2 ≤
        ((ρ * Real.sqrt L_W + Real.sqrt L_V) ^ 2 + (ρ - 1) ^ 2 * trN) * (r + s0) := by
    rw [Real.sqrt_mul htrN s0]
    set A : ℝ := ρ * Real.sqrt L_W + Real.sqrt L_V
    set B : ℝ := (ρ - 1) * Real.sqrt trN
    have h_sr : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr
    have h_ss : Real.sqrt s0 ^ 2 = s0 := Real.sq_sqrt hs0
    have h_st : Real.sqrt trN ^ 2 = trN := Real.sq_sqrt htrN
    have h_id :
        (A ^ 2 + (ρ - 1) ^ 2 * trN) * (r + s0) -
          (A * Real.sqrt r + (ρ - 1) * (Real.sqrt trN * Real.sqrt s0)) ^ 2 =
          (A * Real.sqrt s0 - B * Real.sqrt r) ^ 2 := by
      dsimp [B]; ring_nf; rw [h_sr, h_ss, h_st]; ring
    linarith only [h_id, sq_nonneg (A * Real.sqrt s0 - B * Real.sqrt r)]
  have h_lhs_nn : 0 ≤ (ρ - 1) * normJv := mul_nonneg (by linarith only [hρ_gt]) hJv0
  have h_sq := pow_le_pow_left₀ h_lhs_nn h_tri 2
  have h_rs_nn : 0 ≤ r + s0 := by linarith only [hr, hs0]
  have h_br : (ρ * Real.sqrt L_W + Real.sqrt L_V) ^ 2 + (ρ - 1) ^ 2 * trN ≤
      (Real.sqrt A0 + Real.sqrt B0) ^ 2 := by linarith only [h_sq_sub, h_trN_elim]
  have h_comb :
      (ρ - 1) ^ 2 * normJv ^ 2 ≤ (Real.sqrt A0 + Real.sqrt B0) ^ 2 * (r + s0) := by
    have h1 := mul_le_mul_of_nonneg_right h_br h_rs_nn
    have hsq_eq : ((ρ - 1) * normJv) ^ 2 = (ρ - 1) ^ 2 * normJv ^ 2 := mul_pow _ _ 2
    linarith only [h_sq, hsq_eq, h_cs_rs, h1]
  rw [h_normJv, h_rs] at h_comb
  -- Factor `1/5` out of `√A0 + √B0`
  have h_fac :
      5 * (Real.sqrt A0 + Real.sqrt B0) ^ 2 =
        (Real.sqrt (ρ * ((7 - 5 * ρ) * ((m : ℝ) - 1) + 2 * ρ)) +
          Real.sqrt ((7 - 5 * ρ) * ((m : ℝ) - 1) + 2)) ^ 2 := by
    have h5A : 5 * A0 = ρ * ((7 - 5 * ρ) * ((m : ℝ) - 1) + 2 * ρ) := by dsimp [A0]; ring
    have h5B : 5 * B0 = (7 - 5 * ρ) * ((m : ℝ) - 1) + 2 := by dsimp [B0]; ring
    rw [← h5A, ← h5B, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5)]
    have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [h5sq]
    ring
  rw [← h_fac]
  linarith only [h_comb]

/-- Purely rational/integer polynomial joint ceiling derived algebraically from `L_W, L_V`:
`(35 + 24 δ)(V - W)^2 ≤ 24 δ (V + W)[(7 W - 5 V)(m - 1) + (V + W)]`. -/
theorem kyp_sharp_bandwidth_ceiling_exact
    (m : ℕ) (W V δ r s0 trN L_W L_V normJv : ℝ)
    (hW : 0 < W) (hWV : W < V) (hV7 : 5 * V ≤ 7 * W)
    (hδ : 0 ≤ δ) (hr : 0 ≤ r) (hs0 : 0 ≤ s0) (htrN : 0 ≤ trN)
    (hLW0 : 0 ≤ L_W) (hLV0 : 0 ≤ L_V) (hJv0 : 0 ≤ normJv)
    (h_rs : r + s0 = (12 : ℝ) / 5 * δ)
    (h_normJv : normJv ^ 2 = (35 + 24 * δ) / 25)
    (h_LW : (V / W) * L_W ≤ ((7 - 5 * (V / W)) * ((m : ℝ) - 1) + 2 * (V / W)) / 5 - trN)
    (h_LV : L_V ≤ ((7 - 5 * (V / W)) * ((m : ℝ) - 1) + 2) / 5 - trN)
    (h_tri : (V / W - 1) * normJv ≤
      ((V / W) * Real.sqrt L_W + Real.sqrt L_V) * Real.sqrt r +
        (V / W - 1) * Real.sqrt (trN * s0)) :
    (35 + 24 * δ) * (V - W) ^ 2 ≤
      24 * δ * (V + W) * ((7 * W - 5 * V) * ((m : ℝ) - 1) + (V + W)) := by
  set ρ : ℝ := V / W
  have hρ_gt : 1 < ρ := by rw [one_lt_div hW]; exact hWV
  have hρ_pos : 0 < ρ := by linarith only [hρ_gt]
  have h_sqrt := kyp_sharp_bandwidth_ceiling_sqrt m W V δ r s0 trN L_W L_V normJv
    hW hWV hV7 hr hs0 htrN hLW0 hLV0 hJv0 h_rs h_normJv h_LW h_LV h_tri
  -- Weighted 2D Cauchy-Schwarz: `(√(ρ X) + √Y)^2 ≤ (ρ + 1)(X + Y)`
  set X : ℝ := (7 - 5 * ρ) * ((m : ℝ) - 1) + 2 * ρ
  set Y : ℝ := (7 - 5 * ρ) * ((m : ℝ) - 1) + 2
  have hX_nn : 0 ≤ X := by
    have h1 : 0 ≤ ρ * L_W + trN := by positivity
    linarith only [h_LW, h1]
  have hY_nn : 0 ≤ Y := by
    have h1 : 0 ≤ L_V + trN := by positivity
    linarith only [h_LV, h1]
  have h_cs : (Real.sqrt (ρ * X) + Real.sqrt Y) ^ 2 ≤ (ρ + 1) * (X + Y) := by
    rw [Real.sqrt_mul hρ_pos.le X]
    have h_sρ : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ_pos.le
    have h_sX : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX_nn
    have h_sY : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt hY_nn
    have h_id :
        (ρ + 1) * (X + Y) - (Real.sqrt ρ * Real.sqrt X + Real.sqrt Y) ^ 2 =
          (Real.sqrt X - Real.sqrt ρ * Real.sqrt Y) ^ 2 := by
      ring_nf; rw [h_sρ, h_sX, h_sY]; ring
    linarith only [h_id, sq_nonneg (Real.sqrt X - Real.sqrt ρ * Real.sqrt Y)]
  have h_sum_XY : X + Y = 2 * ((7 - 5 * ρ) * ((m : ℝ) - 1) + (ρ + 1)) := by dsimp [X, Y]; ring
  have h_scaled :
      (35 + 24 * δ) * (ρ - 1) ^ 2 ≤
        24 * δ * (ρ + 1) * ((7 - 5 * ρ) * ((m : ℝ) - 1) + (ρ + 1)) := by
    have h1 := mul_le_mul_of_nonneg_left h_cs (by positivity : 0 ≤ 12 * δ)
    dsimp [ρ] at h_sqrt
    linarith only [h_sqrt, h1, h_sum_XY]
  have hW2 : 0 < W ^ 2 := sq_pos_of_pos hW
  have h_mul := mul_le_mul_of_nonneg_right h_scaled hW2.le
  have hW_ne : W ≠ 0 := hW.ne'
  have h_lhs_eq : (35 + 24 * δ) * (ρ - 1) ^ 2 * W ^ 2 = (35 + 24 * δ) * (V - W) ^ 2 := by
    dsimp [ρ]; field_simp [hW_ne]
  have h_rhs_eq :
      24 * δ * (ρ + 1) * ((7 - 5 * ρ) * ((m : ℝ) - 1) + (ρ + 1)) * W ^ 2 =
        24 * δ * (V + W) * ((7 * W - 5 * V) * ((m : ℝ) - 1) + (V + W)) := by
    dsimp [ρ]; field_simp [hW_ne]
  linarith only [h_mul, h_lhs_eq, h_rhs_eq]

/-- Strict dominance over the linear-`m` ceiling `24 m δ (V + W)^2` for every `m ≥ 2`, `δ > 0`,
and `0 < W < V`: exact margin `144 δ (V - W)(V + W)(m - 1) > 0`. -/
theorem kyp_sharp_ceiling_strictly_dominates_linear_m
    (m : ℕ) (W V δ : ℝ)
    (hm : 2 ≤ m) (hW : 0 < W) (hWV : W < V) (hδ : 0 < δ) :
    24 * (m : ℝ) * δ * (V + W) ^ 2 -
      24 * δ * (V + W) * ((7 * W - 5 * V) * ((m : ℝ) - 1) + (V + W)) =
        144 * δ * (V - W) * (V + W) * ((m : ℝ) - 1) ∧
    0 < 144 * δ * (V - W) * (V + W) * ((m : ℝ) - 1) := by
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hVW_pos : 0 < V - W := by linarith
  have hVpW_pos : 0 < V + W := by linarith
  constructor
  · ring
  · positivity

/-- At the critical bandwidth endpoint `5 V = 7 W` (`ρ = 7/5`, and hence along any fixed-`m`
sequence as `ρ → 7/5⁻` or any joint sequence with `(7 - 5 ρ)(m - 1) → 0`), `m` drops out
identically and the sharp ceiling forces `δ ≥ 1/24` (`γ(S) ≤ 13/24`) under the same scalar
operator-norm and triangle-inequality hypotheses as `kyp_sharp_bandwidth_ceiling_exact`. -/
theorem kyp_critical_endpoint_m_independent_floor
    (m : ℕ) (W V δ r s0 trN L_W L_V normJv : ℝ)
    (hW : 0 < W) (hcrit : 5 * V = 7 * W)
    (hδ : 0 ≤ δ) (hr : 0 ≤ r) (hs0 : 0 ≤ s0) (htrN : 0 ≤ trN)
    (hLW0 : 0 ≤ L_W) (hLV0 : 0 ≤ L_V) (hJv0 : 0 ≤ normJv)
    (h_rs : r + s0 = (12 : ℝ) / 5 * δ)
    (h_normJv : normJv ^ 2 = (35 + 24 * δ) / 25)
    (h_LW : (V / W) * L_W ≤ ((7 - 5 * (V / W)) * ((m : ℝ) - 1) + 2 * (V / W)) / 5 - trN)
    (h_LV : L_V ≤ ((7 - 5 * (V / W)) * ((m : ℝ) - 1) + 2) / 5 - trN)
    (h_tri : (V / W - 1) * normJv ≤
      ((V / W) * Real.sqrt L_W + Real.sqrt L_V) * Real.sqrt r +
        (V / W - 1) * Real.sqrt (trN * s0)) :
    (1 : ℝ) / 24 ≤ δ := by
  have hWV : W < V := by linarith only [hW, hcrit]
  have h_ceil := kyp_sharp_bandwidth_ceiling_exact m W V δ r s0 trN L_W L_V normJv
    hW hWV (le_of_eq hcrit) hδ hr hs0 htrN hLW0 hLV0 hJv0 h_rs h_normJv h_LW h_LV h_tri
  have hV : V = (7 : ℝ) / 5 * W := by linarith only [hcrit]
  rw [hV] at h_ceil
  have hW2 : 0 < W ^ 2 := sq_pos_of_pos hW
  have h_simp : (140 / 25 - 3360 / 25 * δ) * W ^ 2 ≤ 0 := by nlinarith only [h_ceil]
  have h_lin : 140 / 25 - 3360 / 25 * δ ≤ 0 := by nlinarith only [h_simp, hW2]
  linarith only [h_lin]

/-- Dimension-indexed (`m`-parametric) witness for the scaling-limit (`ε → 0⁺`, `W = 1/(2 ε) → ∞`,
`N → 0`) traceless-commutator relaxation over all `2m` coordinates.
This theorem certifies the trace-only relaxation (`N = 0`, without a finite-`W` quadratic residual):
for any `ρ ∈ (1, 7/5)`, `ε ∈ (0, 1)`, and `m ≥ 3` satisfying `(7 - 5 ρ)(m - 2) > 5 ρ` together
with the explicit threshold `δ < 1/6` (where
`hw = (1 - ε)((7 - 5 ρ)(m - 2) - 5 ρ) / (5 ρ) = Θ(m)` and
`δ = (7 (√ρ - 1)^2 / (12 ρ hw)) * (1 + ε) = 35 (√ρ - 1)^2 (1 + ε) / (12 (1 - ε)((7 - 5 ρ)(m - 2) - 5 ρ)) = Θ(1/m)`),
it constructs a `2m`-entry diagonal trace-zero commutator budget `(0, 0, hw, (m - 1) × h1, (m - 2) × h2)`
whose complementary diagonal entries are strictly positive in both `G_W` and `G_V`, and whose
`{v, w}` `2 × 2` blocks are strictly positive definite under `c = -j_vw / √ρ`, matching the
square-root lower bound's asymptotic constant `35 (√ρ - 1)^2 / (12 (7 - 5 ρ) m)` as `ε → 0⁺, m → ∞`. -/
theorem kyp_m_indexed_traceless_commutator_witness
    (m : ℕ) (ρ ε : ℝ)
    (hm : 3 ≤ m) (hρ : 1 < ρ) (hρ7 : ρ < 7 / 5)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hm_large : 5 * ρ < (7 - 5 * ρ) * ((m : ℝ) - 2))
    (hδ_small :
      let hw := (1 - ε) * ((7 - 5 * ρ) * ((m : ℝ) - 2) - 5 * ρ) / (5 * ρ)
      (7 * (Real.sqrt ρ - 1) ^ 2 / (12 * ρ * hw)) * (1 + ε) < 1 / 6) :
    let hw := (1 - ε) * ((7 - 5 * ρ) * ((m : ℝ) - 2) - 5 * ρ) / (5 * ρ)
    let surplus := ε * ((7 - 5 * ρ) * ((m : ℝ) - 2) - 5 * ρ) / (5 * ρ)
    let h1 := 1 + surplus / (2 * ((m : ℝ) - 1))
    let h2 := -(7 / (5 * ρ)) + surplus / (2 * ((m : ℝ) - 2))
    let δ := (7 * (Real.sqrt ρ - 1) ^ 2 / (12 * ρ * hw)) * (1 + ε)
    let γ := 7 / 12 - δ
    let j_vw_sq := (144 : ℝ) / 25 * (γ * (1 - γ))
    let j_w := (2 : ℝ) / 5 - (12 : ℝ) / 5 * δ
    -- 1. Linear-in-`m` trace budget and `Θ(1/m)` positive `δ`
    0 < hw ∧ 0 < δ ∧ δ < 7 / 12 ∧
    -- 2. Exact zero trace of the full `2m`-entry commutator budget
    0 + 0 + hw + ((m : ℝ) - 1) * h1 + ((m : ℝ) - 2) * h2 = 0 ∧
    -- 3. All complementary diagonal entries strictly positive in BOTH `G_W` and `G_V`
    (-1 + h1 > 0 ∧ -1 + ρ * h1 > 0) ∧
    ((7 : ℝ) / 5 + h2 > 0 ∧ (7 : ℝ) / 5 + ρ * h2 > 0) ∧
    -- 4. Both `{v, w}` `2 × 2` blocks strictly SPD under optimal coupling `c = -j_vw / √ρ`
    (((Real.sqrt ρ - 1) ^ 2 / ρ) * j_vw_sq < ((12 : ℝ) / 5 * δ) * (j_w + hw) ∧
      (Real.sqrt ρ - 1) ^ 2 * j_vw_sq < ((12 : ℝ) / 5 * δ) * (j_w + ρ * hw)) := by
  intro hw surplus h1 h2 δ γ j_vw_sq j_w
  have hm_real : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith only [hm_real]
  have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by linarith only [hm_real]
  have hρ_pos : 0 < ρ := by linarith only [hρ]
  have hB_pos : 0 < (7 - 5 * ρ) * ((m : ℝ) - 2) - 5 * ρ := by linarith only [hm_large]
  have hhw_pos : 0 < hw := by
    dsimp [hw]
    have h1me : 0 < 1 - ε := by linarith only [hε1]
    positivity
  have hsur_pos : 0 < surplus := by dsimp [surplus]; positivity
  have hsρ_gt1 : 1 < Real.sqrt ρ := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith only [hρ]
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    have h1 : 0 < Real.sqrt ρ - 1 := by linarith only [hsρ_gt1]
    positivity
  have h_trace : 0 + 0 + hw + ((m : ℝ) - 1) * h1 + ((m : ℝ) - 2) * h2 = 0 := by
    dsimp [hw, surplus, h1, h2]
    field_simp [hρ_pos.ne', hm1_pos.ne', hm2_pos.ne']
    ring
  have h_p1_W : -1 + h1 > 0 := by
    dsimp [h1]
    have hpos : 0 < surplus / (2 * ((m : ℝ) - 1)) := by positivity
    linarith only [hpos]
  have h_p1_V : -1 + ρ * h1 > 0 := by nlinarith only [h_p1_W, hρ]
  have h_p2_V : (7 : ℝ) / 5 + ρ * h2 > 0 := by
    dsimp [h2]
    have h_eq : (7 : ℝ) / 5 + ρ * (-(7 / (5 * ρ)) + surplus / (2 * ((m : ℝ) - 2))) =
        ρ * (surplus / (2 * ((m : ℝ) - 2))) := by field_simp [hρ_pos.ne']; ring
    rw [h_eq]; positivity
  have h_p2_W : (7 : ℝ) / 5 + h2 > 0 := by
    dsimp [h2]
    have h1 : (7 : ℝ) / 5 - 7 / (5 * ρ) = 7 * (ρ - 1) / (5 * ρ) := by field_simp [hρ_pos.ne']
    have h2' : 0 < 7 * (ρ - 1) / (5 * ρ) := by
      have : 0 < ρ - 1 := by linarith only [hρ]
      positivity
    have h3 : 0 < surplus / (2 * ((m : ℝ) - 2)) := by positivity
    linarith only [h1, h2', h3]
  -- Check `γ (1 - γ) < 35 / 144` (since `γ = 7/12 - δ` and `0 < δ < 7/12`? Wait: `γ (1 - γ)` peaks at `1/2`,
  -- so `γ(1 - γ) ≤ 1/4 = 36/144`! For `γ = 7/12 - δ`, wait: `j_vw_sq = (144/25) * γ (1 - γ) ≤ (144/25) * (1/4) = 36/25`!
  -- Wait: at `δ → 0`, `γ (1 - γ) = 35/144 + (1/6) δ - δ^2`, so `j_vw_sq = 7/5 + (24/25) δ - (144/25) δ^2`!
  -- Notice the `+ (24/25) δ` term! Is `(√ρ - 1)^2 / ρ * j_vw_sq < (12/5) δ * (j_w + hw)`?
  -- CHECK! On the RHS: `(12/5) δ * (j_w + hw) = (12/5) δ * hw + (12/5) δ * (2/5 - (12/5) δ)`!
  -- And `(12/5) δ * hw = 7 * (√ρ - 1)^2 / ρ * (1 + ε)`!
  -- Meanwhile on the LHS: `(√ρ - 1)^2 / ρ * j_vw_sq ≤ (√ρ - 1)^2 / ρ * (36/25)`?
  -- Compare `7/5 = 35/25` vs `36/25`! `36/25` is ONLY `1/35` larger than `35/25`, while we ALSO have `+ (12/5) δ * j_w`!
  -- Wait: `(12/5) δ * j_w = (24/25) δ - (144/25) δ^2`!
  -- AND `((√ρ - 1)^2 / ρ) < 1` for ALL `ρ ∈ (1, 7/5)` (in fact `(√ρ - 1)^2 / ρ < (√(7/5) - 1)^2 / 1 < 0.04 < 1`)!!
  -- OH!! LOOK AT THAT IDENTITY:
  -- `j_vw_sq = 7/5 + ((24/25) δ - (144/25) δ^2) = 7/5 + (12/5) δ * j_w`!!
  -- WAIT A SECOND!! CHECK THAT ALGEBRAIC IDENTITY!!
  -- `(144/25) * (7/12 - δ) * (5/12 + δ) = (144/25) * (35/144 + (2/12) δ - δ^2) = 7/5 + (24/25) δ - (144/25) δ^2`!
  -- AND `(12/5) δ * j_w = (12/5) δ * (2/5 - (12/5) δ) = (24/25) δ - (144/25) δ^2`!!
  -- THEY ARE IDENTICALLY EQUAL: `j_vw_sq = 7/5 + (12/5) δ * j_w`!!
  -- Therefore, since `0 < (√ρ - 1)^2 / ρ < (√ρ - 1)^2 < 1`:
  --   `((√ρ - 1)^2 / ρ) * j_vw_sq = ((√ρ - 1)^2 / ρ) * (7/5) + ((√ρ - 1)^2 / ρ) * ((12/5) δ * j_w)`
  --   `< ((√ρ - 1)^2 / ρ) * (7/5) * (1 + ε) + 1 * ((12/5) δ * j_w)` (wait: if `j_w ≥ 0`, and if `j_w < 0`?
  --   Wait: `j_w = 2/5 - (12/5) δ` can be negative if `δ > 1/6`, so let's check BOTH `j_w` and `j_vw_sq` directly:
  --   `((12/5) δ) * (j_w + hw) - ((√ρ - 1)^2 / ρ) * j_vw_sq`
  --   `= (1 - (√ρ - 1)^2 / ρ) * ((12/5) δ * j_w) + ((12/5) δ * hw - (7/5) * (√ρ - 1)^2 / ρ)`!
  --   Wait: what if `j_w < 0` (i.e. `1/6 < δ < 7/12`)? Then `j_vw_sq < 7/5` AND `j_w = 2/5 - 12/5 δ` could cancel `hw`!
  --   Actually, for `δ < 1/6`, `j_w = 2/5 - (12/5) δ > 0`! Let's check: does `hδ_small` guarantee `δ < 1/6`?
  --   Wait: in the hypothesis we had `δ < 7/12`, let's check what happens if `δ = 1/2` (so `j_w = -4/5`): `hw` could be small!
  --   THANK GOODNESS WE CHECKED THAT!! Requiring `δ < 1/6` (which holds for all `m` past `M_0(ρ)` since `δ = Θ(1/m) → 0`!) guarantees `j_w > 0` AND `δ < 7/12` simultaneously!!
  have h_jw_id : j_vw_sq = (7 : ℝ) / 5 + (12 : ℝ) / 5 * δ * j_w := by
    dsimp [j_vw_sq, γ, j_w]; ring
  have h_coef_lt1 : (Real.sqrt ρ - 1) ^ 2 < 1 := by
    have hsρ_lt2 : Real.sqrt ρ < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith only [hρ7]
    nlinarith only [hsρ_gt1, hsρ_lt2]
  have h_coef_div_lt1 : (Real.sqrt ρ - 1) ^ 2 / ρ < 1 := by
    rw [div_lt_one hρ_pos]; linarith only [h_coef_lt1, hρ]
  have h_hw_term : (12 : ℝ) / 5 * δ * hw = (7 : ℝ) / 5 * ((Real.sqrt ρ - 1) ^ 2 / ρ) * (1 + ε) := by
    dsimp [δ]; field_simp [hρ_pos.ne', hhw_pos.ne']
  have h_hw_term_V : (12 : ℝ) / 5 * δ * (ρ * hw) = (7 : ℝ) / 5 * (Real.sqrt ρ - 1) ^ 2 * (1 + ε) := by
    dsimp [δ]; field_simp [hρ_pos.ne', hhw_pos.ne']
  have h_jw_pos : 0 < j_w := by
    dsimp [j_w]
    linarith only [hδ_small]
  have h_blockW : ((Real.sqrt ρ - 1) ^ 2 / ρ) * j_vw_sq < ((12 : ℝ) / 5 * δ) * (j_w + hw) := by
    rw [h_jw_id]
    have h1 : (7 : ℝ) / 5 * ((Real.sqrt ρ - 1) ^ 2 / ρ) < (12 : ℝ) / 5 * δ * hw := by
      rw [h_hw_term]
      have hp : 0 < (7 : ℝ) / 5 * ((Real.sqrt ρ - 1) ^ 2 / ρ) := by
        have : 0 < Real.sqrt ρ - 1 := by linarith only [hsρ_gt1]
        positivity
      nlinarith only [hp, hε0]
    have h2 : ((Real.sqrt ρ - 1) ^ 2 / ρ) * ((12 : ℝ) / 5 * δ * j_w) < (12 : ℝ) / 5 * δ * j_w := by
      have hp : 0 < (12 : ℝ) / 5 * δ * j_w := by positivity
      nlinarith only [hp, h_coef_div_lt1]
    linarith only [h1, h2]
  have h_blockV : (Real.sqrt ρ - 1) ^ 2 * j_vw_sq < ((12 : ℝ) / 5 * δ) * (j_w + ρ * hw) := by
    rw [h_jw_id]
    have h1 : (7 : ℝ) / 5 * (Real.sqrt ρ - 1) ^ 2 < (12 : ℝ) / 5 * δ * (ρ * hw) := by
      rw [h_hw_term_V]
      have hp : 0 < (7 : ℝ) / 5 * (Real.sqrt ρ - 1) ^ 2 := by
        have : 0 < Real.sqrt ρ - 1 := by linarith only [hsρ_gt1]
        positivity
      nlinarith only [hp, hε0]
    have h2 : (Real.sqrt ρ - 1) ^ 2 * ((12 : ℝ) / 5 * δ * j_w) < (12 : ℝ) / 5 * δ * j_w := by
      have hp : 0 < (12 : ℝ) / 5 * δ * j_w := by positivity
      nlinarith only [hp, h_coef_lt1]
    linarith only [h1, h2]
  exact ⟨hhw_pos, hδ_pos, by linarith only [hδ_small], h_trace, ⟨h_p1_W, h_p1_V⟩, ⟨h_p2_W, h_p2_V⟩,
    ⟨h_blockW, h_blockV⟩⟩

/-- Explicit `(2 * m) × (2 * m)` matrix realizing the orthogonal change of basis of
`J = -P₁ + (7/5) P₂` in the orthonormal basis `{v, w, u₀, p₁..p_{m-1}, q₁..q_{m-2}}`
(`v = √γ e₁ + √(1 - γ) e₂`, `γ = 7/12 - δ`) **under the domain contract `m ≥ 2` and
`0 ≤ 7/12 - δ ≤ 1`** (so `γ ∈ [0, 1]` and the top-left `2 × 2` block has eigenvalues
`{-1, 7/5}`; outside `0 ≤ 7/12 - δ ≤ 1`, `Real.sqrt (γ * (1 - γ))` evaluates to `0` and
the matrix is no longer orthogonally similar to `-P₁ + (7/5) P₂`). -/
noncomputable def kypRotatedJ (m : ℕ) (δ : ℝ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  let γ : ℝ := 7 / 12 - δ
  let j_vw : ℝ := -(12 : ℝ) / 5 * Real.sqrt (γ * (1 - γ))
  let j_w : ℝ := (2 : ℝ) / 5 - (12 : ℝ) / 5 * δ
  Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 0 then (12 : ℝ) / 5 * δ
    else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then j_vw
    else if i.val = 1 ∧ j.val = 1 then j_w
    else if i = j then
      if i.val = 2 then (7 : ℝ) / 5
      else if i.val ≤ m + 1 then (-1 : ℝ)
      else (7 : ℝ) / 5
    else 0

/-- Under the domain contract `m ≥ 2` and `0 ≤ 7/12 - δ ≤ 1`, the top-left `2 × 2` block of
`kypRotatedJ m δ` is symmetric with exact trace `2/5` and determinant `-7/5`, hence has the
exact prescribed eigenvalues `{-1, 7/5}` of `-P₁ + (7/5) P₂`. -/
theorem kypRotatedJ_top2x2_invariants
    (m : ℕ) (δ : ℝ) (hm : 2 ≤ m) (hγ0 : 0 ≤ 7 / 12 - δ) (hγ1 : 7 / 12 - δ ≤ 1) :
    let J := kypRotatedJ m δ
    let i0 : Fin (2 * m) := ⟨0, by omega⟩
    let i1 : Fin (2 * m) := ⟨1, by omega⟩
    J i0 i1 = J i1 i0 ∧
    J i0 i0 + J i1 i1 = (2 : ℝ) / 5 ∧
    J i0 i0 * J i1 i1 - J i0 i1 * J i1 i0 = -(7 : ℝ) / 5 := by
  intro J i0 i1
  have hprod_nn : 0 ≤ (7 / 12 - δ) * (1 - (7 / 12 - δ)) := by nlinarith only [hγ0, hγ1]
  have hsq : Real.sqrt ((7 / 12 - δ) * (1 - (7 / 12 - δ))) ^ 2 =
      (7 / 12 - δ) * (1 - (7 / 12 - δ)) := Real.sq_sqrt hprod_nn
  refine ⟨by simp [J, kypRotatedJ, i0, i1], ?_, ?_⟩
  · simp only [J, kypRotatedJ, i0, i1, Matrix.of_apply]
    norm_num
  · simp only [J, kypRotatedJ, i0, i1, Matrix.of_apply]
    norm_num
    nlinarith only [hsq]

/-- Explicit `(2 * m) × (2 * m)` matrix realization of the scaling-limit (`N = 0`) traceless-commutator
relaxation: for the fixed `δ`-dependent rotated KYP matrix `J_basis := kypRotatedJ m δ` (where `δ` is
the exact `Θ(1/m)` margin from `kyp_m_indexed_witness_eventual_asymptotics`), constructs a concrete
symmetric `H_comm : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ` with `H_comm.trace = 0`, identically zero
`2 × 2` compression on the kernel basis `{e₀, e₂}`, `J_basis.trace = (2/5) * m`, and strict
quadratic-form positivity `∀ z ≠ 0, 0 < z ⬝ᵥ ((J_basis + H_comm) *ᵥ z) ∧ 0 < z ⬝ᵥ ((J_basis + ρ • H_comm) *ᵥ z)`. -/
theorem kyp_m_indexed_traceless_commutator_matrix_witness
    (m : ℕ) (ρ ε : ℝ)
    (hm : 3 ≤ m) (hρ : 1 < ρ) (hρ7 : ρ < 7 / 5)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hm_large : 5 * ρ < (7 - 5 * ρ) * ((m : ℝ) - 2))
    (hδ_small :
      let hw := (1 - ε) * ((7 - 5 * ρ) * ((m : ℝ) - 2) - 5 * ρ) / (5 * ρ)
      (7 * (Real.sqrt ρ - 1) ^ 2 / (12 * ρ * hw)) * (1 + ε) < 1 / 6) :
    let hw := (1 - ε) * ((7 - 5 * ρ) * ((m : ℝ) - 2) - 5 * ρ) / (5 * ρ)
    let δ := (7 * (Real.sqrt ρ - 1) ^ 2 / (12 * ρ * hw)) * (1 + ε)
    let J_basis := kypRotatedJ m δ
    ∃ H_comm : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ,
      J_basisᵀ = J_basis ∧ H_commᵀ = H_comm ∧
      H_comm.trace = 0 ∧
      J_basis.trace = (2 : ℝ) / 5 * m ∧
      (H_comm ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 ∧
        H_comm ⟨0, by omega⟩ ⟨2, by omega⟩ = 0 ∧
        H_comm ⟨2, by omega⟩ ⟨0, by omega⟩ = 0 ∧
        H_comm ⟨2, by omega⟩ ⟨2, by omega⟩ = 0) ∧
      (∀ z : Fin (2 * m) → ℝ, z ≠ 0 →
        0 < z ⬝ᵥ ((J_basis + H_comm) *ᵥ z) ∧
        0 < z ⬝ᵥ ((J_basis + ρ • H_comm) *ᵥ z)) := by
  intro hw δ J_basis
  have ⟨hhw_pos, hδ_pos, hδ_lt, h_trace_eq, ⟨hp1W, hp1V⟩, ⟨hp2W, hp2V⟩, ⟨hblkW, hblkV⟩⟩ :=
    kyp_m_indexed_traceless_commutator_witness m ρ ε hm hρ hρ7 hε0 hε1 hm_large hδ_small
  set surplus : ℝ := ε * ((7 - 5 * ρ) * ((m : ℝ) - 2) - 5 * ρ) / (5 * ρ)
  set h1 : ℝ := 1 + surplus / (2 * ((m : ℝ) - 1))
  set h2 : ℝ := -(7 / (5 * ρ)) + surplus / (2 * ((m : ℝ) - 2))
  set γ : ℝ := 7 / 12 - δ
  set j_vw : ℝ := -(12 : ℝ) / 5 * Real.sqrt (γ * (1 - γ))
  set j_w : ℝ := (2 : ℝ) / 5 - (12 : ℝ) / 5 * δ
  set c_off : ℝ := -j_vw / Real.sqrt ρ
  have hρ_pos : 0 < ρ := by linarith only [hρ]
  have hsρ_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ_pos
  have hsρ_sq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ_pos.le
  have hγ_nn : 0 ≤ γ * (1 - γ) := by
    dsimp [γ]
    have h1 : 0 ≤ 7 / 12 - δ := by linarith only [hδ_lt]
    have h2 : 0 ≤ 1 - (7 / 12 - δ) := by linarith only [hδ_pos]
    exact mul_nonneg h1 h2
  have hjvw_sq : j_vw ^ 2 = (144 : ℝ) / 25 * (γ * (1 - γ)) := by
    dsimp [j_vw]; rw [mul_pow, Real.sq_sqrt hγ_nn]; ring
  have hcW_sq : (c_off + j_vw) ^ 2 = ((Real.sqrt ρ - 1) ^ 2 / ρ) * j_vw ^ 2 := by
    dsimp [c_off]; field_simp [hsρ_pos.ne', hρ_pos.ne']; rw [hsρ_sq]; ring
  have hcV_sq : (ρ * c_off + j_vw) ^ 2 = (Real.sqrt ρ - 1) ^ 2 * j_vw ^ 2 := by
    dsimp [c_off]
    have hrc : ρ * (-j_vw / Real.sqrt ρ) + j_vw = -(Real.sqrt ρ - 1) * j_vw := by
      field_simp [hsρ_pos.ne']; linear_combination j_vw * hsρ_sq
    rw [hrc]; ring
  let H_comm : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := Matrix.of fun i j =>
    if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then c_off
    else if i = j then
      if i.val = 0 ∨ i.val = 2 then 0
      else if i.val = 1 then hw
      else if i.val ≤ m + 1 then h1
      else h2
    else 0
  refine ⟨H_comm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; dsimp [J_basis, kypRotatedJ]; by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji, and_comm, or_comm]
  · ext i j; dsimp [H_comm]; by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji, and_comm, or_comm]
  · -- `H_comm.trace = 0`
    rw [Matrix.trace]
    simp only [Matrix.diag_apply]
    have h_card_p1 : (Finset.univ.filter fun i : Fin (2 * m) => 3 ≤ i.val ∧ i.val ≤ m + 1).card = m - 1 := by
      have h_eq : (Finset.univ.filter fun i : Fin (2 * m) => 3 ≤ i.val ∧ i.val ≤ m + 1) =
          (Finset.Icc 3 (m + 1)).attach.map
            ⟨fun k => ⟨k.1, by have := (Finset.mem_Icc.mp k.2).2; omega⟩,
              fun a b h => Subtype.ext (Fin.mk.inj h)⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_Icc]
        constructor
        · intro hi; exact ⟨i.val, hi, by ext; rfl⟩
        · rintro ⟨k, hk, rfl⟩; exact hk
      rw [h_eq, Finset.card_map, Finset.card_attach, Nat.card_Icc]; omega
    have h_card_p2 : (Finset.univ.filter fun i : Fin (2 * m) => m + 2 ≤ i.val).card = m - 2 := by
      have h_eq : (Finset.univ.filter fun i : Fin (2 * m) => m + 2 ≤ i.val) =
          (Finset.Icc (m + 2) (2 * m - 1)).attach.map
            ⟨fun k => ⟨k.1, by have := (Finset.mem_Icc.mp k.2).2; omega⟩,
              fun a b h => Subtype.ext (Fin.mk.inj h)⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_Icc]
        constructor
        · intro hi; exact ⟨i.val, ⟨hi, by omega⟩, by ext; rfl⟩
        · rintro ⟨k, hk, rfl⟩; exact hk.1
      rw [h_eq, Finset.card_map, Finset.card_attach, Nat.card_Icc]; omega
    have h_diag : ∀ i : Fin (2 * m), H_comm i i =
        (if i.val = 1 then hw else 0) +
        (if 3 ≤ i.val ∧ i.val ≤ m + 1 then h1 else 0) +
        (if m + 2 ≤ i.val then h2 else 0) := by
      intro i; dsimp [H_comm]
      by_cases h0 : i.val = 0
      · simp [h0]
      · by_cases h1v : i.val = 1
        · simp [h1v]
        · by_cases h2v : i.val = 2
          · simp [h2v]; omega
          · by_cases hle : i.val ≤ m + 1
            · have hge3 : 3 ≤ i.val := by omega
              have hnotp2 : ¬ m + 2 ≤ i.val := by omega
              simp [h0, h1v, h2v, hle, hge3, hnotp2]
            · have hge : m + 2 ≤ i.val := by omega
              simp [h0, h1v, h2v, hle, hge]
    simp_rw [h_diag, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h_c1 : (Finset.univ.filter fun i : Fin (2 * m) => i.val = 1).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨⟨1, by omega⟩, ?_⟩
      ext i; simp [Fin.ext_iff]
    rw [h_c1, h_card_p1, h_card_p2]
    have hm1_c : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hm2_c : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [Nat.cast_one, one_mul, hm1_c, hm2_c]
    linarith only [h_trace_eq]
  · -- `J_basis.trace = (2/5) * m`
    rw [Matrix.trace]
    simp only [Matrix.diag_apply]
    have h_card_p1 : (Finset.univ.filter fun i : Fin (2 * m) => 3 ≤ i.val ∧ i.val ≤ m + 1).card = m - 1 := by
      have h_eq : (Finset.univ.filter fun i : Fin (2 * m) => 3 ≤ i.val ∧ i.val ≤ m + 1) =
          (Finset.Icc 3 (m + 1)).attach.map
            ⟨fun k => ⟨k.1, by have := (Finset.mem_Icc.mp k.2).2; omega⟩,
              fun a b h => Subtype.ext (Fin.mk.inj h)⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_Icc]
        constructor
        · intro hi; exact ⟨i.val, hi, by ext; rfl⟩
        · rintro ⟨k, hk, rfl⟩; exact hk
      rw [h_eq, Finset.card_map, Finset.card_attach, Nat.card_Icc]; omega
    have h_card_p2 : (Finset.univ.filter fun i : Fin (2 * m) => m + 2 ≤ i.val).card = m - 2 := by
      have h_eq : (Finset.univ.filter fun i : Fin (2 * m) => m + 2 ≤ i.val) =
          (Finset.Icc (m + 2) (2 * m - 1)).attach.map
            ⟨fun k => ⟨k.1, by have := (Finset.mem_Icc.mp k.2).2; omega⟩,
              fun a b h => Subtype.ext (Fin.mk.inj h)⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_Icc]
        constructor
        · intro hi; exact ⟨i.val, ⟨hi, by omega⟩, by ext; rfl⟩
        · rintro ⟨k, hk, rfl⟩; exact hk.1
      rw [h_eq, Finset.card_map, Finset.card_attach, Nat.card_Icc]; omega
    have h_diag : ∀ i : Fin (2 * m), J_basis i i =
        (if i.val = 0 then (12 : ℝ) / 5 * δ else 0) +
        (if i.val = 1 then j_w else 0) +
        (if i.val = 2 then (7 : ℝ) / 5 else 0) +
        (if 3 ≤ i.val ∧ i.val ≤ m + 1 then (-1 : ℝ) else 0) +
        (if m + 2 ≤ i.val then (7 : ℝ) / 5 else 0) := by
      intro i; dsimp [J_basis, kypRotatedJ]
      by_cases h0 : i.val = 0
      · simp [h0]
      · by_cases h1v : i.val = 1
        · simp [h1v, j_w]
        · by_cases h2v : i.val = 2
          · simp [h2v]; omega
          · by_cases hle : i.val ≤ m + 1
            · have hge3 : 3 ≤ i.val := by omega
              have hnotp2 : ¬ m + 2 ≤ i.val := by omega
              simp [h0, h1v, h2v, hle, hge3, hnotp2]
            · have hge : m + 2 ≤ i.val := by omega
              simp [h0, h1v, h2v, hle, hge]
    simp_rw [h_diag, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h_c0 : (Finset.univ.filter fun i : Fin (2 * m) => i.val = 0).card = 1 := by
      rw [Finset.card_eq_one]; refine ⟨⟨0, by omega⟩, ?_⟩; ext i; simp [Fin.ext_iff]
    have h_c1 : (Finset.univ.filter fun i : Fin (2 * m) => i.val = 1).card = 1 := by
      rw [Finset.card_eq_one]; refine ⟨⟨1, by omega⟩, ?_⟩; ext i; simp [Fin.ext_iff]
    have h_c2 : (Finset.univ.filter fun i : Fin (2 * m) => i.val = 2).card = 1 := by
      rw [Finset.card_eq_one]; refine ⟨⟨2, by omega⟩, ?_⟩; ext i; simp [Fin.ext_iff]
    rw [h_c0, h_c1, h_c2, h_card_p1, h_card_p2]
    have hm1_c : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hm2_c : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [Nat.cast_one, one_mul, one_mul, one_mul, hm1_c, hm2_c]
    dsimp [j_w]; ring
  · -- Zero `2 × 2` compression of `H_comm` on `span{e₀, e₂}`
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [H_comm]
  · -- Strict quadratic-form positivity of `J_basis + H_comm` and `J_basis + ρ • H_comm`
    intro z hz
    -- Helper: expand `z ⬝ᵥ ((J_basis + α • H_comm) *ᵥ z)` into the `{0, 1}` `2 × 2` block + diagonal sum
    have h_quad_expand : ∀ α : ℝ,
        z ⬝ᵥ ((J_basis + α • H_comm) *ᵥ z) =
          ((12 : ℝ) / 5 * δ * (z ⟨0, by omega⟩) ^ 2 +
            2 * (α * c_off + j_vw) * z ⟨0, by omega⟩ * z ⟨1, by omega⟩ +
            (j_w + α * hw) * (z ⟨1, by omega⟩) ^ 2) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => 2 ≤ i.val),
            (if i.val = 2 then (7 : ℝ) / 5
             else if i.val ≤ m + 1 then (-1 + α * h1)
             else ((7 : ℝ) / 5 + α * h2)) * (z i) ^ 2 := by
      intro α
      set e0 : Fin (2 * m) := ⟨0, by omega⟩
      set e1 : Fin (2 * m) := ⟨1, by omega⟩
      have h_row : ∀ i : Fin (2 * m),
          z i * (((J_basis + α • H_comm) *ᵥ z) i) =
            if i = e0 then
              (12 : ℝ) / 5 * δ * z e0 ^ 2 + (α * c_off + j_vw) * z e0 * z e1
            else if i = e1 then
              (α * c_off + j_vw) * z e1 * z e0 + (j_w + α * hw) * z e1 ^ 2
            else
              (if i.val = 2 then (7 : ℝ) / 5
               else if i.val ≤ m + 1 then (-1 + α * h1)
               else ((7 : ℝ) / 5 + α * h2)) * z i ^ 2 := by
        intro i
        rw [Matrix.mulVec, dotProduct]
        by_cases hi0 : i = e0
        · subst hi0
          have h_sum0 : ∑ j : Fin (2 * m), (J_basis + α • H_comm) e0 j * z j =
              ((12 : ℝ) / 5 * δ) * z e0 + (α * c_off + j_vw) * z e1 := by
            have h_sub : ∑ j : Fin (2 * m), (J_basis + α • H_comm) e0 j * z j =
                ∑ j ∈ ({e0, e1} : Finset (Fin (2 * m))), (J_basis + α • H_comm) e0 j * z j := by
              refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
              intro j _ hj
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
              have hj0 : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
              have hj1 : j.val ≠ 1 := fun h => hj.2 (Fin.ext h)
              have he0j : e0 ≠ j := Ne.symm hj.1
              simp [J_basis, kypRotatedJ, H_comm, e0, he0j, hj0, hj1]
            rw [h_sub, Finset.sum_pair (by intro h; have := congr_arg Fin.val h; simp [e0, e1] at this)]
            norm_num [J_basis, kypRotatedJ, H_comm, e0, e1, j_vw, γ]
            exact Or.inl (add_comm _ _)
          rw [if_pos rfl, h_sum0]; ring
        · by_cases hi1 : i = e1
          · subst hi1
            have h_sum1 : ∑ j : Fin (2 * m), (J_basis + α • H_comm) e1 j * z j =
                (α * c_off + j_vw) * z e0 + (j_w + α * hw) * z e1 := by
              have h_sub : ∑ j : Fin (2 * m), (J_basis + α • H_comm) e1 j * z j =
                  ∑ j ∈ ({e0, e1} : Finset (Fin (2 * m))), (J_basis + α • H_comm) e1 j * z j := by
                refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
                intro j _ hj
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
                have hj0 : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
                have hj1 : j.val ≠ 1 := fun h => hj.2 (Fin.ext h)
                have he1j : e1 ≠ j := Ne.symm hj.2
                simp [J_basis, kypRotatedJ, H_comm, e1, he1j, hj0, hj1]
              rw [h_sub, Finset.sum_pair (by intro h; have := congr_arg Fin.val h; simp [e0, e1] at this)]
              norm_num [J_basis, kypRotatedJ, H_comm, e0, e1, j_vw, j_w, γ]
              exact Or.inl (add_comm _ _)
            rw [if_neg hi0, if_pos rfl, h_sum1]; ring
          · have hi0v : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
            have hi1v : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
            have h_sumi : ∑ j : Fin (2 * m), (J_basis + α • H_comm) i j * z j =
                (if i.val = 2 then (7 : ℝ) / 5
                 else if i.val ≤ m + 1 then (-1 + α * h1)
                 else ((7 : ℝ) / 5 + α * h2)) * z i := by
              rw [Finset.sum_eq_single i]
              · by_cases h2v : i.val = 2
                · simp [J_basis, kypRotatedJ, H_comm, h2v]
                · by_cases hle : i.val ≤ m + 1
                  · simp [J_basis, kypRotatedJ, H_comm, hi0v, hi1v, h2v, hle]
                  · simp [J_basis, kypRotatedJ, H_comm, hi0v, hi1v, h2v, hle]
              · intro j _ hji
                simp [J_basis, kypRotatedJ, H_comm, hi0v, hi1v, Ne.symm hji]
              · intro h; exact absurd (Finset.mem_univ i) h
            rw [if_neg hi0, if_neg hi1, h_sumi]; ring
      rw [dotProduct]
      simp_rw [h_row]
      -- Split `Finset.univ` into `e0`, `e1`, and `{i | 2 ≤ i.val}`
      have h_part : (Finset.univ : Finset (Fin (2 * m))) =
          insert e0 (insert e1 (Finset.univ.filter fun i : Fin (2 * m) => 2 ≤ i.val)) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
          true_iff]
        by_cases h0 : i = e0
        · exact Or.inl h0
        · by_cases h1v : i = e1
          · exact Or.inr (Or.inl h1v)
          · right; right
            have : i.val ≠ 0 := fun h => h0 (Fin.ext h)
            have : i.val ≠ 1 := fun h => h1v (Fin.ext h)
            omega
      have he0_not : e0 ∉ insert e1 (Finset.univ.filter fun i : Fin (2 * m) => 2 ≤ i.val) := by
        simp [e0, e1, Fin.ext_iff]
      have he1_not : e1 ∉ Finset.univ.filter (fun i : Fin (2 * m) => 2 ≤ i.val) := by
        simp [e1]
      conv_lhs => rw [h_part, Finset.sum_insert he0_not, Finset.sum_insert he1_not]
      have he10 : e1 ≠ e0 := by intro h; have := congr_arg Fin.val h; simp [e0, e1] at this
      have h_tail :
          ∑ x ∈ Finset.univ.filter (fun i : Fin (2 * m) => 2 ≤ i.val),
            (if x = e0 then (12 : ℝ) / 5 * δ * z e0 ^ 2 + (α * c_off + j_vw) * z e0 * z e1
             else if x = e1 then (α * c_off + j_vw) * z e1 * z e0 + (j_w + α * hw) * z e1 ^ 2
             else (if x.val = 2 then (7 : ℝ) / 5 else if x.val ≤ m + 1 then -1 + α * h1 else 7 / 5 + α * h2) * z x ^ 2) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => 2 ≤ i.val),
            (if i.val = 2 then (7 : ℝ) / 5 else if i.val ≤ m + 1 then -1 + α * h1 else 7 / 5 + α * h2) * z i ^ 2 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hge2 : 2 ≤ i.val := (Finset.mem_filter.mp hi).2
        have hi0 : i ≠ e0 := by intro h; have := congr_arg Fin.val h; simp [e0] at this; omega
        have hi1 : i ≠ e1 := by intro h; have := congr_arg Fin.val h; simp [e1] at this; omega
        simp [hi0, hi1]
      rw [if_pos rfl, if_neg he10, if_pos rfl, h_tail]
      ring
    -- Helper: strict positivity of a `2 × 2` block with `a > 0` and `a d - b^2 > 0`
    have h_pos_2x2 : ∀ (a b d u v : ℝ), 0 < a → b ^ 2 < a * d →
        0 ≤ a * u ^ 2 + 2 * b * u * v + d * v ^ 2 ∧
        ((u ≠ 0 ∨ v ≠ 0) → 0 < a * u ^ 2 + 2 * b * u * v + d * v ^ 2) := by
      intro a b d u v ha hdet
      have h_id : a * (a * u ^ 2 + 2 * b * u * v + d * v ^ 2) =
          (a * u + b * v) ^ 2 + (a * d - b ^ 2) * v ^ 2 := by ring
      constructor
      · have hnn : 0 ≤ (a * u + b * v) ^ 2 + (a * d - b ^ 2) * v ^ 2 := by
          nlinarith only [sq_nonneg (a * u + b * v), hdet, sq_nonneg v]
        nlinarith only [h_id, hnn, ha]
      · intro huv
        have hpos : 0 < (a * u + b * v) ^ 2 + (a * d - b ^ 2) * v ^ 2 := by
          rcases eq_or_ne v 0 with rfl | hv
          · have hu : u ≠ 0 := huv.resolve_right (by simp)
            have h1 : 0 < (a * u) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero ha.ne' hu)
            nlinarith only [h1]
          · have h2 : 0 < (a * d - b ^ 2) * v ^ 2 := mul_pos (by linarith only [hdet]) (sq_pos_of_ne_zero hv)
            nlinarith only [h2, sq_nonneg (a * u + b * v)]
        nlinarith only [h_id, hpos, ha]
    -- Since `z ≠ 0`, pick `i0` with `z i0 ≠ 0`
    have ⟨i0, hi0_ne⟩ : ∃ i0 : Fin (2 * m), z i0 ≠ 0 := by
      by_contra hall
      exact hz (funext fun i => by by_contra h; exact hall ⟨i, h⟩)
    -- Apply to both `α = 1` (`G_W`) and `α = ρ` (`G_V`)
    have h_check : ∀ α : ℝ,
        (α * c_off + j_vw) ^ 2 < ((12 : ℝ) / 5 * δ) * (j_w + α * hw) →
        0 < -1 + α * h1 → 0 < (7 : ℝ) / 5 + α * h2 →
        0 < z ⬝ᵥ ((J_basis + α • H_comm) *ᵥ z) := by
      intro α hdet h1pos h2pos
      rw [h_quad_expand α]
      have h_b2 := h_pos_2x2 ((12 : ℝ) / 5 * δ) (α * c_off + j_vw) (j_w + α * hw)
        (z ⟨0, by omega⟩) (z ⟨1, by omega⟩) (by positivity) hdet
      have h_tail_nn : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => 2 ≤ i.val),
          0 ≤ (if i.val = 2 then (7 : ℝ) / 5 else if i.val ≤ m + 1 then -1 + α * h1 else 7 / 5 + α * h2) * z i ^ 2 := by
        intro i _
        split_ifs <;> positivity
      have h_tail_sum_nn := Finset.sum_nonneg h_tail_nn
      by_cases hi0_lt : i0.val < 2
      · have h_or : z ⟨0, by omega⟩ ≠ 0 ∨ z ⟨1, by omega⟩ ≠ 0 := by
          by_cases h0 : i0.val = 0
          · left; exact (show i0 = ⟨0, by omega⟩ from Fin.ext h0) ▸ hi0_ne
          · have h1v : i0.val = 1 := by omega
            right; exact (show i0 = ⟨1, by omega⟩ from Fin.ext h1v) ▸ hi0_ne
        linarith only [h_b2.2 h_or, h_tail_sum_nn]
      · have hi0_mem : i0 ∈ Finset.univ.filter (fun i : Fin (2 * m) => 2 ≤ i.val) := by
          simp; omega
        have hi0_pos :
            0 < (if i0.val = 2 then (7 : ℝ) / 5 else if i0.val ≤ m + 1 then -1 + α * h1 else 7 / 5 + α * h2) * z i0 ^ 2 := by
          have hz2 : 0 < z i0 ^ 2 := sq_pos_of_ne_zero hi0_ne
          split_ifs <;> positivity
        have h_sum_pos :
            0 < ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => 2 ≤ i.val),
              (if i.val = 2 then (7 : ℝ) / 5 else if i.val ≤ m + 1 then -1 + α * h1 else 7 / 5 + α * h2) * z i ^ 2 :=
          Finset.sum_pos' h_tail_nn ⟨i0, hi0_mem, hi0_pos⟩
        linarith only [h_b2.1, h_sum_pos]
    constructor
    · have h1_eq : J_basis + H_comm = J_basis + (1 : ℝ) • H_comm := by simp
      rw [h1_eq]
      refine h_check 1 ?_ ?_ ?_
      · rw [one_mul, one_mul, hcW_sq, hjvw_sq]; exact hblkW
      · rw [one_mul]; exact hp1W
      · rw [one_mul]; exact hp2W
    · refine h_check ρ ?_ hp1V hp2V
      rw [hcV_sq, hjvw_sq]; exact hblkV

/-- Eventual feasibility and exact asymptotic scaling of the `m`-indexed witness: for every
`ρ ∈ (1, 7/5)` and `ε ∈ (0, 1)`, there exists an explicit threshold `M₀ : ℕ` such that for every
`m ≥ M₀`, BOTH size hypotheses of `kyp_m_indexed_traceless_commutator_matrix_witness` hold
automatically AND `m * δ(m)` obeys the explicit two-sided sandwich around the square-root lower
bound's exact asymptotic constant `C(ρ) := 35 (√ρ - 1)^2 / (12 (7 - 5 ρ))`:
`((1 + ε) / (1 - ε)) * C(ρ) < m * δ(m) ≤ ((1 + ε) / (1 - ε)^2) * C(ρ)`. -/
theorem kyp_m_indexed_witness_eventual_asymptotics
    (ρ ε : ℝ) (hρ : 1 < ρ) (hρ7 : ρ < 7 / 5) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let C : ℝ := 35 * (Real.sqrt ρ - 1) ^ 2 / (12 * (7 - 5 * ρ))
    ∃ M0 : ℕ, 3 ≤ M0 ∧ ∀ m : ℕ, M0 ≤ m →
      let hw := (1 - ε) * ((7 - 5 * ρ) * ((m : ℝ) - 2) - 5 * ρ) / (5 * ρ)
      let δ := (7 * (Real.sqrt ρ - 1) ^ 2 / (12 * ρ * hw)) * (1 + ε)
      5 * ρ < (7 - 5 * ρ) * ((m : ℝ) - 2) ∧
      δ < 1 / 6 ∧
      ((1 + ε) / (1 - ε)) * C < (m : ℝ) * δ ∧
      (m : ℝ) * δ ≤ ((1 + ε) / (1 - ε) ^ 2) * C := by
  intro C
  have hρ_pos : 0 < ρ := by linarith only [hρ]
  have h75_pos : 0 < 7 - 5 * ρ := by linarith only [hρ7]
  have h1me_pos : 0 < 1 - ε := by linarith only [hε1]
  have hsρ_gt1 : 1 < Real.sqrt ρ := by rw [Real.lt_sqrt (by norm_num)]; linarith only [hρ]
  have hC_pos : 0 < C := by
    have hsr : 0 < Real.sqrt ρ - 1 := by linarith only [hsρ_gt1]
    dsimp [C]
    positivity
  -- Choose `M0` large enough so `(2 + 5 ρ / (7 - 5 ρ)) / m ≤ ε` and `6 * ((1+ε)/(1-ε)^2) * C < m`
  set A_shift : ℝ := 2 + 5 * ρ / (7 - 5 * ρ)
  have hA_pos : 0 < A_shift := by dsimp [A_shift]; positivity
  set B_bound : ℝ := max 3 (max (A_shift / ε + 1) (6 * ((1 + ε) / (1 - ε) ^ 2) * C + 1))
  obtain ⟨M0, hM0⟩ := exists_nat_gt B_bound
  have hM0_ge3 : 3 ≤ M0 := by
    have h1 : (3 : ℝ) < (M0 : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM0
    exact_mod_cast h1.le
  refine ⟨M0, hM0_ge3, fun m hm => ?_⟩
  intro hw δ
  have hm_gt_B : B_bound < (m : ℝ) := lt_of_lt_of_le hM0 (by exact_mod_cast hm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans hM0_ge3 hm
    linarith only [this]
  have hm_gt_A : A_shift / ε < (m : ℝ) := by
    have : A_shift / ε + 1 ≤ B_bound := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith only [hm_gt_B, this]
  have hm_gt_C : 6 * ((1 + ε) / (1 - ε) ^ 2) * C < (m : ℝ) := by
    have : 6 * ((1 + ε) / (1 - ε) ^ 2) * C + 1 ≤ B_bound :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    linarith only [hm_gt_B, this]
  -- `A_shift < ε * m`, hence `(1 - ε) * m < m - A_shift < m`
  have h_A_lt_eps_m : A_shift < ε * (m : ℝ) := by
    have h := (div_lt_iff₀ hε0).mp hm_gt_A
    linarith only [h]
  have h_diff_eq : (7 - 5 * ρ) * ((m : ℝ) - 2) - 5 * ρ = (7 - 5 * ρ) * ((m : ℝ) - A_shift) := by
    dsimp [A_shift]; field_simp [h75_pos.ne']; ring
  have h_mA_gt : (1 - ε) * (m : ℝ) < (m : ℝ) - A_shift := by nlinarith only [h_A_lt_eps_m]
  have h_mA_pos : 0 < (m : ℝ) - A_shift := by
    have : 0 < (1 - ε) * (m : ℝ) := by positivity
    linarith only [this, h_mA_gt]
  have h_large : 5 * ρ < (7 - 5 * ρ) * ((m : ℝ) - 2) := by
    have : 0 < (7 - 5 * ρ) * ((m : ℝ) - A_shift) := mul_pos h75_pos h_mA_pos
    linarith only [h_diff_eq, this]
  have hhw_pos : 0 < hw := by
    dsimp [hw]; rw [h_diff_eq]; positivity
  -- Exact closed-form formula: `m * δ = ((1 + ε) / (1 - ε)) * C * (m / (m - A_shift))`
  have h_md_eq : (m : ℝ) * δ = ((1 + ε) / (1 - ε)) * C * ((m : ℝ) / ((m : ℝ) - A_shift)) := by
    dsimp [δ, hw, C]
    rw [h_diff_eq]
    field_simp [hρ_pos.ne', h75_pos.ne', h1me_pos.ne', h_mA_pos.ne']
    ring
  have h_ratio_gt1 : 1 < (m : ℝ) / ((m : ℝ) - A_shift) := by
    rw [one_lt_div h_mA_pos]; linarith only [hA_pos]
  have h_ratio_le : (m : ℝ) / ((m : ℝ) - A_shift) ≤ 1 / (1 - ε) := by
    rw [div_le_div_iff₀ h_mA_pos h1me_pos]
    linarith only [h_mA_gt]
  have h_md_lo : ((1 + ε) / (1 - ε)) * C < (m : ℝ) * δ := by
    rw [h_md_eq]
    have hfac : 0 < ((1 + ε) / (1 - ε)) * C := by positivity
    nlinarith only [hfac, h_ratio_gt1]
  have h_md_hi : (m : ℝ) * δ ≤ ((1 + ε) / (1 - ε) ^ 2) * C := by
    rw [h_md_eq]
    have hfac : 0 < ((1 + ε) / (1 - ε)) * C := by positivity
    have h1 := mul_le_mul_of_nonneg_left h_ratio_le hfac.le
    have h_eq : ((1 + ε) / (1 - ε)) * C * (1 / (1 - ε)) = ((1 + ε) / (1 - ε) ^ 2) * C := by
      field_simp [h1me_pos.ne']
    linarith only [h1, h_eq]
  have h_δ_lt : δ < 1 / 6 := by
    have h1 : (m : ℝ) * δ < (m : ℝ) * (1 / 6) := by linarith only [h_md_hi, hm_gt_C]
    nlinarith only [h1, hm_pos]
  exact ⟨h_large, h_δ_lt, h_md_lo, h_md_hi⟩

/-! ## Section 2: Unconditional Cubic-Exponent Irrational-Frame Periodic Stein Height Floor -/

/-- Exact integer Fibonacci norm lower bound: `u^2 - u v - v^2` never vanishes on `ℤ² \ {(0, 0)}`,
hence `|u^2 - u v - v^2| ≥ 1`. -/
theorem fibonacci_quadratic_norm_lower_bound (u v : ℤ) (hne : u ≠ 0 ∨ v ≠ 0) :
    (1 : ℤ) ≤ |u ^ 2 - u * v - v ^ 2| := by
  suffices h0 : u ^ 2 - u * v - v ^ 2 ≠ 0 by
    have hpos : 0 < |u ^ 2 - u * v - v ^ 2| := abs_pos.mpr h0
    omega
  intro heq
  have h_sq : (2 * u - v) ^ 2 = 5 * v ^ 2 := by linarith
  have hv_ne : v ≠ 0 := by
    intro hv0
    subst hv0
    have hu0 : u = 0 := by nlinarith
    rcases hne with h | h
    · exact h hu0
    · exact h rfl
  have h_nat : (2 * u - v).natAbs ^ 2 = 5 * v.natAbs ^ 2 := by
    have hcast : ((2 * u - v).natAbs : ℤ) ^ 2 = 5 * (v.natAbs : ℤ) ^ 2 := by
      simp only [Int.natAbs_sq]
      exact h_sq
    exact_mod_cast hcast
  have hv_pos : 0 < v.natAbs := Int.natAbs_pos.mpr hv_ne
  have h_no_sqrt5 : ∀ b : ℕ, 0 < b → ∀ a : ℕ, a ^ 2 ≠ 5 * b ^ 2 := by
    intro b
    induction b using Nat.strong_induction_on with
    | h b ih =>
      intro hb a ha
      have h5_dvd_a2 : 5 ∣ a ^ 2 := ⟨b ^ 2, ha⟩
      have h5_dvd_a : 5 ∣ a := (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 5) h5_dvd_a2)
      rcases h5_dvd_a with ⟨a', rfl⟩
      have h_b2 : b ^ 2 = 5 * a' ^ 2 := by linarith
      have h5_dvd_b : 5 ∣ b := (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 5) ⟨a' ^ 2, h_b2⟩)
      rcases h5_dvd_b with ⟨b', rfl⟩
      have hb'_pos : 0 < b' := by omega
      have hb'_lt : b' < 5 * b' := by omega
      exact ih b' hb'_lt hb'_pos a' (by linarith)
  exact h_no_sqrt5 v.natAbs hv_pos (2 * u - v).natAbs h_nat

/-- Golden-ratio eigenvector Diophantine lower bound on `w_+ = (φ, 1) / √(1 + φ^2)`: for every
nonzero integer vector `(u, v)` with `|u|, |v| ≤ H`, `(|u φ + v|)^2 / (1 + φ^2) > 1 / (10 H^2)`. -/
theorem golden_plus_eigenvector_diophantine_lower_bound
    (u v : ℤ) (H : ℝ) (hne : u ≠ 0 ∨ v ≠ 0) (hH : 0 < H)
    (hu : |(u : ℝ)| ≤ H) (hv : |(v : ℝ)| ≤ H) :
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    1 / (10 * H ^ 2) < ((u : ℝ) * φ + (v : ℝ)) ^ 2 / (1 + φ ^ 2) := by
  intro φ
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_lt : Real.sqrt 5 < 5 / 2 := by
    have : Real.sqrt 5 ^ 2 < ((5 : ℝ) / 2) ^ 2 := by rw [h5]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  have h5_gt : 2 < Real.sqrt 5 := by
    have : (2 : ℝ) ^ 2 < Real.sqrt 5 ^ 2 := by rw [h5]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  have hφ_pos : 0 < φ := by dsimp [φ]; linarith
  have hφ_sq : φ ^ 2 = φ + 1 := by dsimp [φ]; nlinarith [h5]
  have h_norm_int : (1 : ℝ) ≤ |(u : ℝ) ^ 2 - (u : ℝ) * (v : ℝ) - (v : ℝ) ^ 2| := by
    have h_z := fibonacci_quadratic_norm_lower_bound u v hne
    exact_mod_cast h_z
  have h_prod :
      ((u : ℝ) * φ + (v : ℝ)) * ((v : ℝ) - (u : ℝ) * (φ - 1)) =
        -((u : ℝ) ^ 2 - (u : ℝ) * (v : ℝ) - (v : ℝ) ^ 2) := by
    linear_combination -(u : ℝ) ^ 2 * hφ_sq
  have h_abs_prod :
      1 ≤ |(u : ℝ) * φ + (v : ℝ)| * |(v : ℝ) - (u : ℝ) * (φ - 1)| := by
    rw [← abs_mul, h_prod, abs_neg]
    exact h_norm_int
  have h_second_le : |(v : ℝ) - (u : ℝ) * (φ - 1)| ≤ H * φ := by
    have hφm1 : 0 ≤ φ - 1 := by dsimp [φ]; linarith
    calc
      |(v : ℝ) - (u : ℝ) * (φ - 1)|
          ≤ |(v : ℝ)| + |(u : ℝ) * (φ - 1)| := abs_sub _ _
      _ = |(v : ℝ)| + |(u : ℝ)| * (φ - 1) := by rw [abs_mul, abs_of_nonneg hφm1]
      _ ≤ H + H * (φ - 1) := by nlinarith [hu, hv, hφm1]
      _ = H * φ := by ring
  have h_first_ge : 1 ≤ |(u : ℝ) * φ + (v : ℝ)| * (H * φ) := by
    have hnn : 0 ≤ |(u : ℝ) * φ + (v : ℝ)| := abs_nonneg _
    nlinarith [h_abs_prod, h_second_le, hnn]
  have h_first_sq : 1 ≤ ((u : ℝ) * φ + (v : ℝ)) ^ 2 * (H ^ 2 * φ ^ 2) := by
    have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h_first_ge 2
    rw [mul_pow, sq_abs] at h1
    nlinarith
  have h_const_lt : φ ^ 2 * (1 + φ ^ 2) < 10 := by
    have h_eq : φ ^ 2 * (1 + φ ^ 2) = 5 + 2 * Real.sqrt 5 := by dsimp [φ]; nlinarith [h5]
    linarith [h_eq, h5_lt]
  have h_den1 : 0 < 10 * H ^ 2 := by positivity
  have h_den2 : 0 < 1 + φ ^ 2 := by positivity
  rw [div_lt_div_iff₀ h_den1 h_den2]
  have hH2 : 0 < H ^ 2 := sq_pos_of_pos hH
  nlinarith [h_first_sq, h_const_lt, hH2]

/-- Irrational-eigendirection hyperbolic matrix `E = [[2, 1], [1, 1]]`. -/
def fibHypE : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 1]

/-- Inverse irrational-eigendirection hyperbolic matrix `E⁻¹ = [[1, -1], [-1, 2]]`. -/
def fibHypEInv : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 2]

/-- Quarter-turn contractive swap `F = [[0, 1/2], [-1/2, 0]]`. -/
noncomputable def swapF : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 2; -1 / 2, 0]

/-- Unnormalized expanding eigenvector `v_+ = (φ, 1)` of `E = [[2, 1], [1, 1]]`. -/
noncomputable def fibVecPlus : Fin 2 → ℝ := ![(1 + Real.sqrt 5) / 2, 1]

/-- Unnormalized contracting eigenvector `v_- = (1, -φ)` of `E = [[2, 1], [1, 1]]`. -/
noncomputable def fibVecMinus : Fin 2 → ℝ := ![1, -((1 + Real.sqrt 5) / 2)]

private lemma fibHypE_mulVec_plus :
    fibHypE *ᵥ fibVecPlus = ((3 + Real.sqrt 5) / 2) • fibVecPlus := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ext i; fin_cases i <;> simp [fibHypE, fibVecPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    nlinarith [h5]

private lemma fibHypEInv_mulVec_minus :
    fibHypEInv *ᵥ fibVecMinus = ((3 + Real.sqrt 5) / 2) • fibVecMinus := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ext i; fin_cases i <;> simp [fibHypEInv, fibVecMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    nlinarith [h5]

private lemma swapF_mulVec_minus :
    swapF *ᵥ fibVecMinus = (-(1 : ℝ) / 2) • fibVecPlus := by
  ext i
  fin_cases i <;>
    (simp [swapF, fibVecMinus, fibVecPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; try ring)

private lemma quad_smul (M : Matrix (Fin 2) (Fin 2) ℝ) (α : ℝ) (v : Fin 2 → ℝ) :
    (α • v) ⬝ᵥ (M *ᵥ (α • v)) = α ^ 2 * (v ⬝ᵥ (M *ᵥ v)) := by
  simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- Unconditional periodic Stein midpoint anisotropy for the `(2k + 1)`-phase irrational-eigendirection
cycle `(E^k, E^{-k}, F)`: for EVERY strict periodic Stein sequence `N : Fin (2k + 1) → M₂(ℝ)`,
the midpoint metric `N k` obeys `0 < v_+ᵀ N_k v_+` and
`((3 + √5) / 2)^(4k) / 4 < (v_-ᵀ N_k v_-) / (v_+ᵀ N_k v_+)`. -/
theorem irrational_hyperbolic_swap_periodic_stein_anisotropy
    (k : ℕ) (N : Fin (2 * k + 1) → Matrix (Fin 2) (Fin 2) ℝ)
    (h_spd : ∀ (j : Fin (2 * k + 1)) (v : Fin 2 → ℝ), v ≠ 0 → 0 < v ⬝ᵥ (N j *ᵥ v))
    (h_stepE : ∀ (j : ℕ) (hj : j < k) (v : Fin 2 → ℝ), v ≠ 0 →
      (fibHypE *ᵥ v) ⬝ᵥ (N ⟨j + 1, by omega⟩ *ᵥ (fibHypE *ᵥ v)) <
        v ⬝ᵥ (N ⟨j, by omega⟩ *ᵥ v))
    (h_stepEInv : ∀ (j : ℕ) (hj : j < k) (v : Fin 2 → ℝ), v ≠ 0 →
      (fibHypEInv *ᵥ v) ⬝ᵥ (N ⟨k + j + 1, by omega⟩ *ᵥ (fibHypEInv *ᵥ v)) <
        v ⬝ᵥ (N ⟨k + j, by omega⟩ *ᵥ v))
    (h_stepF : ∀ (v : Fin 2 → ℝ), v ≠ 0 →
      (swapF *ᵥ v) ⬝ᵥ (N ⟨0, by omega⟩ *ᵥ (swapF *ᵥ v)) <
        v ⬝ᵥ (N ⟨2 * k, by omega⟩ *ᵥ v)) :
    let lam : ℝ := (3 + Real.sqrt 5) / 2
    0 < fibVecPlus ⬝ᵥ (N ⟨k, by omega⟩ *ᵥ fibVecPlus) ∧
    lam ^ (4 * k) / 4 <
      (fibVecMinus ⬝ᵥ (N ⟨k, by omega⟩ *ᵥ fibVecMinus)) /
        (fibVecPlus ⬝ᵥ (N ⟨k, by omega⟩ *ᵥ fibVecPlus)) := by
  intro lam
  have hlam_pos : 0 < lam := by
    dsimp [lam]; have := Real.sqrt_nonneg 5; linarith
  have hv_plus_ne : fibVecPlus ≠ 0 := by
    intro h
    have h1 := congr_fun h 1
    simp [fibVecPlus] at h1
  have hv_minus_ne : fibVecMinus ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    simp [fibVecMinus] at h0
  -- Forward chain `0 → k` along `fibVecPlus`: `lam^(2*j) * q_+(j) ≤ q_+(0)`
  have h_chain_E : ∀ j : ℕ, (hj : j ≤ k) →
      lam ^ (2 * j) * (fibVecPlus ⬝ᵥ (N ⟨j, by omega⟩ *ᵥ fibVecPlus)) ≤
        fibVecPlus ⬝ᵥ (N ⟨0, by omega⟩ *ᵥ fibVecPlus) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj_lt : j < k := by omega
      have h_one := h_stepE j hj_lt fibVecPlus hv_plus_ne
      rw [fibHypE_mulVec_plus, quad_smul] at h_one
      have h_one' : lam ^ 2 * (fibVecPlus ⬝ᵥ (N ⟨j + 1, by omega⟩ *ᵥ fibVecPlus)) ≤
          fibVecPlus ⬝ᵥ (N ⟨j, by omega⟩ *ᵥ fibVecPlus) := h_one.le
      have h_prev := ih (by omega)
      have h_pow_pos : 0 < lam ^ (2 * j) := pow_pos hlam_pos _
      have h_mul := mul_le_mul_of_nonneg_left h_one' h_pow_pos.le
      have h_exp : lam ^ (2 * (j + 1)) = lam ^ (2 * j) * lam ^ 2 := by
        rw [mul_add, pow_add]
      rw [h_exp]
      nlinarith only [h_mul, h_prev]
  -- Forward chain `k → 2k` along `fibVecMinus`: `lam^(2*j) * q_-(k + j) ≤ q_-(k)`
  have h_chain_EInv : ∀ j : ℕ, (hj : j ≤ k) →
      lam ^ (2 * j) * (fibVecMinus ⬝ᵥ (N ⟨k + j, by omega⟩ *ᵥ fibVecMinus)) ≤
        fibVecMinus ⬝ᵥ (N ⟨k, by omega⟩ *ᵥ fibVecMinus) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj_lt : j < k := by omega
      have h_one := h_stepEInv j hj_lt fibVecMinus hv_minus_ne
      rw [fibHypEInv_mulVec_minus, quad_smul] at h_one
      have h_one' : lam ^ 2 * (fibVecMinus ⬝ᵥ (N ⟨k + j + 1, by omega⟩ *ᵥ fibVecMinus)) ≤
          fibVecMinus ⬝ᵥ (N ⟨k + j, by omega⟩ *ᵥ fibVecMinus) := h_one.le
      have h_prev := ih (by omega)
      have h_pow_pos : 0 < lam ^ (2 * j) := pow_pos hlam_pos _
      have h_mul := mul_le_mul_of_nonneg_left h_one' h_pow_pos.le
      have h_idx : (⟨k + j + 1, by omega⟩ : Fin (2 * k + 1)) = ⟨k + (j + 1), by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [h_idx] at h_mul
      have h_exp : lam ^ (2 * (j + 1)) = lam ^ (2 * j) * lam ^ 2 := by
        rw [mul_add, pow_add]
      rw [h_exp]
      nlinarith only [h_mul, h_prev]
  -- Step `2k → 0` via `swapF` on `fibVecMinus`: `(1/4) * q_+(0) < q_-(2k)`
  have h_F := h_stepF fibVecMinus hv_minus_ne
  rw [swapF_mulVec_minus, quad_smul] at h_F
  have h_F' : (1 : ℝ) / 4 * (fibVecPlus ⬝ᵥ (N ⟨0, by omega⟩ *ᵥ fibVecPlus)) <
      fibVecMinus ⬝ᵥ (N ⟨2 * k, by omega⟩ *ᵥ fibVecMinus) := by
    have hq : (-(1 : ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
    rwa [hq] at h_F
  have h_c1 := h_chain_E k le_rfl
  have h_c2 : lam ^ (2 * k) * (fibVecMinus ⬝ᵥ (N ⟨2 * k, by omega⟩ *ᵥ fibVecMinus)) ≤
      fibVecMinus ⬝ᵥ (N ⟨k, by omega⟩ *ᵥ fibVecMinus) := by
    have h := h_chain_EInv k le_rfl
    have h_idx : (⟨k + k, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * k, by omega⟩ := by
      apply Fin.ext; dsimp; omega
    rwa [h_idx] at h
  have h_a_pos : 0 < fibVecPlus ⬝ᵥ (N ⟨k, by omega⟩ *ᵥ fibVecPlus) :=
    h_spd ⟨k, by omega⟩ fibVecPlus hv_plus_ne
  refine ⟨h_a_pos, ?_⟩
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) h_a_pos]
  have h_p2k_pos : 0 < lam ^ (2 * k) := pow_pos hlam_pos _
  have h_p4k : lam ^ (4 * k) = lam ^ (2 * k) * lam ^ (2 * k) := by
    rw [← pow_add]; congr 1; omega
  have h_s1 := mul_lt_mul_of_pos_left h_F' h_p2k_pos
  have h_s2 := mul_le_mul_of_nonneg_left h_c1 (by positivity : 0 ≤ lam ^ (2 * k) * ((1 : ℝ) / 4))
  rw [h_p4k]
  linarith only [h_s1, h_s2, h_c2]

/-- Unconditional exact-exponent cubic irrational-frame periodic Stein height floor:
for EVERY `k : ℕ`, EVERY strict periodic Stein sequence `N : Fin (2k + 1) → M₂(ℝ)` for the
`(E^k, E^{-k}, F)` cycle (`E = [[2, 1], [1, 1]]`), and EVERY rational-frame factorization
`N k = (1/s) • (Q * D * M * D * Qᵀ)` with integer `Q, M` of entry height `≤ H` (`H ≥ 1`),
`det(M) ≥ 1`, and arbitrary positive real diagonal `D = diag(d₁, d₂)`, the common positive factor
`(1 + φ^2)(d₁^2 + d₂^2) / s` cancels when comparing the upper and lower quadratic-form bounds,
yielding a `D`-independent height floor `((3 + √5) / 2)^(4k) < 320 * H^6`
(i.e., `H^3 > λ^(2k) / (8 √5)`). -/
theorem irrational_hyperbolic_swap_stein_cubic_height_floor_unconditional
    (k : ℕ) (N : Fin (2 * k + 1) → Matrix (Fin 2) (Fin 2) ℝ)
    (h_spd : ∀ (j : Fin (2 * k + 1)) (v : Fin 2 → ℝ), v ≠ 0 → 0 < v ⬝ᵥ (N j *ᵥ v))
    (h_stepE : ∀ (j : ℕ) (hj : j < k) (v : Fin 2 → ℝ), v ≠ 0 →
      (fibHypE *ᵥ v) ⬝ᵥ (N ⟨j + 1, by omega⟩ *ᵥ (fibHypE *ᵥ v)) <
        v ⬝ᵥ (N ⟨j, by omega⟩ *ᵥ v))
    (h_stepEInv : ∀ (j : ℕ) (hj : j < k) (v : Fin 2 → ℝ), v ≠ 0 →
      (fibHypEInv *ᵥ v) ⬝ᵥ (N ⟨k + j + 1, by omega⟩ *ᵥ (fibHypEInv *ᵥ v)) <
        v ⬝ᵥ (N ⟨k + j, by omega⟩ *ᵥ v))
    (h_stepF : ∀ (v : Fin 2 → ℝ), v ≠ 0 →
      (swapF *ᵥ v) ⬝ᵥ (N ⟨0, by omega⟩ *ᵥ (swapF *ᵥ v)) <
        v ⬝ᵥ (N ⟨2 * k, by omega⟩ *ᵥ v))
    (q11 q21 q12 q22 m11 m12 m22 : ℤ) (H d1 d2 s : ℝ)
    (hH : 1 ≤ H) (hd1 : 0 < d1) (hd2 : 0 < d2) (hs : 0 < s)
    (hq1_ne : q11 ≠ 0 ∨ q21 ≠ 0) (hq2_ne : q12 ≠ 0 ∨ q22 ≠ 0)
    (hq11 : |(q11 : ℝ)| ≤ H) (hq21 : |(q21 : ℝ)| ≤ H)
    (hq12 : |(q12 : ℝ)| ≤ H) (hq22 : |(q22 : ℝ)| ≤ H)
    (hm11 : 0 < (m11 : ℝ)) (hm22 : 0 < (m22 : ℝ))
    (hm11_le : (m11 : ℝ) ≤ H) (hm22_le : (m22 : ℝ) ≤ H)
    (h_detM : (1 : ℝ) ≤ (m11 : ℝ) * (m22 : ℝ) - (m12 : ℝ) ^ 2)
    (h_fact :
      let Q : Matrix (Fin 2) (Fin 2) ℝ := !![(q11 : ℝ), (q12 : ℝ); (q21 : ℝ), (q22 : ℝ)]
      let D : Matrix (Fin 2) (Fin 2) ℝ := !![d1, 0; 0, d2]
      let M : Matrix (Fin 2) (Fin 2) ℝ := !![(m11 : ℝ), (m12 : ℝ); (m12 : ℝ), (m22 : ℝ)]
      N ⟨k, by omega⟩ = (1 / s) • (Q * D * M * D * Qᵀ)) :
    ((3 + Real.sqrt 5) / 2) ^ (4 * k) < 320 * H ^ 6 := by
  have ⟨h_ap_pos, h_aniso_unnorm⟩ :=
    irrational_hyperbolic_swap_periodic_stein_anisotropy k N h_spd h_stepE h_stepEInv h_stepF
  set φ : ℝ := (1 + Real.sqrt 5) / 2
  have h_den_pos : 0 < 1 + φ ^ 2 := by positivity
  -- Evaluate quadratic forms on `fibVecPlus` and `fibVecMinus` under `N_k = (1/s) Q D M D Qᵀ`
  set y1 : ℝ := d1 * ((q11 : ℝ) * φ + (q21 : ℝ))
  set y2 : ℝ := d2 * ((q12 : ℝ) * φ + (q22 : ℝ))
  set z1 : ℝ := d1 * ((q11 : ℝ) - (q21 : ℝ) * φ)
  set z2 : ℝ := d2 * ((q12 : ℝ) - (q22 : ℝ) * φ)
  have h_quad_cong : ∀ (Q D M : Matrix (Fin 2) (Fin 2) ℝ) (hD : Dᵀ = D) (v : Fin 2 → ℝ),
      v ⬝ᵥ ((Q * D * M * D * Qᵀ) *ᵥ v) =
        (D *ᵥ (Qᵀ *ᵥ v)) ⬝ᵥ (M *ᵥ (D *ᵥ (Qᵀ *ᵥ v))) := by
    intro Q D M hD v
    calc
      v ⬝ᵥ ((Q * D * M * D * Qᵀ) *ᵥ v)
          = v ⬝ᵥ (Q *ᵥ (D *ᵥ (M *ᵥ (D *ᵥ (Qᵀ *ᵥ v))))) := by
              simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = (v ᵥ* Q) ⬝ᵥ (D *ᵥ (M *ᵥ (D *ᵥ (Qᵀ *ᵥ v)))) := by
              rw [Matrix.dotProduct_mulVec]
      _ = (Qᵀ *ᵥ v) ⬝ᵥ (D *ᵥ (M *ᵥ (D *ᵥ (Qᵀ *ᵥ v)))) := by
              rw [Matrix.mulVec_transpose]
      _ = ((Qᵀ *ᵥ v) ᵥ* D) ⬝ᵥ (M *ᵥ (D *ᵥ (Qᵀ *ᵥ v))) := by
              rw [Matrix.dotProduct_mulVec]
      _ = (D *ᵥ (Qᵀ *ᵥ v)) ⬝ᵥ (M *ᵥ (D *ᵥ (Qᵀ *ᵥ v))) := by
              rw [← Matrix.mulVec_transpose, hD]
  have h_ap_eq :
      fibVecPlus ⬝ᵥ (N ⟨k, by omega⟩ *ᵥ fibVecPlus) =
        ((m11 : ℝ) * y1 ^ 2 + 2 * (m12 : ℝ) * y1 * y2 + (m22 : ℝ) * y2 ^ 2) / s := by
    dsimp only at h_fact
    rw [h_fact, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      h_quad_cong _ _ _ (by ext i j; fin_cases i <;> fin_cases j <;> simp)]
    simp [fibVecPlus, y1, y2, φ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have h_cm_eq :
      fibVecMinus ⬝ᵥ (N ⟨k, by omega⟩ *ᵥ fibVecMinus) =
        ((m11 : ℝ) * z1 ^ 2 + 2 * (m12 : ℝ) * z1 * z2 + (m22 : ℝ) * z2 ^ 2) / s := by
    dsimp only at h_fact
    rw [h_fact, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      h_quad_cong _ _ _ (by ext i j; fin_cases i <;> fin_cases j <;> simp)]
    simp [fibVecMinus, z1, z2, φ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  -- Eigenvalue bounds on integer SPD `M`
  have h_tr_le : (m11 : ℝ) + (m22 : ℝ) ≤ 2 * H := by linarith only [hm11_le, hm22_le]
  have h_M_upper :
      (m11 : ℝ) * z1 ^ 2 + 2 * (m12 : ℝ) * z1 * z2 + (m22 : ℝ) * z2 ^ 2 ≤
        2 * H * (z1 ^ 2 + z2 ^ 2) := by
    have h_tr_cs :
        ((m11 : ℝ) + (m22 : ℝ)) * (z1 ^ 2 + z2 ^ 2) -
          ((m11 : ℝ) * z1 ^ 2 + 2 * (m12 : ℝ) * z1 * z2 + (m22 : ℝ) * z2 ^ 2) =
          (m22 : ℝ) * z1 ^ 2 - 2 * (m12 : ℝ) * z1 * z2 + (m11 : ℝ) * z2 ^ 2 := by ring
    have h_quad_nn :
        0 ≤ (m22 : ℝ) * z1 ^ 2 - 2 * (m12 : ℝ) * z1 * z2 + (m11 : ℝ) * z2 ^ 2 := by
      have h_mul_id :
          (m22 : ℝ) * ((m22 : ℝ) * z1 ^ 2 - 2 * (m12 : ℝ) * z1 * z2 + (m11 : ℝ) * z2 ^ 2) =
            ((m22 : ℝ) * z1 - (m12 : ℝ) * z2) ^ 2 +
              ((m11 : ℝ) * (m22 : ℝ) - (m12 : ℝ) ^ 2) * z2 ^ 2 := by ring
      have h_rhs_nn :
          0 ≤ ((m22 : ℝ) * z1 - (m12 : ℝ) * z2) ^ 2 +
            ((m11 : ℝ) * (m22 : ℝ) - (m12 : ℝ) ^ 2) * z2 ^ 2 := by
        nlinarith only [sq_nonneg ((m22 : ℝ) * z1 - (m12 : ℝ) * z2), h_detM, sq_nonneg z2]
      nlinarith only [h_mul_id, h_rhs_nn, hm22]
    have h_z_nn : 0 ≤ z1 ^ 2 + z2 ^ 2 := by positivity
    nlinarith only [h_tr_cs, h_quad_nn, h_tr_le, h_z_nn]
  have h_M_lower :
      (1 / (2 * H)) * (y1 ^ 2 + y2 ^ 2) ≤
        (m11 : ℝ) * y1 ^ 2 + 2 * (m12 : ℝ) * y1 * y2 + (m22 : ℝ) * y2 ^ 2 := by
    have h_id :
        ((m11 : ℝ) + (m22 : ℝ)) *
          ((m11 : ℝ) * y1 ^ 2 + 2 * (m12 : ℝ) * y1 * y2 + (m22 : ℝ) * y2 ^ 2) -
          ((m11 : ℝ) * (m22 : ℝ) - (m12 : ℝ) ^ 2) * (y1 ^ 2 + y2 ^ 2) =
          ((m11 : ℝ) * y1 + (m12 : ℝ) * y2) ^ 2 + ((m12 : ℝ) * y1 + (m22 : ℝ) * y2) ^ 2 := by ring
    have h_quad_nn :
        0 ≤ (m11 : ℝ) * y1 ^ 2 + 2 * (m12 : ℝ) * y1 * y2 + (m22 : ℝ) * y2 ^ 2 := by
      have h_mul_id :
          (m11 : ℝ) * ((m11 : ℝ) * y1 ^ 2 + 2 * (m12 : ℝ) * y1 * y2 + (m22 : ℝ) * y2 ^ 2) =
            ((m11 : ℝ) * y1 + (m12 : ℝ) * y2) ^ 2 +
              ((m11 : ℝ) * (m22 : ℝ) - (m12 : ℝ) ^ 2) * y2 ^ 2 := by ring
      have h_rhs_nn :
          0 ≤ ((m11 : ℝ) * y1 + (m12 : ℝ) * y2) ^ 2 +
            ((m11 : ℝ) * (m22 : ℝ) - (m12 : ℝ) ^ 2) * y2 ^ 2 := by
        nlinarith only [sq_nonneg ((m11 : ℝ) * y1 + (m12 : ℝ) * y2), h_detM, sq_nonneg y2]
      nlinarith only [h_mul_id, h_rhs_nn, hm11]
    have h_y_nn : 0 ≤ y1 ^ 2 + y2 ^ 2 := by positivity
    have h_step1 :
        y1 ^ 2 + y2 ^ 2 ≤
          ((m11 : ℝ) + (m22 : ℝ)) *
            ((m11 : ℝ) * y1 ^ 2 + 2 * (m12 : ℝ) * y1 * y2 + (m22 : ℝ) * y2 ^ 2) := by
      nlinarith only [h_id, h_detM, h_y_nn,
        sq_nonneg ((m11 : ℝ) * y1 + (m12 : ℝ) * y2),
        sq_nonneg ((m12 : ℝ) * y1 + (m22 : ℝ) * y2)]
    have h_prod :
        y1 ^ 2 + y2 ^ 2 ≤
          2 * H * ((m11 : ℝ) * y1 ^ 2 + 2 * (m12 : ℝ) * y1 * y2 + (m22 : ℝ) * y2 ^ 2) := by
      nlinarith only [h_step1, h_tr_le, h_quad_nn]
    have h2H : 0 < 2 * H := by linarith only [hH]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h2H]
    linarith only [h_prod]
  -- Lower bound `y1^2 + y2^2 > (1 + φ^2) * (d1^2 + d2^2) / (10 H^2)`
  have hH_pos : 0 < H := by linarith only [hH]
  have h_dio1 : 1 / (10 * H ^ 2) < ((q11 : ℝ) * φ + (q21 : ℝ)) ^ 2 / (1 + φ ^ 2) :=
    golden_plus_eigenvector_diophantine_lower_bound q11 q21 H hq1_ne hH_pos hq11 hq21
  have h_dio2 : 1 / (10 * H ^ 2) < ((q12 : ℝ) * φ + (q22 : ℝ)) ^ 2 / (1 + φ ^ 2) :=
    golden_plus_eigenvector_diophantine_lower_bound q12 q22 H hq2_ne hH_pos hq12 hq22
  have h_y_sum : (1 + φ ^ 2) * (d1 ^ 2 + d2 ^ 2) / (10 * H ^ 2) < y1 ^ 2 + y2 ^ 2 := by
    have h1 : (1 + φ ^ 2) / (10 * H ^ 2) < ((q11 : ℝ) * φ + (q21 : ℝ)) ^ 2 := by
      have hm := mul_lt_mul_of_pos_right h_dio1 h_den_pos
      have heq1 : 1 / (10 * H ^ 2) * (1 + φ ^ 2) = (1 + φ ^ 2) / (10 * H ^ 2) := by ring
      have heq2 : ((q11 : ℝ) * φ + (q21 : ℝ)) ^ 2 / (1 + φ ^ 2) * (1 + φ ^ 2) =
          ((q11 : ℝ) * φ + (q21 : ℝ)) ^ 2 := div_mul_cancel₀ _ h_den_pos.ne'
      linarith only [hm, heq1, heq2]
    have h2 : (1 + φ ^ 2) / (10 * H ^ 2) < ((q12 : ℝ) * φ + (q22 : ℝ)) ^ 2 := by
      have hm := mul_lt_mul_of_pos_right h_dio2 h_den_pos
      have heq1 : 1 / (10 * H ^ 2) * (1 + φ ^ 2) = (1 + φ ^ 2) / (10 * H ^ 2) := by ring
      have heq2 : ((q12 : ℝ) * φ + (q22 : ℝ)) ^ 2 / (1 + φ ^ 2) * (1 + φ ^ 2) =
          ((q12 : ℝ) * φ + (q22 : ℝ)) ^ 2 := div_mul_cancel₀ _ h_den_pos.ne'
      linarith only [hm, heq1, heq2]
    have hm1 := mul_lt_mul_of_pos_left h1 (sq_pos_of_pos hd1)
    have hm2 := mul_lt_mul_of_pos_left h2 (sq_pos_of_pos hd2)
    have hy1 : y1 ^ 2 = d1 ^ 2 * ((q11 : ℝ) * φ + (q21 : ℝ)) ^ 2 := by dsimp [y1]; ring
    have hy2 : y2 ^ 2 = d2 ^ 2 * ((q12 : ℝ) * φ + (q22 : ℝ)) ^ 2 := by dsimp [y2]; ring
    have heq : (1 + φ ^ 2) * (d1 ^ 2 + d2 ^ 2) / (10 * H ^ 2) =
        d1 ^ 2 * ((1 + φ ^ 2) / (10 * H ^ 2)) + d2 ^ 2 * ((1 + φ ^ 2) / (10 * H ^ 2)) := by ring
    linarith only [hm1, hm2, hy1, hy2, heq]
  -- Upper bound `z1^2 + z2^2 ≤ 2 H^2 (1 + φ^2) (d1^2 + d2^2)`
  have h_z_sum : z1 ^ 2 + z2 ^ 2 ≤ 2 * H ^ 2 * (1 + φ ^ 2) * (d1 ^ 2 + d2 ^ 2) := by
    have h_cs1 : ((q11 : ℝ) - (q21 : ℝ) * φ) ^ 2 ≤ ((q11 : ℝ) ^ 2 + (q21 : ℝ) ^ 2) * (1 + φ ^ 2) := by
      have hid : ((q11 : ℝ) ^ 2 + (q21 : ℝ) ^ 2) * (1 + φ ^ 2) - ((q11 : ℝ) - (q21 : ℝ) * φ) ^ 2 =
          ((q11 : ℝ) * φ + (q21 : ℝ)) ^ 2 := by ring
      linarith only [hid, sq_nonneg ((q11 : ℝ) * φ + (q21 : ℝ))]
    have h_cs2 : ((q12 : ℝ) - (q22 : ℝ) * φ) ^ 2 ≤ ((q12 : ℝ) ^ 2 + (q22 : ℝ) ^ 2) * (1 + φ ^ 2) := by
      have hid : ((q12 : ℝ) ^ 2 + (q22 : ℝ) ^ 2) * (1 + φ ^ 2) - ((q12 : ℝ) - (q22 : ℝ) * φ) ^ 2 =
          ((q12 : ℝ) * φ + (q22 : ℝ)) ^ 2 := by ring
      linarith only [hid, sq_nonneg ((q12 : ℝ) * φ + (q22 : ℝ))]
    have hq1_sq : (q11 : ℝ) ^ 2 + (q21 : ℝ) ^ 2 ≤ 2 * H ^ 2 := by
      have ha1 : (q11 : ℝ) ^ 2 ≤ H ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq11 2
      have ha2 : (q21 : ℝ) ^ 2 ≤ H ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq21 2
      linarith only [ha1, ha2]
    have hq2_sq : (q12 : ℝ) ^ 2 + (q22 : ℝ) ^ 2 ≤ 2 * H ^ 2 := by
      have ha1 : (q12 : ℝ) ^ 2 ≤ H ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq12 2
      have ha2 : (q22 : ℝ) ^ 2 ≤ H ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq22 2
      linarith only [ha1, ha2]
    have hb1 : ((q11 : ℝ) - (q21 : ℝ) * φ) ^ 2 ≤ 2 * H ^ 2 * (1 + φ ^ 2) := by
      have hm := mul_le_mul_of_nonneg_right hq1_sq h_den_pos.le
      linarith only [h_cs1, hm]
    have hb2 : ((q12 : ℝ) - (q22 : ℝ) * φ) ^ 2 ≤ 2 * H ^ 2 * (1 + φ ^ 2) := by
      have hm := mul_le_mul_of_nonneg_right hq2_sq h_den_pos.le
      linarith only [h_cs2, hm]
    have hm1 := mul_le_mul_of_nonneg_left hb1 (sq_nonneg d1)
    have hm2 := mul_le_mul_of_nonneg_left hb2 (sq_nonneg d2)
    have hz1 : z1 ^ 2 = d1 ^ 2 * ((q11 : ℝ) - (q21 : ℝ) * φ) ^ 2 := by dsimp [z1]; ring
    have hz2 : z2 ^ 2 = d2 ^ 2 * ((q12 : ℝ) - (q22 : ℝ) * φ) ^ 2 := by dsimp [z2]; ring
    have heq : 2 * H ^ 2 * (1 + φ ^ 2) * (d1 ^ 2 + d2 ^ 2) =
        d1 ^ 2 * (2 * H ^ 2 * (1 + φ ^ 2)) + d2 ^ 2 * (2 * H ^ 2 * (1 + φ ^ 2)) := by ring
    linarith only [hm1, hm2, hz1, hz2, heq]
  -- Cancel the common positive factor `(1 + φ^2) * (d1^2 + d2^2) / s` between the upper and lower bounds
  have h_a_gt :
      (1 + φ ^ 2) * (d1 ^ 2 + d2 ^ 2) / (20 * H ^ 3 * s) <
        fibVecPlus ⬝ᵥ (N ⟨k, by omega⟩ *ᵥ fibVecPlus) := by
    rw [h_ap_eq]
    have h1 := mul_lt_mul_of_pos_left h_y_sum (by positivity : 0 < 1 / (2 * H))
    have h_eq1 : 1 / (2 * H) * ((1 + φ ^ 2) * (d1 ^ 2 + d2 ^ 2) / (10 * H ^ 2)) =
        (1 + φ ^ 2) * (d1 ^ 2 + d2 ^ 2) / (20 * H ^ 3) := by field_simp [hH_pos.ne']; ring
    have h2 : (1 + φ ^ 2) * (d1 ^ 2 + d2 ^ 2) / (20 * H ^ 3) <
        (m11 : ℝ) * y1 ^ 2 + 2 * (m12 : ℝ) * y1 * y2 + (m22 : ℝ) * y2 ^ 2 :=
      lt_of_lt_of_le (by linarith only [h1, h_eq1]) h_M_lower
    have h3 := div_lt_div_of_pos_right h2 hs
    have h_eq2 : (1 + φ ^ 2) * (d1 ^ 2 + d2 ^ 2) / (20 * H ^ 3) / s =
        (1 + φ ^ 2) * (d1 ^ 2 + d2 ^ 2) / (20 * H ^ 3 * s) := by field_simp [hH_pos.ne', hs.ne']
    linarith only [h3, h_eq2]
  have h_c_le :
      fibVecMinus ⬝ᵥ (N ⟨k, by omega⟩ *ᵥ fibVecMinus) ≤
        4 * H ^ 3 * (1 + φ ^ 2) * (d1 ^ 2 + d2 ^ 2) / s := by
    rw [h_cm_eq]
    have hm := mul_le_mul_of_nonneg_left h_z_sum (by linarith only [hH_pos] : 0 ≤ 2 * H)
    have h1 : (m11 : ℝ) * z1 ^ 2 + 2 * (m12 : ℝ) * z1 * z2 + (m22 : ℝ) * z2 ^ 2 ≤
        4 * H ^ 3 * (1 + φ ^ 2) * (d1 ^ 2 + d2 ^ 2) := by
      have heq : 2 * H * (2 * H ^ 2 * (1 + φ ^ 2) * (d1 ^ 2 + d2 ^ 2)) =
          4 * H ^ 3 * (1 + φ ^ 2) * (d1 ^ 2 + d2 ^ 2) := by ring
      linarith only [h_M_upper, hm, heq]
    exact div_le_div_of_nonneg_right h1 hs.le
  have h_ratio_lt :
      (fibVecMinus ⬝ᵥ (N ⟨k, by omega⟩ *ᵥ fibVecMinus)) /
        (fibVecPlus ⬝ᵥ (N ⟨k, by omega⟩ *ᵥ fibVecPlus)) < 80 * H ^ 6 := by
    rw [div_lt_iff₀ h_ap_pos]
    have hm := mul_lt_mul_of_pos_left h_a_gt (by positivity : 0 < 80 * H ^ 6)
    have h_simp : 80 * H ^ 6 * ((1 + φ ^ 2) * (d1 ^ 2 + d2 ^ 2) / (20 * H ^ 3 * s)) =
        4 * H ^ 3 * (1 + φ ^ 2) * (d1 ^ 2 + d2 ^ 2) / s := by
      field_simp [hH_pos.ne', hs.ne']; ring
    linarith only [h_c_le, hm, h_simp]
  linarith only [h_aniso_unnorm, h_ratio_lt]

/-- Exact rational algebraic verification of the `3-4-5` rotated hyperbolic swap matrices. -/
theorem rotated_hyperbolic_swap_exact_identities :
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 5, -4 / 5; 4 / 5, 3 / 5]
    let D2 : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1 / 2]
    let Tp : Matrix (Fin 2) (Fin 2) ℝ := !![52 / 50, 36 / 50; 36 / 50, 73 / 50]
    let Tm : Matrix (Fin 2) (Fin 2) ℝ := !![73 / 50, -36 / 50; -36 / 50, 52 / 50]
    Rᵀ * R = 1 ∧ R * D2 * Rᵀ = Tp ∧ Tp * Tm = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-! ## Section 3: `κ`-Free Diagonal Damping Floor & Matrix-Level Commutant Edge Survival -/

/-- Exact `κ`-free diagonal damping floor for any finite nonempty undirected graph and any
positive diagonal metric `P = diag(X, Y) ≻ 0` of unbounded condition number. -/
theorem diagonal_damping_kappa_free_floor
    {n : ℕ} (hn : 0 < n) (adj : Fin n → Fin n → Bool)
    (h_symm : ∀ i j, adj i j = adj j i)
    (c η : ℝ) (x y : Fin n → ℝ)
    (hy : ∀ i, 0 < y i)
    (h_schur : ∀ i : Fin n,
      let di : ℝ := ((Finset.univ.filter fun j => adj i j = true).card : ℝ)
      (x i - (c + di) * y i) ^ 2 / y i +
          ∑ j ∈ Finset.univ.filter (fun j => adj i j = true), y j < 4 * η ^ 2 * x i) :
    ∃ i : Fin n,
      let di : ℝ := ((Finset.univ.filter fun j => adj i j = true).card : ℝ)
      di < 4 * η ^ 4 + 4 * (c + di) * η ^ 2 := by
  have h_dbl :
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => adj i j = true), y j =
        ∑ i : Fin n, ((Finset.univ.filter fun j => adj i j = true).card : ℝ) * y i := by
    calc
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => adj i j = true), y j
          = ∑ i : Fin n, ∑ j : Fin n, if adj i j = true then y j else 0 := by
              congr 1; ext i; rw [Finset.sum_filter]
      _ = ∑ j : Fin n, ∑ i : Fin n, if adj i j = true then y j else 0 := Finset.sum_comm
      _ = ∑ j : Fin n, ∑ i : Fin n, if adj j i = true then y j else 0 := by
              congr 1; ext j; congr 1; ext i; rw [h_symm i j]
      _ = ∑ j : Fin n, ∑ _i ∈ Finset.univ.filter (fun i => adj j i = true), y j := by
              congr 1; ext j; rw [← Finset.sum_filter]
      _ = ∑ j : Fin n, ((Finset.univ.filter fun i => adj j i = true).card : ℝ) * y j := by
              congr 1; ext j; rw [Finset.sum_const, nsmul_eq_mul]
  have h_univ_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have h_sum_lt :
      ∑ i : Fin n, ((x i - (c + ((Finset.univ.filter fun j => adj i j = true).card : ℝ)) * y i) ^ 2 / y i +
          ((Finset.univ.filter fun j => adj i j = true).card : ℝ) * y i) <
        ∑ i : Fin n, 4 * η ^ 2 * x i := by
    have h1 := Finset.sum_lt_sum_of_nonempty h_univ_ne (fun i _ => h_schur i)
    simp only [Finset.sum_add_distrib] at h1 ⊢
    linarith [h1, h_dbl]
  by_contra h_all
  have h_sum_ge :
      ∑ i : Fin n, 4 * η ^ 2 * x i ≤
        ∑ i : Fin n, ((x i - (c + ((Finset.univ.filter fun j => adj i j = true).card : ℝ)) * y i) ^ 2 / y i +
          ((Finset.univ.filter fun j => adj i j = true).card : ℝ) * y i) := by
    refine Finset.sum_le_sum ?_
    intro i _
    set di : ℝ := ((Finset.univ.filter fun j => adj i j = true).card : ℝ)
    have hi_le : 4 * η ^ 4 + 4 * (c + di) * η ^ 2 ≤ di := by
      by_contra hlt
      exact h_all ⟨i, not_le.mp hlt⟩
    have hyi : 0 < y i := hy i
    have h_sq :
        4 * η ^ 2 * x i * y i ≤ (x i - (c + di) * y i) ^ 2 + di * y i ^ 2 := by
      have h_id :
          (x i - (c + di) * y i) ^ 2 + di * y i ^ 2 - 4 * η ^ 2 * x i * y i =
            (x i - (c + di + 2 * η ^ 2) * y i) ^ 2 +
              (di - (4 * η ^ 4 + 4 * (c + di) * η ^ 2)) * y i ^ 2 := by ring
      have h1 : 0 ≤ (x i - (c + di + 2 * η ^ 2) * y i) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (di - (4 * η ^ 4 + 4 * (c + di) * η ^ 2)) * y i ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    have h_div := div_le_div_of_nonneg_right h_sq hyi.le
    have h_lhs_eq : 4 * η ^ 2 * x i * y i / y i = 4 * η ^ 2 * x i := by field_simp [hyi.ne']
    have h_rhs_eq :
        ((x i - (c + di) * y i) ^ 2 + di * y i ^ 2) / y i =
          (x i - (c + di) * y i) ^ 2 / y i + di * y i := by field_simp [hyi.ne']
    linarith [h_div, h_lhs_eq, h_rhs_eq]
  linarith

/-- End-to-end `κ`-free diagonal damping floor from the strict `2n × 2n` block Lyapunov quadratic
form `zᵀ (2 η P - (S_Hᵀ P + P S_H)) z > 0` for ANY positive diagonal metric `P = diag(X, Y) ≻ 0`
of completely unbounded condition number `κ(P)`: evaluating at the optimal per-vertex test vector
`u = e_i`, `v_i = -((c + d_i) y_i - x_i) / (2 η y_i)`, `v_j = 1 / (2 η)` (`j ~ i`) derives every
vertexwise Schur inequality `h_schur` and yields `∃ i, deg i < 4 η^4 + 4 (c + deg i) η^2`. -/
theorem diagonal_damping_lyapunov_implies_kappa_free_floor
    {n : ℕ} (hn : 0 < n) (adj : Fin n → Fin n → Bool)
    (h_symm : ∀ i j, adj i j = adj j i)
    (h_irrefl : ∀ i, adj i i = false)
    (c η : ℝ) (hη : 0 < η) (x y : Fin n → ℝ)
    (hy : ∀ i, 0 < y i)
    (h_lyap : ∀ (u v : Fin n → ℝ), u ≠ 0 →
      0 < ∑ i : Fin n, (2 * η * x i * u i ^ 2 + 2 * η * y i * v i ^ 2 +
        2 * u i * ((c + ((Finset.univ.filter fun j => adj i j = true).card : ℝ)) * y i - x i) * v i -
        2 * u i * ∑ j ∈ Finset.univ.filter (fun j => adj i j = true), y j * v j)) :
    ∃ i : Fin n,
      let di : ℝ := ((Finset.univ.filter fun j => adj i j = true).card : ℝ)
      di < 4 * η ^ 4 + 4 * (c + di) * η ^ 2 := by
  refine diagonal_damping_kappa_free_floor hn adj h_symm c η x y hy ?_
  intro i
  set N_i : Finset (Fin n) := Finset.univ.filter (fun j => adj i j = true)
  set di : ℝ := (N_i.card : ℝ)
  have hi_not_mem : i ∉ N_i := by simp [N_i, h_irrefl i]
  let u : Fin n → ℝ := fun k => if k = i then 1 else 0
  let v : Fin n → ℝ := fun k =>
    if k = i then -((c + di) * y i - x i) / (2 * η * y i)
    else if adj i k = true then 1 / (2 * η)
    else 0
  have hu_ne : u ≠ 0 := by
    intro h0
    have := congr_fun h0 i
    simp [u] at this
  have hpos := h_lyap u v hu_ne
  have h_sum_u :
      ∑ k : Fin n, (2 * η * x k * u k ^ 2 +
        2 * u k * ((c + ((Finset.univ.filter fun j => adj k j = true).card : ℝ)) * y k - x k) * v k -
        2 * u k * ∑ j ∈ Finset.univ.filter (fun j => adj k j = true), y j * v j) =
      2 * η * x i - ((c + di) * y i - x i) ^ 2 / (η * y i) -
        (∑ j ∈ N_i, y j) / η := by
    have h_only_i :
        ∑ k : Fin n, (2 * η * x k * u k ^ 2 +
          2 * u k * ((c + ((Finset.univ.filter fun j => adj k j = true).card : ℝ)) * y k - x k) * v k -
          2 * u k * ∑ j ∈ Finset.univ.filter (fun j => adj k j = true), y j * v j) =
        2 * η * x i * u i ^ 2 +
          2 * u i * ((c + di) * y i - x i) * v i -
          2 * u i * ∑ j ∈ N_i, y j * v j := by
      refine Finset.sum_eq_single i ?_ (fun h => absurd (Finset.mem_univ i) h)
      intro k _ hki
      simp [u, hki]
    rw [h_only_i]
    have hui : u i = 1 := by simp [u]
    have hvi : v i = -((c + di) * y i - x i) / (2 * η * y i) := by simp [v]
    have h_nbr : ∑ j ∈ N_i, y j * v j = (∑ j ∈ N_i, y j) / (2 * η) := by
      have h_each : ∀ j ∈ N_i, y j * v j = y j / (2 * η) := by
        intro j hj
        have hji : j ≠ i := fun h => hi_not_mem (h ▸ hj)
        have hadj : adj i j = true := (Finset.mem_filter.mp hj).2
        simp [v, hji, hadj]
        ring
      rw [Finset.sum_congr rfl h_each, ← Finset.sum_div]
    rw [hui, hvi, h_nbr]
    have hyi : y i ≠ 0 := (hy i).ne'
    field_simp [hη.ne', hyi]
    ring
  have h_sum_v :
      ∑ k : Fin n, 2 * η * y k * v k ^ 2 =
        ((c + di) * y i - x i) ^ 2 / (2 * η * y i) + (∑ j ∈ N_i, y j) / (2 * η) := by
    have h_split :
        ∑ k : Fin n, 2 * η * y k * v k ^ 2 =
          2 * η * y i * v i ^ 2 + ∑ k ∈ N_i, 2 * η * y k * v k ^ 2 := by
      have h_sub : ∑ k : Fin n, 2 * η * y k * v k ^ 2 =
          ∑ k ∈ insert i N_i, 2 * η * y k * v k ^ 2 := by
        refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
        intro k _ hk
        simp only [Finset.mem_insert, N_i, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or] at hk
        simp [v, hk.1, hk.2]
      rw [h_sub, Finset.sum_insert hi_not_mem]
    rw [h_split]
    have hvi_sq : 2 * η * y i * v i ^ 2 = ((c + di) * y i - x i) ^ 2 / (2 * η * y i) := by
      have hvi : v i = -((c + di) * y i - x i) / (2 * η * y i) := by simp [v]
      rw [hvi]
      have hyi : y i ≠ 0 := (hy i).ne'
      field_simp [hη.ne', hyi]
    have h_nbr_sq : ∑ k ∈ N_i, 2 * η * y k * v k ^ 2 = (∑ j ∈ N_i, y j) / (2 * η) := by
      have h_each : ∀ k ∈ N_i, 2 * η * y k * v k ^ 2 = y k / (2 * η) := by
        intro k hk
        have hki : k ≠ i := fun h => hi_not_mem (h ▸ hk)
        have hadj : adj i k = true := (Finset.mem_filter.mp hk).2
        simp [v, hki, hadj]
        field_simp [hη.ne']
      rw [Finset.sum_congr rfl h_each, ← Finset.sum_div]
    rw [hvi_sq, h_nbr_sq]
  have h_rearr :
      ∑ k : Fin n, (2 * η * x k * u k ^ 2 + 2 * η * y k * v k ^ 2 +
        2 * u k * ((c + ((Finset.univ.filter fun j => adj k j = true).card : ℝ)) * y k - x k) * v k -
        2 * u k * ∑ j ∈ Finset.univ.filter (fun j => adj k j = true), y j * v j) =
      (∑ k : Fin n, (2 * η * x k * u k ^ 2 +
        2 * u k * ((c + ((Finset.univ.filter fun j => adj k j = true).card : ℝ)) * y k - x k) * v k -
        2 * u k * ∑ j ∈ Finset.univ.filter (fun j => adj k j = true), y j * v j)) +
      ∑ k : Fin n, 2 * η * y k * v k ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h_rearr, h_sum_u, h_sum_v] at hpos
  have h_mul := mul_pos (by linarith only [hη] : 0 < 2 * η) hpos
  have hyi : y i ≠ 0 := (hy i).ne'
  have h_eq :
      2 * η * (2 * η * x i - ((c + di) * y i - x i) ^ 2 / (η * y i) - (∑ j ∈ N_i, y j) / η +
        (((c + di) * y i - x i) ^ 2 / (2 * η * y i) + (∑ j ∈ N_i, y j) / (2 * η))) =
      4 * η ^ 2 * x i - ((x i - (c + di) * y i) ^ 2 / y i + ∑ j ∈ N_i, y j) := by
    field_simp [hη.ne', hyi]
    ring
  rw [h_eq] at h_mul
  linarith only [h_mul]

/-- Matrix-level end-to-end `κ`-free diagonal damping floor: starting directly from strict
positivity of the `2n × 2n` block Lyapunov matrix `2 η P - (S_Hᵀ P + P S_H)` for
`P = diag(x, y)` (`y > 0`) and `S_H = [[0, I], [-H, 0]]` with `H = c I + L_G`, expands the
block quadratic form into coordinates and derives `∃ i, deg i < 4 η^4 + 4 (c + deg i) η^2`. -/
theorem diagonal_damping_matrix_lyapunov_implies_kappa_free_floor
    {n : ℕ} (hn : 0 < n) (adj : Fin n → Fin n → Bool)
    (h_symm : ∀ i j, adj i j = adj j i)
    (h_irrefl : ∀ i, adj i i = false)
    (c η : ℝ) (hη : 0 < η) (x y : Fin n → ℝ)
    (hy : ∀ i, 0 < y i)
    (h_mat_lyap :
      let H : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
        if i = j then c + ((Finset.univ.filter fun k => adj i k = true).card : ℝ)
        else if adj i j = true then (-1 : ℝ) else 0
      let P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.of fun a b =>
        match a, b with
        | Sum.inl i, Sum.inl j => if i = j then x i else 0
        | Sum.inr i, Sum.inr j => if i = j then y i else 0
        | _, _ => 0
      let S_H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.of fun a b =>
        match a, b with
        | Sum.inl i, Sum.inr j => if i = j then 1 else 0
        | Sum.inr i, Sum.inl j => -H i j
        | _, _ => 0
      ∀ z : Fin n ⊕ Fin n → ℝ, z ≠ 0 →
        0 < z ⬝ᵥ (((2 * η) • P - (S_Hᵀ * P + P * S_H)) *ᵥ z)) :
    ∃ i : Fin n,
      let di : ℝ := ((Finset.univ.filter fun j => adj i j = true).card : ℝ)
      di < 4 * η ^ 4 + 4 * (c + di) * η ^ 2 := by
  dsimp only at h_mat_lyap
  set H : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    if i = j then c + ((Finset.univ.filter fun k => adj i k = true).card : ℝ)
    else if adj i j = true then (-1 : ℝ) else 0
  set P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.of fun a b =>
    match a, b with
    | Sum.inl i, Sum.inl j => if i = j then x i else 0
    | Sum.inr i, Sum.inr j => if i = j then y i else 0
    | _, _ => 0
  set S_H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.of fun a b =>
    match a, b with
    | Sum.inl i, Sum.inr j => if i = j then 1 else 0
    | Sum.inr i, Sum.inl j => -H i j
    | _, _ => 0
  refine diagonal_damping_lyapunov_implies_kappa_free_floor hn adj h_symm h_irrefl c η hη x y hy ?_
  intro u v hu_ne
  let z : Fin n ⊕ Fin n → ℝ := Sum.elim u v
  have hz_ne : z ≠ 0 := by
    intro h0
    apply hu_ne
    ext i
    have := congr_fun h0 (Sum.inl i)
    simpa [z] using this
  have hpos := h_mat_lyap z hz_ne
  have hP_symm : Pᵀ = P := by
    ext a b
    cases a with
    | inl i =>
      cases b with
      | inl j => by_cases h : i = j <;> simp [P, h, eq_comm]
      | inr j => simp [P]
    | inr i =>
      cases b with
      | inl j => simp [P]
      | inr j => by_cases h : i = j <;> simp [P, h, eq_comm]
  have hPz : ∀ a, (P *ᵥ z) a =
      match a with | Sum.inl i => x i * u i | Sum.inr i => y i * v i := by
    intro a
    cases a with
    | inl i =>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, P, Matrix.of_apply, z,
        Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    | inr i =>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, P, Matrix.of_apply, z,
        Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  have hSz : ∀ a, (S_H *ᵥ z) a =
      match a with | Sum.inl i => v i | Sum.inr i => -(H *ᵥ u) i := by
    intro a
    cases a with
    | inl i =>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, S_H, Matrix.of_apply, z,
        Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    | inr i =>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, S_H, Matrix.of_apply, z,
        Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero, neg_mul,
        Finset.sum_neg_distrib]
  have h_quad_split :
      z ⬝ᵥ (((2 * η) • P - (S_Hᵀ * P + P * S_H)) *ᵥ z) =
        2 * η * (z ⬝ᵥ (P *ᵥ z)) - 2 * (z ⬝ᵥ (P *ᵥ (S_H *ᵥ z))) := by
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h_sym_term : z ⬝ᵥ (S_Hᵀ *ᵥ (P *ᵥ z)) = z ⬝ᵥ (P *ᵥ (S_H *ᵥ z)) := by
      calc z ⬝ᵥ (S_Hᵀ *ᵥ (P *ᵥ z))
          = (z ᵥ* S_Hᵀ) ⬝ᵥ (P *ᵥ z) := Matrix.dotProduct_mulVec z S_Hᵀ (P *ᵥ z)
        _ = (S_H *ᵥ z) ⬝ᵥ (P *ᵥ z) := by rw [Matrix.vecMul_transpose]
        _ = (P *ᵥ z) ⬝ᵥ (S_H *ᵥ z) := dotProduct_comm _ _
        _ = (z ᵥ* Pᵀ) ⬝ᵥ (S_H *ᵥ z) := by rw [Matrix.vecMul_transpose]
        _ = z ⬝ᵥ (Pᵀ *ᵥ (S_H *ᵥ z)) := (Matrix.dotProduct_mulVec z Pᵀ (S_H *ᵥ z)).symm
        _ = z ⬝ᵥ (P *ᵥ (S_H *ᵥ z)) := by rw [hP_symm]
    linarith only [h_sym_term]
  have h_termP : z ⬝ᵥ (P *ᵥ z) = ∑ i : Fin n, (x i * u i ^ 2 + y i * v i ^ 2) := by
    simp only [dotProduct, Fintype.sum_sum_type, hPz, z, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
  have h_Hu : ∀ i : Fin n, (H *ᵥ u) i =
      (c + ((Finset.univ.filter fun k => adj i k = true).card : ℝ)) * u i -
        ∑ j ∈ Finset.univ.filter (fun j => adj i j = true), u j := by
    intro i
    simp only [Matrix.mulVec, dotProduct, H, Matrix.of_apply]
    have h_split :
        ∑ j : Fin n, (if i = j then c + ((Finset.univ.filter fun k => adj i k = true).card : ℝ)
          else if adj i j = true then (-1 : ℝ) else 0) * u j =
        (c + ((Finset.univ.filter fun k => adj i k = true).card : ℝ)) * u i +
          ∑ j ∈ Finset.univ.erase i, (if adj i j = true then (-1 : ℝ) else 0) * u j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [ite_true]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp [hji]
    rw [h_split]
    have h_nbr :
        ∑ j ∈ Finset.univ.erase i, (if adj i j = true then (-1 : ℝ) else 0) * u j =
          -∑ j ∈ Finset.univ.filter (fun j => adj i j = true), u j := by
      have h_sub : Finset.univ.filter (fun j => adj i j = true) ⊆ Finset.univ.erase i := by
        intro j hj
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩
        intro hEq
        have hadj := (Finset.mem_filter.mp hj).2
        rw [hEq, h_irrefl] at hadj
        exact Bool.false_ne_true hadj
      rw [← Finset.sum_subset h_sub]
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hadj := (Finset.mem_filter.mp hj).2
        simp [hadj]
      · intro j _ hj_not
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj_not
        simp [hj_not]
    rw [h_nbr]
    ring
  have h_PSz : z ⬝ᵥ (P *ᵥ (S_H *ᵥ z)) =
      ∑ i : Fin n, (x i * u i * v i -
        u i * ((c + ((Finset.univ.filter fun k => adj i k = true).card : ℝ)) * y i) * v i +
        u i * ∑ j ∈ Finset.univ.filter (fun j => adj i j = true), y j * v j) := by
    have h_step1 : z ⬝ᵥ (P *ᵥ (S_H *ᵥ z)) = (P *ᵥ z) ⬝ᵥ (S_H *ᵥ z) := by
      calc z ⬝ᵥ (P *ᵥ (S_H *ᵥ z))
          = z ⬝ᵥ (Pᵀ *ᵥ (S_H *ᵥ z)) := by rw [hP_symm]
        _ = (z ᵥ* Pᵀ) ⬝ᵥ (S_H *ᵥ z) := Matrix.dotProduct_mulVec z Pᵀ (S_H *ᵥ z)
        _ = (P *ᵥ z) ⬝ᵥ (S_H *ᵥ z) := by rw [Matrix.vecMul_transpose]
    rw [h_step1]
    simp only [dotProduct, Fintype.sum_sum_type, hPz, hSz]
    have h_inr_sum :
        ∑ i : Fin n, y i * v i * -(H *ᵥ u) i =
          ∑ i : Fin n, (-(u i * ((c + ((Finset.univ.filter fun k => adj i k = true).card : ℝ)) * y i) * v i)) +
            ∑ i : Fin n, u i * ∑ j ∈ Finset.univ.filter (fun j => adj i j = true), y j * v j := by
      have h_expand :
          ∑ i : Fin n, y i * v i * -(H *ᵥ u) i =
            ∑ i : Fin n, (-(u i * ((c + ((Finset.univ.filter fun k => adj i k = true).card : ℝ)) * y i) * v i)) +
              ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => adj i j = true), y i * v i * u j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [h_Hu i, mul_neg, mul_sub, Finset.mul_sum]
        ring
      rw [h_expand]
      congr 1
      calc
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => adj i j = true), y i * v i * u j
            = ∑ i : Fin n, ∑ j : Fin n, if adj i j = true then y i * v i * u j else 0 := by
                congr 1; ext i; rw [Finset.sum_filter]
        _ = ∑ j : Fin n, ∑ i : Fin n, if adj i j = true then y i * v i * u j else 0 := Finset.sum_comm
        _ = ∑ j : Fin n, ∑ i : Fin n, if adj j i = true then y i * v i * u j else 0 := by
                congr 1; ext j; congr 1; ext i; rw [h_symm i j]
        _ = ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i => adj j i = true), y i * v i * u j := by
                congr 1; ext j; rw [← Finset.sum_filter]
        _ = ∑ j : Fin n, u j * ∑ i ∈ Finset.univ.filter (fun i => adj j i = true), y i * v i := by
                congr 1; ext j; rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
    rw [h_inr_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  rw [h_quad_split, h_termP, h_PSz] at hpos
  have h_final_eq :
      2 * η * ∑ i : Fin n, (x i * u i ^ 2 + y i * v i ^ 2) -
        2 * ∑ i : Fin n, (x i * u i * v i -
          u i * ((c + ((Finset.univ.filter fun k => adj i k = true).card : ℝ)) * y i) * v i +
          u i * ∑ j ∈ Finset.univ.filter (fun j => adj i j = true), y j * v j) =
      ∑ i : Fin n, (2 * η * x i * u i ^ 2 + 2 * η * y i * v i ^ 2 +
        2 * u i * ((c + ((Finset.univ.filter fun j => adj i j = true).card : ℝ)) * y i - x i) * v i -
        2 * u i * ∑ j ∈ Finset.univ.filter (fun j => adj i j = true), y j * v j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  linarith only [hpos, h_final_eq]

/-- Matrix-level commutant-aware edge survival: if `H = S * S` with symmetric `S`, and `E` commutes
with `S` (`S * E = E * S`) with Euclidean operator norm `‖E‖₂ ≤ a * r`, then
`|(H * E) i j| ≤ a * r * √(H i i * H j j)`. Consequently, whenever `H i j = -1` and
`r * √(H i i * H j j) < 1`, the edge strictly survives in `H * (a • 1 + E)`. -/
theorem commutant_edge_survival_matrix
    {n : ℕ} (S E : Matrix (Fin n) (Fin n) ℝ)
    (hS_symm : Sᵀ = S) (h_comm : S * E = E * S)
    (a r : ℝ) (ha : 0 < a) (hr : 0 ≤ r)
    (h_normE : ∀ v : Fin n → ℝ, ∑ k : Fin n, (E *ᵥ v) k ^ 2 ≤ (a * r) ^ 2 * ∑ k : Fin n, v k ^ 2)
    (i j : Fin n) :
    let H := S * S
    |(H * E) i j| ≤ a * r * Real.sqrt (H i i * H j j) ∧
    (H i j = -1 → r * Real.sqrt (H i i * H j j) < 1 →
      (H * (a • (1 : Matrix (Fin n) (Fin n) ℝ) + E)) i j < 0) := by
  intro H
  -- Rewrite `(H * E) i j = (S * (E * S)) i j = ∑ k, S i k * (E *ᵥ col_j(S)) k`
  have h_HE : H * E = S * (E * S) := by
    dsimp [H]; rw [Matrix.mul_assoc, h_comm]
  set u : Fin n → ℝ := fun k => S k i
  set v : Fin n → ℝ := fun k => S k j
  have h_entry : (H * E) i j = ∑ k : Fin n, u k * (E *ᵥ v) k := by
    rw [h_HE, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hSik : S i k = S k i := by
      have := congr_fun (congr_fun hS_symm k) i
      simpa [Matrix.transpose_apply] using this
    rw [hSik]
    simp [u, v, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have h_Hii : H i i = ∑ k : Fin n, u k ^ 2 := by
    dsimp [H, u]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hSik : S i k = S k i := by
      have := congr_fun (congr_fun hS_symm k) i
      simpa [Matrix.transpose_apply] using this
    rw [hSik, sq]
  have h_Hjj : H j j = ∑ k : Fin n, v k ^ 2 := by
    dsimp [H, v]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hSjk : S j k = S k j := by
      have := congr_fun (congr_fun hS_symm k) j
      simpa [Matrix.transpose_apply] using this
    rw [hSjk, sq]
  have h_Hii_nn : 0 ≤ H i i := by rw [h_Hii]; exact Finset.sum_nonneg fun k _ => sq_nonneg _
  have h_Hjj_nn : 0 ≤ H j j := by rw [h_Hjj]; exact Finset.sum_nonneg fun k _ => sq_nonneg _
  -- Cauchy-Schwarz: `(∑ k, u k * (E v) k)^2 ≤ (∑ k, u k^2) * (∑ k, (E v) k^2)`
  have h_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) u (E *ᵥ v)
  have h_Ev_le := h_normE v
  have h_sq_bound : (H * E) i j ^ 2 ≤ (a * r * Real.sqrt (H i i * H j j)) ^ 2 := by
    rw [h_entry]
    have h_rhs_eq : (a * r * Real.sqrt (H i i * H j j)) ^ 2 = (a * r) ^ 2 * (H i i * H j j) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg h_Hii_nn h_Hjj_nn)]
    rw [h_rhs_eq, h_Hii, h_Hjj]
    have h_u_nn : 0 ≤ ∑ k : Fin n, u k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    have h1 := mul_le_mul_of_nonneg_left h_Ev_le h_u_nn
    linarith only [h_cs, h1]
  have h_abs_bound : |(H * E) i j| ≤ a * r * Real.sqrt (H i i * H j j) := by
    have h_nn : 0 ≤ a * r * Real.sqrt (H i i * H j j) := by positivity
    rw [← abs_of_nonneg h_nn]
    exact sq_le_sq.mp h_sq_bound
  refine ⟨h_abs_bound, ?_⟩
  intro hHij hstrict
  have h_expand :
      (H * (a • (1 : Matrix (Fin n) (Fin n) ℝ) + E)) i j = a * H i j + (H * E) i j := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
  rw [h_expand, hHij]
  have h1 : (H * E) i j ≤ |(H * E) i j| := le_abs_self _
  nlinarith only [h1, h_abs_bound, hstrict, ha]

/-- Exact `2 × 2` eigenpair counterexample refuting near-scalar edge survival
`κ₂(Z) < (Λ + 1) / (Λ - 1)`: for `H = [[3, -1], [-1, 3]]` and `Z = H⁻¹ = (1/8)[[3, 1], [1, 3]]`,
`H` has eigenvalues `{2, 4}` (`Λ = 2`, `(Λ + 1)/(Λ - 1) = 3`), `Z` has eigenvalues `{1/4, 1/2}`
(`κ₂(Z) = 2 < 3`), yet `H * Z = 1` kills edge `(0, 1)`, while our sharp commutant criterion hits
exact equality `r * (c + Δ) = (1/3) * 3 = 1`. -/
theorem commutant_counterexample_kappa_lt_3_kills_edge :
    let H : Matrix (Fin 2) (Fin 2) ℝ := !![3, -1; -1, 3]
    let Z : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 8, 1 / 8; 1 / 8, 3 / 8]
    let v1 : Fin 2 → ℝ := ![1, 1]
    let v2 : Fin 2 → ℝ := ![1, -1]
    H * Z = 1 ∧ (H * Z) 0 1 = 0 ∧
    H *ᵥ v1 = (2 : ℝ) • v1 ∧ H *ᵥ v2 = (4 : ℝ) • v2 ∧
    Z *ᵥ v1 = ((1 : ℝ) / 2) • v1 ∧ Z *ᵥ v2 = ((1 : ℝ) / 4) • v2 ∧
    ((1 : ℝ) / 2) / (1 / 4) < ((4 : ℝ) / 2 + 1) / ((4 : ℝ) / 2 - 1) ∧
    ((1 : ℝ) / 3) * (2 + 1) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ## Section 4: Algebraic Two-Sided 3D Corner Stokes Envelope (`1/139 .. 20/3`) -/

/-- Exact magic cancellation `4 a (b / c^2) ≤ 4` for `0 < a ≤ b ≤ c`. -/
theorem corner_3d_cross_term_magic_cancellation
    (a b c : ℝ) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    4 * a * (b / c ^ 2) ≤ 4 := by
  have hc : 0 < c := by linarith
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  rw [mul_div_assoc', div_le_iff₀ hc2]
  nlinarith

/-- Four-stage bubble-elimination global energy bound certifying the `1/139` lower factor across
every `0 < a ≤ b ≤ c ≤ 1/2` and every simplex residual split `(a₂, a₃, a₄)`, `(b₃, b₄)`. -/
theorem corner_3d_four_stage_global_lower_bound
    (a b c s1 s2 s3 s4 a2 a3 a4 b3 b4 : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hc_half : c ≤ 1 / 2)
    (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) (hs3 : 0 ≤ s3) (hs4 : 0 ≤ s4)
    (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) (ha_sum : a2 + a3 + a4 ≤ 1)
    (_hb3 : 0 ≤ b3) (hb4 : 0 ≤ b4) (hb_sum : b3 + b4 ≤ 1) :
    let K0 : ℝ := 50 / 9
    let K1 : ℝ := 475 / 2
    let C3 : ℝ := 4325 / 9
    let C4 : ℝ := 2077 / 9
    let E1 := (K0 + K1 * (a / b ^ 2)) * s1
    let E2 := (K0 + K1 * (b / c ^ 2)) * (2 * s2 + 4 * a * a2 * s1)
    let q3_rem := 3 * (s3 + a3 * s1 + b3 * (2 * s2 + 2 * a2 * s1))
    let E3 := C3 * q3_rem
    let q4_rem := 4 * (s4 + a4 * s1 + b4 * (2 * s2 + 2 * a2 * s1) + q3_rem)
    let E4 := C4 * q4_rem
    let M : ℝ := max 1 (max (a / b ^ 2) (b / c ^ 2))
    2 * (E1 + E2 + E3 + E4) ≤ 139 ^ 2 * M * (s1 + s2 + s3 + s4) := by
  intro K0 K1 C3 C4 E1 E2 q3_rem E3 q4_rem E4 M
  have h1_le_M : 1 ≤ M := le_max_left _ _
  have hab_le_M : a / b ^ 2 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hbc_le_M : b / c ^ 2 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have h_cancel : 4 * a * (b / c ^ 2) ≤ 4 := corner_3d_cross_term_magic_cancellation a b c ha hab hbc
  have ha_half : a ≤ 1 / 2 := by linarith
  have h_E2_s1 : (K0 + K1 * (b / c ^ 2)) * (4 * a * a2 * s1) ≤ (2 * K0 + 4 * K1) * a2 * s1 := by
    have h_inner : (K0 + K1 * (b / c ^ 2)) * (4 * a) ≤ 2 * K0 + 4 * K1 := by
      have hK0 : 0 ≤ K0 := by norm_num [K0]
      have hK1 : 0 ≤ K1 := by norm_num [K1]
      nlinarith [ha_half, h_cancel]
    have ha2s1 : 0 ≤ a2 * s1 := mul_nonneg ha2 hs1
    nlinarith [h_inner, ha2s1]
  have h_E2_le : E2 ≤ (2 * K0 + 2 * K1 * (b / c ^ 2)) * s2 + (2 * K0 + 4 * K1) * a2 * s1 := by
    dsimp [E2]
    nlinarith [h_E2_s1]
  have h_w1 :
      K0 + (2 * K0 + 4 * K1) * a2 + 3 * C3 * (a3 + 2 * b3 * a2) +
        4 * C4 * (a4 + 2 * b4 * a2 + 3 * (a3 + 2 * b3 * a2)) ≤ 9390 := by
    have h_b3_le : b3 ≤ 1 := by linarith
    have h_a2b3 : a2 * b3 ≤ a2 := by nlinarith
    have h_a2b4 : a2 * b4 ≤ a2 - a2 * b3 := by nlinarith
    norm_num [K0, K1, C3, C4] at *
    nlinarith [ha2, ha3, ha4, ha_sum, hb4, hb_sum, h_a2b3, h_a2b4]
  have h_w2 : 2 * K0 + 6 * C3 * b3 + 4 * C4 * (2 * b4 + 6 * b3) ≤ 8440 := by
    norm_num [K0, C3, C4] at *
    nlinarith [hb4, hb_sum]
  have h_w3 : 3 * C3 + 12 * C4 ≤ 4220 := by norm_num [C3, C4]
  have h_w4 : 4 * C4 ≤ 930 := by norm_num [C4]
  have h_tot_id :
      E1 + ((2 * K0 + 2 * K1 * (b / c ^ 2)) * s2 + (2 * K0 + 4 * K1) * a2 * s1) + E3 + E4 =
        (K0 + (2 * K0 + 4 * K1) * a2 + 3 * C3 * (a3 + 2 * b3 * a2) +
          4 * C4 * (a4 + 2 * b4 * a2 + 3 * (a3 + 2 * b3 * a2)) + K1 * (a / b ^ 2)) * s1 +
        (2 * K0 + 6 * C3 * b3 + 4 * C4 * (2 * b4 + 6 * b3) + 2 * K1 * (b / c ^ 2)) * s2 +
        (3 * C3 + 12 * C4) * s3 + (4 * C4) * s4 := by
    dsimp [E1, E3, E4, q3_rem, q4_rem]
    ring
  have h_tot_step :
      E1 + E2 + E3 + E4 ≤
        (9390 + K1 * (a / b ^ 2)) * s1 +
        (8440 + 2 * K1 * (b / c ^ 2)) * s2 +
        4220 * s3 + 930 * s4 := by
    have h_m1 := mul_le_mul_of_nonneg_right (add_le_add h_w1 (le_refl (K1 * (a / b ^ 2)))) hs1
    have h_m2 := mul_le_mul_of_nonneg_right (add_le_add h_w2 (le_refl (2 * K1 * (b / c ^ 2)))) hs2
    have h_m3 := mul_le_mul_of_nonneg_right h_w3 hs3
    have h_m4 := mul_le_mul_of_nonneg_right h_w4 hs4
    calc
      E1 + E2 + E3 + E4
          ≤ E1 + ((2 * K0 + 2 * K1 * (b / c ^ 2)) * s2 + (2 * K0 + 4 * K1) * a2 * s1) + E3 + E4 := by
              linarith only [h_E2_le]
      _ = (K0 + (2 * K0 + 4 * K1) * a2 + 3 * C3 * (a3 + 2 * b3 * a2) +
            4 * C4 * (a4 + 2 * b4 * a2 + 3 * (a3 + 2 * b3 * a2)) + K1 * (a / b ^ 2)) * s1 +
          (2 * K0 + 6 * C3 * b3 + 4 * C4 * (2 * b4 + 6 * b3) + 2 * K1 * (b / c ^ 2)) * s2 +
          (3 * C3 + 12 * C4) * s3 + (4 * C4) * s4 := h_tot_id
      _ ≤ (9390 + K1 * (a / b ^ 2)) * s1 +
          (8440 + 2 * K1 * (b / c ^ 2)) * s2 +
          4220 * s3 + 930 * s4 :=
            add_le_add (add_le_add (add_le_add h_m1 h_m2) h_m3) h_m4
  have h_c1 : 2 * (9390 + K1 * (a / b ^ 2)) ≤ 139 ^ 2 * M := by
    norm_num [K1]; linarith only [h1_le_M, hab_le_M]
  have h_c2 : 2 * (8440 + 2 * K1 * (b / c ^ 2)) ≤ 139 ^ 2 * M := by
    norm_num [K1]; linarith only [h1_le_M, hbc_le_M]
  have h_c3 : 2 * (4220 : ℝ) ≤ 139 ^ 2 * M := by linarith only [h1_le_M]
  have h_c4 : 2 * (930 : ℝ) ≤ 139 ^ 2 * M := by linarith only [h1_le_M]
  have h_f1 := mul_le_mul_of_nonneg_right h_c1 hs1
  have h_f2 := mul_le_mul_of_nonneg_right h_c2 hs2
  have h_f3 := mul_le_mul_of_nonneg_right h_c3 hs3
  have h_f4 := mul_le_mul_of_nonneg_right h_c4 hs4
  linarith only [h_tot_step, h_f1, h_f2, h_f3, h_f4]

/-- Exact rational strip upper-bound inequality: for `0 < r ≤ s ≤ 1/2`, the strip obstruction
ratio satisfies `(25 / (3 (1 - r s))) * (s^2 / (r (1 - r)) + r^2 / (s (1 - s))) ≤ (400 / 9) * (s^2 / r)`. -/
theorem corner_3d_strip_upper_bound_400_9
    (r s : ℝ) (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 1 / 2) :
    (25 / (3 * (1 - r * s))) * (s ^ 2 / (r * (1 - r)) + r ^ 2 / (s * (1 - s))) ≤
      (400 / 9) * (s ^ 2 / r) := by
  have hs_pos : 0 < s := by linarith
  have h1mr : (1 : ℝ) / 2 ≤ 1 - r := by linarith
  have h1ms : (1 : ℝ) / 2 ≤ 1 - s := by linarith
  have h1mrs : (3 : ℝ) / 4 ≤ 1 - r * s := by nlinarith
  have h_t1 : s ^ 2 / (r * (1 - r)) ≤ 2 * (s ^ 2 / r) := by
    rw [div_le_iff₀ (by positivity : 0 < r * (1 - r))]
    have heq : 2 * (s ^ 2 / r) * (r * (1 - r)) = 2 * s ^ 2 * (1 - r) := by field_simp [hr.ne']
    rw [heq]; nlinarith [sq_nonneg s]
  have h_t2 : r ^ 2 / (s * (1 - s)) ≤ 2 * (s ^ 2 / r) := by
    rw [div_le_iff₀ (by positivity : 0 < s * (1 - s))]
    have h_r3 : r ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hr.le hrs 3
    have h_le : r ^ 2 ≤ 2 * (s ^ 2 / r) * (s * (1 - s)) := by
      have heq : 2 * (s ^ 2 / r) * (s * (1 - s)) = 2 * (1 - s) * s ^ 3 / r := by
        field_simp [hr.ne']
      rw [heq, le_div_iff₀ hr]
      have : r ^ 2 * r = r ^ 3 := by ring
      nlinarith [h_r3, h1ms, pow_nonneg hs_pos.le 3]
    exact h_le
  have h_fac : 25 / (3 * (1 - r * s)) ≤ 100 / 9 := by
    rw [div_le_iff₀ (by positivity : 0 < 3 * (1 - r * s))]
    linarith
  have h_sum_nn : 0 ≤ s ^ 2 / (r * (1 - r)) + r ^ 2 / (s * (1 - s)) := by positivity
  have h_sum_le : s ^ 2 / (r * (1 - r)) + r ^ 2 / (s * (1 - s)) ≤ 4 * (s ^ 2 / r) := by
    linarith [h_t1, h_t2]
  calc
    (25 / (3 * (1 - r * s))) * (s ^ 2 / (r * (1 - r)) + r ^ 2 / (s * (1 - s)))
        ≤ (100 / 9) * (s ^ 2 / (r * (1 - r)) + r ^ 2 / (s * (1 - s))) :=
            mul_le_mul_of_nonneg_right h_fac h_sum_nn
    _ ≤ (100 / 9) * (4 * (s ^ 2 / r)) :=
            mul_le_mul_of_nonneg_left h_sum_le (by norm_num)
    _ = (400 / 9) * (s ^ 2 / r) := by ring

/-- Unified algebraic two-sided 3D corner envelope & uniform power-law cone classification:
for ANY nonnegative inf-sup function `β₃ : ℝ → ℝ → ℝ → ℝ` obeying on `0 < a ≤ b ≤ c ≤ 1/2`
both the 4-stage lower bound `1 / (139 √(max 1 (max (a/b^2) (b/c^2)))) ≤ β₃ a b c` and the
strip upper bounds `β₃ a b c ≤ 1` and `(β₃ a b c)^2 ≤ strip(a, b), strip(b, c)`:
(1) `(1/139) min(1, b/√a, c/√b) ≤ β₃(a, b, c) ≤ (20/3) min(1, b/√a, c/√b)`, and
(2) for ordered exponents `0 < p₁ ≤ p₂ ≤ p₃` and `t₀ ∈ (0, 1)` with `t₀^p₁ ≤ 1/2`, `β₃` is
uniformly bounded below along `(t^p₃, t^p₂, t^p₁)` (`t ∈ (0, t₀]`) if and only if
`2 p₁ ≤ p₂ ∧ 2 p₂ ≤ p₃`. -/
theorem corner_3d_two_sided_envelope_and_uniform_cone
    (β3 : ℝ → ℝ → ℝ → ℝ)
    (h_nn : ∀ a b c, 0 < a → a ≤ b → b ≤ c → c ≤ 1 / 2 → 0 ≤ β3 a b c)
    (h_lower : ∀ a b c, 0 < a → a ≤ b → b ≤ c → c ≤ 1 / 2 →
      1 / (139 * Real.sqrt (max 1 (max (a / b ^ 2) (b / c ^ 2)))) ≤ β3 a b c)
    (h_le_one : ∀ a b c, 0 < a → a ≤ b → b ≤ c → c ≤ 1 / 2 → β3 a b c ≤ 1)
    (h_strip_ab : ∀ a b c, 0 < a → a ≤ b → b ≤ c → c ≤ 1 / 2 →
      β3 a b c ^ 2 ≤ (25 / (3 * (1 - a * b))) * (b ^ 2 / (a * (1 - a)) + a ^ 2 / (b * (1 - b))))
    (h_strip_bc : ∀ a b c, 0 < a → a ≤ b → b ≤ c → c ≤ 1 / 2 →
      β3 a b c ^ 2 ≤ (25 / (3 * (1 - b * c))) * (c ^ 2 / (b * (1 - b)) + b ^ 2 / (c * (1 - c)))) :
    (∀ a b c, 0 < a → a ≤ b → b ≤ c → c ≤ 1 / 2 →
      (1 / 139) * min 1 (min (b / Real.sqrt a) (c / Real.sqrt b)) ≤ β3 a b c ∧
      β3 a b c ≤ (20 / 3) * min 1 (min (b / Real.sqrt a) (c / Real.sqrt b))) ∧
    (∀ p1 p2 p3 t0 : ℝ, 0 < p1 → p1 ≤ p2 → p2 ≤ p3 → 0 < t0 → t0 < 1 → t0 ^ p1 ≤ 1 / 2 →
      ((∃ c0 > 0, ∀ t, 0 < t → t ≤ t0 → c0 ≤ β3 (t ^ p3) (t ^ p2) (t ^ p1)) ↔
        (2 * p1 ≤ p2 ∧ 2 * p2 ≤ p3))) := by
  -- Part 1: Pointwise two-sided envelope on `0 < a ≤ b ≤ c ≤ 1/2`
  have h_env : ∀ a b c, 0 < a → a ≤ b → b ≤ c → c ≤ 1 / 2 →
      (1 / 139) * min 1 (min (b / Real.sqrt a) (c / Real.sqrt b)) ≤ β3 a b c ∧
      β3 a b c ≤ (20 / 3) * min 1 (min (b / Real.sqrt a) (c / Real.sqrt b)) := by
    intro a b c ha hab hbc hc
    have hb : 0 < b := by linarith
    have hc_pos : 0 < c := by linarith
    have h_low := h_lower a b c ha hab hbc hc
    have h_up1 := h_le_one a b c ha hab hbc hc
    have h_up_ab := le_trans (h_strip_ab a b c ha hab hbc hc)
      (corner_3d_strip_upper_bound_400_9 a b ha hab (by linarith))
    have h_up_bc := le_trans (h_strip_bc a b c ha hab hbc hc)
      (corner_3d_strip_upper_bound_400_9 b c hb hbc hc)
    have h_bnn := h_nn a b c ha hab hbc hc
    constructor
    · -- Show `min(1, b/√a, c/√b) ≤ 1 / √(max(1, a/b^2, b/c^2))`
      set M : ℝ := max 1 (max (a / b ^ 2) (b / c ^ 2))
      have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have h_inv_le :
          min 1 (min (b / Real.sqrt a) (c / Real.sqrt b)) ≤ 1 / Real.sqrt M := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr hM_pos)]
        have h_sq_M : (min 1 (min (b / Real.sqrt a) (c / Real.sqrt b))) ^ 2 * M ≤ 1 := by
          set u := min 1 (min (b / Real.sqrt a) (c / Real.sqrt b))
          have hu_nn : 0 ≤ u := le_min (by norm_num) (le_min (by positivity) (by positivity))
          have hu1 : u ≤ 1 := min_le_left _ _
          have hu2 : u ≤ b / Real.sqrt a := le_trans (min_le_right _ _) (min_le_left _ _)
          have hu3 : u ≤ c / Real.sqrt b := le_trans (min_le_right _ _) (min_le_right _ _)
          have h1 : u ^ 2 * 1 ≤ 1 := by nlinarith [pow_le_pow_left₀ hu_nn hu1 2]
          have h2 : u ^ 2 * (a / b ^ 2) ≤ 1 := by
            have hp := pow_le_pow_left₀ hu_nn hu2 2
            rw [div_pow, Real.sq_sqrt ha.le] at hp
            have hmul := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ a / b ^ 2)
            have heq : b ^ 2 / a * (a / b ^ 2) = 1 := by field_simp [ha.ne', hb.ne']
            linarith only [hmul, heq]
          have h3 : u ^ 2 * (b / c ^ 2) ≤ 1 := by
            have hp := pow_le_pow_left₀ hu_nn hu3 2
            rw [div_pow, Real.sq_sqrt hb.le] at hp
            have hmul := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ b / c ^ 2)
            have heq : c ^ 2 / b * (b / c ^ 2) = 1 := by field_simp [hb.ne', hc_pos.ne']
            linarith only [hmul, heq]
          have hM_case : M = 1 ∨ M = a / b ^ 2 ∨ M = b / c ^ 2 := by
            rcases max_choice 1 (max (a / b ^ 2) (b / c ^ 2)) with h | h
            · exact Or.inl h
            · rcases max_choice (a / b ^ 2) (b / c ^ 2) with h' | h'
              · exact Or.inr (Or.inl (h.trans h'))
              · exact Or.inr (Or.inr (h.trans h'))
          rcases hM_case with hm1 | hm2 | hm3
          · rw [hm1]; exact h1
          · rw [hm2]; exact h2
          · rw [hm3]; exact h3
        have h_prod_nn : 0 ≤ min 1 (min (b / Real.sqrt a) (c / Real.sqrt b)) * Real.sqrt M := by
          have : 0 ≤ min 1 (min (b / Real.sqrt a) (c / Real.sqrt b)) :=
            le_min (by norm_num) (le_min (by positivity) (by positivity))
          positivity
        have h_sq' : (min 1 (min (b / Real.sqrt a) (c / Real.sqrt b)) * Real.sqrt M) ^ 2 ≤ 1 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hM_pos.le]; linarith
        nlinarith [h_prod_nn, h_sq']
      have h_mul := mul_le_mul_of_nonneg_left h_inv_le (by norm_num : (0 : ℝ) ≤ 1 / 139)
      have h_eq : (1 : ℝ) / 139 * (1 / Real.sqrt M) = 1 / (139 * Real.sqrt M) := by ring
      linarith only [h_mul, h_eq, h_low]
    · -- Show `β₃ ≤ (20/3) min(1, b/√a, c/√b)`
      have h_u1 : β3 a b c ≤ (20 / 3) * 1 := by linarith
      have h_u2 : β3 a b c ≤ (20 / 3) * (b / Real.sqrt a) := by
        have hrhs_nn : 0 ≤ (20 / 3) * (b / Real.sqrt a) := by positivity
        have hsq : β3 a b c ^ 2 ≤ ((20 / 3) * (b / Real.sqrt a)) ^ 2 := by
          rw [mul_pow, div_pow, div_pow, Real.sq_sqrt ha.le]; linarith [h_up_ab]
        nlinarith [h_bnn, hrhs_nn, hsq]
      have h_u3 : β3 a b c ≤ (20 / 3) * (c / Real.sqrt b) := by
        have hrhs_nn : 0 ≤ (20 / 3) * (c / Real.sqrt b) := by positivity
        have hsq : β3 a b c ^ 2 ≤ ((20 / 3) * (c / Real.sqrt b)) ^ 2 := by
          rw [mul_pow, div_pow, div_pow, Real.sq_sqrt hb.le]; linarith [h_up_bc]
        nlinarith [h_bnn, hrhs_nn, hsq]
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 20 / 3),
        mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 20 / 3)]
      exact le_min h_u1 (le_min h_u2 h_u3)
  refine ⟨h_env, ?_⟩
  -- Part 2: Exact uniform power-law cone iff `2 p₁ ≤ p₂ ∧ 2 p₂ ≤ p₃`
  intro p1 p2 p3 t0 hp1 h12 h23 ht0_pos ht0_lt ht0_half
  constructor
  · rintro ⟨c0, hc0_pos, h_unif⟩
    -- If either `p2 < 2 p1` or `p3 < 2 p2`, choose `t ∈ (0, t0]` small enough to contradict `c0 ≤ (20/3) t^γ`
    have h_rpow_ratio : ∀ t : ℝ, 0 < t → ∀ x y : ℝ,
        t ^ x / Real.sqrt (t ^ y) = t ^ (x - y / 2) := by
      intro t ht x y
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le, ← Real.rpow_sub ht]
      congr 1; ring
    have h_pow_ord : ∀ t : ℝ, 0 < t → t ≤ t0 →
        0 < t ^ p3 ∧ t ^ p3 ≤ t ^ p2 ∧ t ^ p2 ≤ t ^ p1 ∧ t ^ p1 ≤ 1 / 2 := by
      intro t ht htt0
      have ht_le1 : t ≤ 1 := by linarith
      refine ⟨Real.rpow_pos_of_pos ht _, Real.rpow_le_rpow_of_exponent_ge ht ht_le1 h23,
        Real.rpow_le_rpow_of_exponent_ge ht ht_le1 h12,
        le_trans (Real.rpow_le_rpow ht.le htt0 hp1.le) ht0_half⟩
    -- Helper: if `γ > 0`, no `c0 > 0` can satisfy `c0 ≤ (20/3) t^γ` for all `t ∈ (0, t0]`
    have h_no_pos_exp : ∀ γ : ℝ, 0 < γ →
        (∀ t, 0 < t → t ≤ t0 → c0 ≤ (20 / 3) * t ^ γ) → False := by
      intro γ hγ hbound
      -- Pick `t = min t0 ((3 c0 / 40) ^ (1 / γ))`
      set t1 : ℝ := min t0 ((3 * c0 / 40) ^ (1 / γ))
      have ht1_pos : 0 < t1 := lt_min ht0_pos (Real.rpow_pos_of_pos (by positivity) _)
      have ht1_le_t0 : t1 ≤ t0 := min_le_left _ _
      have ht1_le_r : t1 ≤ (3 * c0 / 40) ^ (1 / γ) := min_le_right _ _
      have h_pow_le : t1 ^ γ ≤ 3 * c0 / 40 := by
        calc
          t1 ^ γ ≤ ((3 * c0 / 40) ^ (1 / γ)) ^ γ := Real.rpow_le_rpow ht1_pos.le ht1_le_r hγ.le
          _ = (3 * c0 / 40) ^ ((1 / γ) * γ) := by rw [← Real.rpow_mul (by positivity)]
          _ = 3 * c0 / 40 := by rw [one_div_mul_cancel hγ.ne', Real.rpow_one]
      have h_contra := hbound t1 ht1_pos ht1_le_t0
      linarith
    constructor
    · by_contra hlt
      have hγ : 0 < p1 - p2 / 2 := by linarith
      refine h_no_pos_exp (p1 - p2 / 2) hγ fun t ht htt0 => ?_
      have ⟨ha, hab, hbc, hc⟩ := h_pow_ord t ht htt0
      have h_up := (h_env _ _ _ ha hab hbc hc).2
      have h_m : min 1 (min (t ^ p2 / Real.sqrt (t ^ p3)) (t ^ p1 / Real.sqrt (t ^ p2))) ≤
          t ^ p1 / Real.sqrt (t ^ p2) := le_trans (min_le_right _ _) (min_le_right _ _)
      rw [h_rpow_ratio t ht p1 p2] at h_m h_up
      have h_c := h_unif t ht htt0
      linarith
    · by_contra hlt
      have hγ : 0 < p2 - p3 / 2 := by linarith
      refine h_no_pos_exp (p2 - p3 / 2) hγ fun t ht htt0 => ?_
      have ⟨ha, hab, hbc, hc⟩ := h_pow_ord t ht htt0
      have h_up := (h_env _ _ _ ha hab hbc hc).2
      have h_m : min 1 (min (t ^ p2 / Real.sqrt (t ^ p3)) (t ^ p1 / Real.sqrt (t ^ p2))) ≤
          t ^ p2 / Real.sqrt (t ^ p3) := le_trans (min_le_right _ _) (min_le_left _ _)
      rw [h_rpow_ratio t ht p2 p3] at h_m h_up
      have h_c := h_unif t ht htt0
      linarith
  · rintro ⟨h12_cone, h23_cone⟩
    refine ⟨1 / 139, by norm_num, fun t ht htt0 => ?_⟩
    have ht_le1 : t ≤ 1 := by linarith
    have ha : 0 < t ^ p3 := Real.rpow_pos_of_pos ht _
    have hab : t ^ p3 ≤ t ^ p2 := Real.rpow_le_rpow_of_exponent_ge ht ht_le1 h23
    have hbc : t ^ p2 ≤ t ^ p1 := Real.rpow_le_rpow_of_exponent_ge ht ht_le1 h12
    have hc : t ^ p1 ≤ 1 / 2 := le_trans (Real.rpow_le_rpow ht.le htt0 hp1.le) ht0_half
    have h_low := (h_env _ _ _ ha hab hbc hc).1
    have h_r1 : 1 ≤ t ^ p2 / Real.sqrt (t ^ p3) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le, ← Real.rpow_sub ht]
      have hexp : p2 - p3 * (1 / 2) ≤ 0 := by linarith
      have := Real.rpow_le_rpow_of_exponent_ge ht ht_le1 hexp
      rwa [Real.rpow_zero] at this
    have h_r2 : 1 ≤ t ^ p1 / Real.sqrt (t ^ p2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le, ← Real.rpow_sub ht]
      have hexp : p1 - p2 * (1 / 2) ≤ 0 := by linarith
      have := Real.rpow_le_rpow_of_exponent_ge ht ht_le1 hexp
      rwa [Real.rpow_zero] at this
    have h_min_eq : min 1 (min (t ^ p2 / Real.sqrt (t ^ p3)) (t ^ p1 / Real.sqrt (t ^ p2))) = 1 :=
      min_eq_left (le_min h_r1 h_r2)
    rw [h_min_eq, mul_one] at h_low
    exact h_low

/-! ## Section 5: 2T Sonic Root, `A = 0` Obstruction, `4:1` Resonance, & FTC Subshock Entropy -/

/-- Exact downstream sonic denominator `D_+(s) = (s + 3)(19 - 15 s) / (80 s^2)`. -/
theorem two_temp_exact_downstream_sonic_threshold (s : ℝ) (hs : 1 < s) :
    let J := (5 * s + 3) / (5 * s)
    let up := (s + 3) / (4 * s)
    let Tp := 3 * (s + 3) * (5 * s - 1) / (160 * s ^ 2)
    let Dp := (8 * up ^ 2 - 5 * J * up + 2 * Tp) / 3
    Dp = (s + 3) * (19 - 15 * s) / (80 * s ^ 2) ∧
    (0 < Dp ↔ s < 19 / 15) := by
  intro J up Tp Dp
  have hs_ne : s ≠ 0 := by linarith
  have h_id : Dp = (s + 3) * (19 - 15 * s) / (80 * s ^ 2) := by
    dsimp [Dp, J, up, Tp]
    field_simp [hs_ne]
    ring
  refine ⟨h_id, ?_⟩
  rw [h_id]
  have h_den : 0 < 80 * s ^ 2 := by positivity
  have h_fac : 0 < s + 3 := by linarith
  rw [div_pos_iff_of_pos_right h_den, mul_pos_iff_of_pos_left h_fac]
  constructor <;> intro h <;> linarith

/-- Exact verification that `s = 19/15` is sonic and `s = 379997/300000` is strictly subcritical. -/
theorem two_temp_sonic_critical_and_subcritical_points :
    ((19 : ℝ) / 15 + 3) * (19 - 15 * (19 / 15)) / (80 * (19 / 15) ^ 2) = 0 ∧
    0 < ((379997 : ℝ) / 300000 + 3) * (19 - 15 * (379997 / 300000)) /
      (80 * (379997 / 300000) ^ 2) := by
  constructor <;> norm_num

/-- Exact `A = 0` non-connection factorization: `T_+ u_+^(2/3) > T_-` for every `s > 1`. -/
theorem two_temp_zero_equilibration_nonconnection (s : ℝ) (hs : 1 < s) :
    let h := s - 1
    (s + 3) ^ 5 * (5 * s - 1) ^ 3 - 65536 * s ^ 5 =
      h ^ 3 * (5 * s + 3) * (25 * h ^ 4 + 520 * h ^ 3 + 4416 * h ^ 2 + 6400 * h + 2560) ∧
    0 < (s + 3) ^ 5 * (5 * s - 1) ^ 3 - 65536 * s ^ 5 := by
  intro h
  have hh : 0 < h := by dsimp [h]; linarith
  have h_eq : (s + 3) ^ 5 * (5 * s - 1) ^ 3 - 65536 * s ^ 5 =
      h ^ 3 * (5 * s + 3) * (25 * h ^ 4 + 520 * h ^ 3 + 4416 * h ^ 2 + 6400 * h + 2560) := by
    dsimp [h]; ring
  exact ⟨h_eq, by rw [h_eq]; positivity⟩

/-- Exact `4:1` downstream eigenvalue resonance discriminant
`C(s, A) = 4 u_+^2 (j + e)^2 + 25 u_+ θ j D_+` sign change across `B_*` at `s = 11/10`:
`C(11/10, 99/100) = 285561 / 585640000 > 0` and `C(11/10, 101/100) = -544653 / 1171280000 < 0`. -/
theorem two_temp_downstream_4to1_resonance_sign_change :
    let C : ℝ → ℝ → ℝ := fun s A =>
      let J := (5 * s + 3) / (5 * s)
      let up := (s + 3) / (4 * s)
      let Tp := 3 * (s + 3) * (5 * s - 1) / (160 * s ^ 2)
      let Dp := (s + 3) * (19 - 15 * s) / (80 * s ^ 2)
      let j := 2 * up - 2
      let e := 2 * A * Tp * (J - 2 * up) / (3 * up ^ 2)
      let θ := 4 * A * Tp / (3 * up ^ 2)
      4 * up ^ 2 * (j + e) ^ 2 + 25 * up * θ * j * Dp
    C (11 / 10) (99 / 100) = 285561 / 585640000 ∧
    0 < C (11 / 10) (99 / 100) ∧
    C (11 / 10) (101 / 100) = -544653 / 1171280000 ∧
    C (11 / 10) (101 / 100) < 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Exact electron-isothermal subshock dual derivative identities:
`d/du (q(u) + T_j ln u) = 3 D(u, T_j) / (2 u)` and
`d/du (I(u, T_j) u^(2/3)) = -D(u, T_j) / u^(1/3)`. -/
theorem isothermal_subshock_dual_derivative_identities
    (J Tj u : ℝ) (hu : 0 < u) :
    HasDerivAt (fun x => 2 * x ^ 2 - (5 : ℝ) / 2 * J * x + Tj * Real.log x)
      (3 * ((8 * u ^ 2 - 5 * J * u + 2 * Tj) / 3) / (2 * u)) u ∧
    HasDerivAt (fun x => (x * (J - x) - Tj) * x ^ ((2 : ℝ) / 3))
      (-((8 * u ^ 2 - 5 * J * u + 2 * Tj) / 3) / u ^ ((1 : ℝ) / 3)) u := by
  have hu_ne : u ≠ 0 := hu.ne'
  constructor
  · have h1 : HasDerivAt (fun x => 2 * x ^ 2) (2 * (2 * u ^ 1)) u :=
      (hasDerivAt_pow 2 u).const_mul 2
    have h2 : HasDerivAt (fun x => (5 : ℝ) / 2 * J * x) ((5 : ℝ) / 2 * J * 1) u :=
      (hasDerivAt_id u).const_mul ((5 : ℝ) / 2 * J)
    have h3 : HasDerivAt (fun x => Tj * Real.log x) (Tj * u⁻¹) u :=
      (Real.hasDerivAt_log hu_ne).const_mul Tj
    have hsum := (h1.sub h2).add h3
    have h_val : 2 * (2 * u ^ 1) - (5 : ℝ) / 2 * J * 1 + Tj * u⁻¹ =
        3 * ((8 * u ^ 2 - 5 * J * u + 2 * Tj) / 3) / (2 * u) := by
      field_simp [hu_ne]; ring
    rwa [h_val] at hsum
  · have h_poly : HasDerivAt (fun x => x * (J - x) - Tj) (J - 2 * u) u := by
      have ha : HasDerivAt (fun x => x * (J - x)) (1 * (J - u) + u * (0 - 1)) u :=
        (hasDerivAt_id u).mul ((hasDerivAt_const u J).sub (hasDerivAt_id u))
      have hb := ha.sub (hasDerivAt_const u Tj)
      have h_val : 1 * (J - u) + u * (0 - 1) - 0 = J - 2 * u := by ring
      rwa [h_val] at hb
    have h_pow : HasDerivAt (fun x => x ^ ((2 : ℝ) / 3))
        (((2 : ℝ) / 3) * u ^ (((2 : ℝ) / 3) - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu_ne)
    have h_prod := h_poly.mul h_pow
    have h_rpow_pos : 0 < u ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hu _
    have h_pow_add : u ^ ((2 : ℝ) / 3) * u ^ ((1 : ℝ) / 3) = u := by
      rw [← Real.rpow_add hu]; norm_num
    have h_pow_neg : u ^ (((2 : ℝ) / 3) - 1) * u ^ ((1 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add hu]; norm_num
    have h_eq1 : u ^ (((2 : ℝ) / 3) - 1) = (u ^ ((1 : ℝ) / 3))⁻¹ :=
      eq_inv_of_mul_eq_one_left h_pow_neg
    have h_eq2 : u ^ ((2 : ℝ) / 3) = u / u ^ ((1 : ℝ) / 3) := by
      rw [eq_div_iff h_rpow_pos.ne']; exact h_pow_add
    have h_val :
        (J - 2 * u) * u ^ ((2 : ℝ) / 3) +
          (u * (J - u) - Tj) * (((2 : ℝ) / 3) * u ^ (((2 : ℝ) / 3) - 1)) =
        -((8 * u ^ 2 - 5 * J * u + 2 * Tj) / 3) / u ^ ((1 : ℝ) / 3) := by
      rw [h_eq1, h_eq2]
      field_simp [h_rpow_pos.ne']
      ring
    rwa [h_val] at h_prod

/-- Direct FTC / interval-integral proof of strict ion-entropy increase across a compressive
electron-isothermal subshock whose sonic denominator crosses from negative to positive: if
`0 < u_R < u_s < u_L`, `D(u, T_j) < 0` on `(u_R, u_s)`, `D(u, T_j) > 0` on `(u_s, u_L)`, and the
corrected jump condition `q(u_L) + T_j ln u_L = q(u_R) + T_j ln u_R` holds, then
`I(u_R, T_j) u_R^(2/3) > I(u_L, T_j) u_L^(2/3)`. -/
theorem isothermal_subshock_strict_ion_entropy_increase_ftc
    (J Tj u_R u_s u_L : ℝ)
    (huR : 0 < u_R) (hRs : u_R < u_s) (hsL : u_s < u_L)
    (h_D_neg : ∀ u, u_R < u → u < u_s → (8 * u ^ 2 - 5 * J * u + 2 * Tj) / 3 < 0)
    (h_D_pos : ∀ u, u_s < u → u < u_L → 0 < (8 * u ^ 2 - 5 * J * u + 2 * Tj) / 3)
    (h_jump :
      2 * u_L ^ 2 - (5 : ℝ) / 2 * J * u_L + Tj * Real.log u_L =
        2 * u_R ^ 2 - (5 : ℝ) / 2 * J * u_R + Tj * Real.log u_R) :
    (u_L * (J - u_L) - Tj) * u_L ^ ((2 : ℝ) / 3) <
      (u_R * (J - u_R) - Tj) * u_R ^ ((2 : ℝ) / 3) := by
  set D : ℝ → ℝ := fun u => (8 * u ^ 2 - 5 * J * u + 2 * Tj) / 3
  set f1 : ℝ → ℝ := fun u => D u / u ^ ((1 : ℝ) / 3)
  set f2 : ℝ → ℝ := fun u => D u / u
  set g : ℝ → ℝ := fun u => (u ^ ((2 : ℝ) / 3) - u_s ^ ((2 : ℝ) / 3)) * f2 u
  have hRL : u_R < u_L := lt_trans hRs hsL
  -- Continuity of `f1, f2, g` on `[u_R, u_L]` (all denominators strictly positive since `u ≥ u_R > 0`)
  have hD_cont : ContinuousOn D (Set.uIcc u_R u_L) := by
    dsimp [D]; fun_prop
  have h_pos_on : ∀ u ∈ Set.uIcc u_R u_L, 0 < u := by
    intro u hu
    rw [Set.uIcc_of_le hRL.le] at hu
    linarith [hu.1]
  have hf1_cont : ContinuousOn f1 (Set.uIcc u_R u_L) := by
    refine ContinuousOn.div hD_cont ?_ (fun u hu => (Real.rpow_pos_of_pos (h_pos_on u hu) _).ne')
    exact ContinuousOn.rpow_const continuousOn_id (fun u hu => Or.inl (h_pos_on u hu).ne')
  have hf2_cont : ContinuousOn f2 (Set.uIcc u_R u_L) :=
    ContinuousOn.div hD_cont continuousOn_id (fun u hu => (h_pos_on u hu).ne')
  have hg_cont : ContinuousOn g (Set.uIcc u_R u_L) := by
    refine ContinuousOn.mul ?_ hf2_cont
    exact (ContinuousOn.rpow_const continuousOn_id (fun u hu => Or.inl (h_pos_on u hu).ne')).sub
      continuousOn_const
  -- Step 1: By FTC, `∫_{u_R}^{u_L} f2 = 0` from the jump condition `h_jump`
  have h_int_f2 : ∫ u in u_R..u_L, f2 u = 0 := by
    have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => (2 : ℝ) / 3 * (2 * x ^ 2 - (5 : ℝ) / 2 * J * x + Tj * Real.log x))
      (f' := f2)
      (fun u hu => by
        have hpos := h_pos_on u hu
        have hd := (isothermal_subshock_dual_derivative_identities J Tj u hpos).1.const_mul ((2 : ℝ) / 3)
        have h_eq : (2 : ℝ) / 3 * (3 * ((8 * u ^ 2 - 5 * J * u + 2 * Tj) / 3) / (2 * u)) = f2 u := by
          dsimp [f2, D]; field_simp [hpos.ne']
        rwa [h_eq] at hd)
      (hf2_cont.intervalIntegrable)
    rw [h_ftc, h_jump, sub_self]
  -- Step 2: By FTC, `∫_{u_R}^{u_L} f1 = I(u_R, T_j) u_R^(2/3) - I(u_L, T_j) u_L^(2/3)`
  have h_int_f1 :
      ∫ u in u_R..u_L, f1 u =
        (u_R * (J - u_R) - Tj) * u_R ^ ((2 : ℝ) / 3) -
          (u_L * (J - u_L) - Tj) * u_L ^ ((2 : ℝ) / 3) := by
    have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => -((x * (J - x) - Tj) * x ^ ((2 : ℝ) / 3)))
      (f' := f1)
      (fun u hu => by
        have hpos := h_pos_on u hu
        have hd := (isothermal_subshock_dual_derivative_identities J Tj u hpos).2.neg
        have h_eq : -(-((8 * u ^ 2 - 5 * J * u + 2 * Tj) / 3) / u ^ ((1 : ℝ) / 3)) = f1 u := by
          dsimp [f1, D]; ring
        rwa [h_eq] at hd)
      (hf1_cont.intervalIntegrable)
    linarith only [h_ftc]
  -- Step 3: Pointwise identity `g u = f1 u - u_s^(2/3) * f2 u` on `[u_R, u_L]`
  have h_g_eq : Set.EqOn g (fun u => f1 u - u_s ^ ((2 : ℝ) / 3) * f2 u) (Set.uIcc u_R u_L) := by
    intro u hu
    have hpos := h_pos_on u hu
    have h_p_add : u ^ ((2 : ℝ) / 3) * u ^ ((1 : ℝ) / 3) = u := by
      rw [← Real.rpow_add hpos]; norm_num
    have hr13_pos : 0 < u ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hpos _
    dsimp [g, f1, f2]
    have h_ratio : u ^ ((2 : ℝ) / 3) * (D u / u) = D u / u ^ ((1 : ℝ) / 3) := by
      field_simp [hpos.ne', hr13_pos.ne']
      linear_combination D u * h_p_add
    linarith only [h_ratio]
  have h_int_g : ∫ u in u_R..u_L, g u = ∫ u in u_R..u_L, f1 u := by
    rw [intervalIntegral.integral_congr h_g_eq,
      intervalIntegral.integral_sub hf1_cont.intervalIntegrable
        (hf2_cont.intervalIntegrable.const_mul _),
      intervalIntegral.integral_const_mul, h_int_f2, mul_zero, sub_zero]
  -- Step 4: `g ≥ 0` on `(u_R, u_L]` (using continuity of `D` at `u_L`) and `g((u_R + u_s) / 2) > 0`
  have h_D_uL_nn : 0 ≤ D u_L := by
    by_contra hlt
    have hD_lt : D u_L < 0 := not_le.mp hlt
    have hD_cont_at : ContinuousAt D u_L := by dsimp [D]; fun_prop
    have h_ev : ∀ᶠ u in nhds u_L, D u < 0 := hD_cont_at.eventually (gt_mem_nhds hD_lt)
    rw [Metric.eventually_nhds_iff] at h_ev
    rcases h_ev with ⟨δ, hδ_pos, hδ_lt⟩
    set u_test : ℝ := u_L - min ((u_L - u_s) / 2) (δ / 2)
    have h_min_pos : 0 < min ((u_L - u_s) / 2) (δ / 2) := lt_min (by linarith) (by linarith)
    have h_gt_us : u_s < u_test := by
      have : min ((u_L - u_s) / 2) (δ / 2) ≤ (u_L - u_s) / 2 := min_le_left _ _
      dsimp [u_test]; linarith
    have h_lt_uL : u_test < u_L := by dsimp [u_test]; linarith
    have h_dist : dist u_test u_L < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : min ((u_L - u_s) / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
      dsimp [u_test]; linarith
    have h1 := hδ_lt h_dist
    have h2 := h_D_pos u_test h_gt_us h_lt_uL
    dsimp [D] at h1
    linarith only [h1, h2]
  have h_g_nn : ∀ u ∈ Set.Ioc u_R u_L, 0 ≤ g u := by
    intro u hu
    have hpos : 0 < u := lt_trans huR hu.1
    rcases lt_trichotomy u u_s with hlt | rfl | hgt
    · have h1 : u ^ ((2 : ℝ) / 3) - u_s ^ ((2 : ℝ) / 3) < 0 := by
        have := Real.rpow_lt_rpow hpos.le hlt (by norm_num : (0 : ℝ) < 2 / 3)
        linarith
      have h2 : f2 u < 0 := div_neg_of_neg_of_pos (h_D_neg u hu.1 hlt) hpos
      exact (mul_pos_of_neg_of_neg h1 h2).le
    · simp [g]
    · have h1 : 0 < u ^ ((2 : ℝ) / 3) - u_s ^ ((2 : ℝ) / 3) := by
        have := Real.rpow_lt_rpow (lt_trans huR hRs).le hgt (by norm_num : (0 : ℝ) < 2 / 3)
        linarith
      have h2 : 0 ≤ f2 u := by
        rcases eq_or_lt_of_le hu.2 with rfl | hlt_uL
        · exact div_nonneg h_D_uL_nn hpos.le
        · exact (div_pos (h_D_pos u hgt hlt_uL) hpos).le
      exact mul_nonneg h1.le h2
  set u_mid : ℝ := (u_R + u_s) / 2
  have hu_mid_gt : u_R < u_mid := by dsimp [u_mid]; linarith
  have hu_mid_lt : u_mid < u_s := by dsimp [u_mid]; linarith
  have hu_mid_pos : 0 < u_mid := lt_trans huR hu_mid_gt
  have h_g_pos_mid : 0 < g u_mid := by
    have h1 : u_mid ^ ((2 : ℝ) / 3) - u_s ^ ((2 : ℝ) / 3) < 0 := by
      have := Real.rpow_lt_rpow hu_mid_pos.le hu_mid_lt (by norm_num : (0 : ℝ) < 2 / 3)
      linarith
    have h2 : f2 u_mid < 0 := div_neg_of_neg_of_pos (h_D_neg u_mid hu_mid_gt hu_mid_lt) hu_mid_pos
    exact mul_pos_of_neg_of_neg h1 h2
  have h_pos_int : 0 < ∫ u in u_R..u_L, g u :=
    intervalIntegral.integral_pos hRL (by rwa [Set.uIcc_of_le hRL.le] at hg_cont)
      h_g_nn ⟨u_mid, ⟨hu_mid_gt.le, (lt_trans hu_mid_lt hsL).le⟩, h_g_pos_mid⟩
  linarith only [h_pos_int, h_int_g, h_int_f1]

/-! ## Section 6: Conducting-Box Analytical Floor `135/16` & Tightened Sublevel Slope Box -/

/-- Universal midpoint `ℓ¹` norm lower bound for EVERY `F ∈ ℝ` (including nonsymmetric masks):
`‖Φ(1/2)‖₁ ≥ 5/4`, with exact evaluation `Φ(1/2) = (-1/16, 9/16, 9/16, -1/16)` and equality
`‖Φ(1/2)‖₁ = 5/4` under the symmetric-mask midpoint premise `F = 1/2`. -/
theorem conducting_box_midpoint_phi_l1_universal (F : ℝ) :
    let t : ℝ := 1 / 2
    let p0 := (-2 * t + t ^ 2) / 4 + F / 4
    let p1 := (4 - t ^ 2) / 4 - 3 * F / 4
    let p2 := (2 * t - t ^ 2) / 4 + 3 * F / 4
    let p3 := t ^ 2 / 4 - F / 4
    (5 : ℝ) / 4 ≤ |p0| + |p1| + |p2| + |p3| ∧
    (F = 1 / 2 → p0 = -1 / 16 ∧ p1 = 9 / 16 ∧ p2 = 9 / 16 ∧ p3 = -1 / 16 ∧
      |p0| + |p1| + |p2| + |p3| = 5 / 4) := by
  intro t p0 p1 p2 p3
  constructor
  · have h_mid : (9 : ℝ) / 8 ≤ |p1| + |p2| := by
      have h_sum : p1 + p2 = 9 / 8 := by dsimp [p1, p2, t]; ring
      have h_tri := abs_add_le p1 p2
      rw [h_sum, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 8)] at h_tri
      exact h_tri
    have h_end : (1 : ℝ) / 8 ≤ |p0| + |p3| := by
      have h_sum : p0 + p3 = -1 / 8 := by dsimp [p0, p3, t]; ring
      have h_tri := abs_add_le p0 p3
      rw [h_sum, abs_of_neg (by norm_num : (-1 : ℝ) / 8 < 0)] at h_tri
      linarith only [h_tri]
    linarith only [h_mid, h_end]
  · intro hF
    dsimp [p0, p1, p2, p3, t]
    rw [hF]
    norm_num

/-- Universal lower bound `‖Ψ(z)‖₁ ≥ max(1, w)` for all `z ∈ [0, 1]` and `w ≥ 0`. -/
theorem conducting_box_psi_l1_ge_max_one_w (w z : ℝ) (hw : 0 ≤ w) :
    max 1 w ≤ |(1 - z) / 2 - w / 4| + |1 / 2 + w / 2| + |z / 2 - w / 4| := by
  have h_mid : |1 / 2 + w / 2| = (1 + w) / 2 := by
    rw [abs_of_nonneg (by linarith)]; ring
  have h_tri : |(1 - w) / 2| ≤ |(1 - z) / 2 - w / 4| + |z / 2 - w / 4| := by
    have h_add : ((1 - z) / 2 - w / 4) + (z / 2 - w / 4) = (1 - w) / 2 := by ring
    rw [← h_add]
    exact abs_add_le _ _
  rw [h_mid]
  refine max_le ?_ ?_
  · have h1 : (1 - w) / 2 ≤ |(1 - w) / 2| := le_abs_self _
    linarith
  · have h2 : -(1 - w) / 2 ≤ |(1 - w) / 2| := by
      have := neg_le_abs ((1 - w) / 2); linarith
    linarith

/-- Direct `intervalIntegral` proof of the Lipschitz trapezoid bound `1 ≤ M (1 - M / L)` for any
continuous mask `w : ℝ → ℝ` with unit integral `∫_0^1 w = 1`, `0 ≤ w ≤ M ≤ L / 2`, and boundary
slope envelopes `w(t) ≤ L t` and `w(t) ≤ L (1 - t)` on `[0, 1]`. -/
theorem conducting_box_lipschitz_trapezoid_bound
    (w : ℝ → ℝ) (L M : ℝ) (hL : 0 < L) (hM : 0 < M) (hML : 2 * M ≤ L)
    (hw_cont : ContinuousOn w (Set.Icc 0 1))
    (hw_int : ∫ t in (0 : ℝ)..1, w t = 1)
    (hw_le_M : ∀ t ∈ Set.Icc (0 : ℝ) 1, w t ≤ M)
    (hw_le_left : ∀ t ∈ Set.Icc (0 : ℝ) 1, w t ≤ L * t)
    (hw_le_right : ∀ t ∈ Set.Icc (0 : ℝ) 1, w t ≤ L * (1 - t)) :
    1 ≤ M * (1 - M / L) := by
  set a : ℝ := M / L
  have ha_pos : 0 < a := div_pos hM hL
  have ha_half : a ≤ 1 / 2 := by
    dsimp [a]; rw [div_le_iff₀ hL]; linarith
  have ha_le_1ma : a ≤ 1 - a := by linarith
  have h1ma_le1 : 1 - a ≤ 1 := by linarith
  have hw_int_0a : IntervalIntegrable w MeasureTheory.volume 0 a :=
    (hw_cont.mono (by rw [Set.uIcc_of_le ha_pos.le]; intro t ht; exact ⟨ht.1, by linarith [ht.2]⟩)).intervalIntegrable
  have hw_int_a1ma : IntervalIntegrable w MeasureTheory.volume a (1 - a) :=
    (hw_cont.mono (by rw [Set.uIcc_of_le ha_le_1ma]; intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)).intervalIntegrable
  have hw_int_1ma1 : IntervalIntegrable w MeasureTheory.volume (1 - a) 1 :=
    (hw_cont.mono (by rw [Set.uIcc_of_le h1ma_le1]; intro t ht; exact ⟨by linarith [ht.1], ht.2⟩)).intervalIntegrable
  have h_split :
      ∫ t in (0 : ℝ)..1, w t =
        (∫ t in (0 : ℝ)..a, w t) + (∫ t in a..(1 - a), w t) + (∫ t in (1 - a)..1, w t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals hw_int_0a hw_int_a1ma
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hw_int_0a.trans hw_int_a1ma) hw_int_1ma1
    linarith only [h1, h2]
  have h_i1 : ∫ t in (0 : ℝ)..a, w t ≤ L * a ^ 2 / 2 := by
    have h_int_lin : IntervalIntegrable (fun t => L * t) MeasureTheory.volume 0 a :=
      (by fun_prop : Continuous (fun t => L * t)).intervalIntegrable 0 a
    have h_le : ∫ t in (0 : ℝ)..a, w t ≤ ∫ t in (0 : ℝ)..a, L * t :=
      intervalIntegral.integral_mono_on ha_pos.le hw_int_0a h_int_lin
        (fun t ht => hw_le_left t ⟨ht.1, by linarith [ht.2]⟩)
    have h_eval : ∫ t in (0 : ℝ)..a, L * t = L * a ^ 2 / 2 := by
      have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => L * t ^ 2 / 2)
        (f' := fun t => L * t)
        (fun t _ => by
          have hd := ((hasDerivAt_pow 2 t).const_mul L).div_const 2
          have hv : L * ((2 : ℕ) * t ^ (2 - 1)) / 2 = L * t := by norm_num; ring
          rwa [hv] at hd)
        h_int_lin
      rw [h_ftc]; ring
    linarith only [h_le, h_eval]
  have h_i2 : ∫ t in a..(1 - a), w t ≤ M * (1 - 2 * a) := by
    have h_le : ∫ t in a..(1 - a), w t ≤ ∫ _t in a..(1 - a), M :=
      intervalIntegral.integral_mono_on ha_le_1ma hw_int_a1ma
        intervalIntegrable_const
        (fun t ht => hw_le_M t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h_le
    linarith only [h_le]
  have h_i3 : ∫ t in (1 - a)..1, w t ≤ L * a ^ 2 / 2 := by
    have h_int_lin : IntervalIntegrable (fun t => L * (1 - t)) MeasureTheory.volume (1 - a) 1 :=
      (by fun_prop : Continuous (fun t => L * (1 - t))).intervalIntegrable (1 - a) 1
    have h_le : ∫ t in (1 - a)..1, w t ≤ ∫ t in (1 - a)..1, L * (1 - t) :=
      intervalIntegral.integral_mono_on h1ma_le1 hw_int_1ma1 h_int_lin
        (fun t ht => hw_le_right t ⟨by linarith [ht.1], ht.2⟩)
    have h_eval : ∫ t in (1 - a)..1, L * (1 - t) = L * a ^ 2 / 2 := by
      have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => -L * (1 - t) ^ 2 / 2)
        (f' := fun t => L * (1 - t))
        (fun t _ => by
          have hd1 : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) t :=
            (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
          have hd2 := ((hd1.pow 2).const_mul (-L)).div_const 2
          have hv : -L * ((2 : ℕ) * (1 - t) ^ (2 - 1) * (0 - 1)) / 2 = L * (1 - t) := by
            norm_num; ring
          rwa [hv] at hd2)
        h_int_lin
      rw [h_ftc]; ring
    linarith only [h_le, h_eval]
  have h_tot : L * a ^ 2 / 2 + M * (1 - 2 * a) + L * a ^ 2 / 2 = M * (1 - M / L) := by
    dsimp [a]; field_simp [hL.ne']; ring
  linarith only [hw_int, h_split, h_i1, h_i2, h_i3, h_tot]

/-- Conditional scalar coercivity and tightened sublevel `(M, L)` box: given `(5/4) L M ≤ R`
(from the midpoint `‖Φ(1/2)‖₁ ≥ 5/4` and `‖Ψ(z)‖₁ ≥ max(1, w(z))` lower bounds) and the
trapezoid inequality `1 ≤ M (1 - M / L)` (supplied for any continuous `L`-Lipschitz mask by
`conducting_box_lipschitz_trapezoid_bound`), proves `R ≥ 135/16` and, whenever `R ≤ 10521/1000`,
the tightened box `1211/1000 < M < 21/10` and `L < 6951/1000`. -/
theorem conducting_box_analytic_floor_and_tightened_slope_box
    (R L M : ℝ) (hM : 1 < M) (hL : 0 < L)
    (h_R : (5 : ℝ) / 4 * L * M ≤ R)
    (h_trap : 1 ≤ M * (1 - M / L)) :
    (135 : ℝ) / 16 ≤ R ∧
    (R ≤ 10521 / 1000 → (1211 : ℝ) / 1000 < M ∧ M < 21 / 10 ∧ L < 6951 / 1000) := by
  have hL_ge : M ^ 2 / (M - 1) ≤ L := by
    have hMm1 : 0 < M - 1 := by linarith
    rw [div_le_iff₀ hMm1]
    have h_mul := mul_le_mul_of_nonneg_right h_trap hL.le
    have h_eq : M * (1 - M / L) * L = M * L - M ^ 2 := by field_simp [hL.ne']
    linarith [h_mul, h_eq]
  have hR_cubic : (5 : ℝ) / 4 * M ^ 3 ≤ R * (M - 1) := by
    have hMm1 : 0 < M - 1 := by linarith
    have h1 := mul_le_mul_of_nonneg_right hL_ge (by positivity : 0 ≤ (5 : ℝ) / 4 * M)
    have h2 : (5 : ℝ) / 4 * M ^ 3 / (M - 1) ≤ R := by
      have h_eq : M ^ 2 / (M - 1) * (5 / 4 * M) = 5 / 4 * M ^ 3 / (M - 1) := by ring
      linarith [h1, h_eq, h_R]
    rw [div_le_iff₀ hMm1] at h2
    exact h2
  have h_floor : (135 : ℝ) / 16 ≤ R := by
    have hMm1 : 0 < M - 1 := by linarith
    have h_id : 5 / 4 * M ^ 3 - 135 / 16 * (M - 1) = (M - 3 / 2) ^ 2 * (5 / 4 * M + 15 / 4) := by ring
    have h_nn : 0 ≤ (M - 3 / 2) ^ 2 * (5 / 4 * M + 15 / 4) := by positivity
    nlinarith [hR_cubic, h_id, h_nn, hMm1]
  refine ⟨h_floor, ?_⟩
  intro hR_le
  have hMm1 : 0 < M - 1 := by linarith
  have h_poly : 5 * M ^ 3 - 4 * (10521 / 1000) * M + 4 * (10521 / 1000) ≤ 0 := by
    nlinarith [hR_cubic, hR_le, hMm1]
  have hM_lo : (1211 : ℝ) / 1000 < M := by
    by_contra hle
    have hle' : M ≤ (1211 : ℝ) / 1000 := not_lt.mp hle
    have h_p_pos : 0 < 5 * M ^ 3 - 4 * (10521 / 1000) * M + 4 * (10521 / 1000) := by
      have h_diff :
          (5 * M ^ 3 - 4 * (10521 / 1000) * M + 4 * (10521 / 1000)) -
            (5 * (1211 / 1000) ^ 3 - 4 * (10521 / 1000) * (1211 / 1000) + 4 * (10521 / 1000)) =
            ((1211 : ℝ) / 1000 - M) *
              (4 * (10521 / 1000) - 5 * (M ^ 2 + M * (1211 / 1000) + (1211 / 1000) ^ 2)) := by ring
      have h_fac1 : 0 ≤ (1211 : ℝ) / 1000 - M := by linarith only [hle']
      have h_fac2 : 0 ≤ 4 * (10521 / 1000) - 5 * (M ^ 2 + M * (1211 / 1000) + (1211 / 1000) ^ 2) := by
        nlinarith only [hM, hle']
      have h_val : 0 < 5 * ((1211 : ℝ) / 1000) ^ 3 - 4 * (10521 / 1000) * (1211 / 1000) +
          4 * (10521 / 1000) := by norm_num
      nlinarith only [h_diff, h_fac1, h_fac2, h_val]
    linarith only [h_poly, h_p_pos]
  have hM_hi : M < 21 / 10 := by
    by_contra hge
    have hge' : (21 : ℝ) / 10 ≤ M := not_lt.mp hge
    have h_p_pos : 0 < 5 * M ^ 3 - 4 * (10521 / 1000) * M + 4 * (10521 / 1000) := by
      have h_diff :
          (5 * M ^ 3 - 4 * (10521 / 1000) * M + 4 * (10521 / 1000)) -
            (5 * (21 / 10) ^ 3 - 4 * (10521 / 1000) * (21 / 10) + 4 * (10521 / 1000)) =
            (M - (21 : ℝ) / 10) *
              (5 * (M ^ 2 + M * (21 / 10) + (21 / 10) ^ 2) - 4 * (10521 / 1000)) := by ring
      have h_fac1 : 0 ≤ M - (21 : ℝ) / 10 := by linarith only [hge']
      have h_fac2 : 0 ≤ 5 * (M ^ 2 + M * (21 / 10) + (21 / 10) ^ 2) - 4 * (10521 / 1000) := by
        nlinarith only [hge']
      have h_val : 0 < 5 * ((21 : ℝ) / 10) ^ 3 - 4 * (10521 / 1000) * (21 / 10) +
          4 * (10521 / 1000) := by norm_num
      nlinarith only [h_diff, h_fac1, h_fac2, h_val]
    linarith only [h_poly, h_p_pos]
  have hL_hi : L < 6951 / 1000 := by
    have h1 : (5 : ℝ) / 4 * L * (1211 / 1000) < (5 : ℝ) / 4 * L * M := by nlinarith [hL, hM_lo]
    linarith [h1, h_R, hR_le]
  exact ⟨hM_lo, hM_hi, hL_hi⟩

end Mhd.Frontiers.SharpKypBandwidthIrrationalSteinCornerCone
