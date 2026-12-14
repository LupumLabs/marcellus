import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# In-House Frontier Theorems

Machine-checked Lean 4 proofs (zero `sorry`, zero custom axioms) covering:

1. **Section 1 (& Consistent 2T Shock Reservoirs, Exact Entropy Factorization,
   Unpinned Singular-Core Clearance `D_+ > 0` on `(1, 19/15)`, Conditional Transonic SH3 Cutoff
   Exclusion from Sonic Compatibility and Flux Bounds, `C(J/2) < 0` Polynomial-Bound Counterexample,
   Polynomial Lift, and Scalar Algebraic Inversion of the `(L, R)` Closure Pair)**
   - `unpinned_core_sh3_and_necessity`

2. **Section 2 (Single-Grid H2b Witness & Scalar Algebra for the External MAC
   Corner Ceiling Formula and Robin Slip Length, Pointwise Universal 3-Point Slope-Jump Cubic-Cliff
   Lower Bound with `eps^2 ≤ h^5` and `eps = h^3` Specializations, Naive 4-Point Cubic Cliff, and
   Single `3 x 3 x 3` Coarse-Grid Hidden Null-Mode Witness in the 3-Component Centered Gradient
   Kernel)**
   - `mac_weight_and_universal_three_point_cubic_cliff`

3. **Section 3 (& Global Existence, Uniqueness, and 16-Digit Isolation of the
   Endpoint-Repair Sextic `C_*`, Exact Algebraic Knot Moment Elimination, Factored Dual-Cubic Sign
   Pattern and Signed Integral Identity, and Numerical Rational Bracket Check)**
   - `sextic_repair_uniqueness_and_moment_elimination`

4. **Section 4 (& Admissible 300-Face 5-Cell Conducting-Box Circulation Witness
   `box300FacePlanes`, Exact Single-Cell Quartic Relaxed-Profile Contraction `(S4)`, True `HasDerivAt`
   Coordinate Derivatives, Exact Dyadic Row Sum `1431896709 / 134217728 > 10`, and Scalar
   Tangential Identity `psi_0 - psi_1 + psi_2 = -w`)**
   - `full_basis_circulation_defeats_quartic_witness`
-/

namespace Mhd
namespace UnpinnedShockExactRepairFrontiers

/-! ## Section 1: & (Unpinned Singular 2T Shock Core & SH3) -/

/-- Unpinned Singular 2T Shock Core, Conditional Transonic SH3 Exclusion,
`C(J / 2) < 0` Necessity Counterexample, Polynomial Lift, and Scalar `(L, R)` Algebraic Inversion:
1. Literal cold upstream reservoir contradiction (`J - 1 = 3 / (5 s) > 0` for `s > 0`) and
   consistent equilibria `T_- = I_- = 3 / (10 s)`, `T_+ = I_+ = 3 (s + 3)(5 s - 1) / (160 s^2)`.
2. Exact polynomial downstream entropy excess factorization:
   `(s + 3)^5 (5 s - 1)^3 - 65536 s^5 = (s - 1)^3 (5 s + 3) (25 (s - 1)^4 + 520 (s - 1)^3 + 4416 (s - 1)^2 + 6400 (s - 1) + 2560) > 0`
   for every `s > 1`.
3. Exact threshold separation: equilibrium sonic `D_+ = (s + 3)(19 - 15 s) / (80 s^2)` vanishes at
   `s = 19/15` (`> 0` on `(1, 19/15)`), while isothermal crossing `u_+ - J / 2 = (9 - 5 s) / (20 s)`
   vanishes at `s = 9/5`.
4. Proposition SH3 endpoint values `C(u_+) = 3 a A (s - 1)(15 s - 19) / (20 s^2)` and
   `C(m) = 9 (s - 1)^2 / (32 s^2)`, strict ordering `0 < C(u_+) < C(m)` and uniform quadratic-chord
   lower bound `C(u_+) ≤ C(u)` on `[u_+, m]` for `19/15 < s ≤ 9/5` and `0 < a A ≤ 3/28`, AND
   conditional profile exclusion: when additionally `0 < a < 1`, `c_cond > 0`, and `λ > 0`, under
   any Green-function flux bound `|Q_*| ≤ c_cond (J / 2)^7 / (7 λ)` and filter length above the SH3
   cutoff `λ > (1 - a) c_cond (J / 2)^7 / (7 C(u_+))`, sonic compatibility `(1 - a) Q_* = -C(u)`
   cannot hold at any `u ∈ [u_+, m]`.
5. counterexample to relaxing the SH3 polynomial lower bound to `[J / 2, m]`: at
   `s = 3/2, a A = 1/100`, `C(J / 2) = -401 / 15000 < 0 < 7 / 6000 = C(u_+)`.
6. Exact rational polynomial lift (`T = alpha r^2`) and scalar algebraic inversion
   `Qc = (L - R) / (2 λ)`, `Pc = (F - (L + R) / 2) / λ^2` solving
   `F + λ Qc - λ^2 Pc = L`, `F - λ Qc - λ^2 Pc = R` for arbitrary scalars `(F, L, R)` (the
   whole-line Green-function integral representation and reservoir-limit derivation of `L, R` from
   the shock closure are outside this theorem). -/
theorem unpinned_core_sh3_and_necessity
    (s a A u alpha r lam Q P F L R : ℝ)
    (hs : 1 < s) (hlam : lam ≠ 0) :
    let J := (5 * s + 3) / (5 * s)
    let up := (s + 3) / (4 * s)
    let m := 5 * J / 8
    let Tminus := (J - 1) / 2
    let Tplus := up * (J - up) / 2
    let Dplus := (8 * up ^ 2 - 5 * J * up + 2 * Tplus) / 3
    let q := fun x : ℝ => 2 * (x - 1) * (x - up)
    let C := fun x : ℝ => -q x - (2 / 3) * a * A * (5 * J / 2 - 4 * x) * (7 * x - 4 * J)
    -- (1) Upstream contradiction and consistent equilibria:
    (0 < J - 1 ∧ Tminus = 3 / (10 * s) ∧ Tplus = 3 * (s + 3) * (5 * s - 1) / (160 * s ^ 2)) ∧
    -- (2) Exact entropy factorization and strict positivity for s > 1:
    ((s + 3) ^ 5 * (5 * s - 1) ^ 3 - 65536 * s ^ 5 =
      (s - 1) ^ 3 * (5 * s + 3) *
        (25 * (s - 1) ^ 4 + 520 * (s - 1) ^ 3 + 4416 * (s - 1) ^ 2 + 6400 * (s - 1) + 2560) ∧
     65536 * s ^ 5 < (s + 3) ^ 5 * (5 * s - 1) ^ 3) ∧
    -- (3) Separation of 19/15 (D_+ = 0) and 9/5 (u_+ = J/2):
    (Dplus = (s + 3) * (19 - 15 * s) / (80 * s ^ 2) ∧
     up - J / 2 = (9 - 5 * s) / (20 * s) ∧
     (s < 19 / 15 → 0 < Dplus)) ∧
    -- (4) Proposition SH3 exact concavity, [u_+, m] minimum, and conditional cutoff exclusion:
    (C up = 3 * a * A * (s - 1) * (15 * s - 19) / (20 * s ^ 2) ∧
     C m = 9 * (s - 1) ^ 2 / (32 * s ^ 2) ∧
     (19 / 15 < s → s ≤ 9 / 5 → 0 < a * A → a * A ≤ 3 / 28 →
       0 < C up ∧ C up < C m ∧ (up ≤ u → u ≤ m → C up ≤ C u) ∧
       (∀ c_cond Q_star : ℝ, 0 < c_cond → 0 < a → a < 1 → 0 < lam →
         up ≤ u → u ≤ m →
         |Q_star| ≤ c_cond * (J / 2) ^ 7 / (7 * lam) →
         (1 - a) * c_cond * (J / 2) ^ 7 / (7 * C up) < lam →
         (1 - a) * Q_star ≠ -C u))) ∧
    -- (5) necessity counterexample at s = 3/2, a*A = 1/100:
    (let J32 : ℝ := (5 * (3 / 2) + 3) / (5 * (3 / 2))
     let up32 : ℝ := ((3 / 2) + 3) / (4 * (3 / 2))
     let C32 := fun x : ℝ =>
       -2 * (x - 1) * (x - up32) - (2 / 3) * (1 / 100 : ℝ) * (5 * J32 / 2 - 4 * x) * (7 * x - 4 * J32)
     C32 (J32 / 2) = -401 / 15000 ∧ C32 (J32 / 2) < 0 ∧ C32 up32 = 7 / 6000 ∧ 0 < C32 up32) ∧
    -- (6) Scalar algebraic inversion of the (L, R) pair (Green-function connection outside scope):
    (let Qc := (L - R) / (2 * lam)
     let Pc := (F - (L + R) / 2) / lam ^ 2
     F + lam * Qc - lam ^ 2 * Pc = L ∧ F - lam * Qc - lam ^ 2 * Pc = R) ∧
    -- (7) Exact rational polynomial lift components:
    (a ≠ 0 → alpha ≠ 0 → u ≠ 0 → r ≠ 0 →
      (8 * u ^ 2 - 5 * J * u + 2 * (alpha * r ^ 2)) / 3 ≠ 0 →
      let D := (8 * u ^ 2 - 5 * J * u + 2 * (alpha * r ^ 2)) / 3
      let N := 3 * u ^ 2 * (q u - (1 - a) * Q) + 2 * a * A * alpha * r ^ 2 * (u * (J - u) - 2 * alpha * r ^ 2)
      let clock := 6 * a * alpha * lam ^ 2 * u * r ^ 6 * D
      clock * (N / (3 * a * u * r ^ 5 * D)) = 2 * alpha * lam ^ 2 * r * N ∧
      clock * (((1 - a) * Q - q u) / (2 * a * alpha * r ^ 6)) = 3 * lam ^ 2 * u * D * ((1 - a) * Q - q u) ∧
      clock * ((Q - q u) / (a * lam ^ 2)) = 6 * alpha * u * r ^ 6 * D * (Q - q u) ∧
      clock * P = 6 * a * alpha * lam ^ 2 * u * r ^ 6 * D * P) := by
  have hs_pos : 0 < s := by linarith
  have hs_ne : s ≠ 0 := hs_pos.ne'
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, by norm_num, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · have h : (5 * s + 3) / (5 * s) - 1 = 3 / (5 * s) := by field_simp [hs_ne]; ring
      rw [h]; positivity
    · field_simp [hs_ne]; ring
    · field_simp [hs_ne]; ring
  · have hfac : (s + 3) ^ 5 * (5 * s - 1) ^ 3 - 65536 * s ^ 5 =
        (s - 1) ^ 3 * (5 * s + 3) *
          (25 * (s - 1) ^ 4 + 520 * (s - 1) ^ 3 + 4416 * (s - 1) ^ 2 + 6400 * (s - 1) + 2560) := by
      ring
    refine ⟨hfac, ?_⟩
    have hsm1 : 0 < s - 1 := by linarith
    have hpos : 0 < (s - 1) ^ 3 * (5 * s + 3) *
        (25 * (s - 1) ^ 4 + 520 * (s - 1) ^ 3 + 4416 * (s - 1) ^ 2 + 6400 * (s - 1) + 2560) := by
      positivity
    linarith
  · have hDp : (8 * ((s + 3) / (4 * s)) ^ 2 - 5 * ((5 * s + 3) / (5 * s)) * ((s + 3) / (4 * s)) +
        2 * (((s + 3) / (4 * s)) * ((5 * s + 3) / (5 * s) - (s + 3) / (4 * s)) / 2)) / 3 =
        (s + 3) * (19 - 15 * s) / (80 * s ^ 2) := by
      field_simp [hs_ne]; ring
    refine ⟨hDp, by field_simp [hs_ne]; ring, ?_⟩
    intro hs19
    rw [hDp]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  · have hCup : -(2 * ((s + 3) / (4 * s) - 1) * ((s + 3) / (4 * s) - (s + 3) / (4 * s))) -
        2 / 3 * a * A * (5 * ((5 * s + 3) / (5 * s)) / 2 - 4 * ((s + 3) / (4 * s))) *
          (7 * ((s + 3) / (4 * s)) - 4 * ((5 * s + 3) / (5 * s))) =
        3 * a * A * (s - 1) * (15 * s - 19) / (20 * s ^ 2) := by
      field_simp [hs_ne]; ring
    have hCm : -(2 * (5 * ((5 * s + 3) / (5 * s)) / 8 - 1) *
        (5 * ((5 * s + 3) / (5 * s)) / 8 - (s + 3) / (4 * s))) -
        2 / 3 * a * A * (5 * ((5 * s + 3) / (5 * s)) / 2 - 4 * (5 * ((5 * s + 3) / (5 * s)) / 8)) *
          (7 * (5 * ((5 * s + 3) / (5 * s)) / 8) - 4 * ((5 * s + 3) / (5 * s))) =
        9 * (s - 1) ^ 2 / (32 * s ^ 2) := by
      field_simp [hs_ne]; ring
    refine ⟨hCup, hCm, ?_⟩
    intro hs_lo hs_hi haA_pos haA_hi
    have hCup_pos : 0 < 3 * a * A * (s - 1) * (15 * s - 19) / (20 * s ^ 2) := by
      have h1 : 0 < s - 1 := by linarith
      have h2 : 0 < 15 * s - 19 := by linarith
      have h3 : 0 < 3 * (a * A) * (s - 1) * (15 * s - 19) := by positivity
      have hnum : 3 * a * A * (s - 1) * (15 * s - 19) = 3 * (a * A) * (s - 1) * (15 * s - 19) := by ring
      rw [hnum]
      exact div_pos h3 (by positivity)
    have hgap_pos : 3 * a * A * (s - 1) * (15 * s - 19) / (20 * s ^ 2) <
        9 * (s - 1) ^ 2 / (32 * s ^ 2) := by
      have hdiff : 9 * (s - 1) ^ 2 / (32 * s ^ 2) -
          3 * a * A * (s - 1) * (15 * s - 19) / (20 * s ^ 2) =
          (s - 1) * (9 * (5 * s + 3) + 168 * (3 / 28 - a * A) * (15 * s - 19)) / (1120 * s ^ 2) := by
        field_simp [hs_ne]; ring
      have hnn : 0 < (s - 1) * (9 * (5 * s + 3) + 168 * (3 / 28 - a * A) * (15 * s - 19)) /
          (1120 * s ^ 2) := by
        have h1 : 0 < s - 1 := by linarith
        have h2 : 0 ≤ (3 / 28 - a * A) * (15 * s - 19) := mul_nonneg (by linarith) (by linarith)
        have h3 : 0 < 9 * (5 * s + 3) + 168 * (3 / 28 - a * A) * (15 * s - 19) := by linarith
        exact div_pos (mul_pos h1 h3) (by positivity)
      linarith
    have hfloor : (s + 3) / (4 * s) ≤ u → u ≤ 5 * ((5 * s + 3) / (5 * s)) / 8 →
        (-(2 * ((s + 3) / (4 * s) - 1) * ((s + 3) / (4 * s) - (s + 3) / (4 * s))) -
          2 / 3 * a * A * (5 * ((5 * s + 3) / (5 * s)) / 2 - 4 * ((s + 3) / (4 * s))) *
            (7 * ((s + 3) / (4 * s)) - 4 * ((5 * s + 3) / (5 * s)))) ≤
        (-(2 * (u - 1) * (u - (s + 3) / (4 * s))) -
          2 / 3 * a * A * (5 * ((5 * s + 3) / (5 * s)) / 2 - 4 * u) *
            (7 * u - 4 * ((5 * s + 3) / (5 * s)))) := by
      intro hu_lo hu_hi
      set up_v := (s + 3) / (4 * s)
      set m_v := 5 * ((5 * s + 3) / (5 * s)) / 8
      have hlen_pos : 0 < m_v - up_v := by
        have : m_v - up_v = 3 * (s - 1) / (8 * s) := by dsimp only [up_v, m_v]; field_simp [hs_ne]; ring
        rw [this]
        exact div_pos (by linarith) (by positivity)
      set t := (u - up_v) / (m_v - up_v)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hlen_pos.le
      have ht1 : t ≤ 1 := (div_le_one hlen_pos).mpr (by linarith)
      have hquad :
          (-(2 * (u - 1) * (u - up_v)) -
            2 / 3 * a * A * (5 * ((5 * s + 3) / (5 * s)) / 2 - 4 * u) *
              (7 * u - 4 * ((5 * s + 3) / (5 * s)))) -
          ((1 - t) * (3 * a * A * (s - 1) * (15 * s - 19) / (20 * s ^ 2)) +
           t * (9 * (s - 1) ^ 2 / (32 * s ^ 2))) =
          (2 - (56 / 3) * (a * A)) * (u - up_v) * (m_v - u) := by
        have hs1_ne : s - 1 ≠ 0 := by linarith
        have ht_eq : t = (u - (s + 3) / (4 * s)) / (3 * (s - 1) / (8 * s)) := by
          dsimp only [t, up_v, m_v]
          congr 1
          field_simp [hs_ne]
          ring
        rw [ht_eq]
        dsimp only [up_v, m_v]
        field_simp [hs_ne, hs1_ne]
        ring
      have hconc : 0 ≤ (2 - (56 / 3) * (a * A)) * (u - up_v) * (m_v - u) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have hconv : 3 * a * A * (s - 1) * (15 * s - 19) / (20 * s ^ 2) ≤
          (1 - t) * (3 * a * A * (s - 1) * (15 * s - 19) / (20 * s ^ 2)) +
          t * (9 * (s - 1) ^ 2 / (32 * s ^ 2)) := by
        nlinarith
      rw [hCup]
      linarith
    refine ⟨by rw [hCup]; exact hCup_pos, by rw [hCup, hCm]; exact hgap_pos, hfloor, ?_⟩
    intro c_cond Q_star hc_pos _ha_pos ha_lt1 hlam_pos hu_lo hu_hi hQ_bd hcut hcompat
    have hCup_pos' : 0 <
        (-(2 * ((s + 3) / (4 * s) - 1) * ((s + 3) / (4 * s) - (s + 3) / (4 * s))) -
          2 / 3 * a * A * (5 * ((5 * s + 3) / (5 * s)) / 2 - 4 * ((s + 3) / (4 * s))) *
            (7 * ((s + 3) / (4 * s)) - 4 * ((5 * s + 3) / (5 * s)))) := by
      rw [hCup]; exact hCup_pos
    have hCu_ge :
        (-(2 * ((s + 3) / (4 * s) - 1) * ((s + 3) / (4 * s) - (s + 3) / (4 * s))) -
          2 / 3 * a * A * (5 * ((5 * s + 3) / (5 * s)) / 2 - 4 * ((s + 3) / (4 * s))) *
            (7 * ((s + 3) / (4 * s)) - 4 * ((5 * s + 3) / (5 * s)))) ≤
        (-(2 * (u - 1) * (u - (s + 3) / (4 * s))) -
          2 / 3 * a * A * (5 * ((5 * s + 3) / (5 * s)) / 2 - 4 * u) *
            (7 * u - 4 * ((5 * s + 3) / (5 * s)))) :=
      hfloor hu_lo hu_hi
    have h1a_pos : 0 < 1 - a := by linarith
    have hmul_lt : (1 - a) * c_cond * ((5 * s + 3) / (5 * s) / 2) ^ 7 <
        7 * lam *
          (-(2 * ((s + 3) / (4 * s) - 1) * ((s + 3) / (4 * s) - (s + 3) / (4 * s))) -
            2 / 3 * a * A * (5 * ((5 * s + 3) / (5 * s)) / 2 - 4 * ((s + 3) / (4 * s))) *
              (7 * ((s + 3) / (4 * s)) - 4 * ((5 * s + 3) / (5 * s)))) := by
      have hden : 0 < 7 *
          (-(2 * ((s + 3) / (4 * s) - 1) * ((s + 3) / (4 * s) - (s + 3) / (4 * s))) -
            2 / 3 * a * A * (5 * ((5 * s + 3) / (5 * s)) / 2 - 4 * ((s + 3) / (4 * s))) *
              (7 * ((s + 3) / (4 * s)) - 4 * ((5 * s + 3) / (5 * s)))) := by positivity
      have h1 := (div_lt_iff₀ hden).mp hcut
      linarith
    have hdiv_lt : (1 - a) * (c_cond * ((5 * s + 3) / (5 * s) / 2) ^ 7 / (7 * lam)) <
        (-(2 * ((s + 3) / (4 * s) - 1) * ((s + 3) / (4 * s) - (s + 3) / (4 * s))) -
          2 / 3 * a * A * (5 * ((5 * s + 3) / (5 * s)) / 2 - 4 * ((s + 3) / (4 * s))) *
            (7 * ((s + 3) / (4 * s)) - 4 * ((5 * s + 3) / (5 * s)))) := by
      have hden : 0 < 7 * lam := by positivity
      have hrew : (1 - a) * (c_cond * ((5 * s + 3) / (5 * s) / 2) ^ 7 / (7 * lam)) =
          ((1 - a) * c_cond * ((5 * s + 3) / (5 * s) / 2) ^ 7) / (7 * lam) := by ring
      rw [hrew, div_lt_iff₀ hden]
      linarith
    have habs_le : |(1 - a) * Q_star| ≤
        (1 - a) * (c_cond * ((5 * s + 3) / (5 * s) / 2) ^ 7 / (7 * lam)) := by
      rw [abs_mul, abs_of_pos h1a_pos]
      exact mul_le_mul_of_nonneg_left hQ_bd h1a_pos.le
    have habs_eq : |(1 - a) * Q_star| =
        (-(2 * (u - 1) * (u - (s + 3) / (4 * s))) -
          2 / 3 * a * A * (5 * ((5 * s + 3) / (5 * s)) / 2 - 4 * u) *
            (7 * u - 4 * ((5 * s + 3) / (5 * s)))) := by
      rw [hcompat, abs_neg, abs_of_pos (lt_of_lt_of_le hCup_pos' hCu_ge)]
    linarith
  · exact ⟨by field_simp [hlam]; ring, by field_simp [hlam]; ring⟩
  · intro ha_ne hal_ne hu_ne hr_ne hD_ne
    set Dval := (8 * u ^ 2 - 5 * ((5 * s + 3) / (5 * s)) * u + 2 * (alpha * r ^ 2)) / 3
    set Nval := 3 * u ^ 2 * (2 * (u - 1) * (u - (s + 3) / (4 * s)) - (1 - a) * Q) +
      2 * a * A * alpha * r ^ 2 * (u * ((5 * s + 3) / (5 * s) - u) - 2 * alpha * r ^ 2)
    have hr5 : r ^ 5 ≠ 0 := pow_ne_zero 5 hr_ne
    have hr6 : r ^ 6 ≠ 0 := pow_ne_zero 6 hr_ne
    have hlam2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
    refine ⟨?_, ?_, ?_, rfl⟩
    · field_simp [ha_ne, hu_ne, hr5, hD_ne]; ring
    · field_simp [ha_ne, hal_ne, hr6]; ring
    · field_simp [ha_ne, hlam2]

/-! ## Section 2: H2a, Single-Grid H2b Witness & (MAC Threshold & 3-Point Cubic Cliff) -/

/-- Rational ceiling expression `3 / (tau (eps + H) (1 - eps^3))` representing the externally
established unit-cube MAC corner squared inf-sup upper bound (valid under matching axis widths
with `eps + H ≤ 1`, zero normal wall velocity, unit viscosity, and tangential wall penalty `tau`). -/
noncomputable def macCornerCeiling (eps H tau : ℝ) : ℝ :=
  3 / (tau * (eps + H) * (1 - eps ^ 3))

/-- Effective weak-wall Robin slip length `ell = 1 / tau - eps / 2` for tangential wall weight
`tau` on a boundary cell of width `eps`. -/
noncomputable def macRobinSlip (eps tau : ℝ) : ℝ :=
  1 / tau - eps / 2

/-- Three-component centered no-slip pressure gradient `(Gx, Gy, Gz)` evaluated at interior velocity
node `(i + 1, j + 1, k + 1)` (`i, j, k ∈ Fin 2`) on the uniform `3 x 3 x 3` cell (`4 x 4 x 4`
node) grid (unscaled by the uniform cell width `2 h_cell`, so vanishing is equivalent to lying in
the kernel of the centered gradient). -/
def centeredNoSlipGrad3x3x3 (p : Fin 4 → Fin 4 → Fin 4 → ℝ) (i j k : Fin 2) : ℝ × ℝ × ℝ :=
  (p ⟨i.1 + 2, by omega⟩ ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩ -
     p ⟨i.1, by omega⟩ ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩,
   p ⟨i.1 + 1, by omega⟩ ⟨j.1 + 2, by omega⟩ ⟨k.1 + 1, by omega⟩ -
     p ⟨i.1 + 1, by omega⟩ ⟨j.1, by omega⟩ ⟨k.1 + 1, by omega⟩,
   p ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩ -
     p ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ ⟨k.1, by omega⟩)

set_option maxHeartbeats 400000 in
/-- H2a, single coarse-grid H2b witness, and Scalar Algebra for the MAC Wall-Weight
Threshold Expression, Universal 3-Point Cubic-Cliff Obstruction, Naive 4-Point Cubic Cliff, and
`3 x 3 x 3` Coarse-Grid Hidden Null-Mode Witness:
1. Scalar algebra conditional on the externally established unit-cube MAC corner upper bound
   `beta_sq ≤ macCornerCeiling eps H tau` (the discrete MAC inf-sup inequality itself is external
   to this theorem and requires the grid/energy premises matching axis widths with `eps + H ≤ 1`,
   zero normal wall velocity, unit viscosity, and tangential wall penalty `tau`):
   - For any positive parameters `0 < eps < 1`, `0 < H`, `tau > 0`, `beta_sq > 0`,
     `beta_sq ≤ macCornerCeiling eps H tau ↔ tau ≤ 3 / (beta_sq * (eps + H) * (1 - eps^3))`
     (retaining the exact `(1 - eps^3)` factor);
   - Under the unit-cube corridor premise `eps + H ≤ 1` with `1 / 2 ≤ H` (so `eps ≤ 1 / 2` and
     `1 - eps^3 ≥ 7 / 8`), `beta_sq ≤ macCornerCeiling eps H tau` implies the explicit uniform
     upper bound `tau < 24 / (7 * beta_sq * H)`;
   - Strong-wall specialization `tau = 2 / eps`: zero Robin slip (`macRobinSlip eps (2 / eps) = 0`),
     exact ceiling `macCornerCeiling eps H (2 / eps) = 3 eps / (2 (eps + H) (1 - eps^3))`, and
     exact scalar inequality `macCornerCeiling eps H (2 / eps) < beta_sq ↔ 3 eps < 2 beta_sq (eps + H) (1 - eps^3)`;
   - Weak-wall specialization `tau = 2 / (eps + H)`: uniform ceiling expression
     `macCornerCeiling eps H (2 / (eps + H)) = 3 / (2 (1 - eps^3)) > 3 / 2`, paired with
     macroscopic Robin slip length `macRobinSlip eps (2 / (eps + H)) = H / 2`.
2. Pointwise universal 3-point slope-jump cubic-cliff lower bound (parameterized by arbitrary
   positive width-scaled diagonal slope-jump weights `M_1 = sigma_1 * (h + eps)`,
   `M_2 = sigma_2 * (2 * eps)`, `M_3 = sigma_3 * (2 * eps)` where `sigma_1, sigma_2, sigma_3 > 0`
   are the raw diagonal weights of the slope-jump form `J^T diag(sigma) J`, on a mesh starting at
   boundary origin `x_0` with four widths `(h, eps, eps, eps)` under trapezoidal nodal masses
   `W_{00} = h / 2`, `W_{11} = (h + eps) / 2`, `W_{22} = eps`, and boundary-local monomials
   `(x - x_0)^2`, `(x - x_0)^3`):
   - Exact telescoping identities `d_2 = M_1 / h + (h + eps) q_1 / 2 + eps q_2` and
     `r_2 = -(h - eps) M_1 / eps^2 + 3 h q_2 + 6 d_2`;
   - Whenever `0 < eps < h`, `2 M_1 / (h^3 (h + eps)) ≥ kappa`, and `|q_0|, |q_1|, |q_2| ≤ C h^2`:
     `-r_2 ≥ (kappa / 2) * h^3 * (h^2 - eps^2) / eps^2 - 9 C (h^3 + h^2 eps)`,
     specializing across the entire supercritical/critical regime `eps^2 ≤ h^5` to
     `-r_2 ≥ (kappa / 2) * (1 - eps^2 / h^2) - 9 C (h^3 + h^2 eps)`, at `eps = h^3` to
     `-r_2 ≥ kappa / (2 h) - (kappa / 2) h^3 - 9 C h^3 (1 + h^2)`, and at `eps^2 = h^5` to
     `-r_2 ≥ (kappa / 2) (1 - h^3) - 9 C (h^3 + h^2 eps)` (asymptotic convergence below `p = 5/2`
     is outside this pointwise lower-bound theorem).
3. Naive 4-point quadratic-null rescue `eta_i = (x_{i+3} - x_i)^7` on `(h, h^3, h^3, ...)`:
   `h^3 * (-(h + 2 h^3)^7 / ((h + h^3) h^9) + 729 h^9)` simplifies to
   `-(1 + 2 h^2)^7 / (1 + h^2) + 729 h^12` (converging to `-1`, worse `O(h^{-3})` blow-up).
4. Single `3 x 3 x 3` coarse-grid hidden null-mode witness
   `p(a, b, c) = (a/3 - 1/3)(a/3 - 2/3)(b/3 - 1/3)(b/3 - 2/3)`: proved to lie in the full
   three-component kernel `centeredNoSlipGrad3x3x3 p i j k = (0, 0, 0)` at all `8` interior nodes
   `(i, j, k) ∈ Fin 2 × Fin 2 × Fin 2`, while `p 0 0 0 = 4/81 ≠ 0 = p 1 1 0` (the general
   width-independent nullity `4(nx + ny + nz) + 4` of the centered tensor-product no-slip gradient
   is outside this theorem). -/
theorem mac_weight_and_universal_three_point_cubic_cliff
    (h eps H kappa C M1 M2 M3 : ℝ)
    (hh : 0 < h) (heps : 0 < eps) (helt : eps < h) (heps1 : eps < 1)
    (hH : 0 < H) (hkap : 0 < kappa) (hC : 0 < C) :
    -- (1) General MAC wall-weight threshold criterion, unit-cube O(1/(beta_sq H)) bound, and strong/weak specializations:
    ((∀ tau beta_sq : ℝ, 0 < tau → 0 < beta_sq →
       (beta_sq ≤ macCornerCeiling eps H tau ↔
         tau ≤ 3 / (beta_sq * (eps + H) * (1 - eps ^ 3)))) ∧
     (∀ tau beta_sq : ℝ, 0 < tau → 0 < beta_sq →
       eps + H ≤ 1 → 1 / 2 ≤ H →
       beta_sq ≤ macCornerCeiling eps H tau →
       tau < 24 / (7 * beta_sq * H)) ∧
     macRobinSlip eps (2 / eps) = 0 ∧
     macCornerCeiling eps H (2 / eps) = 3 * eps / (2 * (eps + H) * (1 - eps ^ 3)) ∧
     (∀ beta_sq : ℝ, 0 < beta_sq →
       (macCornerCeiling eps H (2 / eps) < beta_sq ↔
         3 * eps < 2 * beta_sq * (eps + H) * (1 - eps ^ 3))) ∧
     macCornerCeiling eps H (2 / (eps + H)) = 3 / (2 * (1 - eps ^ 3)) ∧
     (3 / 2 : ℝ) < macCornerCeiling eps H (2 / (eps + H)) ∧
     macRobinSlip eps (2 / (eps + H)) = H / 2) ∧
    -- (2) Universal 3-point telescoping identities and forced cubic cliff:
    (let d1 := (M2 - M1) / eps
     let d2 := (M3 - M2) / eps
     let q0 := 2 * M1 / h ^ 2
     let q1 := 2 * (d1 - M1 / h) / (h + eps)
     let q2 := (d2 - d1) / eps
     let r2 := ((2 * h + eps) * M1 - 2 * (3 * h + 3 * eps) * M2 + (3 * h + 6 * eps) * M3) / eps ^ 2
     d2 = M1 / h + (h + eps) * q1 / 2 + eps * q2 ∧
     r2 = -(h - eps) * M1 / eps ^ 2 + 3 * h * q2 + 6 * d2 ∧
     (kappa ≤ 2 * M1 / (h ^ 3 * (h + eps)) →
      |q0| ≤ C * h ^ 2 → |q1| ≤ C * h ^ 2 → |q2| ≤ C * h ^ 2 →
      (kappa / 2) * h ^ 3 * (h ^ 2 - eps ^ 2) / eps ^ 2 - 9 * C * (h ^ 3 + h ^ 2 * eps) ≤ -r2 ∧
      (eps ^ 2 ≤ h ^ 5 → (kappa / 2) * (1 - eps ^ 2 / h ^ 2) - 9 * C * (h ^ 3 + h ^ 2 * eps) ≤ -r2) ∧
      (eps = h ^ 3 → kappa / (2 * h) - (kappa / 2) * h ^ 3 - 9 * C * h ^ 3 * (1 + h ^ 2) ≤ -r2) ∧
      (eps ^ 2 = h ^ 5 → (kappa / 2) * (1 - h ^ 3) - 9 * C * (h ^ 3 + h ^ 2 * eps) ≤ -r2))) ∧
    -- (3) Naive 4-point cubic residual blow-up identity on (h, h^3, h^3, ...):
    (h ^ 3 * (-(h + 2 * h ^ 3) ^ 7 / ((h + h ^ 3) * (h ^ 3) ^ 3) + 729 * (h ^ 3) ^ 3) =
      -(1 + 2 * h ^ 2) ^ 7 / (1 + h ^ 2) + 729 * h ^ 12) ∧
    -- (4) Coarse 3x3x3 quadratic-null hidden null mode in full 3-component centered gradient kernel:
    (let qx := fun x : ℝ => (x - 1 / 3) * (x - 2 / 3)
     let p3 : Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b _ => qx ((a.1 : ℝ) / 3) * qx ((b.1 : ℝ) / 3)
     (∀ i j k : Fin 2, centeredNoSlipGrad3x3x3 p3 i j k = (0, 0, 0)) ∧
     p3 0 0 0 = 4 / 81 ∧ p3 1 1 0 = 0 ∧ p3 0 0 0 ≠ p3 1 1 0) := by
  have heh : h + eps ≠ 0 := by linarith
  have heH_pos : 0 < eps + H := by linarith
  have heH : eps + H ≠ 0 := heH_pos.ne'
  have h1e3_pos : 0 < 1 - eps ^ 3 := by
    have hlt1 : eps ^ 3 < 1 := by nlinarith [sq_nonneg eps]
    linarith
  have h1e3 : 1 - eps ^ 3 ≠ 0 := h1e3_pos.ne'
  have hmac :
      (∀ tau beta_sq : ℝ, 0 < tau → 0 < beta_sq →
        (beta_sq ≤ macCornerCeiling eps H tau ↔
          tau ≤ 3 / (beta_sq * (eps + H) * (1 - eps ^ 3)))) ∧
      (∀ tau beta_sq : ℝ, 0 < tau → 0 < beta_sq →
        eps + H ≤ 1 → 1 / 2 ≤ H →
        beta_sq ≤ macCornerCeiling eps H tau →
        tau < 24 / (7 * beta_sq * H)) ∧
      macRobinSlip eps (2 / eps) = 0 ∧
      macCornerCeiling eps H (2 / eps) = 3 * eps / (2 * (eps + H) * (1 - eps ^ 3)) ∧
      (∀ beta_sq : ℝ, 0 < beta_sq →
        (macCornerCeiling eps H (2 / eps) < beta_sq ↔
          3 * eps < 2 * beta_sq * (eps + H) * (1 - eps ^ 3))) ∧
      macCornerCeiling eps H (2 / (eps + H)) = 3 / (2 * (1 - eps ^ 3)) ∧
      (3 / 2 : ℝ) < macCornerCeiling eps H (2 / (eps + H)) ∧
      macRobinSlip eps (2 / (eps + H)) = H / 2 := by
    have hstrong : macCornerCeiling eps H (2 / eps) = 3 * eps / (2 * (eps + H) * (1 - eps ^ 3)) := by
      unfold macCornerCeiling
      field_simp [heps.ne', heH, h1e3]
    have hweak : macCornerCeiling eps H (2 / (eps + H)) = 3 / (2 * (1 - eps ^ 3)) := by
      unfold macCornerCeiling
      field_simp [heH, h1e3]
    have hthresh : ∀ tau beta_sq : ℝ, 0 < tau → 0 < beta_sq →
        (beta_sq ≤ macCornerCeiling eps H tau ↔
          tau ≤ 3 / (beta_sq * (eps + H) * (1 - eps ^ 3))) := by
      intro tau beta_sq htau hbeta
      unfold macCornerCeiling
      have hd1 : 0 < tau * (eps + H) * (1 - eps ^ 3) := by positivity
      have hd2 : 0 < beta_sq * (eps + H) * (1 - eps ^ 3) := by positivity
      rw [le_div_iff₀ hd1, le_div_iff₀ hd2]
      constructor <;> intro hle <;> nlinarith
    refine ⟨hthresh, ?_, ?_, hstrong, ?_, hweak, ?_, ?_⟩
    · intro tau beta_sq htau hbeta hcube hH_half hceil
      have htau_le := (hthresh tau beta_sq htau hbeta).mp hceil
      have heps_half : eps ≤ 1 / 2 := by linarith
      have heps3_le : eps ^ 3 ≤ 1 / 8 := by nlinarith [sq_nonneg eps]
      have h1e3_ge : 7 / 8 ≤ 1 - eps ^ 3 := by linarith
      have hden_lt : (7 / 8 : ℝ) * (beta_sq * H) < beta_sq * (eps + H) * (1 - eps ^ 3) := by
        have h1 : beta_sq * H < beta_sq * (eps + H) := by nlinarith
        nlinarith [mul_pos hbeta hH]
      have hdiv_lt : 3 / (beta_sq * (eps + H) * (1 - eps ^ 3)) < 24 / (7 * beta_sq * H) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith
      exact lt_of_le_of_lt htau_le hdiv_lt
    · unfold macRobinSlip
      field_simp [heps.ne']
      ring
    · intro beta_sq hbeta
      rw [hstrong]
      have hd : 0 < 2 * (eps + H) * (1 - eps ^ 3) := by positivity
      rw [div_lt_iff₀ hd]
      constructor <;> intro hlt <;> nlinarith
    · rw [hweak]
      have hd : 0 < 2 * (1 - eps ^ 3) := by positivity
      rw [div_lt_div_iff₀ (by norm_num) hd]
      have he3_pos : 0 < eps ^ 3 := by positivity
      linarith
    · unfold macRobinSlip
      field_simp [heH]
      ring
  refine ⟨hmac, ?_, ?_, ?_⟩
  · dsimp only
    have hd2 : (M3 - M2) / eps = M1 / h + (h + eps) * (2 * ((M2 - M1) / eps - M1 / h) / (h + eps)) / 2 +
        eps * (((M3 - M2) / eps - (M2 - M1) / eps) / eps) := by
      field_simp [hh.ne', heps.ne', heh]
      ring
    have hr2 : ((2 * h + eps) * M1 - 2 * (3 * h + 3 * eps) * M2 + (3 * h + 6 * eps) * M3) / eps ^ 2 =
        -(h - eps) * M1 / eps ^ 2 +
        3 * h * (((M3 - M2) / eps - (M2 - M1) / eps) / eps) +
        6 * ((M3 - M2) / eps) := by
      field_simp [heps.ne']
      ring
    refine ⟨hd2, hr2, ?_⟩
    intro hcoerc hq0 hq1 hq2
    have hM1_lo : kappa * h ^ 3 * (h + eps) / 2 ≤ M1 := by
      have h1 := mul_le_mul_of_nonneg_right hcoerc (by positivity : (0 : ℝ) ≤ h ^ 3 * (h + eps))
      have hcancel : 2 * M1 / (h ^ 3 * (h + eps)) * (h ^ 3 * (h + eps)) = 2 * M1 := by
        field_simp [hh.ne', heh]
      linarith
    have hM1_hi : |M1| ≤ C * h ^ 4 / 2 := by
      have hq0_eq : |2 * M1 / h ^ 2| = 2 * |M1| / h ^ 2 := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by positivity : (0 : ℝ) < h ^ 2)]
      rw [hq0_eq] at hq0
      have h1 := mul_le_mul_of_nonneg_right hq0 (by positivity : (0 : ℝ) ≤ h ^ 2)
      have hcancel : 2 * |M1| / h ^ 2 * h ^ 2 = 2 * |M1| := by field_simp [hh.ne']
      linarith
    have hd2_bd : |(M3 - M2) / eps| ≤ C * h ^ 3 + (3 / 2) * C * h ^ 2 * eps := by
      rw [hd2]
      have ht1 : |M1 / h| ≤ C * h ^ 3 / 2 := by
        rw [abs_div, abs_of_pos hh]
        have h1 := div_le_div_of_nonneg_right hM1_hi hh.le
        have hsimp : C * h ^ 4 / 2 / h = C * h ^ 3 / 2 := by field_simp [hh.ne']
        linarith
      have ht2 : |(h + eps) * (2 * ((M2 - M1) / eps - M1 / h) / (h + eps)) / 2| ≤
          (h + eps) / 2 * (C * h ^ 2) := by
        have hrew : (h + eps) * (2 * ((M2 - M1) / eps - M1 / h) / (h + eps)) / 2 =
            ((h + eps) / 2) * (2 * ((M2 - M1) / eps - M1 / h) / (h + eps)) := by ring
        rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (h + eps) / 2)]
        exact mul_le_mul_of_nonneg_left hq1 (by positivity)
      have ht3 : |eps * (((M3 - M2) / eps - (M2 - M1) / eps) / eps)| ≤ eps * (C * h ^ 2) := by
        rw [abs_mul, abs_of_pos heps]
        exact mul_le_mul_of_nonneg_left hq2 heps.le
      have htri : |M1 / h + (h + eps) * (2 * ((M2 - M1) / eps - M1 / h) / (h + eps)) / 2 +
          eps * (((M3 - M2) / eps - (M2 - M1) / eps) / eps)| ≤
          |M1 / h| + |(h + eps) * (2 * ((M2 - M1) / eps - M1 / h) / (h + eps)) / 2| +
          |eps * (((M3 - M2) / eps - (M2 - M1) / eps) / eps)| :=
        le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
      linarith
    have hrem_bd : |3 * h * (((M3 - M2) / eps - (M2 - M1) / eps) / eps) + 6 * ((M3 - M2) / eps)| ≤
        9 * C * (h ^ 3 + h ^ 2 * eps) := by
      have ha1 : |3 * h * (((M3 - M2) / eps - (M2 - M1) / eps) / eps)| ≤ 3 * h * (C * h ^ 2) := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * h)]
        exact mul_le_mul_of_nonneg_left hq2 (by positivity)
      have ha2 : |6 * ((M3 - M2) / eps)| ≤ 6 * (C * h ^ 3 + (3 / 2) * C * h ^ 2 * eps) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        exact mul_le_mul_of_nonneg_left hd2_bd (by norm_num)
      have htri : |3 * h * (((M3 - M2) / eps - (M2 - M1) / eps) / eps) + 6 * ((M3 - M2) / eps)| ≤
          |3 * h * (((M3 - M2) / eps - (M2 - M1) / eps) / eps)| + |6 * ((M3 - M2) / eps)| :=
        abs_add_le _ _
      linarith
    have hrem_upper : 3 * h * (((M3 - M2) / eps - (M2 - M1) / eps) / eps) + 6 * ((M3 - M2) / eps) ≤
        9 * C * (h ^ 3 + h ^ 2 * eps) := le_trans (le_abs_self _) hrem_bd
    have hlead_lo : (kappa / 2) * h ^ 3 * (h ^ 2 - eps ^ 2) / eps ^ 2 ≤ (h - eps) * M1 / eps ^ 2 := by
      have hfac : (kappa / 2) * h ^ 3 * (h ^ 2 - eps ^ 2) / eps ^ 2 =
          (h - eps) * (kappa * h ^ 3 * (h + eps) / 2) / eps ^ 2 := by ring
      rw [hfac]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM1_lo (by linarith)) (by positivity)
    have hmain' : (kappa / 2) * h ^ 3 * (h ^ 2 - eps ^ 2) / eps ^ 2 - 9 * C * (h ^ 3 + h ^ 2 * eps) ≤
        -(((2 * h + eps) * M1 - 2 * (3 * h + 3 * eps) * M2 + (3 * h + 6 * eps) * M3) / eps ^ 2) := by
      rw [hr2]
      have hneg :
          -(-(h - eps) * M1 / eps ^ 2 +
            3 * h * (((M3 - M2) / eps - (M2 - M1) / eps) / eps) + 6 * ((M3 - M2) / eps)) =
          (h - eps) * M1 / eps ^ 2 -
            (3 * h * (((M3 - M2) / eps - (M2 - M1) / eps) / eps) + 6 * ((M3 - M2) / eps)) := by ring
      linarith
    refine ⟨hmain', ?_, ?_, ?_⟩
    · intro hle5
      have hfactor : (kappa / 2) * (1 - eps ^ 2 / h ^ 2) ≤ (kappa / 2) * h ^ 3 * (h ^ 2 - eps ^ 2) / eps ^ 2 := by
        have hrew : (kappa / 2) * (1 - eps ^ 2 / h ^ 2) =
            (kappa / 2) * (h ^ 2 - eps ^ 2) / h ^ 2 := by field_simp [hh.ne']
        have hdiff_nn : 0 ≤ h ^ 2 - eps ^ 2 := by nlinarith
        rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (kappa / 2) * (h ^ 2 - eps ^ 2) * eps ^ 2 ≤
            (kappa / 2) * (h ^ 2 - eps ^ 2) * h ^ 5 :=
          mul_le_mul_of_nonneg_left hle5 (mul_nonneg (by positivity) hdiff_nn)
        linarith
      linarith
    · intro he3
      have hspec : (kappa / 2) * h ^ 3 * (h ^ 2 - eps ^ 2) / eps ^ 2 - 9 * C * (h ^ 3 + h ^ 2 * eps) =
          kappa / (2 * h) - (kappa / 2) * h ^ 3 - 9 * C * h ^ 3 * (1 + h ^ 2) := by
        rw [he3]
        field_simp [hh.ne']
      linarith
    · intro he25
      have hspec : (kappa / 2) * h ^ 3 * (h ^ 2 - eps ^ 2) / eps ^ 2 = (kappa / 2) * (1 - h ^ 3) := by
        rw [he25]
        field_simp [hh.ne']
      linarith
  · have h1 : 1 + h ^ 2 ≠ 0 := by positivity
    have h2 : h + h ^ 3 ≠ 0 := by positivity
    field_simp [hh.ne', h1, h2]
  · dsimp only
    refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [centeredNoSlipGrad3x3x3, Prod.mk.injEq] <;>
      norm_num

/-! ## Section 3: & (Exact Sextic Endpoint-Repair Uniqueness & Elimination) -/

/-- Endpoint-repair sextic polynomial `P(C) = 9 C^6 - 54 C^5 - 63 C^4 + 36 C^3 - 9 C^2 - 6 C - 1`. -/
def repairSextic (C : ℝ) : ℝ :=
  9 * C ^ 6 - 54 * C ^ 5 - 63 * C ^ 4 + 36 * C ^ 3 - 9 * C ^ 2 - 6 * C - 1

private lemma endpoint_repair_moment_elim
    (d x1 x3 : ℝ)
    (hfd : 8 * d ^ 6 - 12 * d ^ 4 - 32 * d ^ 3 + 90 * d ^ 2 - 48 * d + 5 = 0)
    (hden : 2 * d ^ 2 - 1 ≠ 0) :
    let x2 := -(2 * d ^ 3 - 3 * d + 2) / (3 * (2 * d ^ 2 - 1))
    let s := d + x2
    let p0 := d ^ 2 / 2 + d * x2 - 1 / 4
    s ^ 2 - 4 * p0 = 2 * (2 * d - 1) ^ 2 / (2 * d ^ 2 - 1) ^ 2 ∧
    (x1 + x3 = s → x1 * x3 = p0 →
      x1 - x2 + x3 = d ∧
      x1 ^ 2 - x2 ^ 2 + x3 ^ 2 = 1 / 2 ∧
      x1 ^ 3 - x2 ^ 3 + x3 ^ 3 = 1 / 2 ∧
      x1 ^ 4 - x2 ^ 4 + x3 ^ 4 = 1 / 2) := by
  dsimp only
  set y := -(2 * d ^ 3 - 3 * d + 2) / (3 * (2 * d ^ 2 - 1))
  have hD_ne : 3 * (2 * d ^ 2 - 1) ≠ 0 := mul_ne_zero (by norm_num) hden
  have hy_clear : y * (3 * (2 * d ^ 2 - 1)) = -(2 * d ^ 3 - 3 * d + 2) := by
    dsimp only [y]
    field_simp [hden]
  have hterm : 2 * (2 * d - 1) ^ 2 / (2 * d ^ 2 - 1) ^ 2 * (3 * (2 * d ^ 2 - 1)) ^ 2 =
      18 * (2 * d - 1) ^ 2 := by
    have hsq_ne : (2 * d ^ 2 - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hden
    field_simp [hsq_ne]
    ring
  have hdisc_mul :
      ((d + y) ^ 2 - 4 * (d ^ 2 / 2 + d * y - 1 / 4) - 2 * (2 * d - 1) ^ 2 / (2 * d ^ 2 - 1) ^ 2) *
        (3 * (2 * d ^ 2 - 1)) ^ 2 =
      -(8 * d ^ 6 - 12 * d ^ 4 - 32 * d ^ 3 + 90 * d ^ 2 - 48 * d + 5) := by
    calc
      ((d + y) ^ 2 - 4 * (d ^ 2 / 2 + d * y - 1 / 4) - 2 * (2 * d - 1) ^ 2 / (2 * d ^ 2 - 1) ^ 2) *
          (3 * (2 * d ^ 2 - 1)) ^ 2
          = ((d + y) ^ 2 - 4 * (d ^ 2 / 2 + d * y - 1 / 4)) * (3 * (2 * d ^ 2 - 1)) ^ 2 -
            2 * (2 * d - 1) ^ 2 / (2 * d ^ 2 - 1) ^ 2 * (3 * (2 * d ^ 2 - 1)) ^ 2 := by ring
      _ = (y * (3 * (2 * d ^ 2 - 1))) ^ 2 -
            2 * d * (3 * (2 * d ^ 2 - 1)) * (y * (3 * (2 * d ^ 2 - 1))) +
            (1 - d ^ 2) * (3 * (2 * d ^ 2 - 1)) ^ 2 - 18 * (2 * d - 1) ^ 2 := by
            rw [hterm]
            ring
      _ = (-(2 * d ^ 3 - 3 * d + 2)) ^ 2 -
            2 * d * (3 * (2 * d ^ 2 - 1)) * (-(2 * d ^ 3 - 3 * d + 2)) +
            (1 - d ^ 2) * (3 * (2 * d ^ 2 - 1)) ^ 2 - 18 * (2 * d - 1) ^ 2 := by rw [hy_clear]
      _ = -(8 * d ^ 6 - 12 * d ^ 4 - 32 * d ^ 3 + 90 * d ^ 2 - 48 * d + 5) := by ring
  rw [hfd, neg_zero] at hdisc_mul
  have hdisc_zero : (d + y) ^ 2 - 4 * (d ^ 2 / 2 + d * y - 1 / 4) -
      2 * (2 * d - 1) ^ 2 / (2 * d ^ 2 - 1) ^ 2 = 0 :=
    (mul_eq_zero.mp hdisc_mul).resolve_right (pow_ne_zero 2 hD_ne)
  refine ⟨by linarith only [hdisc_zero], ?_⟩
  intro hsum hprod
  have hpow2 : x1 ^ 2 - y ^ 2 + x3 ^ 2 = (x1 + x3) ^ 2 - 2 * (x1 * x3) - y ^ 2 := by ring
  have hpow3 : x1 ^ 3 - y ^ 3 + x3 ^ 3 = (x1 + x3) ^ 3 - 3 * (x1 * x3) * (x1 + x3) - y ^ 3 := by ring
  have hpow4 : x1 ^ 4 - y ^ 4 + x3 ^ 4 =
      (x1 + x3) ^ 4 - 4 * (x1 * x3) * (x1 + x3) ^ 2 + 2 * (x1 * x3) ^ 2 - y ^ 4 := by ring
  refine ⟨by linarith only [hsum], ?_, ?_, ?_⟩
  · rw [hpow2, hsum, hprod]; ring
  · rw [hpow3, hsum, hprod]
    have h3_mul : ((d + y) ^ 3 - 3 * (d ^ 2 / 2 + d * y - 1 / 4) * (d + y) - y ^ 3 - 1 / 2) *
        (3 * (2 * d ^ 2 - 1)) = 0 := by
      calc
        ((d + y) ^ 3 - 3 * (d ^ 2 / 2 + d * y - 1 / 4) * (d + y) - y ^ 3 - 1 / 2) *
            (3 * (2 * d ^ 2 - 1))
            = (3 / 4) * (1 - 2 * d ^ 2) * (y * (3 * (2 * d ^ 2 - 1))) +
              (-d ^ 3 / 2 + 3 * d / 4 - 1 / 2) * (3 * (2 * d ^ 2 - 1)) := by ring
        _ = (3 / 4) * (1 - 2 * d ^ 2) * (-(2 * d ^ 3 - 3 * d + 2)) +
              (-d ^ 3 / 2 + 3 * d / 4 - 1 / 2) * (3 * (2 * d ^ 2 - 1)) := by rw [hy_clear]
        _ = 0 := by ring
    have h3_zero := (mul_eq_zero.mp h3_mul).resolve_right hD_ne
    linarith only [h3_zero]
  · rw [hpow4, hsum, hprod]
    have hres_mul :
        ((d + y) ^ 4 - 4 * (d ^ 2 / 2 + d * y - 1 / 4) * (d + y) ^ 2 +
          2 * (d ^ 2 / 2 + d * y - 1 / 4) ^ 2 - y ^ 4 - 1 / 2) * (3 * (2 * d ^ 2 - 1)) ^ 2 =
        -(2 * d ^ 2 - 1) * (8 * d ^ 6 - 12 * d ^ 4 - 32 * d ^ 3 + 90 * d ^ 2 - 48 * d + 5) / 8 := by
      calc
        ((d + y) ^ 4 - 4 * (d ^ 2 / 2 + d * y - 1 / 4) * (d + y) ^ 2 +
            2 * (d ^ 2 / 2 + d * y - 1 / 4) ^ 2 - y ^ 4 - 1 / 2) * (3 * (2 * d ^ 2 - 1)) ^ 2
            = -(2 * d ^ 2 - 1) * (y * (3 * (2 * d ^ 2 - 1))) ^ 2 -
              d * (2 * d ^ 2 - 1) * (3 * (2 * d ^ 2 - 1)) * (y * (3 * (2 * d ^ 2 - 1))) +
              (-d ^ 4 / 2 + d ^ 2 / 2 - 3 / 8) * (3 * (2 * d ^ 2 - 1)) ^ 2 := by ring
        _ = -(2 * d ^ 2 - 1) * (-(2 * d ^ 3 - 3 * d + 2)) ^ 2 -
              d * (2 * d ^ 2 - 1) * (3 * (2 * d ^ 2 - 1)) * (-(2 * d ^ 3 - 3 * d + 2)) +
              (-d ^ 4 / 2 + d ^ 2 / 2 - 3 / 8) * (3 * (2 * d ^ 2 - 1)) ^ 2 := by rw [hy_clear]
        _ = -(2 * d ^ 2 - 1) * (8 * d ^ 6 - 12 * d ^ 4 - 32 * d ^ 3 + 90 * d ^ 2 - 48 * d + 5) / 8 := by ring
    rw [hfd, mul_zero, zero_div] at hres_mul
    have hzero := (mul_eq_zero.mp hres_mul).resolve_right (pow_ne_zero 2 hD_ne)
    linarith only [hzero]

private lemma endpoint_repair_dual_cubic_optimality
    (C d x1 x2 x3 : ℝ)
    (hC_pos : 0 < C)
    (h2d1_eq : 2 * d - 1 = 1 / C)
    (hx1_pos : 0 < x1) (hx12 : x1 < x2) (hx23 : x2 < x3) (hx31 : x3 < 1)
    (hm1 : x1 - x2 + x3 = d)
    (hm2 : x1 ^ 2 - x2 ^ 2 + x3 ^ 2 = 1 / 2)
    (hm3 : x1 ^ 3 - x2 ^ 3 + x3 ^ 3 = 1 / 2)
    (hm4 : x1 ^ 4 - x2 ^ 4 + x3 ^ 4 = 1 / 2) :
    let pstar := fun t : ℝ => (1 - t / x1) * (1 - t / x2) * (1 - t / x3)
    (∫ t in (0 : ℝ)..1, |pstar t|) = 1 / C ∧
    (∀ (u : ℝ → ℝ) (M : ℝ),
      IntervalIntegrable u MeasureTheory.volume 0 1 →
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1), |u t| ≤ M) →
      (∫ t in (0 : ℝ)..1, u t) = -1 →
      (∫ t in (0 : ℝ)..1, t * u t) = 0 →
      (∫ t in (0 : ℝ)..1, t ^ 2 * u t) = 0 →
      (∫ t in (0 : ℝ)..1, t ^ 3 * u t) = 0 →
      C ≤ M) := by
  dsimp only
  set pstar : ℝ → ℝ := fun t => (1 - t / x1) * (1 - t / x2) * (1 - t / x3)
  set c1 : ℝ := -(1 / x1 + 1 / x2 + 1 / x3)
  set c2 : ℝ := 1 / (x1 * x2) + 1 / (x1 * x3) + 1 / (x2 * x3)
  set c3 : ℝ := -(1 / (x1 * x2 * x3))
  set P : ℝ → ℝ := fun t => t + c1 * t ^ 2 / 2 + c2 * t ^ 3 / 3 + c3 * t ^ 4 / 4
  have hx2_pos : 0 < x2 := lt_trans hx1_pos hx12
  have hx3_pos : 0 < x3 := lt_trans hx2_pos hx23
  have hpstar_exp : ∀ t : ℝ, pstar t = 1 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 := by
    intro t
    dsimp only [pstar, c1, c2, c3]
    field_simp [hx1_pos.ne', hx2_pos.ne', hx3_pos.ne']
    ring
  have hP_deriv : ∀ t : ℝ, HasDerivAt P (pstar t) t := by
    intro t
    rw [hpstar_exp t]
    unfold P
    have h1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun s : ℝ => c1 * s ^ 2 / 2) (c1 * t) t :=
      (((hasDerivAt_pow 2 t).const_mul c1).div_const 2).congr_deriv (by norm_num; ring)
    have h3 : HasDerivAt (fun s : ℝ => c2 * s ^ 3 / 3) (c2 * t ^ 2) t :=
      (((hasDerivAt_pow 3 t).const_mul c2).div_const 3).congr_deriv (by norm_num; ring)
    have h4 : HasDerivAt (fun s : ℝ => c3 * s ^ 4 / 4) (c3 * t ^ 3) t :=
      (((hasDerivAt_pow 4 t).const_mul c3).div_const 4).congr_deriv (by norm_num; ring)
    exact ((h1.add h2).add h3).add h4
  have hp_cont : Continuous pstar := by unfold pstar; fun_prop
  have hpabs_cont : Continuous (fun t => |pstar t|) := hp_cont.abs
  have hsub_nn : ∀ a t : ℝ, 0 < a → t ≤ a → 0 ≤ 1 - t / a := fun a t ha hta => by
    rw [sub_nonneg, div_le_one ha]; exact hta
  have hsub_np : ∀ a t : ℝ, 0 < a → a ≤ t → 1 - t / a ≤ 0 := fun a t ha hat => by
    rw [sub_nonpos, one_le_div ha]; exact hat
  have hint_seg : ∀ a b : ℝ, (∫ t in a..b, pstar t) = P b - P a := fun a b =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hP_deriv t) (hp_cont.intervalIntegrable a b)
  have hseg1 : (∫ t in (0 : ℝ)..x1, |pstar t|) = P x1 - P 0 := by
    rw [← hint_seg 0 x1]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx1_pos.le] at ht
    exact abs_of_nonneg (mul_nonneg
      (mul_nonneg (hsub_nn x1 t hx1_pos ht.2) (hsub_nn x2 t hx2_pos (le_trans ht.2 hx12.le)))
      (hsub_nn x3 t hx3_pos (le_trans ht.2 (le_trans hx12.le hx23.le))))
  have hseg2 : (∫ t in x1..x2, |pstar t|) = -(P x2 - P x1) := by
    rw [← hint_seg x1 x2, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx12.le] at ht
    exact abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (hsub_np x1 t hx1_pos ht.1) (hsub_nn x2 t hx2_pos ht.2))
      (hsub_nn x3 t hx3_pos (le_trans ht.2 hx23.le)))
  have hseg3 : (∫ t in x2..x3, |pstar t|) = P x3 - P x2 := by
    rw [← hint_seg x2 x3]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx23.le] at ht
    exact abs_of_nonneg (mul_nonneg
      (mul_nonneg_of_nonpos_of_nonpos
        (hsub_np x1 t hx1_pos (le_trans hx12.le ht.1))
        (hsub_np x2 t hx2_pos ht.1))
      (hsub_nn x3 t hx3_pos ht.2))
  have hseg4 : (∫ t in x3..1, |pstar t|) = -(P 1 - P x3) := by
    rw [← hint_seg x3 1, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx31.le] at ht
    exact abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos
        (hsub_np x1 t hx1_pos (le_trans (le_trans hx12.le hx23.le) ht.1))
        (hsub_np x2 t hx2_pos (le_trans hx23.le ht.1)))
      (hsub_np x3 t hx3_pos ht.1))
  have hL1_norm : (∫ t in (0 : ℝ)..1, |pstar t|) = 1 / C := by
    have h02 := intervalIntegral.integral_add_adjacent_intervals
      (hpabs_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 x1)
      (hpabs_cont.intervalIntegrable (μ := MeasureTheory.volume) x1 x2)
    have h03 := intervalIntegral.integral_add_adjacent_intervals
      (hpabs_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 x2)
      (hpabs_cont.intervalIntegrable (μ := MeasureTheory.volume) x2 x3)
    have h01 := intervalIntegral.integral_add_adjacent_intervals
      (hpabs_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 x3)
      (hpabs_cont.intervalIntegrable (μ := MeasureTheory.volume) x3 1)
    have hsum_int :
        (∫ t in (0 : ℝ)..1, |pstar t|) =
        (P x1 - P 0) - (P x2 - P x1) + (P x3 - P x2) - (P 1 - P x3) := by
      linarith only [h02, h03, h01, hseg1, hseg2, hseg3, hseg4]
    have halt_id :
        (P x1 - P 0) - (P x2 - P x1) + (P x3 - P x2) - (P 1 - P x3) =
        2 * (x1 - x2 + x3) - 1 +
        c1 * (x1 ^ 2 - x2 ^ 2 + x3 ^ 2 - 1 / 2) +
        (2 / 3) * c2 * (x1 ^ 3 - x2 ^ 3 + x3 ^ 3 - 1 / 2) +
        (1 / 2) * c3 * (x1 ^ 4 - x2 ^ 4 + x3 ^ 4 - 1 / 2) := by
      dsimp only [P]; ring
    rw [hsum_int, halt_id, hm1, hm2, hm3, hm4, h2d1_eq]
    ring
  refine ⟨hL1_norm, ?_⟩
  intro u M hu hbd hm0 hu1 hu2 hu3
  have hpu_int : IntervalIntegrable (fun t => pstar t * u t) MeasureTheory.volume 0 1 :=
    hu.continuousOn_mul hp_cont.continuousOn
  have h1_int : IntervalIntegrable (fun t => t * u t) MeasureTheory.volume 0 1 :=
    hu.continuousOn_mul (continuous_id.continuousOn)
  have h2_int : IntervalIntegrable (fun t => t ^ 2 * u t) MeasureTheory.volume 0 1 :=
    hu.continuousOn_mul ((continuous_pow 2).continuousOn)
  have h3_int : IntervalIntegrable (fun t => t ^ 3 * u t) MeasureTheory.volume 0 1 :=
    hu.continuousOn_mul ((continuous_pow 3).continuousOn)
  have hpair : (∫ t in (0 : ℝ)..1, pstar t * u t) = -1 := by
    have hfn : (fun t => pstar t * u t) =
        fun t => ((u t + c1 * (t * u t)) + c2 * (t ^ 2 * u t)) + c3 * (t ^ 3 * u t) := by
      ext t; rw [hpstar_exp t]; ring
    rw [hfn,
        intervalIntegral.integral_add ((hu.add (h1_int.const_mul c1)).add (h2_int.const_mul c2))
          (h3_int.const_mul c3),
        intervalIntegral.integral_add (hu.add (h1_int.const_mul c1)) (h2_int.const_mul c2),
        intervalIntegral.integral_add hu (h1_int.const_mul c1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hm0, hu1, hu2, hu3]
    ring
  have hmono :
      (∫ t in (0 : ℝ)..1, -(M * |pstar t|)) ≤ ∫ t in (0 : ℝ)..1, pstar t * u t := by
    apply intervalIntegral.integral_mono_ae_restrict (by norm_num)
      ((hpabs_cont.const_mul M).neg.intervalIntegrable 0 1) hpu_int
    filter_upwards [hbd] with t ht
    have habs_le : -(pstar t * u t) ≤ M * |pstar t| := by
      calc
        -(pstar t * u t) ≤ |-(pstar t * u t)| := le_abs_self _
        _ = |pstar t| * |u t| := by rw [abs_neg, abs_mul]
        _ ≤ |pstar t| * M := mul_le_mul_of_nonneg_left ht (abs_nonneg _)
        _ = M * |pstar t| := by ring
    linarith only [habs_le]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, hL1_norm, hpair] at hmono
  have h1_le : 1 ≤ M * (1 / C) := by linarith only [hmono]
  have hmul := mul_le_mul_of_nonneg_right h1_le hC_pos.le
  have hcancel : M * (1 / C) * C = M := by field_simp [hC_pos.ne']
  linarith only [hmul, hcancel]

/-- Four-piece bang-bang endpoint-repair competitor on `[0, 1]` taking values `-C, +C, -C, +C`
on `(0, x1], (x1, x2], (x2, x3], (x3, 1]` (matching `Set.uIoc` pointwise on every subinterval). -/
noncomputable def bangBangRepair (C x1 x2 x3 t : ℝ) : ℝ :=
  if t ≤ x1 then -C else if t ≤ x2 then C else if t ≤ x3 then -C else C

private lemma endpoint_repair_primal_attainment
    (C d x1 x2 x3 : ℝ)
    (hC_pos : 0 < C)
    (h2d1_eq : 2 * d - 1 = 1 / C)
    (hx1_pos : 0 < x1) (hx12 : x1 < x2) (hx23 : x2 < x3) (hx31 : x3 < 1)
    (hm1 : x1 - x2 + x3 = d)
    (hm2 : x1 ^ 2 - x2 ^ 2 + x3 ^ 2 = 1 / 2)
    (hm3 : x1 ^ 3 - x2 ^ 3 + x3 ^ 3 = 1 / 2)
    (hm4 : x1 ^ 4 - x2 ^ 4 + x3 ^ 4 = 1 / 2) :
    let vstar := bangBangRepair C x1 x2 x3
    IntervalIntegrable vstar MeasureTheory.volume 0 1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, |vstar t| ≤ C) ∧
    (∫ t in (0 : ℝ)..1, vstar t) = -1 ∧
    (∫ t in (0 : ℝ)..1, t * vstar t) = 0 ∧
    (∫ t in (0 : ℝ)..1, t ^ 2 * vstar t) = 0 ∧
    (∫ t in (0 : ℝ)..1, t ^ 3 * vstar t) = 0 := by
  dsimp only
  set vstar : ℝ → ℝ := bangBangRepair C x1 x2 x3
  have heq1 : Set.EqOn (fun _ : ℝ => -C) vstar (Set.uIoc 0 x1) := by
    intro t ht
    rw [Set.uIoc_of_le hx1_pos.le] at ht
    simp [vstar, bangBangRepair, ht.2]
  have heq2 : Set.EqOn (fun _ : ℝ => C) vstar (Set.uIoc x1 x2) := by
    intro t ht
    rw [Set.uIoc_of_le hx12.le] at ht
    have hnot1 : ¬ t ≤ x1 := not_le.mpr ht.1
    simp [vstar, bangBangRepair, hnot1, ht.2]
  have heq3 : Set.EqOn (fun _ : ℝ => -C) vstar (Set.uIoc x2 x3) := by
    intro t ht
    rw [Set.uIoc_of_le hx23.le] at ht
    have hnot1 : ¬ t ≤ x1 := not_le.mpr (lt_trans hx12 ht.1)
    have hnot2 : ¬ t ≤ x2 := not_le.mpr ht.1
    simp [vstar, bangBangRepair, hnot1, hnot2, ht.2]
  have heq4 : Set.EqOn (fun _ : ℝ => C) vstar (Set.uIoc x3 1) := by
    intro t ht
    rw [Set.uIoc_of_le hx31.le] at ht
    have hnot1 : ¬ t ≤ x1 := not_le.mpr (lt_trans (lt_trans hx12 hx23) ht.1)
    have hnot2 : ¬ t ≤ x2 := not_le.mpr (lt_trans hx23 ht.1)
    have hnot3 : ¬ t ≤ x3 := not_le.mpr ht.1
    simp [vstar, bangBangRepair, hnot1, hnot2, hnot3]
  have hint1 : IntervalIntegrable vstar MeasureTheory.volume 0 x1 :=
    (intervalIntegrable_const (μ := MeasureTheory.volume)).congr heq1
  have hint2 : IntervalIntegrable vstar MeasureTheory.volume x1 x2 :=
    (intervalIntegrable_const (μ := MeasureTheory.volume)).congr heq2
  have hint3 : IntervalIntegrable vstar MeasureTheory.volume x2 x3 :=
    (intervalIntegrable_const (μ := MeasureTheory.volume)).congr heq3
  have hint4 : IntervalIntegrable vstar MeasureTheory.volume x3 1 :=
    (intervalIntegrable_const (μ := MeasureTheory.volume)).congr heq4
  have hint02 : IntervalIntegrable vstar MeasureTheory.volume 0 x2 := hint1.trans hint2
  have hint03 : IntervalIntegrable vstar MeasureTheory.volume 0 x3 := hint02.trans hint3
  have hint01 : IntervalIntegrable vstar MeasureTheory.volume 0 1 := hint03.trans hint4
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |vstar t| ≤ C := by
    intro t _
    dsimp only [vstar, bangBangRepair]
    split_ifs <;> simp [abs_of_pos hC_pos]
  -- Helper: for any continuous weight g and antiderivative G (G' = g), ∫_0^1 g(t) vstar(t) dt
  -- equals the exact alternating antiderivative sum with slopes (-C, +C, -C, +C).
  have hmoment_eval : ∀ (g G : ℝ → ℝ), Continuous g → (∀ t : ℝ, HasDerivAt G (g t) t) →
      (∫ t in (0 : ℝ)..1, g t * vstar t) =
        (-C) * (G x1 - G 0) + C * (G x2 - G x1) + (-C) * (G x3 - G x2) + C * (G 1 - G x3) := by
    intro g G hg hG
    have hgi1 : IntervalIntegrable (fun t => g t * vstar t) MeasureTheory.volume 0 x1 :=
      hint1.continuousOn_mul hg.continuousOn
    have hgi2 : IntervalIntegrable (fun t => g t * vstar t) MeasureTheory.volume x1 x2 :=
      hint2.continuousOn_mul hg.continuousOn
    have hgi3 : IntervalIntegrable (fun t => g t * vstar t) MeasureTheory.volume x2 x3 :=
      hint3.continuousOn_mul hg.continuousOn
    have hgi4 : IntervalIntegrable (fun t => g t * vstar t) MeasureTheory.volume x3 1 :=
      hint4.continuousOn_mul hg.continuousOn
    have hgi02 : IntervalIntegrable (fun t => g t * vstar t) MeasureTheory.volume 0 x2 := hgi1.trans hgi2
    have hgi03 : IntervalIntegrable (fun t => g t * vstar t) MeasureTheory.volume 0 x3 := hgi02.trans hgi3
    have h02 := intervalIntegral.integral_add_adjacent_intervals hgi1 hgi2
    have h03 := intervalIntegral.integral_add_adjacent_intervals hgi02 hgi3
    have h01 := intervalIntegral.integral_add_adjacent_intervals hgi03 hgi4
    have hseg : ∀ (a b c0 : ℝ), Set.EqOn (fun _ : ℝ => c0) vstar (Set.uIoc a b) →
        (∫ t in a..b, g t * vstar t) = c0 * (G b - G a) := by
      intro a b c0 heq
      have hcongr : (∫ t in a..b, g t * vstar t) = ∫ t in a..b, c0 * g t := by
        apply intervalIntegral.integral_congr_ae
        exact Filter.Eventually.of_forall (fun t ht => by rw [← heq ht]; ring)
      rw [hcongr, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t) (hg.intervalIntegrable a b)]
    rw [← h01, ← h03, ← h02, hseg 0 x1 (-C) heq1, hseg x1 x2 C heq2,
        hseg x2 x3 (-C) heq3, hseg x3 1 C heq4]
  have hm0_int : (∫ t in (0 : ℝ)..1, vstar t) = -1 := by
    have h1 := hmoment_eval (fun _ => 1) (fun t => t) continuous_const (fun t => hasDerivAt_id t)
    simp only [one_mul] at h1
    rw [h1]
    have hid : (-C) * (x1 - 0) + C * (x2 - x1) + (-C) * (x3 - x2) + C * (1 - x3) =
        -C * (2 * (x1 - x2 + x3) - 1) := by ring
    rw [hid, hm1, h2d1_eq]
    field_simp [hC_pos.ne']
  have hm1_int : (∫ t in (0 : ℝ)..1, t * vstar t) = 0 := by
    have h1 := hmoment_eval (fun t => t) (fun t => t ^ 2 / 2) continuous_id
      (fun t => ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by norm_num))
    rw [h1]
    have hid : (-C) * (x1 ^ 2 / 2 - 0 ^ 2 / 2) + C * (x2 ^ 2 / 2 - x1 ^ 2 / 2) +
        (-C) * (x3 ^ 2 / 2 - x2 ^ 2 / 2) + C * (1 ^ 2 / 2 - x3 ^ 2 / 2) =
        C * (1 - 2 * (x1 ^ 2 - x2 ^ 2 + x3 ^ 2)) / 2 := by ring
    rw [hid, hm2]; ring
  have hm2_int : (∫ t in (0 : ℝ)..1, t ^ 2 * vstar t) = 0 := by
    have h1 := hmoment_eval (fun t => t ^ 2) (fun t => t ^ 3 / 3) (continuous_pow 2)
      (fun t => ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by norm_num))
    rw [h1]
    have hid : (-C) * (x1 ^ 3 / 3 - 0 ^ 3 / 3) + C * (x2 ^ 3 / 3 - x1 ^ 3 / 3) +
        (-C) * (x3 ^ 3 / 3 - x2 ^ 3 / 3) + C * (1 ^ 3 / 3 - x3 ^ 3 / 3) =
        C * (1 - 2 * (x1 ^ 3 - x2 ^ 3 + x3 ^ 3)) / 3 := by ring
    rw [hid, hm3]; ring
  have hm3_int : (∫ t in (0 : ℝ)..1, t ^ 3 * vstar t) = 0 := by
    have h1 := hmoment_eval (fun t => t ^ 3) (fun t => t ^ 4 / 4) (continuous_pow 3)
      (fun t => ((hasDerivAt_pow 4 t).div_const 4).congr_deriv (by norm_num))
    rw [h1]
    have hid : (-C) * (x1 ^ 4 / 4 - 0 ^ 4 / 4) + C * (x2 ^ 4 / 4 - x1 ^ 4 / 4) +
        (-C) * (x3 ^ 4 / 4 - x2 ^ 4 / 4) + C * (1 ^ 4 / 4 - x3 ^ 4 / 4) =
        C * (1 - 2 * (x1 ^ 4 - x2 ^ 4 + x3 ^ 4)) / 4 := by ring
    rw [hid, hm4]; ring
  exact ⟨hint01, hbound, hm0_int, hm1_int, hm2_int, hm3_int⟩

private lemma endpoint_repair_exact_primal_dual_at_root
    (C : ℝ)
    (hC_lo : (69300993432242463 / 10000000000000000 : ℝ) < C)
    (hC_hi : C < (69300993432242464 / 10000000000000000 : ℝ))
    (hC_root : repairSextic C = 0) :
    let d := (1 + 1 / C) / 2
    let x2 := -(2 * d ^ 3 - 3 * d + 2) / (3 * (2 * d ^ 2 - 1))
    let s := d + x2
    let delta := Real.sqrt 2 * (2 * d - 1) / (1 - 2 * d ^ 2)
    let x1 := (s - delta) / 2
    let x3 := (s + delta) / 2
    let vstar := bangBangRepair C x1 x2 x3
    let pstar := fun t : ℝ => (1 - t / x1) * (1 - t / x2) * (1 - t / x3)
    2 * d ^ 2 - 1 ≠ 0 ∧
    0 < x1 ∧ x1 < x2 ∧ x2 < x3 ∧ x3 < 1 ∧
    x1 - x2 + x3 = d ∧
    x1 ^ 2 - x2 ^ 2 + x3 ^ 2 = 1 / 2 ∧
    x1 ^ 3 - x2 ^ 3 + x3 ^ 3 = 1 / 2 ∧
    x1 ^ 4 - x2 ^ 4 + x3 ^ 4 = 1 / 2 ∧
    (IntervalIntegrable vstar MeasureTheory.volume 0 1 ∧
     (∀ t ∈ Set.Icc (0 : ℝ) 1, |vstar t| ≤ C) ∧
     (∫ t in (0 : ℝ)..1, vstar t) = -1 ∧
     (∫ t in (0 : ℝ)..1, t * vstar t) = 0 ∧
     (∫ t in (0 : ℝ)..1, t ^ 2 * vstar t) = 0 ∧
     (∫ t in (0 : ℝ)..1, t ^ 3 * vstar t) = 0) ∧
    (∫ t in (0 : ℝ)..1, |pstar t|) = 1 / C ∧
    (∀ (u : ℝ → ℝ) (M : ℝ),
      IntervalIntegrable u MeasureTheory.volume 0 1 →
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1), |u t| ≤ M) →
      (∫ t in (0 : ℝ)..1, u t) = -1 →
      (∫ t in (0 : ℝ)..1, t * u t) = 0 →
      (∫ t in (0 : ℝ)..1, t ^ 2 * u t) = 0 →
      (∫ t in (0 : ℝ)..1, t ^ 3 * u t) = 0 →
      C ≤ M) := by
  dsimp only
  have hC_pos : 0 < C := by linarith only [hC_lo]
  have hC_lo693 : (693 / 100 : ℝ) < C := by linarith only [hC_lo]
  have hC_hi694 : C < (694 / 100 : ℝ) := by linarith only [hC_hi]
  set d := (1 + 1 / C) / 2
  have hinv_lo : (100 / 694 : ℝ) < 1 / C := by
    rw [div_lt_div_iff₀ (by norm_num) hC_pos]; linarith only [hC_hi694]
  have hinv_hi : 1 / C < (100 / 693 : ℝ) := by
    rw [div_lt_div_iff₀ hC_pos (by norm_num)]; linarith only [hC_lo693]
  have hd_lo : (572 / 1000 : ℝ) < d := by dsimp only [d]; linarith only [hinv_lo]
  have hd_hi : d < (573 / 1000 : ℝ) := by dsimp only [d]; linarith only [hinv_hi]
  have h2d1_eq : 2 * d - 1 = 1 / C := by dsimp only [d]; ring
  have h2d1_lo : (144 / 1000 : ℝ) < 2 * d - 1 := by linarith only [h2d1_eq, hinv_lo]
  have h2d1_hi : 2 * d - 1 < (145 / 1000 : ℝ) := by linarith only [h2d1_eq, hinv_hi]
  have h1m2d2_lo : (34 / 100 : ℝ) < 1 - 2 * d ^ 2 := by nlinarith only [hd_lo, hd_hi]
  have h1m2d2_hi : 1 - 2 * d ^ 2 < (35 / 100 : ℝ) := by nlinarith only [hd_lo, hd_hi]
  have hden_ne : 2 * d ^ 2 - 1 ≠ 0 := by linarith only [h1m2d2_lo]
  have hfd : 8 * d ^ 6 - 12 * d ^ 4 - 32 * d ^ 3 + 90 * d ^ 2 - 48 * d + 5 = 0 := by
    have hcov : 8 * d ^ 6 - 12 * d ^ 4 - 32 * d ^ 3 + 90 * d ^ 2 - 48 * d + 5 =
        -repairSextic C / (8 * C ^ 6) := by
      dsimp only [d, repairSextic]
      field_simp [hC_pos.ne']
      ring
    rw [hcov, hC_root, neg_zero, zero_div]
  set x2 := -(2 * d ^ 3 - 3 * d + 2) / (3 * (2 * d ^ 2 - 1))
  set s := d + x2
  set p0 := d ^ 2 / 2 + d * x2 - 1 / 4
  set delta := Real.sqrt 2 * (2 * d - 1) / (1 - 2 * d ^ 2)
  set x1 := (s - delta) / 2
  set x3 := (s + delta) / 2
  have hx2_eq : x2 = (2 * d ^ 3 - 3 * d + 2) / (3 * (1 - 2 * d ^ 2)) := by
    dsimp only [x2]
    have h1 : 3 * (2 * d ^ 2 - 1) ≠ 0 := mul_ne_zero (by norm_num) hden_ne
    have h2 : 3 * (1 - 2 * d ^ 2) ≠ 0 := by linarith only [h1m2d2_lo]
    field_simp [h1, h2]
    ring
  have hnum_lo : (65 / 100 : ℝ) < 2 * d ^ 3 - 3 * d + 2 := by
    have hd2_lo : (572 / 1000 : ℝ) ^ 2 < d ^ 2 := by nlinarith only [hd_lo]
    have hd3_lo : (572 / 1000 : ℝ) ^ 3 < d ^ 3 := by nlinarith only [hd_lo, hd2_lo]
    linarith only [hd3_lo, hd_hi]
  have hnum_hi : 2 * d ^ 3 - 3 * d + 2 < (67 / 100 : ℝ) := by
    have hd2_hi : d ^ 2 < (573 / 1000 : ℝ) ^ 2 := by nlinarith only [hd_lo, hd_hi]
    have hd3_hi : d ^ 3 < (573 / 1000 : ℝ) ^ 3 := by nlinarith only [hd_lo, hd_hi, hd2_hi]
    linarith only [hd3_hi, hd_lo]
  have hx2_lo : (61 / 100 : ℝ) < x2 := by
    rw [hx2_eq, lt_div_iff₀ (by linarith only [h1m2d2_lo] : (0 : ℝ) < 3 * (1 - 2 * d ^ 2))]
    nlinarith only [hnum_lo, h1m2d2_hi]
  have hx2_hi : x2 < (66 / 100 : ℝ) := by
    rw [hx2_eq, div_lt_iff₀ (by linarith only [h1m2d2_lo] : (0 : ℝ) < 3 * (1 - 2 * d ^ 2))]
    nlinarith only [hnum_hi, h1m2d2_lo]
  have hs_lo : (118 / 100 : ℝ) < s := by dsimp only [s]; linarith only [hd_lo, hx2_lo]
  have hs_hi : s < (124 / 100 : ℝ) := by dsimp only [s]; linarith only [hd_hi, hx2_hi]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_lo : (141 / 100 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq2_hi : Real.sqrt 2 < (142 / 100 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hdel_lo : (58 / 100 : ℝ) < delta := by
    dsimp only [delta]
    rw [lt_div_iff₀ (by linarith only [h1m2d2_lo] : (0 : ℝ) < 1 - 2 * d ^ 2)]
    nlinarith only [hsq2_lo, h2d1_lo, h1m2d2_hi]
  have hdel_hi : delta < (61 / 100 : ℝ) := by
    dsimp only [delta]
    rw [div_lt_iff₀ (by linarith only [h1m2d2_lo] : (0 : ℝ) < 1 - 2 * d ^ 2)]
    nlinarith only [hsq2_hi, h2d1_hi, h1m2d2_lo, hsq2_lo]
  have hx1_pos : 0 < x1 := by dsimp only [x1]; linarith only [hs_lo, hdel_hi]
  have hx12 : x1 < x2 := by dsimp only [x1]; linarith only [hs_hi, hdel_lo, hx2_lo]
  have hx23 : x2 < x3 := by dsimp only [x3]; linarith only [hs_lo, hdel_lo, hx2_hi]
  have hx31 : x3 < 1 := by dsimp only [x3]; linarith only [hs_hi, hdel_hi]
  have helim := endpoint_repair_moment_elim d x1 x3 hfd hden_ne
  have hdel_sq : delta ^ 2 = 2 * (2 * d - 1) ^ 2 / (2 * d ^ 2 - 1) ^ 2 := by
    dsimp only [delta]
    have h1 : (1 - 2 * d ^ 2) ^ 2 = (2 * d ^ 2 - 1) ^ 2 := by ring
    rw [div_pow, mul_pow, hsq2, h1]
  have hsum_x : x1 + x3 = s := by dsimp only [x1, x3]; ring
  have hprod_x : x1 * x3 = p0 := by
    have h1 : x1 * x3 = (s ^ 2 - delta ^ 2) / 4 := by dsimp only [x1, x3]; ring
    have hdisc : s ^ 2 - 4 * p0 = 2 * (2 * d - 1) ^ 2 / (2 * d ^ 2 - 1) ^ 2 := helim.1
    rw [h1, hdel_sq]
    linarith only [hdisc]
  obtain ⟨hm1, hm2, hm3, hm4⟩ := helim.2 hsum_x hprod_x
  have hprimal :=
    endpoint_repair_primal_attainment C d x1 x2 x3 hC_pos h2d1_eq hx1_pos hx12 hx23 hx31 hm1 hm2 hm3 hm4
  obtain ⟨hL1_norm, hdual⟩ :=
    endpoint_repair_dual_cubic_optimality C d x1 x2 x3 hC_pos h2d1_eq hx1_pos hx12 hx23 hx31 hm1 hm2 hm3 hm4
  exact ⟨hden_ne, hx1_pos, hx12, hx23, hx31, hm1, hm2, hm3, hm4, hprimal, hL1_norm, hdual⟩

/-- Global Existence, Uniqueness, 16-Digit Isolation, Exact Knot Construction,
Matching Primal & Infinite-Dimensional Dual Optimality at `C_*`, and Numerical Bracket Check:
1. Global existence, uniqueness, and 16-digit isolation of the unique positive root `C_*` of
   `repairSextic C = 0`:
   - `∀ C ∈ [0, 6], repairSextic C ≤ -1 < 0`;
   - `∀ x y, 6 ≤ x → x < y → repairSextic x < repairSextic y` (all-positive bivariate divided difference);
   - `repairSextic (69300993432242463 / 10^16) < 0 < repairSextic (69300993432242464 / 10^16)`;
   - By continuity of `repairSextic` and the intermediate value theorem (`intermediate_value_Icc`),
     there exists a unique positive root `∃! C > 0, repairSextic C = 0`, strictly isolated in
     `(69300993432242463 / 10^16, 69300993432242464 / 10^16)`.
2. End-to-end exact optimality certificate at the isolated positive root `C_*`:
   constructing `d = (1 + 1 / C_*) / 2`, `x2 = -(2 d^3 - 3 d + 2) / (3 (2 d^2 - 1))`,
   `s = d + x2`, `delta = √2 (2 d - 1) / (1 - 2 d^2)`, `x1 = (s - delta) / 2`, `x3 = (s + delta) / 2`
   directly from `C_*`, proves:
   - `2 d^2 - 1 ≠ 0` and strict interior knot ordering `0 < x1 < x2 < x3 < 1`;
   - exact knot moments `x1 - x2 + x3 = d` and `x1^k - x2^k + x3^k = 1 / 2` (`k = 2, 3, 4`);
   - primal feasibility of the 4-piece bang-bang repair with slopes `(-C_*, +C_*, -C_*, +C_*)`
     (exact moments `(-1, 0, 0, 0)` and `‖v‖_∞ = C_*`);
   - exact dual cubic norm `∫_0^1 |p_*(t)| dt = 1 / C_*` and infinite-dimensional dual lower bound
     `C_* ≤ M` for every `IntervalIntegrable` competitor `u` on `[0, 1]` with `|u| ≤ M` almost
     everywhere on `[0, 1]` and moments `(-1, 0, 0, 0)`.
3. General parametric change-of-variable, knot elimination, factored dual-cubic sign alternation,
   and alternating antiderivative identities, plus the numerical rational bracket check straddling
   the 16-digit interval with gap `< 448 / 10^10`. -/
theorem sextic_repair_uniqueness_and_moment_elimination :
    -- (1) Global existence, uniqueness, & 16-digit isolation of C_*:
    (∀ C : ℝ, 0 ≤ C → C ≤ 6 → repairSextic C ≤ -1) ∧
    (∀ x y : ℝ, 6 ≤ x → x < y → repairSextic x < repairSextic y) ∧
    (repairSextic (69300993432242463 / 10000000000000000) < 0 ∧
     0 < repairSextic (69300993432242464 / 10000000000000000)) ∧
    ((∃! C : ℝ, 0 < C ∧ repairSextic C = 0) ∧
     ∀ C : ℝ, 0 < C → repairSextic C = 0 →
      (69300993432242463 / 10000000000000000 : ℝ) < C ∧
      C < (69300993432242464 / 10000000000000000 : ℝ)) ∧
    -- (2) End-to-end exact knot construction, IntervalIntegrable primal attainment, & dual optimality at C_*:
    (∀ C : ℝ, 0 < C → repairSextic C = 0 →
      let d := (1 + 1 / C) / 2
      let x2 := -(2 * d ^ 3 - 3 * d + 2) / (3 * (2 * d ^ 2 - 1))
      let s := d + x2
      let delta := Real.sqrt 2 * (2 * d - 1) / (1 - 2 * d ^ 2)
      let x1 := (s - delta) / 2
      let x3 := (s + delta) / 2
      let vstar := bangBangRepair C x1 x2 x3
      let pstar := fun t : ℝ => (1 - t / x1) * (1 - t / x2) * (1 - t / x3)
      2 * d ^ 2 - 1 ≠ 0 ∧
      0 < x1 ∧ x1 < x2 ∧ x2 < x3 ∧ x3 < 1 ∧
      x1 - x2 + x3 = d ∧
      x1 ^ 2 - x2 ^ 2 + x3 ^ 2 = 1 / 2 ∧
      x1 ^ 3 - x2 ^ 3 + x3 ^ 3 = 1 / 2 ∧
      x1 ^ 4 - x2 ^ 4 + x3 ^ 4 = 1 / 2 ∧
      (IntervalIntegrable vstar MeasureTheory.volume 0 1 ∧
       (∀ t ∈ Set.Icc (0 : ℝ) 1, |vstar t| ≤ C) ∧
       (∫ t in (0 : ℝ)..1, vstar t) = -1 ∧
       (∫ t in (0 : ℝ)..1, t * vstar t) = 0 ∧
       (∫ t in (0 : ℝ)..1, t ^ 2 * vstar t) = 0 ∧
       (∫ t in (0 : ℝ)..1, t ^ 3 * vstar t) = 0) ∧
      (∫ t in (0 : ℝ)..1, |pstar t|) = 1 / C ∧
      (∀ (u : ℝ → ℝ) (M : ℝ),
        IntervalIntegrable u MeasureTheory.volume 0 1 →
        (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1), |u t| ≤ M) →
        (∫ t in (0 : ℝ)..1, u t) = -1 →
        (∫ t in (0 : ℝ)..1, t * u t) = 0 →
        (∫ t in (0 : ℝ)..1, t ^ 2 * u t) = 0 →
        (∫ t in (0 : ℝ)..1, t ^ 3 * u t) = 0 →
        C ≤ M)) ∧
    -- (3) Exact change of variable and algebraic knot elimination from f(d) = 0:
    (∀ C : ℝ, C ≠ 0 →
      let d := (1 + 1 / C) / 2
      8 * d ^ 6 - 12 * d ^ 4 - 32 * d ^ 3 + 90 * d ^ 2 - 48 * d + 5 = -repairSextic C / (8 * C ^ 6)) ∧
    (∀ d x1 x3 : ℝ,
      8 * d ^ 6 - 12 * d ^ 4 - 32 * d ^ 3 + 90 * d ^ 2 - 48 * d + 5 = 0 →
      2 * d ^ 2 - 1 ≠ 0 →
      let x2 := -(2 * d ^ 3 - 3 * d + 2) / (3 * (2 * d ^ 2 - 1))
      let s := d + x2
      let p0 := d ^ 2 / 2 + d * x2 - 1 / 4
      s ^ 2 - 4 * p0 = 2 * (2 * d - 1) ^ 2 / (2 * d ^ 2 - 1) ^ 2 ∧
      (x1 + x3 = s → x1 * x3 = p0 →
        x1 - x2 + x3 = d ∧
        x1 ^ 2 - x2 ^ 2 + x3 ^ 2 = 1 / 2 ∧
        x1 ^ 3 - x2 ^ 3 + x3 ^ 3 = 1 / 2 ∧
        x1 ^ 4 - x2 ^ 4 + x3 ^ 4 = 1 / 2)) ∧
    -- (3) Factored dual-cubic (+, -, +, -) sign pattern and alternating antiderivative identity:
    ((∀ x1 x2 x3 t : ℝ, 0 < x1 → x1 < x2 → x2 < x3 → x3 < 1 →
        let pstar := (1 - t / x1) * (1 - t / x2) * (1 - t / x3)
        ((0 ≤ t → t ≤ x1 → 0 ≤ pstar) ∧
         (x1 ≤ t → t ≤ x2 → pstar ≤ 0) ∧
         (x2 ≤ t → t ≤ x3 → 0 ≤ pstar) ∧
         (x3 ≤ t → t ≤ 1 → pstar ≤ 0))) ∧
     (∀ x1 x2 x3 c1 c2 c3 : ℝ,
        x1 ^ 2 - x2 ^ 2 + x3 ^ 2 = 1 / 2 →
        x1 ^ 3 - x2 ^ 3 + x3 ^ 3 = 1 / 2 →
        x1 ^ 4 - x2 ^ 4 + x3 ^ 4 = 1 / 2 →
        let P := fun t : ℝ => t + c1 * t ^ 2 / 2 + c2 * t ^ 3 / 3 + c3 * t ^ 4 / 4
        (P x1 - P 0) - (P x2 - P x1) + (P x3 - P x2) - (P 1 - P x3) = 2 * (x1 - x2 + x3) - 1)) ∧
    -- (4) Numerical rational bracket check (< 4.48e-8 gap) straddling the 16-digit interval:
    (let lo_d : ℝ := 1408923165638010091840512000000 / 203304901684498125560891779493
     let hi_p : ℝ := 1362162049101333550759 / 196557361277624175759
     lo_d < 69300993432242463 / 10000000000000000 ∧
     69300993432242464 / 10000000000000000 < hi_p ∧
     hi_p - lo_d < 448 / 10000000000) := by
  have hle6 : ∀ C : ℝ, 0 ≤ C → C ≤ 6 → repairSextic C ≤ -1 := by
    intro C hC0 hC6
    have hid : repairSextic C = -1 - 6 * C - 9 * C ^ 2 * ((1 - 2 * C) ^ 2 + C ^ 2 * (3 + C * (6 - C))) := by
      dsimp only [repairSextic]; ring
    rw [hid]
    have hnn : 0 ≤ 6 * C + 9 * C ^ 2 * ((1 - 2 * C) ^ 2 + C ^ 2 * (3 + C * (6 - C))) := by
      have h1 : 0 ≤ C * (6 - C) := mul_nonneg hC0 (by linarith)
      have h2 : 0 ≤ (1 - 2 * C) ^ 2 + C ^ 2 * (3 + C * (6 - C)) := by positivity
      positivity
    linarith
  have hinc6 : ∀ x y : ℝ, 6 ≤ x → x < y → repairSextic x < repairSextic y := by
    intro x y hx hxy
    set u := x - 6
    set v := y - 6
    have hu : 0 ≤ u := by linarith
    have hv : 0 ≤ v := by linarith
    have huv : 0 < v - u := by linarith
    have hdiff : repairSextic y - repairSextic x =
        (v - u) * (9 * u ^ 5 + 9 * u ^ 4 * v + 270 * u ^ 4 + 9 * u ^ 3 * v ^ 2 +
          270 * u ^ 3 * v + 3177 * u ^ 3 + 9 * u ^ 2 * v ^ 3 + 270 * u ^ 2 * v ^ 2 +
          3177 * u ^ 2 * v + 17964 * u ^ 2 + 9 * u * v ^ 4 + 270 * u * v ^ 3 +
          3177 * u * v ^ 2 + 17964 * u * v + 45351 * u + 9 * v ^ 5 + 270 * v ^ 4 +
          3177 * v ^ 3 + 17964 * v ^ 2 + 45351 * v + 19326) := by
      have hx' : x = 6 + u := by dsimp only [u]; ring
      have hy' : y = 6 + v := by dsimp only [v]; ring
      rw [hx', hy']
      dsimp only [repairSextic]
      ring
    have hpos : 0 < repairSextic y - repairSextic x := by
      rw [hdiff]
      exact mul_pos huv (by positivity)
    linarith
  have hlo_neg : repairSextic (69300993432242463 / 10000000000000000) < 0 := by
    dsimp only [repairSextic]; norm_num
  have hhi_pos : 0 < repairSextic (69300993432242464 / 10000000000000000) := by
    dsimp only [repairSextic]; norm_num
  have hgt6 : ∀ C : ℝ, 0 < C → repairSextic C = 0 → 6 < C := by
    intro C hCp hCz
    by_contra hnot
    have hle := hle6 C hCp.le (le_of_not_gt hnot)
    linarith
  have huniq : ∀ C1 C2 : ℝ, 0 < C1 → repairSextic C1 = 0 → 0 < C2 → repairSextic C2 = 0 → C1 = C2 := by
    intro C1 C2 hC1_pos hC1_zero hC2_pos hC2_zero
    have h1_6 := hgt6 C1 hC1_pos hC1_zero
    have h2_6 := hgt6 C2 hC2_pos hC2_zero
    rcases lt_trichotomy C1 C2 with hlt | heq | hgt
    · have := hinc6 C1 C2 h1_6.le hlt; linarith
    · exact heq
    · have := hinc6 C2 C1 h2_6.le hgt; linarith
  have hisolate : ∀ C : ℝ, 0 < C → repairSextic C = 0 →
      (69300993432242463 / 10000000000000000 : ℝ) < C ∧
      C < (69300993432242464 / 10000000000000000 : ℝ) := by
    intro C hC_pos hC_zero
    have hC_6 := hgt6 C hC_pos hC_zero
    have hlo : (69300993432242463 / 10000000000000000 : ℝ) < C := by
      by_contra hnot
      rcases lt_or_eq_of_le (le_of_not_gt hnot) with hlt | heq1
      · have := hinc6 C (69300993432242463 / 10000000000000000) hC_6.le hlt; linarith
      · rw [heq1] at hC_zero; linarith
    have hhi : C < (69300993432242464 / 10000000000000000 : ℝ) := by
      by_contra hnot
      rcases lt_or_eq_of_le (le_of_not_gt hnot) with hlt | heq1
      · have := hinc6 (69300993432242464 / 10000000000000000) C (by norm_num) hlt; linarith
      · rw [← heq1] at hC_zero; linarith
    exact ⟨hlo, hhi⟩
  refine ⟨hle6, hinc6, ⟨hlo_neg, hhi_pos⟩, ?_, ?_, ?_, ?_, ?_, by dsimp only; norm_num⟩
  · have hcont : Continuous repairSextic := by
      unfold repairSextic
      fun_prop
    have hlo_le_hi : (69300993432242463 / 10000000000000000 : ℝ) ≤ 69300993432242464 / 10000000000000000 := by
      norm_num
    have hzero_mem : (0 : ℝ) ∈ Set.Icc
        (repairSextic (69300993432242463 / 10000000000000000))
        (repairSextic (69300993432242464 / 10000000000000000)) :=
      ⟨hlo_neg.le, hhi_pos.le⟩
    obtain ⟨Cstar, hCstar_Icc, hCstar_zero⟩ :=
      intermediate_value_Icc hlo_le_hi hcont.continuousOn hzero_mem
    have hCstar_pos : 0 < Cstar := lt_of_lt_of_le (by norm_num) hCstar_Icc.1
    exact ⟨⟨Cstar, ⟨hCstar_pos, hCstar_zero⟩,
      fun C ⟨hCp, hCz⟩ => huniq C Cstar hCp hCz hCstar_pos hCstar_zero⟩, hisolate⟩
  · intro C hC_pos hC_zero
    obtain ⟨hlo, hhi⟩ := hisolate C hC_pos hC_zero
    exact endpoint_repair_exact_primal_dual_at_root C hlo hhi hC_zero
  · intro C hC
    dsimp only [repairSextic]
    field_simp [hC]
    ring
  · intro d x1 x3 hfd hden
    dsimp only
    set y := -(2 * d ^ 3 - 3 * d + 2) / (3 * (2 * d ^ 2 - 1))
    have hD_ne : 3 * (2 * d ^ 2 - 1) ≠ 0 := mul_ne_zero (by norm_num) hden
    have hy_clear : y * (3 * (2 * d ^ 2 - 1)) = -(2 * d ^ 3 - 3 * d + 2) := by
      dsimp only [y]
      field_simp [hden]
    have hterm : 2 * (2 * d - 1) ^ 2 / (2 * d ^ 2 - 1) ^ 2 * (3 * (2 * d ^ 2 - 1)) ^ 2 =
        18 * (2 * d - 1) ^ 2 := by
      have hsq_ne : (2 * d ^ 2 - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hden
      field_simp [hsq_ne]
      ring
    have hdisc_mul :
        ((d + y) ^ 2 - 4 * (d ^ 2 / 2 + d * y - 1 / 4) - 2 * (2 * d - 1) ^ 2 / (2 * d ^ 2 - 1) ^ 2) *
          (3 * (2 * d ^ 2 - 1)) ^ 2 =
        -(8 * d ^ 6 - 12 * d ^ 4 - 32 * d ^ 3 + 90 * d ^ 2 - 48 * d + 5) := by
      calc
        ((d + y) ^ 2 - 4 * (d ^ 2 / 2 + d * y - 1 / 4) - 2 * (2 * d - 1) ^ 2 / (2 * d ^ 2 - 1) ^ 2) *
            (3 * (2 * d ^ 2 - 1)) ^ 2
            = ((d + y) ^ 2 - 4 * (d ^ 2 / 2 + d * y - 1 / 4)) * (3 * (2 * d ^ 2 - 1)) ^ 2 -
              2 * (2 * d - 1) ^ 2 / (2 * d ^ 2 - 1) ^ 2 * (3 * (2 * d ^ 2 - 1)) ^ 2 := by ring
        _ = (y * (3 * (2 * d ^ 2 - 1))) ^ 2 -
              2 * d * (3 * (2 * d ^ 2 - 1)) * (y * (3 * (2 * d ^ 2 - 1))) +
              (1 - d ^ 2) * (3 * (2 * d ^ 2 - 1)) ^ 2 - 18 * (2 * d - 1) ^ 2 := by
              rw [hterm]
              ring
        _ = (-(2 * d ^ 3 - 3 * d + 2)) ^ 2 -
              2 * d * (3 * (2 * d ^ 2 - 1)) * (-(2 * d ^ 3 - 3 * d + 2)) +
              (1 - d ^ 2) * (3 * (2 * d ^ 2 - 1)) ^ 2 - 18 * (2 * d - 1) ^ 2 := by rw [hy_clear]
        _ = -(8 * d ^ 6 - 12 * d ^ 4 - 32 * d ^ 3 + 90 * d ^ 2 - 48 * d + 5) := by ring
    rw [hfd, neg_zero] at hdisc_mul
    have hdisc_zero : (d + y) ^ 2 - 4 * (d ^ 2 / 2 + d * y - 1 / 4) -
        2 * (2 * d - 1) ^ 2 / (2 * d ^ 2 - 1) ^ 2 = 0 :=
      (mul_eq_zero.mp hdisc_mul).resolve_right (pow_ne_zero 2 hD_ne)
    refine ⟨by linarith, ?_⟩
    intro hsum hprod
    have hpow2 : x1 ^ 2 - y ^ 2 + x3 ^ 2 = (x1 + x3) ^ 2 - 2 * (x1 * x3) - y ^ 2 := by ring
    have hpow3 : x1 ^ 3 - y ^ 3 + x3 ^ 3 = (x1 + x3) ^ 3 - 3 * (x1 * x3) * (x1 + x3) - y ^ 3 := by ring
    have hpow4 : x1 ^ 4 - y ^ 4 + x3 ^ 4 =
        (x1 + x3) ^ 4 - 4 * (x1 * x3) * (x1 + x3) ^ 2 + 2 * (x1 * x3) ^ 2 - y ^ 4 := by ring
    refine ⟨by linarith, ?_, ?_, ?_⟩
    · rw [hpow2, hsum, hprod]; ring
    · rw [hpow3, hsum, hprod]
      have h3_mul : ((d + y) ^ 3 - 3 * (d ^ 2 / 2 + d * y - 1 / 4) * (d + y) - y ^ 3 - 1 / 2) *
          (3 * (2 * d ^ 2 - 1)) = 0 := by
        calc
          ((d + y) ^ 3 - 3 * (d ^ 2 / 2 + d * y - 1 / 4) * (d + y) - y ^ 3 - 1 / 2) *
              (3 * (2 * d ^ 2 - 1))
              = (3 / 4) * (1 - 2 * d ^ 2) * (y * (3 * (2 * d ^ 2 - 1))) +
                (-d ^ 3 / 2 + 3 * d / 4 - 1 / 2) * (3 * (2 * d ^ 2 - 1)) := by ring
          _ = (3 / 4) * (1 - 2 * d ^ 2) * (-(2 * d ^ 3 - 3 * d + 2)) +
                (-d ^ 3 / 2 + 3 * d / 4 - 1 / 2) * (3 * (2 * d ^ 2 - 1)) := by rw [hy_clear]
          _ = 0 := by ring
      have h3_zero := (mul_eq_zero.mp h3_mul).resolve_right hD_ne
      linarith
    · rw [hpow4, hsum, hprod]
      have hres_mul :
          ((d + y) ^ 4 - 4 * (d ^ 2 / 2 + d * y - 1 / 4) * (d + y) ^ 2 +
            2 * (d ^ 2 / 2 + d * y - 1 / 4) ^ 2 - y ^ 4 - 1 / 2) * (3 * (2 * d ^ 2 - 1)) ^ 2 =
          -(2 * d ^ 2 - 1) * (8 * d ^ 6 - 12 * d ^ 4 - 32 * d ^ 3 + 90 * d ^ 2 - 48 * d + 5) / 8 := by
        calc
          ((d + y) ^ 4 - 4 * (d ^ 2 / 2 + d * y - 1 / 4) * (d + y) ^ 2 +
              2 * (d ^ 2 / 2 + d * y - 1 / 4) ^ 2 - y ^ 4 - 1 / 2) * (3 * (2 * d ^ 2 - 1)) ^ 2
              = -(2 * d ^ 2 - 1) * (y * (3 * (2 * d ^ 2 - 1))) ^ 2 -
                d * (2 * d ^ 2 - 1) * (3 * (2 * d ^ 2 - 1)) * (y * (3 * (2 * d ^ 2 - 1))) +
                (-d ^ 4 / 2 + d ^ 2 / 2 - 3 / 8) * (3 * (2 * d ^ 2 - 1)) ^ 2 := by ring
          _ = -(2 * d ^ 2 - 1) * (-(2 * d ^ 3 - 3 * d + 2)) ^ 2 -
                d * (2 * d ^ 2 - 1) * (3 * (2 * d ^ 2 - 1)) * (-(2 * d ^ 3 - 3 * d + 2)) +
                (-d ^ 4 / 2 + d ^ 2 / 2 - 3 / 8) * (3 * (2 * d ^ 2 - 1)) ^ 2 := by rw [hy_clear]
          _ = -(2 * d ^ 2 - 1) * (8 * d ^ 6 - 12 * d ^ 4 - 32 * d ^ 3 + 90 * d ^ 2 - 48 * d + 5) / 8 := by ring
      rw [hfd, mul_zero, zero_div] at hres_mul
      have hzero : (d + y) ^ 4 - 4 * (d ^ 2 / 2 + d * y - 1 / 4) * (d + y) ^ 2 +
          2 * (d ^ 2 / 2 + d * y - 1 / 4) ^ 2 - y ^ 4 - 1 / 2 = 0 :=
        (mul_eq_zero.mp hres_mul).resolve_right (pow_ne_zero 2 hD_ne)
      linarith
  · refine ⟨?_, ?_⟩
    · intro x1 x2 x3 t hx1 hx12 hx23 _hx31
      have hx2 : 0 < x2 := lt_trans hx1 hx12
      have hx3 : 0 < x3 := lt_trans hx2 hx23
      have hsub_nn : ∀ a : ℝ, 0 < a → t ≤ a → 0 ≤ 1 - t / a := fun a ha hta => by
        rw [sub_nonneg, div_le_one ha]; exact hta
      have hsub_np : ∀ a : ℝ, 0 < a → a ≤ t → 1 - t / a ≤ 0 := fun a ha hat => by
        rw [sub_nonpos, one_le_div ha]; exact hat
      refine ⟨fun _ h1 => ?_, fun h1 h2 => ?_, fun h2 h3 => ?_, fun h3 _ => ?_⟩
      · exact mul_nonneg (mul_nonneg (hsub_nn x1 hx1 h1) (hsub_nn x2 hx2 (le_trans h1 hx12.le)))
          (hsub_nn x3 hx3 (le_trans h1 (le_trans hx12.le hx23.le)))
      · exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (hsub_np x1 hx1 h1) (hsub_nn x2 hx2 h2))
          (hsub_nn x3 hx3 (le_trans h2 hx23.le))
      · exact mul_nonneg
          (mul_nonneg_of_nonpos_of_nonpos (hsub_np x1 hx1 (le_trans hx12.le h2)) (hsub_np x2 hx2 h2))
          (hsub_nn x3 hx3 h3)
      · exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg_of_nonpos_of_nonpos
            (hsub_np x1 hx1 (le_trans (le_trans hx12.le hx23.le) h3))
            (hsub_np x2 hx2 (le_trans hx23.le h3)))
          (hsub_np x3 hx3 h3)
    · intro x1 x2 x3 c1 c2 c3 h2 h3 h4
      dsimp only
      have hid :
          ((x1 + c1 * x1 ^ 2 / 2 + c2 * x1 ^ 3 / 3 + c3 * x1 ^ 4 / 4) -
            (0 + c1 * 0 ^ 2 / 2 + c2 * 0 ^ 3 / 3 + c3 * 0 ^ 4 / 4)) -
          ((x2 + c1 * x2 ^ 2 / 2 + c2 * x2 ^ 3 / 3 + c3 * x2 ^ 4 / 4) -
            (x1 + c1 * x1 ^ 2 / 2 + c2 * x1 ^ 3 / 3 + c3 * x1 ^ 4 / 4)) +
          ((x3 + c1 * x3 ^ 2 / 2 + c2 * x3 ^ 3 / 3 + c3 * x3 ^ 4 / 4) -
            (x2 + c1 * x2 ^ 2 / 2 + c2 * x2 ^ 3 / 3 + c3 * x2 ^ 4 / 4)) -
          ((1 + c1 * 1 ^ 2 / 2 + c2 * 1 ^ 3 / 3 + c3 * 1 ^ 4 / 4) -
            (x3 + c1 * x3 ^ 2 / 2 + c2 * x3 ^ 3 / 3 + c3 * x3 ^ 4 / 4)) =
          2 * (x1 - x2 + x3) - 1 +
          c1 * (x1 ^ 2 - x2 ^ 2 + x3 ^ 2 - 1 / 2) +
          (2 / 3) * c2 * (x1 ^ 3 - x2 ^ 3 + x3 ^ 3 - 1 / 2) +
          (1 / 2) * c3 * (x1 ^ 4 - x2 ^ 4 + x3 ^ 4 - 1 / 2) := by ring
      rw [hid, h2, h3, h4]
      ring

/-! ## Section 4: & (300-Face Circulation Witness & Scalar Tangential Identity) -/

/-- the complete 300-face integer conducting-box circulation (`12` interior `5 x 5` planes:
`0..3` are x-planes `x = 1..4` indexed by `(y, z)`, `4..7` are y-planes `y = 1..4` indexed by
`(x, z)`, and `8..11` are z-planes `z = 1..4` indexed by `(x, y)`). -/
def box300FacePlanes : Fin 12 → Fin 5 → Fin 5 → ℤ :=
  ![
    -- x plane 1
    ![![ 1, -1,  1, -1, -1],
      ![-1,  1, -1,  1,  1],
      ![-1, -1,  1, -1,  0],
      ![ 1,  1, -1, -1,  1],
      ![ 0,  0,  1,  1, -1]],
    -- x plane 2
    ![![-1,  0,  1, -1, -1],
      ![ 1, -1,  1, -1,  0],
      ![-1,  1, -1,  1,  1],
      ![ 0, -1,  1,  1,  0],
      ![ 0,  1,  1, -1, -1]],
    -- x plane 3
    ![![ 1, -1,  0,  0, -1],
      ![ 0,  1, -1, -1,  1],
      ![-1, -1,  1,  1,  0],
      ![ 0, -1,  1,  1,  1],
      ![-1,  1,  1, -1, -1]],
    -- x plane 4
    ![![ 1,  0, -1, -1,  1],
      ![ 0, -1,  1,  1,  0],
      ![-1,  1, -1, -1,  1],
      ![-1,  1, -1, -1,  1],
      ![ 0,  1,  1,  0, -1]],
    -- y plane 1
    ![![-1,  1,  0,  0,  1],
      ![ 1, -1,  1,  1, -1],
      ![-1,  1, -1, -1,  1],
      ![-1,  1,  1, -1, -1],
      ![ 1, -1,  0, -1,  1]],
    -- y plane 2
    ![![-1,  0,  1,  1, -1],
      ![ 0, -1,  1,  1,  1],
      ![-1, -1,  1,  1, -1],
      ![ 0,  1, -1, -1, -1],
      ![ 1, -1,  1,  0,  0]],
    -- y plane 3
    ![![ 1,  1,  0,  0,  0],
      ![-1, -1,  1,  1, -1],
      ![ 0, -1,  1, -1,  1],
      ![-1,  1,  1, -1, -1],
      ![ 1, -1,  1, -1,  0]],
    -- y plane 4
    ![![ 1,  0,  1, -1,  0],
      ![ 1, -1,  0,  0, -1],
      ![-1,  1, -1,  1, -1],
      ![ 1, -1,  1,  1,  0],
      ![ 1, -1, -1, -1,  1]],
    -- z plane 1
    ![![ 0,  1, -1, -1,  1],
      ![ 1, -1,  1, -1,  1],
      ![-1,  1, -1,  1,  0],
      ![ 1, -1,  1, -1,  0],
      ![ 0,  0, -1, -1,  1]],
    -- z plane 2
    ![![ 0,  1, -1, -1,  1],
      ![ 1,  1, -1,  1, -1],
      ![-1,  1,  1, -1,  1],
      ![-1,  1, -1, -1, -1],
      ![ 1, -1,  0,  0,  1]],
    -- z plane 3
    ![![-1,  1, -1, -1,  1],
      ![ 0, -1,  1,  0, -1],
      ![ 1,  1, -1,  1,  0],
      ![-1,  1, -1,  1,  0],
      ![ 0, -1, -1,  1,  1]],
    -- z plane 4
    ![![ 0, -1,  1,  1, -1],
      ![-1,  1, -1, -1,  1],
      ![ 1, -1,  1, -1,  1],
      ![ 1, -1,  1,  1,  0],
      ![ 0, -1, -1,  0,  0]]
  ]

/-- Face value on the `5 x 5 x 5` conducting-box Yee grid with zero exterior normal flux
(`q = 0` or `q = 5` returns `0`). -/
def conductingBoxFaceVal (planes : Fin 12 → Fin 5 → Fin 5 → ℤ)
    (axis : Fin 3) (x y z : ℕ) : ℤ :=
  if axis.1 = 0 then
    if hx1 : 1 ≤ x then
      if hx4 : x ≤ 4 then
        if hy : y < 5 then
          if hz : z < 5 then planes ⟨x - 1, by omega⟩ ⟨y, hy⟩ ⟨z, hz⟩ else 0
        else 0
      else 0
    else 0
  else if axis.1 = 1 then
    if hy1 : 1 ≤ y then
      if hy4 : y ≤ 4 then
        if hx : x < 5 then
          if hz : z < 5 then planes ⟨4 + (y - 1), by omega⟩ ⟨x, hx⟩ ⟨z, hz⟩ else 0
        else 0
      else 0
    else 0
  else
    if hz1 : 1 ≤ z then
      if hz4 : z ≤ 4 then
        if hx : x < 5 then
          if hy : y < 5 then planes ⟨8 + (z - 1), by omega⟩ ⟨x, hx⟩ ⟨y, hy⟩ else 0
        else 0
      else 0
    else 0

/-- Discrete cell divergence on cell `(x, y, z) ∈ {0..4}^3`. -/
def conductingBoxCellDiv (planes : Fin 12 → Fin 5 → Fin 5 → ℤ) (x y z : Fin 5) : ℤ :=
  (conductingBoxFaceVal planes 0 (x.1 + 1) y.1 z.1 - conductingBoxFaceVal planes 0 x.1 y.1 z.1) +
  (conductingBoxFaceVal planes 1 x.1 (y.1 + 1) z.1 - conductingBoxFaceVal planes 1 x.1 y.1 z.1) +
  (conductingBoxFaceVal planes 2 x.1 y.1 (z.1 + 1) - conductingBoxFaceVal planes 2 x.1 y.1 z.1)

/-- Single-cell quartic relaxed profile `w_q(t) = 5 t (1 - t) (1 + t (1 - t))` on `[0, 1]`
(note `w_q'(0) = 5 ≠ 2`, so this relaxed single-cell profile does not satisfy global `C^2`
intercell seam conditions). -/
def wQuartic (t : ℝ) : ℝ := 5 * t * (1 - t) * (1 + t * (1 - t))

/-- Exact antiderivative `F_q(t) = ∫_0^t w_q(s) ds = (5 / 2) t^2 - (5 / 2) t^4 + t^5`. -/
noncomputable def FQuartic (t : ℝ) : ℝ := (5 / 2 : ℝ) * t ^ 2 - (5 / 2) * t ^ 4 + t ^ 5

/-- Single-cell normal polynomials `phi_{-1}, phi_0, phi_1, phi_2` on `[0, 1]` for the relaxed
quartic profile `wQuartic` (single-cell basis only; fails global `C^2` intercell seam conditions). -/
noncomputable def phiQuartic (i : Fin 4) (t : ℝ) : ℝ :=
  match i.1 with
  | 0 => -t / 2 + t ^ 2 / 4 + FQuartic t / 4
  | 1 => 1 - t ^ 2 / 4 - 3 * FQuartic t / 4
  | 2 => t / 2 - t ^ 2 / 4 + 3 * FQuartic t / 4
  | _ => t ^ 2 / 4 - FQuartic t / 4

/-- Single-cell tangential polynomials `psi_0, psi_1, psi_2` on `[0, 1]` for the relaxed quartic
profile `wQuartic` (single-cell basis only; fails global `C^2` intercell seam conditions). -/
noncomputable def psiQuartic (j : Fin 3) (t : ℝ) : ℝ :=
  match j.1 with
  | 0 => (1 - t) / 2 - wQuartic t / 4
  | 1 => (1 + wQuartic t) / 2
  | _ => t / 2 - wQuartic t / 4

/-- Exact `4 x 3 x 3` tensor-product `B_x` reconstruction on central cell `(2, 2, 2)` from any
5-cell conducting-box interior face array `planes` (indexing interior x-faces `x = 1..4`,
`y = 1..3`, `z = 1..3`). -/
noncomputable def reconstructCentralBxQuartic (planes : Fin 12 → Fin 5 → Fin 5 → ℤ) (a b c : ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 3, ∑ k : Fin 3,
    (conductingBoxFaceVal planes 0 (i.1 + 1) (j.1 + 1) (k.1 + 1) : ℝ) *
      phiQuartic i a * psiQuartic j b * psiQuartic k c

private lemma hasDerivAt_wQuartic (t : ℝ) :
    HasDerivAt wQuartic (5 - 30 * t ^ 2 + 20 * t ^ 3) t := by
  have heq : wQuartic = fun s : ℝ => 5 * s - 10 * s ^ 3 + 5 * s ^ 4 := by
    ext s; unfold wQuartic; ring
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ => 5 * s) 5 t :=
    ((hasDerivAt_id t).const_mul (5 : ℝ)).congr_deriv (by ring)
  have h3 : HasDerivAt (fun s : ℝ => 10 * s ^ 3) (30 * t ^ 2) t :=
    ((hasDerivAt_pow 3 t).const_mul (10 : ℝ)).congr_deriv (by norm_num; ring)
  have h4 : HasDerivAt (fun s : ℝ => 5 * s ^ 4) (20 * t ^ 3) t :=
    ((hasDerivAt_pow 4 t).const_mul (5 : ℝ)).congr_deriv (by norm_num; ring)
  exact (h1.sub h3).add h4

private lemma hasDerivAt_FQuartic (t : ℝ) :
    HasDerivAt FQuartic (wQuartic t) t := by
  unfold FQuartic
  have h2 : HasDerivAt (fun s : ℝ => (5 / 2 : ℝ) * s ^ 2) (5 * t) t :=
    ((hasDerivAt_pow 2 t).const_mul (5 / 2 : ℝ)).congr_deriv (by norm_num; ring)
  have h4 : HasDerivAt (fun s : ℝ => (5 / 2 : ℝ) * s ^ 4) (10 * t ^ 3) t :=
    ((hasDerivAt_pow 4 t).const_mul (5 / 2 : ℝ)).congr_deriv (by norm_num; ring)
  have h5 : HasDerivAt (fun s : ℝ => s ^ 5) (5 * t ^ 4) t :=
    (hasDerivAt_pow 5 t).congr_deriv (by norm_num)
  exact ((h2.sub h4).add h5).congr_deriv (by unfold wQuartic; ring)

/-- Admissible 300-Face Conducting-Box Circulation Witness `box300FacePlanes`, Exact
`(S4)` Tensor-Product Contraction, True `HasDerivAt` Coordinate Derivatives, Exact Dyadic Row Sum
`1431896709 / 134217728 > 10`, and Scalar Tangential Identity `psi_0 - psi_1 + psi_2 = -w`:
1. Exact matrix contraction identities `(S4)` and partition of unity `phi_{-1} + phi_0 + phi_1 + phi_2 = 1`:
   with `psi_0(t) = (1 - t)/2 - w(t)/4`, `psi_1(t) = (1 + w(t))/2`, `psi_2(t) = t/2 - w(t)/4`,
   `M_0 = s_0 s_0^T - 2 e_2 e_2^T` (`s_0 = (1, -1, 1)`) contracts to `P(y, z) = w(y) w(z) - 2 psi_2(y) psi_2(z)`,
   `M_2 = s_2 s_2^T` (`s_2 = (1, -1, -1)`) contracts to `Q(y, z) = (y + w(y)/2)(z + w(z)/2)`,
   `phi_{-1} - phi_0 = F(x) - 1 - K(x)`, `phi_1 - phi_2 = F(x) + K(x)` (`K(x) = x (1 - x) / 2`),
   and scalar tangential identity `psi_0(y) - psi_1(y) + psi_2(y) = -w(y)` (the two separate bulk
   and wall `F_3` extraction circulations realizing the `(1, -1, 1)` tangential stencil are outside
   this theorem; admissibility below applies to the quartic counterexample `box300FacePlanes`).
2. Full discrete admissibility of the embedded 300-face circulation `box300FacePlanes` on the `5 x 5 x 5`
   conducting box (checked by kernel `decide`):
   - unit cap `|box300FacePlanes p r c| ≤ 1` on all `300` interior faces;
   - exact zero exterior normal flux on all `6` box boundary walls;
   - exact zero discrete divergence `conductingBoxCellDiv box300FacePlanes x y z = 0` on all `125` cells.
3. Exact single-cell tensor-product contraction and true `HasDerivAt` partial derivatives:
   for every `(a, b, c) ∈ ℝ^3`, `reconstructCentralBxQuartic box300FacePlanes a b c = B_q(a, b, c)`,
   and `HasDerivAt` holds for all three coordinate partials `(dx_q, dy_q, dz_q)` directly on
   `reconstructCentralBxQuartic box300FacePlanes`.
4. Exact dyadic evaluation at central-cell coordinates `(1/4, 3/4, 3/4)`:
   `dx_q = 453837357 / 134217728`, `dy_q = dz_q = 122257419 / 33554432`,
   `L^1` row sum `|dx_q| + |dy_q| + |dz_q| = dx_q + dy_q + dz_q = 1431896709 / 134217728 = 10 + 89719429 / 134217728 > 10`. -/
theorem full_basis_circulation_defeats_quartic_witness
    (x y z Fx wy wz : ℝ) :
    let Kx := x * (1 - x) / 2
    let phi_m1 := -x / 2 + x ^ 2 / 4 + Fx / 4
    let phi_0 := 1 - x ^ 2 / 4 - 3 * Fx / 4
    let phi_1 := x / 2 - x ^ 2 / 4 + 3 * Fx / 4
    let phi_2 := x ^ 2 / 4 - Fx / 4
    let psi0 := fun t wt : ℝ => (1 - t) / 2 - wt / 4
    let psi1 := fun _ wt : ℝ => (1 + wt) / 2
    let psi2 := fun t wt : ℝ => t / 2 - wt / 4
    -- (1) Exact S4 contraction, nodal linear combinations, scalar tangential identity, and partition of unity:
    (phi_m1 + phi_0 + phi_1 + phi_2 = 1 ∧
     phi_m1 - phi_0 = Fx - 1 - Kx ∧ phi_1 - phi_2 = Fx + Kx ∧
     psi0 y wy - psi1 y wy + psi2 y wy = -wy ∧
     psi0 y wy - psi1 y wy - psi2 y wy = -(y + wy / 2) ∧
     (psi0 y wy - psi1 y wy + psi2 y wy) * (psi0 z wz - psi1 z wz + psi2 z wz) -
       2 * psi2 y wy * psi2 z wz = wy * wz - 2 * psi2 y wy * psi2 z wz ∧
     (psi0 y wy - psi1 y wy - psi2 y wy) * (psi0 z wz - psi1 z wz - psi2 z wz) =
       (y + wy / 2) * (z + wz / 2)) ∧
    -- (2) Admissibility of the concrete 300-face conducting-box circulation box300FacePlanes:
    ((∀ p : Fin 12, ∀ r c : Fin 5, |box300FacePlanes p r c| ≤ 1) ∧
     (∀ j k : Fin 5,
       conductingBoxFaceVal box300FacePlanes 0 0 j.1 k.1 = 0 ∧
       conductingBoxFaceVal box300FacePlanes 0 5 j.1 k.1 = 0 ∧
       conductingBoxFaceVal box300FacePlanes 1 j.1 0 k.1 = 0 ∧
       conductingBoxFaceVal box300FacePlanes 1 j.1 5 k.1 = 0 ∧
       conductingBoxFaceVal box300FacePlanes 2 j.1 k.1 0 = 0 ∧
       conductingBoxFaceVal box300FacePlanes 2 j.1 k.1 5 = 0) ∧
     (∀ i j k : Fin 5, conductingBoxCellDiv box300FacePlanes i j k = 0)) ∧
    -- (3) Exact central-cell quartic contraction, true HasDerivAt partials, and (1/4, 3/4, 3/4) row sum > 10:
    (let wqp := fun t : ℝ => 5 - 30 * t ^ 2 + 20 * t ^ 3
     let Kq := fun t : ℝ => t * (1 - t) / 2
     let Kqp := fun t : ℝ => (1 - 2 * t) / 2
     let psi2q := fun t : ℝ => t / 2 - wQuartic t / 4
     let psi2qp := fun t : ℝ => 1 / 2 - wqp t / 4
     let Pq := fun a b : ℝ => wQuartic a * wQuartic b - 2 * psi2q a * psi2q b
     let Pyq := fun a b : ℝ => wqp a * wQuartic b - 2 * psi2qp a * psi2q b
     let Pzq := fun a b : ℝ => wQuartic a * wqp b - 2 * psi2q a * psi2qp b
     let Qq := fun a b : ℝ => (a + wQuartic a / 2) * (b + wQuartic b / 2)
     let Qyq := fun a b : ℝ => (1 + wqp a / 2) * (b + wQuartic b / 2)
     let Qzq := fun a b : ℝ => (a + wQuartic a / 2) * (1 + wqp b / 2)
     let Bq := fun a b c : ℝ => (FQuartic a - 1 - Kq a) * Pq b c + (FQuartic a + Kq a) * Qq b c
     let dxq := fun a b c : ℝ => (wQuartic a - Kqp a) * Pq b c + (wQuartic a + Kqp a) * Qq b c
     let dyq := fun a b c : ℝ => (FQuartic a - 1 - Kq a) * Pyq b c + (FQuartic a + Kq a) * Qyq b c
     let dzq := fun a b c : ℝ => (FQuartic a - 1 - Kq a) * Pzq b c + (FQuartic a + Kq a) * Qzq b c
     (∀ a b c : ℝ, reconstructCentralBxQuartic box300FacePlanes a b c = Bq a b c) ∧
     (∀ a b c : ℝ,
       HasDerivAt (fun t => reconstructCentralBxQuartic box300FacePlanes t b c) (dxq a b c) a ∧
       HasDerivAt (fun t => reconstructCentralBxQuartic box300FacePlanes a t c) (dyq a b c) b ∧
       HasDerivAt (fun t => reconstructCentralBxQuartic box300FacePlanes a b t) (dzq a b c) c) ∧
     dxq (1 / 4) (3 / 4) (3 / 4) = 453837357 / 134217728 ∧
     dyq (1 / 4) (3 / 4) (3 / 4) = 122257419 / 33554432 ∧
     dzq (1 / 4) (3 / 4) (3 / 4) = 122257419 / 33554432 ∧
     |dxq (1 / 4) (3 / 4) (3 / 4)| + |dyq (1 / 4) (3 / 4) (3 / 4)| + |dzq (1 / 4) (3 / 4) (3 / 4)| =
       1431896709 / 134217728 ∧
     dxq (1 / 4) (3 / 4) (3 / 4) + dyq (1 / 4) (3 / 4) (3 / 4) + dzq (1 / 4) (3 / 4) (3 / 4) - 10 =
       89719429 / 134217728 ∧
     (10 : ℝ) < |dxq (1 / 4) (3 / 4) (3 / 4)| + |dyq (1 / 4) (3 / 4) (3 / 4)| + |dzq (1 / 4) (3 / 4) (3 / 4)|) := by
  have hadm_cap : ∀ p : Fin 12, ∀ r c : Fin 5, |box300FacePlanes p r c| ≤ 1 := by decide
  have hadm_bc : ∀ j k : Fin 5,
      conductingBoxFaceVal box300FacePlanes 0 0 j.1 k.1 = 0 ∧
      conductingBoxFaceVal box300FacePlanes 0 5 j.1 k.1 = 0 ∧
      conductingBoxFaceVal box300FacePlanes 1 j.1 0 k.1 = 0 ∧
      conductingBoxFaceVal box300FacePlanes 1 j.1 5 k.1 = 0 ∧
      conductingBoxFaceVal box300FacePlanes 2 j.1 k.1 0 = 0 ∧
      conductingBoxFaceVal box300FacePlanes 2 j.1 k.1 5 = 0 := by decide
  have hadm_div : ∀ i j k : Fin 5, conductingBoxCellDiv box300FacePlanes i j k = 0 := by decide
  have hcontract : ∀ a b c : ℝ,
      reconstructCentralBxQuartic box300FacePlanes a b c =
      (FQuartic a - 1 - a * (1 - a) / 2) *
        (wQuartic b * wQuartic c - 2 * (b / 2 - wQuartic b / 4) * (c / 2 - wQuartic c / 4)) +
      (FQuartic a + a * (1 - a) / 2) *
        ((b + wQuartic b / 2) * (c + wQuartic c / 2)) := by
    intro a b c
    unfold reconstructCentralBxQuartic
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, phiQuartic, psiQuartic]
    have hv : ∀ i : Fin 4, ∀ j k : Fin 3,
        conductingBoxFaceVal box300FacePlanes 0 (i.1 + 1) (j.1 + 1) (k.1 + 1) =
        box300FacePlanes ⟨i.1, by omega⟩ ⟨j.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩ := by
      intro i j k
      have hj : j.1 + 1 < 5 := by omega
      have hk : k.1 + 1 < 5 := by omega
      simp [conductingBoxFaceVal, i.2, hj, hk]
    simp only [hv]
    norm_num [box300FacePlanes, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    ring
  refine ⟨⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩,
    ⟨hadm_cap, hadm_bc, hadm_div⟩, ?_⟩
  dsimp only
  refine ⟨hcontract, ?_,
    by unfold wQuartic; norm_num,
    by unfold wQuartic FQuartic; norm_num,
    by unfold wQuartic FQuartic; norm_num,
    by unfold wQuartic FQuartic; norm_num,
    by unfold wQuartic FQuartic; norm_num,
    by unfold wQuartic FQuartic; norm_num⟩
  intro a b c
  have hK : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s * (1 - s) / 2) ((1 - 2 * t) / 2) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 - 2 * t) t :=
      ((hasDerivAt_id t).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))).congr_deriv (by simp; ring)
    exact h1.div_const 2
  have hpsi2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s / 2 - wQuartic s / 4)
      (1 / 2 - (5 - 30 * t ^ 2 + 20 * t ^ 3) / 4) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
    have h2 : HasDerivAt (fun s : ℝ => wQuartic s / 4) ((5 - 30 * t ^ 2 + 20 * t ^ 3) / 4) t :=
      (hasDerivAt_wQuartic t).div_const 4
    exact h1.sub h2
  have hlin : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s + wQuartic s / 2)
      (1 + (5 - 30 * t ^ 2 + 20 * t ^ 3) / 2) t := by
    intro t
    exact (hasDerivAt_id t).add ((hasDerivAt_wQuartic t).div_const 2)
  refine ⟨?_, ?_, ?_⟩
  · have hfn : (fun t => reconstructCentralBxQuartic box300FacePlanes t b c) =
        fun t =>
          (FQuartic t - 1 - t * (1 - t) / 2) *
            (wQuartic b * wQuartic c - 2 * (b / 2 - wQuartic b / 4) * (c / 2 - wQuartic c / 4)) +
          (FQuartic t + t * (1 - t) / 2) *
            ((b + wQuartic b / 2) * (c + wQuartic c / 2)) := by
      ext t; exact hcontract t b c
    rw [hfn]
    have hf1 : HasDerivAt (fun t : ℝ => FQuartic t - 1 - t * (1 - t) / 2)
        (wQuartic a - (1 - 2 * a) / 2) a :=
      (((hasDerivAt_FQuartic a).sub (hasDerivAt_const a (1 : ℝ))).sub (hK a)).congr_deriv (by ring)
    have hf2 : HasDerivAt (fun t : ℝ => FQuartic t + t * (1 - t) / 2)
        (wQuartic a + (1 - 2 * a) / 2) a :=
      (hasDerivAt_FQuartic a).add (hK a)
    exact (hf1.mul_const _).add (hf2.mul_const _)
  · have hfn : (fun t => reconstructCentralBxQuartic box300FacePlanes a t c) =
        fun t =>
          (FQuartic a - 1 - a * (1 - a) / 2) *
            (wQuartic t * wQuartic c - 2 * (t / 2 - wQuartic t / 4) * (c / 2 - wQuartic c / 4)) +
          (FQuartic a + a * (1 - a) / 2) *
            ((t + wQuartic t / 2) * (c + wQuartic c / 2)) := by
      ext t; exact hcontract a t c
    rw [hfn]
    have hPy : HasDerivAt
        (fun t : ℝ => wQuartic t * wQuartic c - 2 * (t / 2 - wQuartic t / 4) * (c / 2 - wQuartic c / 4))
        ((5 - 30 * b ^ 2 + 20 * b ^ 3) * wQuartic c -
          2 * (1 / 2 - (5 - 30 * b ^ 2 + 20 * b ^ 3) / 4) * (c / 2 - wQuartic c / 4)) b := by
      have h1 := (hasDerivAt_wQuartic b).mul_const (wQuartic c)
      have h2 := ((hpsi2 b).const_mul (2 : ℝ)).mul_const (c / 2 - wQuartic c / 4)
      exact h1.sub h2
    have hQy : HasDerivAt
        (fun t : ℝ => (t + wQuartic t / 2) * (c + wQuartic c / 2))
        ((1 + (5 - 30 * b ^ 2 + 20 * b ^ 3) / 2) * (c + wQuartic c / 2)) b :=
      (hlin b).mul_const (c + wQuartic c / 2)
    exact (hPy.const_mul _).add (hQy.const_mul _)
  · have hfn : (fun t => reconstructCentralBxQuartic box300FacePlanes a b t) =
        fun t =>
          (FQuartic a - 1 - a * (1 - a) / 2) *
            (wQuartic b * wQuartic t - 2 * (b / 2 - wQuartic b / 4) * (t / 2 - wQuartic t / 4)) +
          (FQuartic a + a * (1 - a) / 2) *
            ((b + wQuartic b / 2) * (t + wQuartic t / 2)) := by
      ext t; exact hcontract a b t
    rw [hfn]
    have hPz : HasDerivAt
        (fun t : ℝ => wQuartic b * wQuartic t - 2 * (b / 2 - wQuartic b / 4) * (t / 2 - wQuartic t / 4))
        (wQuartic b * (5 - 30 * c ^ 2 + 20 * c ^ 3) -
          2 * (b / 2 - wQuartic b / 4) * (1 / 2 - (5 - 30 * c ^ 2 + 20 * c ^ 3) / 4)) c := by
      have h1 := (hasDerivAt_wQuartic c).const_mul (wQuartic b)
      have h2 := (hpsi2 c).const_mul (2 * (b / 2 - wQuartic b / 4))
      exact h1.sub h2
    have hQz : HasDerivAt
        (fun t : ℝ => (b + wQuartic b / 2) * (t + wQuartic t / 2))
        ((b + wQuartic b / 2) * (1 + (5 - 30 * c ^ 2 + 20 * c ^ 3) / 2)) c :=
      (hlin c).const_mul (b + wQuartic b / 2)
    exact (hPz.const_mul _).add (hQz.const_mul _)

end UnpinnedShockExactRepairFrontiers
end Mhd
