import Mathlib
import Navier.HomPolyCapture.ArithRefinement
import Navier.FourierClassicalSynthesisHypotheses
import Navier.ForcedNavierStokesDuhamelBridgeHypotheses

/-!
# End-to-End Two-Space Banach Radii-Polynomial, Weighted Wiener Algebra, Block-LDU Isomorphism, and Classical 3D Navier-Stokes Bridge Hypotheses

Ambitious in-house mechanization closing the structural gap between the Charon/Aeneas-extracted
fixed-width Rust radii-polynomial verifier (`Navier.HomPolyCapture.ArithRefinement`) and genuine
infinite-dimensional classical `C^{1,2}` solutions of the 3D periodic Navier-Stokes equations
(`Navier.ForcedNavierStokesDuhamelBridgeHypotheses`), structured as five falsifiable hypotheses
tested against ten sharp infinite-dimensional and arithmetic-seam counterexamples:

- **H1 (Two-Space Infinite-Dimensional Banach Radii-Polynomial Theorem & Injectivity Gate vs.
  Left-Shift Non-Injectivity on `l^1(N)` and Incomplete `c_{00}` Refutations)**:
  Proves that for a quadratic map `F(u) = L u + B(u, u) - f` between real Banach spaces `X, Y`
  and `A : Y ->L[R] X`, the radii-polynomial inequalities `Y0 + Z1 * r + Z2 * r^2 <= r` and
  `Z1 + 2 * Z2 * r < 1` produce a unique fixed point `u* in closedBall uBar r` of `T(u) = u - A(F u)`,
  and when `Function.Injective A`, `u*` is the unique solution of `F(u) = 0` in `closedBall uBar r`.
  Refutes omitting `Function.Injective A` via the right/left shift pair `(S, S*)` on `lp (fun _ : N => R) 1`
  (`I - S* S = 0`, `Y0 = Z1 = Z2 = 0`, yet `S u - e_0 = 0` has no solution in `l^1(N)`), and refutes
  omitting completeness via `c_{00}` (`N ->_0 R`) with the genuine self-map contraction
  `T(u)_0 = 1/2, T(u)_{n+1} = u_n / 2` (`Y0 = 1/2, Z1 = 1/2, r = 1`, whose fixed point escapes `c_{00}`).

- **H2 (Type-Distinct Weighted Wiener Banach Space `WienerSpace s`, Explicit Physical Embedding
  `wienerEmbed`, Closed Physical Subspace `PhysicalWienerSpace s`, Concrete Steady 3D NS Operators,
  & Closed Invariant Subspace Persistence vs. `A_0` Derivative-Loss and Symmetry-Leak Refutations)**:
  Constructs `WienerSpace s` as an indexed wrapper (`structure WienerSpace (s : ℕ)`) isometric to
  weighted `l^1(Z^3; C^3)` so distinct regularity indices `s1 != s2` cannot silently reinterpret
  coefficients, exposes explicit physical-coefficient-preserving embeddings `wienerEmbed : WienerSpace s2 ->L[R] WienerSpace s1`,
  constructs the closed mean-zero Hermitian solenoidal Banach subspace `PhysicalWienerSpace s`,
  proves exact Euclidean Leray norm `C_P = 1`, constructs the concrete viscous Stokes isomorphism
  (`stokesOp`, `stokesInvOp`) and continuous bilinear Leray convection (`lerayConvOp`) from
  `PhysicalWienerSpace 2` into `PhysicalWienerSpace 0`, and proves closed invariant subspace
  persistence. Refutes same-space `A_0 -> A_0` boundedness via the solenoidal family `k = +-(N, 0, 0)`
  with derivative norm `2*pi*N -> infty`, and refutes symmetry persistence under non-equivariant /
  non-injective preconditioners.

- **H3 (Two-Space Two-Sided Approximate-Tail Block-LDU Schur Operator Isomorphism vs. One-Sided
  Tail-Inverse on `R x l^1(N)` and Singular-Schur-Complement Refutations)**:
  Proves two-sided Neumann invertibility (`||I - Q D|| < 1` and `||I - D Q|| < 1`) implies `D` is a
  continuous linear isomorphism with explicit norm bound `||D^{-1}|| <= ||Q|| / (1 - ||I - Q D||)`,
  and proves injectivity of the two-space block-LDU inverse `A_Schur` from injectivity of `C_F` and
  `||I - D Q|| < 1`. Refutes one-sided left-invertibility (`Q D = I`) via `D = S, Q = S*` on
  `R x l^1(N)` (`I - A_Schur J = 0`, yet `A_Schur (0, e_0) = 0`), and refutes diagonal-only
  invertibility via `[[1, 1], [1, 1]]`.

- **H4 (Steady Classical `C^{1,2}` 3D Navier-Stokes Synthesis and Floquet-Fourier Classical Time
  Differentiation & Multiplier Recurrence vs. Wrong-Sign Pencil and `2*pi*i*omega` Ladder-Aliasing Refutations)**:
  Lifts any Hermitian solenoidal `u* in WienerSpace 2` solving the forced steady modewise equation
  to a global `C^{1,2}` classical 3D periodic forced Navier-Stokes solution `(u, p)`, and proves
  classical `HasDerivAt` time differentiation (`m -> lam + 2*pi*i*m*omega`) and exact Floquet
  multiplier recurrence `w(t + n / omega) = exp(n * lam / omega) * w(t)` (`||w(t + n / omega)|| =
  exp(n * lam.re / omega) * ||w(t)||`) for any absolutely convergent Floquet-Fourier series with
  `lam.re > 0` (noting that checking `w` solves a linearized PDE additionally requires verifying
  the modewise Hill eigenvalue equation for a specified base flow). Refutes sign-flipped `-lam`
  pencils and proves `2*pi*i*omega` ladder-shift non-uniqueness without phase-strip normalization.

- **H5 (End-to-End Charon/Aeneas Rust Kernel to Classical `C^{1,2}` 3D Navier-Stokes PDE Theorem,
  Concrete Unforced Zero-Flow Instantiation, & Inward-Rounding Saddle-Node Falsification)**:
  Composes `Navier.HomPolyCapture.ArithRefinement.check_radii_polynomial_contraction_sound_end_to_end`
  with H1, H2, and H4 into a single theorem (using only Lean's three standard axioms `propext`,
  `Classical.choice`, and `Quot.sound`) on the closed physical subspace `PhysicalWienerSpace 2`:
  from `hom_poly.kernel.check_radii_polynomial_contraction` returning `ok HomStatus.Ok` to existence
  and uniqueness (within `closedBall uBar (r / 2^G)` in `PhysicalWienerSpace 2`) of a real,
  1-periodic, divergence-free, jointly `C^{1,2}` classical 3D forced Navier-Stokes solution `(u, p)`.
  Instantiates H5 concretely on the unforced zero solution (`nu = 1`, `uBar = 0`, `f = 0`,
  `L = stokesOp 1`, `B = lerayConvOp`, `A = stokesInvOp 1`, kernel tuple `(0, 0, 4, 1, shift=2)`)
  to certify local uniqueness in `closedBall 0 (1/4)`. Also evaluates the extracted Rust kernel on
  floored `U128` inputs `(4, 0, 15, 8, shift=4)` of the saddle-node system `x = 9/32 + (31/32) x^2`,
  proving the kernel returns `ok HomStatus.Ok` while zero real solutions exist.
-/

namespace Navier
namespace BanachRadiiPolynomialBridge

open Navier.FourierClassicalSynthesisHypotheses
open Navier.ForcedNavierStokesDuhamelBridge
open NavierHomPolyCapture
open scoped Real

/-! ## H1: Two-Space Infinite-Dimensional Banach Radii-Polynomial Theorem & Counterexamples -/

/-- **Positive Theorem H1 (Two-Space Banach Radii-Polynomial & Injectivity Gate):**
Let `X, Y` be real normed spaces with `[CompleteSpace X]`, `F u = L u + B u u - f` a quadratic
operator from `X` to `Y`, and `A : Y ->L[R] X` a bounded linear approximate inverse.
If the radii-polynomial bounds `Y0 + Z1 * r + Z2 * r^2 <= r` and `Z1 + 2 * Z2 * r < 1` hold on
`closedBall uBar r`, then `T u = u - A (F u)` has a unique fixed point `uStar in closedBall uBar r`
(solving `A (F uStar) = 0`), and if `Function.Injective A`, then `uStar` is the unique zero of `F`
in `closedBall uBar r`. -/
theorem two_space_banach_radii_polynomial
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y) (f : Y) (A : Y →L[ℝ] X)
    (uBar : X) {r Y0 Z1 Z2 : ℝ}
    (hr : 0 < r) (_hY0 : 0 ≤ Y0) (hZ1 : 0 ≤ Z1) (hZ2 : 0 ≤ Z2)
    (hY_bound : ‖A (L uBar + B uBar uBar - f)‖ ≤ Y0)
    (hZ1_bound : ‖ContinuousLinearMap.id ℝ X - A.comp (L + B uBar + B.flip uBar)‖ ≤ Z1)
    (hZ2_bound : ∀ h₁ h₂ : X, ‖A (B h₁ h₂)‖ ≤ Z2 * ‖h₁‖ * ‖h₂‖)
    (h_self : Y0 + Z1 * r + Z2 * r ^ 2 ≤ r)
    (h_lip : Z1 + 2 * Z2 * r < 1) :
    let F : X → Y := fun u => L u + B u u - f
    let T : X → X := fun u => u - A (F u)
    (∃! uStar : X, uStar ∈ Metric.closedBall uBar r ∧ T uStar = uStar) ∧
      (Function.Injective A →
        ∃! uStar : X, uStar ∈ Metric.closedBall uBar r ∧ F uStar = 0) ∧
      (∀ u ∈ Metric.closedBall uBar r, T u ∈ Metric.closedBall uBar r) ∧
      (∀ u ∈ Metric.closedBall uBar r, ∀ v ∈ Metric.closedBall uBar r,
        dist (T u) (T v) ≤ (Z1 + 2 * Z2 * r) * dist u v) := by
  intro F T
  set D : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - A.comp (L + B uBar + B.flip uBar)
  have hT_diff : ∀ u v : X,
      T u - T v = D (u - v) - A (B (u - uBar) (u - v)) - A (B (u - v) (v - uBar)) := by
    intro u v
    have hF_diff :
        F u - F v = (L + B uBar + B.flip uBar) (u - v) +
          B (u - uBar) (u - v) + B (u - v) (v - uBar) := by
      dsimp only [F]
      have hL : L u - L v = L (u - v) := (map_sub L u v).symm
      have hB : B u u - B v v =
          B uBar (u - v) + B (u - v) uBar + B (u - uBar) (u - v) + B (u - v) (v - uBar) := by
        have h1 : B u u - B u v = B u (u - v) := (map_sub (B u) u v).symm
        have h2 : B u v - B v v = B (u - v) v := by
          have := map_sub B u v
          exact (congrArg (fun g : X →L[ℝ] Y => g v) this).symm
        have h3 : B u (u - v) = B uBar (u - v) + B (u - uBar) (u - v) := by
          have hBsum : B u = B uBar + B (u - uBar) := by
            rw [← map_add, add_sub_cancel]
          rw [hBsum]; rfl
        have h4 : B (u - v) v = B (u - v) uBar + B (u - v) (v - uBar) := by
          rw [← map_add, add_sub_cancel]
        calc B u u - B v v
            = (B u u - B u v) + (B u v - B v v) := by abel
          _ = B u (u - v) + B (u - v) v := by rw [h1, h2]
          _ = (B uBar (u - v) + B (u - uBar) (u - v)) +
                (B (u - v) uBar + B (u - v) (v - uBar)) := by rw [h3, h4]
          _ = B uBar (u - v) + B (u - v) uBar +
                B (u - uBar) (u - v) + B (u - v) (v - uBar) := by abel
      have hsum_app : (L + B uBar + B.flip uBar) (u - v) =
          L (u - v) + B uBar (u - v) + B (u - v) uBar := rfl
      rw [hsum_app]
      calc (L u + B u u - f) - (L v + B v v - f)
          = (L u - L v) + (B u u - B v v) := by abel
        _ = L (u - v) + (B uBar (u - v) + B (u - v) uBar +
              B (u - uBar) (u - v) + B (u - v) (v - uBar)) := by rw [hL, hB]
        _ = L (u - v) + B uBar (u - v) + B (u - v) uBar +
              B (u - uBar) (u - v) + B (u - v) (v - uBar) := by abel
    dsimp only [T, D]
    have hD_app : (ContinuousLinearMap.id ℝ X - A.comp (L + B uBar + B.flip uBar)) (u - v) =
        (u - v) - A ((L + B uBar + B.flip uBar) (u - v)) := rfl
    rw [hD_app]
    have hAF : A (F u) - A (F v) = A (F u - F v) := (map_sub A (F u) (F v)).symm
    calc (u - A (F u)) - (v - A (F v))
        = (u - v) - (A (F u) - A (F v)) := by abel
      _ = (u - v) - A (F u - F v) := by rw [hAF]
      _ = (u - v) - (A ((L + B uBar + B.flip uBar) (u - v)) +
            A (B (u - uBar) (u - v)) + A (B (u - v) (v - uBar))) := by
              rw [hF_diff, map_add, map_add]
      _ = (u - v) - A ((L + B uBar + B.flip uBar) (u - v)) -
            A (B (u - uBar) (u - v)) - A (B (u - v) (v - uBar)) := by abel
  have hT_self : ∀ u ∈ Metric.closedBall uBar r, T u ∈ Metric.closedBall uBar r := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
    have hsplit : T u - uBar = (T uBar - uBar) + (T u - T uBar) := by abel
    have hTbar : T uBar - uBar = -A (F uBar) := by dsimp [T]; abel
    have hdiff := hT_diff u uBar
    have hsub0 : uBar - uBar = 0 := sub_self uBar
    rw [hsub0, map_zero, map_zero, sub_zero] at hdiff
    have hnorm1 : ‖T uBar - uBar‖ ≤ Y0 := by rw [hTbar, norm_neg]; exact hY_bound
    have hnorm2 : ‖D (u - uBar)‖ ≤ Z1 * r := by
      calc ‖D (u - uBar)‖ ≤ ‖D‖ * ‖u - uBar‖ := D.le_opNorm (u - uBar)
        _ ≤ Z1 * r := mul_le_mul hZ1_bound hu (norm_nonneg _) hZ1
    have hnorm3 : ‖A (B (u - uBar) (u - uBar))‖ ≤ Z2 * r ^ 2 := by
      calc ‖A (B (u - uBar) (u - uBar))‖
          ≤ Z2 * ‖u - uBar‖ * ‖u - uBar‖ := hZ2_bound (u - uBar) (u - uBar)
        _ = Z2 * (‖u - uBar‖ * ‖u - uBar‖) := by ring
        _ ≤ Z2 * (r * r) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hu hu (norm_nonneg _) hr.le) hZ2
        _ = Z2 * r ^ 2 := by ring
    have hnorm_diff : ‖T u - T uBar‖ ≤ Z1 * r + Z2 * r ^ 2 := by
      rw [hdiff]
      exact le_trans (norm_sub_le _ _) (add_le_add hnorm2 hnorm3)
    calc ‖T u - uBar‖
        = ‖(T uBar - uBar) + (T u - T uBar)‖ := by rw [hsplit]
      _ ≤ ‖T uBar - uBar‖ + ‖T u - T uBar‖ := norm_add_le _ _
      _ ≤ Y0 + (Z1 * r + Z2 * r ^ 2) := add_le_add hnorm1 hnorm_diff
      _ = Y0 + Z1 * r + Z2 * r ^ 2 := by ring
      _ ≤ r := h_self
  have hT_lip : ∀ u ∈ Metric.closedBall uBar r, ∀ v ∈ Metric.closedBall uBar r,
      dist (T u) (T v) ≤ (Z1 + 2 * Z2 * r) * dist u v := by
    intro u hu v hv
    rw [Metric.mem_closedBall, dist_eq_norm] at hu hv
    rw [dist_eq_norm, dist_eq_norm, hT_diff u v]
    have h1 : ‖D (u - v)‖ ≤ Z1 * ‖u - v‖ :=
      le_trans (D.le_opNorm _) (mul_le_mul_of_nonneg_right hZ1_bound (norm_nonneg _))
    have h2 : ‖A (B (u - uBar) (u - v))‖ ≤ Z2 * r * ‖u - v‖ := by
      calc ‖A (B (u - uBar) (u - v))‖
          ≤ Z2 * ‖u - uBar‖ * ‖u - v‖ := hZ2_bound _ _
        _ ≤ Z2 * r * ‖u - v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hZ2) (norm_nonneg _)
    have h3 : ‖A (B (u - v) (v - uBar))‖ ≤ Z2 * r * ‖u - v‖ := by
      calc ‖A (B (u - v) (v - uBar))‖
          ≤ Z2 * ‖u - v‖ * ‖v - uBar‖ := hZ2_bound _ _
        _ ≤ Z2 * ‖u - v‖ * r :=
          mul_le_mul_of_nonneg_left hv (mul_nonneg hZ2 (norm_nonneg _))
        _ = Z2 * r * ‖u - v‖ := by ring
    calc ‖D (u - v) - A (B (u - uBar) (u - v)) - A (B (u - v) (v - uBar))‖
        ≤ ‖D (u - v) - A (B (u - uBar) (u - v))‖ + ‖A (B (u - v) (v - uBar))‖ := norm_sub_le _ _
      _ ≤ (‖D (u - v)‖ + ‖A (B (u - uBar) (u - v))‖) + ‖A (B (u - v) (v - uBar))‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (Z1 * ‖u - v‖ + Z2 * r * ‖u - v‖) + Z2 * r * ‖u - v‖ :=
          add_le_add (add_le_add h1 h2) h3
      _ = (Z1 + 2 * Z2 * r) * ‖u - v‖ := by ring
  -- Apply Banach's contraction mapping theorem on the complete metric subtype `closedBall uBar r`.
  let K : NNReal := ⟨Z1 + 2 * Z2 * r, by positivity⟩
  have hK_lt : K < 1 := by exact_mod_cast h_lip
  let ballType := Metric.closedBall uBar r
  haveI : CompleteSpace ballType := Metric.isClosed_closedBall.completeSpace_coe
  let Tsub : ballType → ballType := fun u => ⟨T u.1, hT_self u.1 u.2⟩
  have hContr : ContractingWith K Tsub := by
    refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    change dist (T u.1) (T v.1) ≤ (Z1 + 2 * Z2 * r) * dist u.1 v.1
    exact hT_lip u.1 u.2 v.1 v.2
  have h_uBar_mem : uBar ∈ ballType := Metric.mem_closedBall_self hr.le
  obtain ⟨uStarSub, huStar_fix, _, _⟩ :=
    hContr.exists_fixedPoint ⟨uBar, h_uBar_mem⟩ (edist_ne_top _ _)
  have h_uniq_T : ∃! uStar : X, uStar ∈ Metric.closedBall uBar r ∧ T uStar = uStar := by
    haveI : Nonempty ballType := ⟨⟨uBar, h_uBar_mem⟩⟩
    refine ⟨uStarSub.1, ⟨uStarSub.2, congrArg Subtype.val huStar_fix⟩, ?_⟩
    intro v ⟨hv_mem, hv_fix⟩
    have hv_sub : Function.IsFixedPt Tsub ⟨v, hv_mem⟩ := Subtype.ext hv_fix
    have hsub_eq := (hContr.fixedPoint_unique hv_sub).trans (hContr.fixedPoint_unique huStar_fix).symm
    exact congrArg Subtype.val hsub_eq
  refine ⟨h_uniq_T, fun hA_inj => ?_, hT_self, hT_lip⟩
  obtain ⟨uStar, ⟨huStar_mem, huStar_T⟩, huStar_uniq⟩ := h_uniq_T
  have hAF_eq : ∀ u : X, T u = u ↔ F u = 0 := by
    intro u
    constructor
    · intro hTu
      have h0 : A (F u) = 0 := sub_eq_self.mp hTu
      exact hA_inj (h0.trans (map_zero A).symm)
    · intro hFu
      dsimp only [T]
      rw [hFu, map_zero, sub_zero]
  refine ⟨uStar, ⟨huStar_mem, (hAF_eq uStar).mp huStar_T⟩, ?_⟩
  intro v ⟨hv_mem, hv_F⟩
  exact huStar_uniq v ⟨hv_mem, (hAF_eq v).mpr hv_F⟩

/-- Concrete infinite-dimensional real sequence Banach space `l^1(N)`. -/
abbrev Ell1Nat := lp (fun _ : ℕ => ℝ) 1

/-- Unit basis vector `e_0 in l^1(N)`. -/
noncomputable def e0Ell1 : Ell1Nat :=
  lp.single 1 (0 : ℕ) (1 : ℝ)

/-- Bounded linear right shift `S : l^1(N) ->L[R] l^1(N)`, `(S u)_0 = 0`, `(S u)_{n+1} = u_n`. -/
noncomputable def rightShiftCLM : Ell1Nat →L[ℝ] Ell1Nat :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        ⟨fun n => match n with | 0 => 0 | k + 1 => u k, by
          have hu : Summable (fun n : ℕ => ‖u n‖) := by
            have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)).mp (lp.memℓp u)
            simpa [ENNReal.toReal_one] using h
          refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)).mpr ?_
          simp only [ENNReal.toReal_one, Real.rpow_one]
          rw [← summable_nat_add_iff 1]
          exact hu⟩
      map_add' := fun u v => by
        ext n; cases n <;> simp
      map_smul' := fun c u => by
        ext n; cases n <;> simp }
    1
    (fun u => by
      have hu : Summable (fun n : ℕ => ‖u n‖) := by
        have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)).mp (lp.memℓp u)
        simpa [ENNReal.toReal_one] using h
      have hs : Summable (fun n : ℕ => ‖(match n with | 0 => (0 : ℝ) | k + 1 => u k)‖) := by
        rw [← summable_nat_add_iff 1]; exact hu
      rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
      change (∑' n : ℕ, ‖match n with | 0 => (0 : ℝ) | k + 1 => u k‖) ≤ ∑' n : ℕ, ‖u n‖
      rw [hs.tsum_eq_zero_add]
      simp)

/-- Bounded linear left shift `S* : l^1(N) ->L[R] l^1(N)`, `(S* u)_n = u_{n+1}`. -/
noncomputable def leftShiftCLM : Ell1Nat →L[ℝ] Ell1Nat :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        ⟨fun n => u (n + 1), by
          have hu : Summable (fun n : ℕ => ‖u n‖) := by
            have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)).mp (lp.memℓp u)
            simpa [ENNReal.toReal_one] using h
          refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)).mpr ?_
          simp only [ENNReal.toReal_one, Real.rpow_one]
          exact (summable_nat_add_iff 1).mpr hu⟩
      map_add' := fun u v => by ext n; simp
      map_smul' := fun c u => by ext n; simp }
    1
    (fun u => by
      have hu : Summable (fun n : ℕ => ‖u n‖) := by
        have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)).mp (lp.memℓp u)
        simpa [ENNReal.toReal_one] using h
      rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
      change (∑' n : ℕ, ‖u (n + 1)‖) ≤ ∑' n : ℕ, ‖u n‖
      rw [hu.tsum_eq_zero_add]
      simp)

/-- **Counterexample H1-CE1 (Infinite-Dimensional Left-Inverse Trap on `l^1(N)`):**
For `L = S` (right shift), `A = S*` (left shift), `B = 0`, `f = e_0`, `uBar = 0` on `l^1(N)`:
`A ∘ L = id` (`Z1 = 0`), `A (F 0) = 0` (`Y0 = 0`), and `Z2 = 0`, so every radii-polynomial
condition holds for every `r > 0`, YET `F u = S u - e_0 = 0` has NO solution anywhere in `l^1(N)`.
This proves `‖I - A DF(uBar)‖ < 1` does NOT imply `Function.Injective A` in infinite dimensions. -/
theorem left_shift_noninjective_radii_polynomial_refutation :
    leftShiftCLM.comp rightShiftCLM = ContinuousLinearMap.id ℝ Ell1Nat ∧
    leftShiftCLM (-e0Ell1) = 0 ∧
    (∀ u : Ell1Nat, rightShiftCLM u - e0Ell1 ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · ext u n
    rfl
  · ext n
    change (leftShiftCLM (-e0Ell1)) n = 0
    change (-e0Ell1) (n + 1) = 0
    simp [e0Ell1, lp.single_apply]
  · intro u hu
    have h0 := congrArg (fun v : Ell1Nat => v 0) hu
    simp [rightShiftCLM, e0Ell1, lp.single_apply] at h0

/-- Genuine self-map contraction `T : c_{00} → c_{00}` defined by `T(u)_0 = 1/2`,
`T(u)_{n+1} = (1/2) * u_n` (equivalently `u - (I - (1/2) S) u + (1/2) e_0`). -/
noncomputable def shiftedContractionC00 (u : ℕ →₀ ℝ) : ℕ →₀ ℝ :=
  Finsupp.single 0 (1 / 2 : ℝ) +
    (u.mapDomain Nat.succ).mapRange (fun x => (1 / 2 : ℝ) * x) (by simp)

/-- `l^1` norm on finitely supported sequences `c_{00} = (ℕ →₀ ℝ)`. -/
def l1NormC00 (u : ℕ →₀ ℝ) : ℝ :=
  u.sum (fun _ x => |x|)

/-- **Counterexample H1-CE2 (Incomplete `c_{00}` Genuine Self-Map Contraction Escape):**
On finitely supported sequences `c_{00} = (ℕ →₀ ℝ)` equipped with the `l^1` norm, the shifted
affine map `T(u)_0 = 1/2`, `T(u)_{n+1} = u_n / 2` genuinely maps `c_{00} → c_{00}` with exact
`Y0 = ‖T(0)‖_1 = 1/2`, exact contraction `‖T(u) - T(v)‖_1 = (1/2) * ‖u - v‖_1` (`Z1 = 1/2`,
`Z2 = 0`), and radii-polynomial closure at `r = 1` (`Y0 + Z1 * r = 1 <= 1`, `Z1 = 1/2 < 1`),
YET `T` has NO fixed point in `c_{00}` (its unique `l^1(ℕ)` fixed point `(2^{-(n+1)})_n` has
infinite support). -/
theorem incomplete_c00_contraction_escape_refutation :
    (l1NormC00 (shiftedContractionC00 0) = 1 / 2) ∧
    (∀ u v : ℕ →₀ ℝ,
      l1NormC00 (shiftedContractionC00 u - shiftedContractionC00 v) = (1 / 2 : ℝ) * l1NormC00 (u - v)) ∧
    ((1 / 2 : ℝ) + (1 / 2 : ℝ) * 1 ≤ 1 ∧ (1 / 2 : ℝ) < 1) ∧
    ¬ ∃ u : ℕ →₀ ℝ, shiftedContractionC00 u = u := by
  have hval0 : ∀ u : ℕ →₀ ℝ, shiftedContractionC00 u 0 = 1 / 2 := by
    intro u
    simp only [shiftedContractionC00, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.mapRange_apply]
    have hnot : (0 : ℕ) ∉ Set.range Nat.succ := by simp
    rw [Finsupp.mapDomain_notin_range u 0 hnot]
    norm_num
  have hvalS : ∀ (u : ℕ →₀ ℝ) (n : ℕ), shiftedContractionC00 u (n + 1) = (1 / 2 : ℝ) * u n := by
    intro u n
    simp only [shiftedContractionC00, Finsupp.add_apply, Finsupp.single_apply,
      Finsupp.mapRange_apply]
    have hne : (0 : ℕ) ≠ n + 1 := Nat.succ_ne_zero n |>.symm
    rw [if_neg hne, zero_add, Finsupp.mapDomain_apply Nat.succ_injective]
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · have hT0 : shiftedContractionC00 0 = Finsupp.single 0 (1 / 2 : ℝ) := by
      ext n
      cases n with
      | zero => simp [hval0]
      | succ k => simp [hvalS]
    rw [hT0, l1NormC00, Finsupp.sum_single_index (by simp)]
    norm_num
  · intro u v
    set d : ℕ →₀ ℝ := u - v
    have hdiff : shiftedContractionC00 u - shiftedContractionC00 v =
        (d.mapDomain Nat.succ).mapRange (fun x => (1 / 2 : ℝ) * x) (by simp) := by
      ext n
      cases n with
      | zero =>
        simp only [Finsupp.sub_apply, hval0, sub_self, Finsupp.mapRange_apply]
        have hnot : (0 : ℕ) ∉ Set.range Nat.succ := by simp
        rw [Finsupp.mapDomain_notin_range d 0 hnot, mul_zero]
      | succ k =>
        simp only [Finsupp.sub_apply, hvalS, Finsupp.mapRange_apply,
          Finsupp.mapDomain_apply Nat.succ_injective, d]
        ring
    rw [hdiff, l1NormC00, l1NormC00]
    rw [Finsupp.sum_mapRange_index (by simp)]
    rw [Finsupp.sum_mapDomain_index_inj Nat.succ_injective]
    simp only [Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  · rintro ⟨u, hu⟩
    have hval : ∀ n : ℕ, u n = (1 / 2 : ℝ) ^ (n + 1) := by
      intro n
      induction n with
      | zero =>
        have h0 := congrArg (fun f : ℕ →₀ ℝ => f 0) hu
        rw [hval0] at h0
        simpa using h0.symm
      | succ k ih =>
        have hk := congrArg (fun f : ℕ →₀ ℝ => f (k + 1)) hu
        rw [hvalS, ih] at hk
        have hpow : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ (k + 1 + 1) := by ring
        linarith
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N ∉ u.support := by
      refine ⟨u.support.sup id + 1, fun hmem => ?_⟩
      have hle : u.support.sup id + 1 ≤ u.support.sup id := Finset.le_sup (f := id) hmem
      omega
    have hu0 : u N = 0 := Finsupp.notMem_support_iff.mp hN
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (N + 1) := by positivity
    linarith [hval N]

/-! ## H2: Concrete Weighted Wiener Banach Space `WienerSpace s`, Leray Convection, & Subspace Persistence -/

/-- Three-component complex Euclidean fiber `C^3` whose norm equals `cNorm`. -/
abbrev Vec3 := EuclideanSpace ℂ (Fin 3)

lemma vec3_norm_eq_cNorm (v : Vec3) : ‖v‖ = cNorm (fun i => v i) := by
  rw [EuclideanSpace.norm_eq]
  unfold cNorm
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_eq_norm_sq]

/-- Concrete infinite-dimensional weighted Wiener Banach space `A_s(T_1^3)` indexed by `s : ℕ`:
distinct indices `s1 ≠ s2` produce distinct types so weighted modes cannot be silently
reinterpreted across scales. An element `x : WienerSpace s` stores the weighted Fourier modes
`x.toLp k = wWeight s k • a k` in `lp (fun _ : Wave => Vec3) 1`, inheriting `NormedAddCommGroup`,
`NormedSpace ℝ`, and `CompleteSpace` with exact norm `‖x‖ = ∑' k, wWeight s k * cNorm (a k)`. -/
@[ext]
structure WienerSpace (s : ℕ) where
  toLp : lp (fun _ : Wave => Vec3) 1

noncomputable def wienerToLpEquiv (s : ℕ) : WienerSpace s ≃ lp (fun _ : Wave => Vec3) 1 :=
  ⟨WienerSpace.toLp, WienerSpace.mk, fun _ => rfl, fun _ => rfl⟩

noncomputable instance (s : ℕ) : AddCommGroup (WienerSpace s) :=
  (wienerToLpEquiv s).addCommGroup

noncomputable instance (s : ℕ) : Module ℝ (WienerSpace s) :=
  (wienerToLpEquiv s).module ℝ

noncomputable instance (s : ℕ) : NormedAddCommGroup (WienerSpace s) :=
  NormedAddCommGroup.induced (WienerSpace s) (lp (fun _ : Wave => Vec3) 1)
    ({ toFun := WienerSpace.toLp, map_zero' := rfl, map_add' := fun _ _ => rfl } :
      WienerSpace s →+ lp (fun _ : Wave => Vec3) 1)
    (fun _ _ h => WienerSpace.ext h)

noncomputable instance (s : ℕ) : NormedSpace ℝ (WienerSpace s) where
  norm_smul_le c x := norm_smul_le c x.toLp

/-- Linear isometry equivalence between `WienerSpace s` and its weighted `lp` storage. -/
noncomputable def wienerToLpLinearIsometryEquiv (s : ℕ) :
    WienerSpace s ≃ₗᵢ[ℝ] lp (fun _ : Wave => Vec3) 1 where
  toFun := WienerSpace.toLp
  invFun := WienerSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

noncomputable instance (s : ℕ) : CompleteSpace (WienerSpace s) :=
  let ue : WienerSpace s ≃ᵤ lp (fun _ : Wave => Vec3) 1 :=
    { toEquiv := wienerToLpEquiv s
      uniformContinuous_toFun := (wienerToLpLinearIsometryEquiv s).isometry.uniformContinuous
      uniformContinuous_invFun := (wienerToLpLinearIsometryEquiv s).symm.isometry.uniformContinuous }
  (completeSpace_congr ue.isUniformEmbedding).mpr inferInstance

@[simp] lemma wienerSpace_toLp_zero (s : ℕ) : (0 : WienerSpace s).toLp = 0 := rfl
@[simp] lemma wienerSpace_toLp_add (s : ℕ) (x y : WienerSpace s) : (x + y).toLp = x.toLp + y.toLp := rfl
@[simp] lemma wienerSpace_toLp_sub (s : ℕ) (x y : WienerSpace s) : (x - y).toLp = x.toLp - y.toLp := rfl
@[simp] lemma wienerSpace_toLp_neg (s : ℕ) (x : WienerSpace s) : (-x).toLp = -x.toLp := rfl
@[simp] lemma wienerSpace_toLp_smul (s : ℕ) (c : ℝ) (x : WienerSpace s) : (c • x).toLp = c • x.toLp := rfl
@[simp] lemma wienerSpace_norm_eq (s : ℕ) (x : WienerSpace s) : ‖x‖ = ‖x.toLp‖ := rfl

/-- Unweighted Fourier coefficient extraction `a k i = (wWeight s k)⁻¹ * x.toLp k i`. -/
noncomputable def toCoeff (s : ℕ) (x : WienerSpace s) (k : Wave) (i : Fin 3) : ℂ :=
  (((wWeight s k)⁻¹ : ℝ) : ℂ) * x.toLp k i

lemma toCoeff_zero (s : ℕ) (k : Wave) (i : Fin 3) : toCoeff s 0 k i = 0 := by
  simp [toCoeff]

lemma toCoeff_add (s : ℕ) (x y : WienerSpace s) (k : Wave) (i : Fin 3) :
    toCoeff s (x + y) k i = toCoeff s x k i + toCoeff s y k i := by
  unfold toCoeff
  change (((wWeight s k)⁻¹ : ℝ) : ℂ) * (x.toLp k i + y.toLp k i) = _
  ring

lemma toCoeff_sub (s : ℕ) (x y : WienerSpace s) (k : Wave) (i : Fin 3) :
    toCoeff s (x - y) k i = toCoeff s x k i - toCoeff s y k i := by
  unfold toCoeff
  change (((wWeight s k)⁻¹ : ℝ) : ℂ) * (x.toLp k i - y.toLp k i) = _
  ring

lemma toCoeff_smul (s : ℕ) (c : ℝ) (x : WienerSpace s) (k : Wave) (i : Fin 3) :
    toCoeff s (c • x) k i = (c : ℂ) * toCoeff s x k i := by
  unfold toCoeff
  change (((wWeight s k)⁻¹ : ℝ) : ℂ) * ((c : ℂ) * x.toLp k i) = _
  ring

lemma wienerSpace_ext_toCoeff {s : ℕ} {x y : WienerSpace s}
    (h : ∀ k i, toCoeff s x k i = toCoeff s y k i) : x = y := by
  apply WienerSpace.ext
  ext k i
  have hk := h k i
  unfold toCoeff at hk
  have hw : (((wWeight s k)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (inv_ne_zero (wWeight_pos s k).ne')
  exact mul_left_cancel₀ hw hk

/-- Explicit physical-coefficient-preserving continuous linear embedding
`WienerSpace s₂ →L[ℝ] WienerSpace s₁` for `s₁ ≤ s₂` (`toCoeff s₁ (wienerEmbed hs x) = toCoeff s₂ x`). -/
noncomputable def wienerEmbed {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) : WienerSpace s₂ →L[ℝ] WienerSpace s₁ :=
  have hratio_le : ∀ k : Wave, wWeight s₁ k / wWeight s₂ k ≤ 1 := fun k => by
    have hge1 : (1 : ℝ) ≤ max 1 (qNorm k) := le_max_left 1 _
    have hpow : wWeight s₁ k ≤ wWeight s₂ k := pow_le_pow_right₀ hge1 hs
    exact (div_le_one (wWeight_pos s₂ k)).mpr hpow
  have hmem : ∀ x : WienerSpace s₂,
      Memℓp (fun k : Wave => (wWeight s₁ k / wWeight s₂ k) • x.toLp k) 1 := by
    intro x
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one]
    have hx : Summable (fun k : Wave => ‖x.toLp k‖) := by
      have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)).mp x.toLp.2
      simpa [ENNReal.toReal_one] using h
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (wWeight_pos s₁ k) (wWeight_pos s₂ k))]
    exact mul_le_of_le_one_left (norm_nonneg _) (hratio_le k)
  LinearMap.mkContinuous
    { toFun := fun x => ⟨⟨fun k => (wWeight s₁ k / wWeight s₂ k) • x.toLp k, hmem x⟩⟩
      map_add' := fun x y => by
        apply WienerSpace.ext; ext k i
        change (((wWeight s₁ k / wWeight s₂ k : ℝ) : ℂ) * (x.toLp k i + y.toLp k i)) =
          (((wWeight s₁ k / wWeight s₂ k : ℝ) : ℂ) * x.toLp k i) +
            (((wWeight s₁ k / wWeight s₂ k : ℝ) : ℂ) * y.toLp k i)
        ring
      map_smul' := fun c x => by
        apply WienerSpace.ext; ext k i
        change (((wWeight s₁ k / wWeight s₂ k : ℝ) : ℂ) * ((c : ℂ) * x.toLp k i)) =
          (c : ℂ) * (((wWeight s₁ k / wWeight s₂ k : ℝ) : ℂ) * x.toLp k i)
        ring }
    1
    (fun x => by
      rw [one_mul, wienerSpace_norm_eq, wienerSpace_norm_eq,
        lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
      have hx : Summable (fun k : Wave => ‖x.toLp k‖) := by
        have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)).mp x.toLp.2
        simpa [ENNReal.toReal_one] using h
      have hterm : ∀ k : Wave, ‖(wWeight s₁ k / wWeight s₂ k) • x.toLp k‖ ≤ ‖x.toLp k‖ := fun k => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (wWeight_pos s₁ k) (wWeight_pos s₂ k))]
        exact mul_le_of_le_one_left (norm_nonneg _) (hratio_le k)
      exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hx).tsum_le_tsum hterm hx)

lemma toCoeff_wienerEmbed {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (x : WienerSpace s₂) (k : Wave) (i : Fin 3) :
    toCoeff s₁ (wienerEmbed hs x) k i = toCoeff s₂ x k i := by
  unfold toCoeff wienerEmbed
  change (((wWeight s₁ k)⁻¹ : ℝ) : ℂ) * (((wWeight s₁ k / wWeight s₂ k : ℝ) : ℂ) * x.toLp k i) =
    (((wWeight s₂ k)⁻¹ : ℝ) : ℂ) * x.toLp k i
  rw [← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  have hw1 : wWeight s₁ k ≠ 0 := (wWeight_pos s₁ k).ne'
  have hw2 : wWeight s₂ k ≠ 0 := (wWeight_pos s₂ k).ne'
  field_simp [hw1, hw2]

lemma wienerSpace_mode_norm (s : ℕ) (x : WienerSpace s) (k : Wave) :
    wWeight s k * cNorm (toCoeff s x k) = ‖x.toLp k‖ := by
  have hwpos : 0 < wWeight s k := wWeight_pos s k
  rw [vec3_norm_eq_cNorm]
  unfold cNorm toCoeff
  have hsq : (∑ j : Fin 3, Complex.normSq ((((wWeight s k)⁻¹ : ℝ) : ℂ) * x.toLp k j)) =
      ((wWeight s k)⁻¹) ^ 2 * ∑ j : Fin 3, Complex.normSq (x.toLp k j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.normSq_mul, Complex.normSq_ofReal, ← sq]
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hwpos.le), ← mul_assoc,
    mul_inv_cancel₀ hwpos.ne', one_mul]

/-- Every element of `WienerSpace s` lies in `InWiener s` with exact norm identity. -/
theorem wienerSpace_inWiener_and_norm (s : ℕ) (x : WienerSpace s) :
    InWiener s (toCoeff s x) ∧
    ‖x‖ = ∑' k : Wave, wWeight s k * cNorm (toCoeff s x k) := by
  have hx : Summable (fun k : Wave => ‖x.toLp k‖) := by
    have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)).mp x.toLp.2
    simpa [ENNReal.toReal_one] using h
  have hfun : (fun k : Wave => wWeight s k * cNorm (toCoeff s x k)) = fun k => ‖x.toLp k‖ :=
    funext (wienerSpace_mode_norm s x)
  refine ⟨?_, ?_⟩
  · unfold InWiener; rw [hfun]; exact hx
  · rw [wienerSpace_norm_eq, hfun, lp.norm_eq_tsum_rpow (by norm_num)]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]

/-- Continuous real-linear coordinate evaluation `x ↦ toCoeff s x k i`. -/
lemma continuous_toCoeff (s : ℕ) (k : Wave) (i : Fin 3) :
    Continuous (fun x : WienerSpace s => toCoeff s x k i) := by
  unfold toCoeff
  let evalK : WienerSpace s →L[ℝ] Vec3 :=
    LinearMap.mkContinuous
      { toFun := fun x => x.toLp k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1
      (fun x => by
        rw [one_mul, wienerSpace_norm_eq]
        exact lp.norm_apply_le_norm (by norm_num : (1 : ENNReal) ≠ 0) x.toLp k)
  have hev_i : Continuous (fun v : Vec3 => v i) := PiLp.continuous_apply 2 _ i
  exact continuous_const.mul (hev_i.comp evalK.continuous)

/-- **Closed Invariant Subspaces of `WienerSpace s`:**
`Hermitian`, `Solenoidal`, `ZeroMean`, and fixed-point loci of continuous linear symmetries `G`
are all closed subsets of `WienerSpace s`. -/
theorem wienerSpace_invariant_subspaces_closed (s : ℕ) (G : WienerSpace s →L[ℝ] WienerSpace s) :
    IsClosed {x : WienerSpace s | IsHermitian (toCoeff s x)} ∧
    IsClosed {x : WienerSpace s | IsSolenoidal (toCoeff s x)} ∧
    IsClosed {x : WienerSpace s | ∀ i : Fin 3, toCoeff s x 0 i = 0} ∧
    IsClosed {x : WienerSpace s | G x = x} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hEq : {x : WienerSpace s | IsHermitian (toCoeff s x)} =
        ⋂ k : Wave, ⋂ i : Fin 3, {x : WienerSpace s | toCoeff s x (-k) i = star (toCoeff s x k i)} := by
      ext x; simp [IsHermitian]
    rw [hEq]
    refine isClosed_iInter fun k => isClosed_iInter fun i =>
      isClosed_eq (continuous_toCoeff s (-k) i) (continuous_star.comp (continuous_toCoeff s k i))
  · have hEq : {x : WienerSpace s | IsSolenoidal (toCoeff s x)} =
        ⋂ k : Wave, {x : WienerSpace s | (∑ j : Fin 3, (qVec k j : ℂ) * toCoeff s x k j) = 0} := by
      ext x; simp [IsSolenoidal]
    rw [hEq]
    refine isClosed_iInter fun k =>
      isClosed_eq (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_toCoeff s k j))
        continuous_const
  · have hEq : {x : WienerSpace s | ∀ i : Fin 3, toCoeff s x 0 i = 0} =
        ⋂ i : Fin 3, {x : WienerSpace s | toCoeff s x 0 i = 0} := by
      ext x; simp
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_eq (continuous_toCoeff s 0 i) continuous_const
  · exact isClosed_eq G.continuous continuous_id

/-- **Closed Subspace Fixed-Point Persistence:**
If `S ⊆ X` is closed, `uBar ∈ S`, and `T` is a contraction on `closedBall uBar r` mapping
`S ∩ closedBall uBar r` into `S`, then the unique fixed point `uStar` automatically lies in `S`. -/
theorem closed_subspace_fixed_point_persistence
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {T : X → X} {uBar uStar : X} {r K : ℝ} {S : Set X}
    (hS_closed : IsClosed S) (huBar_S : uBar ∈ S)
    (hT_S : ∀ u ∈ S ∩ Metric.closedBall uBar r, T u ∈ S)
    (hT_self : ∀ u ∈ Metric.closedBall uBar r, T u ∈ Metric.closedBall uBar r)
    (hK_nn : 0 ≤ K) (hK_lt : K < 1)
    (hT_lip : ∀ u ∈ Metric.closedBall uBar r, ∀ v ∈ Metric.closedBall uBar r,
      dist (T u) (T v) ≤ K * dist u v)
    (huStar_mem : uStar ∈ Metric.closedBall uBar r) (huStar_fix : T uStar = uStar) :
    uStar ∈ S := by
  have hr_nn : 0 ≤ r := le_trans dist_nonneg (Metric.mem_closedBall.mp huStar_mem)
  have hiter_mem : ∀ n : ℕ, (T^[n] uBar) ∈ S ∧ (T^[n] uBar) ∈ Metric.closedBall uBar r := by
    intro n
    induction n with
    | zero => exact ⟨huBar_S, Metric.mem_closedBall_self hr_nn⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨hT_S _ ih, hT_self _ ih.2⟩
  have hdist_le : ∀ n : ℕ, dist (T^[n] uBar) uStar ≤ K ^ n * dist uBar uStar := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      calc dist (T (T^[n] uBar)) uStar
          = dist (T (T^[n] uBar)) (T uStar) := by rw [huStar_fix]
        _ ≤ K * dist (T^[n] uBar) uStar := hT_lip _ (hiter_mem n).2 _ huStar_mem
        _ ≤ K * (K ^ n * dist uBar uStar) := mul_le_mul_of_nonneg_left ih hK_nn
        _ = K ^ (n + 1) * dist uBar uStar := by ring
  have htend : Filter.Tendsto (fun n : ℕ => T^[n] uBar) Filter.atTop (nhds uStar) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow : Filter.Tendsto (fun n : ℕ => K ^ n * dist uBar uStar) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hK_nn hK_lt).mul_const (dist uBar uStar)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hK_nn n) dist_nonneg)] at hlt
    exact lt_of_le_of_lt (hdist_le n) hlt
  exact hS_closed.mem_of_tendsto htend (Filter.Eventually.of_forall fun n => (hiter_mem n).1)

/-- Bilinear Fourier convection `convectionBilin a b k i = ∑' l, (∑ j, a (k-l) j * (I * q_l^j)) * b l i`. -/
noncomputable def convectionBilin (a b : Wave → Fin 3 → ℂ) (k : Wave) (i : Fin 3) : ℂ :=
  ∑' l : Wave, (∑ j : Fin 3, a (k - l) j * ((qVec l j : ℂ) * Complex.I)) * b l i

/-- Exact Euclidean Leray projection non-expansiveness `cNorm (lerayProj h k) ≤ cNorm (h k)` (`C_P = 1`). -/
lemma cNorm_lerayProj_le_one (h : Wave → Fin 3 → ℂ) (k : Wave) :
    cNorm (lerayProj h k) ≤ cNorm (h k) := by
  by_cases hk : k = 0
  · subst hk; simp [lerayProj, cNorm]
  · have hqpos : 0 < qNormSq k := qNormSq_pos_of_ne_zero hk
    set s : ℂ := (∑ j : Fin 3, (qVec k j : ℂ) * h k j) / (qNormSq k : ℂ)
    have hleray : ∀ i : Fin 3, lerayProj h k i = h k i - s * (qVec k i : ℂ) := by
      intro i; unfold lerayProj; rw [if_neg hk]; dsimp [s]; ring
    have hsq_le : ∑ i : Fin 3, Complex.normSq (lerayProj h k i) ≤
        ∑ i : Fin 3, Complex.normSq (h k i) := by
      have hpyth : (∑ i : Fin 3, Complex.normSq (h k i - s * (qVec k i : ℂ))) +
          (∑ i : Fin 3, Complex.normSq (s * (qVec k i : ℂ))) =
          ∑ i : Fin 3, Complex.normSq (h k i) := by
        have hpoint : ∀ i : Fin 3,
            Complex.normSq (h k i - s * (qVec k i : ℂ)) + Complex.normSq (s * (qVec k i : ℂ)) =
            Complex.normSq (h k i) + 2 * Complex.normSq s * (qVec k i) ^ 2 -
              2 * (s * (qVec k i : ℂ) * (starRingEnd ℂ) (h k i)).re := by
          intro i
          have hre : (h k i * (starRingEnd ℂ) (s * (qVec k i : ℂ))).re =
              (s * (qVec k i : ℂ) * (starRingEnd ℂ) (h k i)).re := by
            have h1 := Complex.conj_re (s * (qVec k i : ℂ) * (starRingEnd ℂ) (h k i))
            rw [map_mul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at h1
            have h2 : (starRingEnd ℂ) s * (starRingEnd ℂ) (qVec k i : ℂ) * h k i =
                h k i * (starRingEnd ℂ) (s * (qVec k i : ℂ)) := by rw [map_mul]; ring
            rw [h2] at h1; exact h1
          rw [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_ofReal, ← sq, hre]; ring
        rw [← Finset.sum_add_distrib]
        simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hdot : (∑ i : Fin 3, (s * (qVec k i : ℂ) * (starRingEnd ℂ) (h k i)).re) =
            Complex.normSq s * qNormSq k := by
          have hsum_c : (∑ i : Fin 3, s * (qVec k i : ℂ) * (starRingEnd ℂ) (h k i)) =
              s * (starRingEnd ℂ) (∑ i : Fin 3, (qVec k i : ℂ) * h k i) := by
            rw [map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_mul, Complex.conj_ofReal]; ring
          have hnum : (∑ i : Fin 3, (qVec k i : ℂ) * h k i) = s * (qNormSq k : ℂ) := by
            dsimp [s]
            have hqne : (qNormSq k : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
            field_simp [hqne]
          rw [← Complex.re_sum, hsum_c, hnum, map_mul, Complex.conj_ofReal, ← mul_assoc,
            Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
        have hqsum : (∑ i : Fin 3, (qVec k i) ^ 2) = qNormSq k := rfl
        rw [hqsum, hdot]; ring
      have hnn : 0 ≤ ∑ i : Fin 3, Complex.normSq (s * (qVec k i : ℂ)) :=
        Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
      have heq : (∑ i : Fin 3, Complex.normSq (lerayProj h k i)) =
          ∑ i : Fin 3, Complex.normSq (h k i - s * (qVec k i : ℂ)) :=
        Finset.sum_congr rfl fun i _ => by rw [hleray i]
      linarith
    exact Real.sqrt_le_sqrt hsq_le

/-- Pointwise Euclidean Cauchy-Schwarz bound for a single convection mode:
`cNorm (convectionBilin a b k) ≤ ∑' l, cNorm (a (k - l)) * (qNorm l * cNorm (b l))`. -/
lemma cNorm_convectionBilin_le
    {a b : Wave → Fin 3 → ℂ} (ha0 : InWiener 0 a) (hb1 : InWiener 1 b) (k : Wave) :
    cNorm (convectionBilin a b k) ≤
      ∑' l : Wave, cNorm (a (k - l)) * (qNorm l * cNorm (b l)) := by
  have ha_s : Summable (fun l : Wave => cNorm (a l)) := by simpa [InWiener, wWeight] using ha0
  have hb_s : Summable (fun l : Wave => qNorm l * cNorm (b l)) := by
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (fun l => mul_le_mul_of_nonneg_right (qNorm_le_wWeight_one l) (Real.sqrt_nonneg _)) hb1
  have ha_sup : ∀ l : Wave, cNorm (a (k - l)) ≤ ∑' m : Wave, cNorm (a m) := fun l =>
    ha_s.le_tsum (k - l) (fun m _ => Real.sqrt_nonneg _)
  have hmaj_sum : Summable (fun l : Wave => cNorm (a (k - l)) * (qNorm l * cNorm (b l))) := by
    refine Summable.of_nonneg_of_le
      (fun l => mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      (fun l => mul_le_mul_of_nonneg_right (ha_sup l)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      (hb_s.mul_left _)
  -- Work in `Vec3` (`EuclideanSpace ℂ (Fin 3)`) so triangle inequality `‖∑' l, v l‖ ≤ ∑' l, ‖v l‖` applies cleanly!
  let term : Wave → Vec3 := fun l =>
    WithLp.toLp 2 (fun i => (∑ j : Fin 3, a (k - l) j * ((qVec l j : ℂ) * Complex.I)) * b l i)
  have hterm_norm : ∀ l : Wave, ‖term l‖ ≤ cNorm (a (k - l)) * (qNorm l * cNorm (b l)) := by
    intro l
    rw [vec3_norm_eq_cNorm]
    set sc : ℂ := ∑ j : Fin 3, a (k - l) j * ((qVec l j : ℂ) * Complex.I)
    have hsc_le : ‖sc‖ ≤ cNorm (a (k - l)) * qNorm l := by
      calc ‖sc‖
          ≤ ∑ j : Fin 3, ‖a (k - l) j * ((qVec l j : ℂ) * Complex.I)‖ := norm_sum_le _ _
        _ = ∑ j : Fin 3, ‖a (k - l) j‖ * |qVec l j| := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ Real.sqrt (∑ j : Fin 3, ‖a (k - l) j‖ ^ 2) *
              Real.sqrt (∑ j : Fin 3, |qVec l j| ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
        _ = cNorm (a (k - l)) * qNorm l := by
            unfold cNorm qNorm qNormSq
            congr 1
            · congr 1; refine Finset.sum_congr rfl fun j _ => (Complex.normSq_eq_norm_sq _).symm
            · congr 1; refine Finset.sum_congr rfl fun j _ => sq_abs _
    have hsc_cNorm : cNorm (fun i => sc * b l i) = ‖sc‖ * cNorm (b l) := by
      unfold cNorm
      have hsq : (∑ j : Fin 3, Complex.normSq (sc * b l j)) =
          ‖sc‖ ^ 2 * ∑ j : Fin 3, Complex.normSq (b l j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq]
      rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    calc cNorm (fun i => sc * b l i)
        = ‖sc‖ * cNorm (b l) := hsc_cNorm
      _ ≤ (cNorm (a (k - l)) * qNorm l) * cNorm (b l) :=
          mul_le_mul_of_nonneg_right hsc_le (Real.sqrt_nonneg _)
      _ = cNorm (a (k - l)) * (qNorm l * cNorm (b l)) := by ring
  have hterm_sum : Summable term := Summable.of_norm_bounded hmaj_sum hterm_norm
  have hcoord : ∀ i : Fin 3, (∑' l : Wave, term l) i = convectionBilin a b k i := by
    intro i
    let projI : Vec3 →L[ℂ] ℂ :=
      { toLinearMap :=
          { toFun := fun v => v i
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        cont := PiLp.continuous_apply 2 _ i }
    have hlin := projI.map_tsum hterm_sum
    simpa [convectionBilin, term, projI] using hlin
  calc cNorm (convectionBilin a b k)
      = ‖∑' l : Wave, term l‖ := by
        rw [vec3_norm_eq_cNorm]; congr 1; ext i; exact (hcoord i).symm
    _ ≤ ∑' l : Wave, ‖term l‖ := norm_tsum_le_tsum_norm hterm_sum.norm
    _ ≤ ∑' l : Wave, cNorm (a (k - l)) * (qNorm l * cNorm (b l)) :=
        hterm_sum.norm.tsum_le_tsum hterm_norm hmaj_sum

private lemma conv_double_tsum_eq {α : Type*} [AddCommGroup α] {f g : α → ℝ}
    (hf_nn : ∀ k, 0 ≤ f k) (hg_nn : ∀ l, 0 ≤ g l)
    (hf : Summable f) (hg : Summable g) :
    Summable (fun k : α => ∑' l : α, f (k - l) * g l) ∧
    (∑' k : α, ∑' l : α, f (k - l) * g l) = (∑' k : α, f k) * (∑' l : α, g l) := by
  have hprod : Summable (fun p : α × α => f p.1 * g p.2) :=
    hf.mul_of_nonneg hg hf_nn hg_nn
  let eShear : α × α ≃ α × α :=
    { toFun := fun p => (p.1 - p.2, p.2)
      invFun := fun p => (p.1 + p.2, p.2)
      left_inv := fun ⟨k, l⟩ => by simp
      right_inv := fun ⟨k, l⟩ => by simp }
  have hprod_shear : Summable (fun p : α × α => f (p.1 - p.2) * g p.2) :=
    hprod.comp_injective eShear.injective
  have hfib : HasSum (fun k : α => ∑' l : α, f (k - l) * g l)
      (∑' p : α × α, f (p.1 - p.2) * g p.2) :=
    hprod_shear.hasSum.prod_fiberwise (fun k => (hprod_shear.prod_factor k).hasSum)
  have hprod_eq : (∑' p : α × α, f (p.1 - p.2) * g p.2) = (∑' k : α, f k) * (∑' l : α, g l) := by
    have h1 : (∑' p : α × α, f (p.1 - p.2) * g p.2) = ∑' p : α × α, f p.1 * g p.2 :=
      eShear.tsum_eq (fun p : α × α => f p.1 * g p.2)
    have h2 : (∑' p : α × α, f p.1 * g p.2) = (∑' k : α, f k) * (∑' l : α, g l) := by
      have hfib2 : HasSum (fun k : α => ∑' l : α, f k * g l) (∑' p : α × α, f p.1 * g p.2) :=
        hprod.hasSum.prod_fiberwise (fun k => (hprod.prod_factor k).hasSum)
      rw [← hfib2.tsum_eq]
      simp_rw [tsum_mul_left, tsum_mul_right]
    exact h1.trans h2
  exact ⟨hfib.summable, hfib.tsum_eq.trans hprod_eq⟩

/-- **Positive Theorem H2 (Continuous Bilinear Leray Convection `A_2 × A_2 → A_0`):**
For every `u, v : WienerSpace 2`, the Leray-projected bilinear convection lies in `InWiener 0`
with exact Euclidean norm bound `∑' k, cNorm (lerayProj (convectionBilin (toCoeff 2 u) (toCoeff 2 v)) k) ≤ ‖u‖ * ‖v‖`. -/
theorem wienerSpace_leray_convection_bound (u v : WienerSpace 2) :
    InWiener 0 (lerayProj (convectionBilin (toCoeff 2 u) (toCoeff 2 v))) ∧
    (∑' k : Wave, cNorm (lerayProj (convectionBilin (toCoeff 2 u) (toCoeff 2 v)) k)) ≤ ‖u‖ * ‖v‖ := by
  have hu := wienerSpace_inWiener_and_norm 2 u
  have hv := wienerSpace_inWiener_and_norm 2 v
  set a : Wave → Fin 3 → ℂ := toCoeff 2 u
  set b : Wave → Fin 3 → ℂ := toCoeff 2 v
  have hw_ge1 : ∀ k : Wave, (1 : ℝ) ≤ wWeight 2 k := fun k => by
    unfold wWeight; exact one_le_pow₀ (le_max_left 1 _)
  have hw1_le2 : ∀ k : Wave, wWeight 1 k ≤ wWeight 2 k := fun k => by
    unfold wWeight
    have h1 : (1 : ℝ) ≤ max 1 (qNorm k) := le_max_left 1 _
    nlinarith
  have hu0 : InWiener 0 a := by
    unfold InWiener; simp only [wWeight, pow_zero, one_mul]
    refine Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) (fun k => ?_) hu.1
    have h1 := hw_ge1 k
    have hnn : 0 ≤ cNorm (a k) := Real.sqrt_nonneg _
    nlinarith
  have hv1 : InWiener 1 b := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (le_of_lt (wWeight_pos 1 k)) (Real.sqrt_nonneg _))
      (fun k => mul_le_mul_of_nonneg_right (hw1_le2 k) (Real.sqrt_nonneg _)) hv.1
  have ha_s : Summable (fun k : Wave => cNorm (a k)) := by simpa [InWiener, wWeight] using hu0
  have hb_s : Summable (fun l : Wave => qNorm l * cNorm (b l)) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (fun l => mul_le_mul_of_nonneg_right (qNorm_le_wWeight_one l) (Real.sqrt_nonneg _)) hv1
  have hconv := conv_double_tsum_eq
    (fun _ => Real.sqrt_nonneg _)
    (fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    ha_s hb_s
  have hpoint : ∀ k : Wave,
      cNorm (lerayProj (convectionBilin a b) k) ≤
        ∑' l : Wave, cNorm (a (k - l)) * (qNorm l * cNorm (b l)) := fun k =>
    le_trans (cNorm_lerayProj_le_one _ k) (cNorm_convectionBilin_le hu0 hv1 k)
  have hleray_sum : Summable (fun k : Wave => cNorm (lerayProj (convectionBilin a b) k)) :=
    Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) hpoint hconv.1
  refine ⟨by simpa [InWiener, wWeight] using hleray_sum, ?_⟩
  have hu_le : (∑' k : Wave, cNorm (a k)) ≤ ‖u‖ := by
    rw [hu.2]
    refine ha_s.tsum_le_tsum (fun k => ?_) hu.1
    have h1 := hw_ge1 k
    have hnn : 0 ≤ cNorm (a k) := Real.sqrt_nonneg _
    nlinarith
  have hv_le : (∑' l : Wave, qNorm l * cNorm (b l)) ≤ ‖v‖ := by
    rw [hv.2]
    refine hb_s.tsum_le_tsum (fun l => ?_) hv.1
    exact mul_le_mul_of_nonneg_right (le_trans (qNorm_le_wWeight_one l) (hw1_le2 l)) (Real.sqrt_nonneg _)
  calc ∑' k : Wave, cNorm (lerayProj (convectionBilin a b) k)
      ≤ ∑' k : Wave, ∑' l : Wave, cNorm (a (k - l)) * (qNorm l * cNorm (b l)) :=
        hleray_sum.tsum_le_tsum hpoint hconv.1
    _ = (∑' k : Wave, cNorm (a k)) * (∑' l : Wave, qNorm l * cNorm (b l)) := hconv.2
    _ ≤ ‖u‖ * ‖v‖ :=
        mul_le_mul hu_le hv_le (tsum_nonneg fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (norm_nonneg u)

/-- Closed real submodule of mean-zero, Hermitian, solenoidal fields in `WienerSpace s`. -/
noncomputable def physicalSubmodule (s : ℕ) : Submodule ℝ (WienerSpace s) where
  carrier := {x : WienerSpace s |
    IsHermitian (toCoeff s x) ∧ IsSolenoidal (toCoeff s x) ∧ ∀ i : Fin 3, toCoeff s x 0 i = 0}
  zero_mem' := by
    refine ⟨?_, ?_, ?_⟩
    · intro k i; simp [toCoeff_zero]
    · intro k; simp [toCoeff_zero]
    · intro i; exact toCoeff_zero s 0 i
  add_mem' := by
    rintro x y ⟨hxh, hxs, hx0⟩ ⟨hyh, hys, hy0⟩
    refine ⟨?_, ?_, ?_⟩
    · intro k i
      rw [toCoeff_add, toCoeff_add, hxh k i, hyh k i, star_add]
    · intro k
      simp_rw [toCoeff_add, mul_add, Finset.sum_add_distrib, hxs k, hys k, add_zero]
    · intro i
      rw [toCoeff_add, hx0 i, hy0 i, add_zero]
  smul_mem' := by
    rintro c x ⟨hxh, hxs, hx0⟩
    refine ⟨?_, ?_, ?_⟩
    · intro k i
      rw [toCoeff_smul, toCoeff_smul, hxh k i, star_mul', Complex.star_def, Complex.conj_ofReal]
    · intro k
      have hpull : (∑ j : Fin 3, (qVec k j : ℂ) * ((c : ℂ) * toCoeff s x k j)) =
          (c : ℂ) * ∑ j : Fin 3, (qVec k j : ℂ) * toCoeff s x k j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [toCoeff_smul]
      rw [hpull, hxs k, mul_zero]
    · intro i
      rw [toCoeff_smul, hx0 i, mul_zero]

lemma isClosed_physicalSubmodule (s : ℕ) :
    IsClosed (physicalSubmodule s : Set (WienerSpace s)) := by
  have hc := wienerSpace_invariant_subspaces_closed s (ContinuousLinearMap.id ℝ (WienerSpace s))
  exact hc.1.inter (hc.2.1.inter hc.2.2.1)

/-- Concrete real Banach space of mean-zero, Hermitian, solenoidal fields in `WienerSpace s`. -/
noncomputable abbrev PhysicalWienerSpace (s : ℕ) := physicalSubmodule s

noncomputable instance (s : ℕ) : CompleteSpace (PhysicalWienerSpace s) :=
  (isClosed_physicalSubmodule s).completeSpace_coe

lemma qNorm_ge_one_of_ne_zero {k : Wave} (hk : k ≠ 0) : (1 : ℝ) ≤ qNorm k := by
  have hex : ∃ j : Fin 3, k j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hk (funext hall)
  obtain ⟨j, hj⟩ := hex
  have hsq1 : (1 : ℝ) ≤ ((k j : ℤ) : ℝ) ^ 2 := by
    have habs : (1 : ℤ) ≤ |k j| := Int.one_le_abs hj
    have h1 : (1 : ℝ) ≤ |(k j : ℝ)| := by exact_mod_cast habs
    nlinarith [sq_abs (k j : ℝ)]
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hqj : (1 : ℝ) ≤ (qVec k j) ^ 2 := by
    unfold qVec
    rw [mul_pow]
    nlinarith
  have hsum : (1 : ℝ) ≤ qNormSq k := by
    unfold qNormSq
    calc (1 : ℝ) ≤ (qVec k j) ^ 2 := hqj
      _ ≤ ∑ i : Fin 3, (qVec k i) ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg (qVec k i)) (Finset.mem_univ j)
  unfold qNorm
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (qNormSq k) := Real.sqrt_le_sqrt hsum

lemma wWeight_two_eq_qNormSq {k : Wave} (hk : k ≠ 0) : wWeight 2 k = qNormSq k := by
  unfold wWeight
  rw [max_eq_right (qNorm_ge_one_of_ne_zero hk)]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma qVec_neg (k : Wave) (j : Fin 3) : qVec (-k) j = -qVec k j := by
  unfold qVec
  simp only [Pi.neg_apply, Int.cast_neg]
  ring

lemma qNormSq_neg (k : Wave) : qNormSq (-k) = qNormSq k := by
  unfold qNormSq
  refine Finset.sum_congr rfl fun j _ => by rw [qVec_neg, neg_sq]

lemma physical_toLp_zero_eq_zero {s : ℕ} (u : PhysicalWienerSpace s) (i : Fin 3) :
    u.1.toLp 0 i = 0 := by
  have h0 := u.2.2.2 i
  unfold toCoeff at h0
  have hw : (((wWeight s 0)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (inv_ne_zero (wWeight_pos s 0).ne')
  exact (mul_eq_zero.mp h0).resolve_left hw

/-- Concrete viscous Stokes operator `L_ν : PhysicalWienerSpace 2 →L[ℝ] PhysicalWienerSpace 0`
sending each Fourier coefficient `a k` to `(ν * |2π k|²) • a k`. On mean-zero fields (`k = 0`
vanishes, and `wWeight 2 k = qNormSq k` for `k ≠ 0`), `L_ν` scales the weighted `lp` modes by `ν`. -/
noncomputable def stokesOp (nu : ℝ) (hnu : 0 < nu) :
    PhysicalWienerSpace 2 →L[ℝ] PhysicalWienerSpace 0 :=
  have hmem : ∀ u : PhysicalWienerSpace 2,
      (⟨nu • u.1.toLp⟩ : WienerSpace 0) ∈ physicalSubmodule 0 := by
    intro u
    have hcoeff : ∀ k i, toCoeff 0 (⟨nu • u.1.toLp⟩ : WienerSpace 0) k i =
        ((nu * qNormSq k : ℝ) : ℂ) * toCoeff 2 u.1 k i := by
      intro k i
      by_cases hk : k = 0
      · subst hk
        have h0 := physical_toLp_zero_eq_zero u i
        have hq0 : qNormSq 0 = 0 := by simp [qNormSq, qVec]
        unfold toCoeff
        change (((wWeight 0 0)⁻¹ : ℝ) : ℂ) * ((nu : ℂ) * u.1.toLp 0 i) = _
        rw [h0, hq0]; simp
      · unfold toCoeff
        change (((wWeight 0 k)⁻¹ : ℝ) : ℂ) * ((nu : ℂ) * u.1.toLp k i) =
          ((nu * qNormSq k : ℝ) : ℂ) * ((((wWeight 2 k)⁻¹ : ℝ) : ℂ) * u.1.toLp k i)
        have hw0 : wWeight 0 k = 1 := by simp [wWeight]
        have hw2 : wWeight 2 k = qNormSq k := wWeight_two_eq_qNormSq hk
        have hqne : (qNormSq k : ℂ) ≠ 0 := by exact_mod_cast (qNormSq_pos_of_ne_zero hk).ne'
        rw [hw0, hw2]; push_cast; field_simp [hqne]
    refine ⟨?_, ?_, ?_⟩
    · intro k i
      rw [hcoeff (-k) i, hcoeff k i, qNormSq_neg, u.2.1 k i, star_mul', Complex.star_def, Complex.conj_ofReal]
    · intro k
      simp_rw [hcoeff k]
      have hpull : (∑ j : Fin 3, (qVec k j : ℂ) * (((nu * qNormSq k : ℝ) : ℂ) * toCoeff 2 u.1 k j)) =
          ((nu * qNormSq k : ℝ) : ℂ) * ∑ j : Fin 3, (qVec k j : ℂ) * toCoeff 2 u.1 k j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hpull, u.2.2.1 k, mul_zero]
    · intro i
      rw [hcoeff 0 i, u.2.2.2 i, mul_zero]
  LinearMap.mkContinuous
    { toFun := fun u => ⟨⟨nu • u.1.toLp⟩, hmem u⟩
      map_add' := fun u v => by
        apply Subtype.ext; apply WienerSpace.ext
        change nu • (u.1.toLp + v.1.toLp) = nu • u.1.toLp + nu • v.1.toLp
        rw [smul_add]
      map_smul' := fun c u => by
        apply Subtype.ext; apply WienerSpace.ext
        change nu • (c • u.1.toLp) = c • (nu • u.1.toLp)
        rw [smul_comm] }
    nu
    (fun u => by
      change ‖(⟨nu • u.1.toLp⟩ : WienerSpace 0)‖ ≤ nu * ‖u.1‖
      rw [wienerSpace_norm_eq, wienerSpace_norm_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hnu])

lemma toCoeff_stokesOp (nu : ℝ) (hnu : 0 < nu) (u : PhysicalWienerSpace 2) (k : Wave) (i : Fin 3) :
    toCoeff 0 (stokesOp nu hnu u).1 k i = ((nu * qNormSq k : ℝ) : ℂ) * toCoeff 2 u.1 k i := by
  by_cases hk : k = 0
  · subst hk
    have h0 := physical_toLp_zero_eq_zero u i
    have hq0 : qNormSq 0 = 0 := by simp [qNormSq, qVec]
    change (((wWeight 0 0)⁻¹ : ℝ) : ℂ) * ((nu : ℂ) * u.1.toLp 0 i) = _
    rw [h0, hq0]; simp
  · change (((wWeight 0 k)⁻¹ : ℝ) : ℂ) * ((nu : ℂ) * u.1.toLp k i) =
      ((nu * qNormSq k : ℝ) : ℂ) * ((((wWeight 2 k)⁻¹ : ℝ) : ℂ) * u.1.toLp k i)
    have hw0 : wWeight 0 k = 1 := by simp [wWeight]
    have hw2 : wWeight 2 k = qNormSq k := wWeight_two_eq_qNormSq hk
    have hqne : (qNormSq k : ℂ) ≠ 0 := by exact_mod_cast (qNormSq_pos_of_ne_zero hk).ne'
    rw [hw0, hw2]; push_cast; field_simp [hqne]

/-- Concrete exact inverse Stokes operator `A_ν : PhysicalWienerSpace 0 →L[ℝ] PhysicalWienerSpace 2`
satisfying `A_ν (L_ν u) = u`, `L_ν (A_ν y) = y`, `Function.Injective A_ν`, and `‖A_ν y‖ = ν⁻¹ * ‖y‖`. -/
noncomputable def stokesInvOp (nu : ℝ) (hnu : 0 < nu) :
    PhysicalWienerSpace 0 →L[ℝ] PhysicalWienerSpace 2 :=
  have hmem : ∀ y : PhysicalWienerSpace 0,
      (⟨nu⁻¹ • y.1.toLp⟩ : WienerSpace 2) ∈ physicalSubmodule 2 := by
    intro y
    have hcoeff : ∀ k i, toCoeff 2 (⟨nu⁻¹ • y.1.toLp⟩ : WienerSpace 2) k i =
        (((nu * wWeight 2 k)⁻¹ : ℝ) : ℂ) * toCoeff 0 y.1 k i := by
      intro k i
      unfold toCoeff
      have hw0 : wWeight 0 k = 1 := by simp [wWeight]
      change (((wWeight 2 k)⁻¹ : ℝ) : ℂ) * (((nu⁻¹ : ℝ) : ℂ) * y.1.toLp k i) =
        (((nu * wWeight 2 k)⁻¹ : ℝ) : ℂ) * ((((wWeight 0 k)⁻¹ : ℝ) : ℂ) * y.1.toLp k i)
      rw [hw0, inv_one, Complex.ofReal_one, one_mul, mul_inv]
      push_cast; ring
    refine ⟨?_, ?_, ?_⟩
    · intro k i
      rw [hcoeff (-k) i, hcoeff k i, y.2.1 k i, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hw_neg : wWeight 2 (-k) = wWeight 2 k := by
        unfold wWeight qNorm; rw [qNormSq_neg]
      rw [hw_neg]
    · intro k
      simp_rw [hcoeff k]
      have hpull : (∑ j : Fin 3, (qVec k j : ℂ) * ((((nu * wWeight 2 k)⁻¹ : ℝ) : ℂ) * toCoeff 0 y.1 k j)) =
          (((nu * wWeight 2 k)⁻¹ : ℝ) : ℂ) * ∑ j : Fin 3, (qVec k j : ℂ) * toCoeff 0 y.1 k j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hpull, y.2.2.1 k, mul_zero]
    · intro i
      rw [hcoeff 0 i, y.2.2.2 i, mul_zero]
  LinearMap.mkContinuous
    { toFun := fun y => ⟨⟨nu⁻¹ • y.1.toLp⟩, hmem y⟩
      map_add' := fun x y => by
        apply Subtype.ext; apply WienerSpace.ext
        change nu⁻¹ • (x.1.toLp + y.1.toLp) = nu⁻¹ • x.1.toLp + nu⁻¹ • y.1.toLp
        rw [smul_add]
      map_smul' := fun c y => by
        apply Subtype.ext; apply WienerSpace.ext
        change nu⁻¹ • (c • y.1.toLp) = c • (nu⁻¹ • y.1.toLp)
        rw [smul_comm] }
    nu⁻¹
    (fun y => by
      change ‖(⟨nu⁻¹ • y.1.toLp⟩ : WienerSpace 2)‖ ≤ nu⁻¹ * ‖y.1‖
      rw [wienerSpace_norm_eq, wienerSpace_norm_eq, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnu)])

lemma stokesInvOp_comp_stokesOp (nu : ℝ) (hnu : 0 < nu) :
    (stokesInvOp nu hnu).comp (stokesOp nu hnu) = ContinuousLinearMap.id ℝ (PhysicalWienerSpace 2) := by
  refine ContinuousLinearMap.ext fun u => Subtype.ext (WienerSpace.ext ?_)
  change nu⁻¹ • (nu • u.1.toLp) = u.1.toLp
  rw [inv_smul_smul₀ hnu.ne']

lemma stokesInvOp_injective (nu : ℝ) (hnu : 0 < nu) :
    Function.Injective (stokesInvOp nu hnu) := by
  intro x y hxy
  have h1 : stokesOp nu hnu (stokesInvOp nu hnu x) = stokesOp nu hnu (stokesInvOp nu hnu y) :=
    congrArg (stokesOp nu hnu) hxy
  have hid : ∀ z : PhysicalWienerSpace 0, stokesOp nu hnu (stokesInvOp nu hnu z) = z := fun z => by
    apply Subtype.ext; apply WienerSpace.ext
    change nu • (nu⁻¹ • z.1.toLp) = z.1.toLp
    rw [smul_inv_smul₀ hnu.ne']
  rwa [hid x, hid y] at h1

lemma stokesInvOp_norm_le (nu : ℝ) (hnu : 0 < nu) (y : PhysicalWienerSpace 0) :
    ‖stokesInvOp nu hnu y‖ ≤ nu⁻¹ * ‖y‖ := by
  change ‖(⟨nu⁻¹ • y.1.toLp⟩ : WienerSpace 2)‖ ≤ nu⁻¹ * ‖y.1‖
  rw [wienerSpace_norm_eq, wienerSpace_norm_eq, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hnu)]

/-- Leray projection preserves solenoidality at every mode `k`. -/
lemma lerayProj_solenoidal (h : Wave → Fin 3 → ℂ) : IsSolenoidal (lerayProj h) := by
  intro k
  by_cases hk : k = 0
  · subst hk
    have hq0 : ∀ j : Fin 3, qVec 0 j = 0 := fun j => by unfold qVec; simp
    simp [hq0]
  · have hqne : (qNormSq k : ℂ) ≠ 0 := by exact_mod_cast (qNormSq_pos_of_ne_zero hk).ne'
    have hpt : ∀ j : Fin 3,
        (qVec k j : ℂ) * lerayProj h k j =
          (qVec k j : ℂ) * h k j -
            (((qVec k j : ℂ) ^ 2) / (qNormSq k : ℂ)) * (∑ i : Fin 3, (qVec k i : ℂ) * h k i) := by
      intro j; unfold lerayProj; rw [if_neg hk]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]
    have hqsum : (∑ j : Fin 3, (qVec k j : ℂ) ^ 2) = (qNormSq k : ℂ) := by
      unfold qNormSq; push_cast; rfl
    rw [hqsum, div_self hqne, one_mul, sub_self]

/-- Leray projection preserves Hermitian symmetry. -/
lemma lerayProj_hermitian {h : Wave → Fin 3 → ℂ} (hh : IsHermitian h) :
    IsHermitian (lerayProj h) := by
  intro k i
  by_cases hk : k = 0
  · subst hk; simpa [lerayProj] using hh 0 i
  · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
    unfold lerayProj
    rw [if_neg hnk, if_neg hk, qNormSq_neg, qVec_neg, hh k i]
    have hdot : (∑ j : Fin 3, (qVec (-k) j : ℂ) * h (-k) j) =
        -star (∑ j : Fin 3, (qVec k j : ℂ) * h k j) := by
      rw [star_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [qVec_neg, hh k j, star_mul', Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    rw [hdot, star_sub, star_mul', star_div₀, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal, ← Complex.star_def]
    push_cast; ring

/-- Bilinear convection preserves Hermitian symmetry on `WienerSpace 2`. -/
lemma convectionBilin_hermitian {a b : Wave → Fin 3 → ℂ}
    (ha : IsHermitian a) (hb : IsHermitian b) :
    IsHermitian (convectionBilin a b) := by
  intro k i
  unfold convectionBilin
  have hstar : star (∑' l : Wave, (∑ j : Fin 3, a (k - l) j * ((qVec l j : ℂ) * Complex.I)) * b l i) =
      ∑' l : Wave, star ((∑ j : Fin 3, a (k - l) j * ((qVec l j : ℂ) * Complex.I)) * b l i) := by
    rw [Complex.star_def, Complex.conj_tsum]
  rw [hstar]
  have hreidx : (∑' l : Wave, (∑ j : Fin 3, a (-k - l) j * ((qVec l j : ℂ) * Complex.I)) * b l i) =
      ∑' l : Wave, (∑ j : Fin 3, a (-k - (-l)) j * ((qVec (-l) j : ℂ) * Complex.I)) * b (-l) i :=
    ((Equiv.neg Wave).tsum_eq _).symm
  rw [hreidx]
  refine tsum_congr fun l => ?_
  have hkl : -k - (-l) = -(k - l) := by abel
  rw [hkl, hb l i, star_mul', star_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ha (k - l) j, qVec_neg, star_mul', star_mul', Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal, ← Complex.star_def]
  push_cast; ring

/-- Conservation of linear momentum: for solenoidal `a`, the `k = 0` convection mode vanishes identically. -/
lemma convectionBilin_zero_of_solenoidal {a b : Wave → Fin 3 → ℂ} (ha : IsSolenoidal a) (i : Fin 3) :
    convectionBilin a b 0 i = 0 := by
  unfold convectionBilin
  have hterm : ∀ l : Wave, (∑ j : Fin 3, a (0 - l) j * ((qVec l j : ℂ) * Complex.I)) * b l i = 0 := by
    intro l
    have hsum : (∑ j : Fin 3, a (0 - l) j * ((qVec l j : ℂ) * Complex.I)) =
        (-Complex.I) * ∑ j : Fin 3, (qVec (-l) j : ℂ) * a (-l) j := by
      rw [zero_sub, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [qVec_neg]; push_cast; ring
    rw [hsum, ha (-l), mul_zero, zero_mul]
  simp_rw [hterm, tsum_zero]

/-- Concrete continuous bilinear Leray-projected convection operator
`lerayConvOp : PhysicalWienerSpace 2 →L[ℝ] PhysicalWienerSpace 2 →L[ℝ] PhysicalWienerSpace 0`
with exact norm bound `‖lerayConvOp u v‖ ≤ ‖u‖ * ‖v‖` and diagonal identity
`toCoeff 0 (lerayConvOp u u).1 = lerayProj (convectionCoeff (toCoeff 2 u.1))`. -/
noncomputable def lerayConvOp :
    PhysicalWienerSpace 2 →L[ℝ] PhysicalWienerSpace 2 →L[ℝ] PhysicalWienerSpace 0 :=
  have hmk : ∀ u v : PhysicalWienerSpace 2,
      Memℓp (fun k : Wave => WithLp.toLp 2 (lerayProj (convectionBilin (toCoeff 2 u.1) (toCoeff 2 v.1)) k)) 1 := by
    intro u v
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one]
    have hb := (wienerSpace_leray_convection_bound u.1 v.1).1
    unfold InWiener at hb
    simp only [wWeight, pow_zero, one_mul] at hb
    simpa [vec3_norm_eq_cNorm] using hb
  let raw (u v : PhysicalWienerSpace 2) : WienerSpace 0 :=
    ⟨⟨fun k => WithLp.toLp 2 (lerayProj (convectionBilin (toCoeff 2 u.1) (toCoeff 2 v.1)) k), hmk u v⟩⟩
  have hraw_coeff : ∀ u v k i, toCoeff 0 (raw u v) k i =
      lerayProj (convectionBilin (toCoeff 2 u.1) (toCoeff 2 v.1)) k i := fun u v k i => by
    unfold toCoeff raw
    simp only [wWeight, pow_zero, inv_one, Complex.ofReal_one, one_mul]
    rfl
  have hraw_mem : ∀ u v : PhysicalWienerSpace 2, raw u v ∈ physicalSubmodule 0 := by
    intro u v
    refine ⟨?_, ?_, ?_⟩
    · intro k i; rw [hraw_coeff, hraw_coeff]
      exact lerayProj_hermitian (convectionBilin_hermitian u.2.1 v.2.1) k i
    · intro k
      have hsol := lerayProj_solenoidal (convectionBilin (toCoeff 2 u.1) (toCoeff 2 v.1)) k
      simpa [hraw_coeff] using hsol
    · intro i
      rw [hraw_coeff, lerayProj, if_pos rfl]
      exact convectionBilin_zero_of_solenoidal u.2.2.1 i
  have hconv_summable : ∀ (u v : PhysicalWienerSpace 2) (k : Wave) (i : Fin 3),
      Summable (fun l : Wave =>
        (∑ j : Fin 3, toCoeff 2 u.1 (k - l) j * ((qVec l j : ℂ) * Complex.I)) * toCoeff 2 v.1 l i) := by
    intro u v k i
    have hu := (wienerSpace_inWiener_and_norm 2 u.1).1
    have hv := (wienerSpace_inWiener_and_norm 2 v.1).1
    have hu0 : InWiener 0 (toCoeff 2 u.1) := by
      unfold InWiener; simp only [wWeight, pow_zero, one_mul]
      refine Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) (fun m => ?_) hu
      have h1 : (1 : ℝ) ≤ wWeight 2 m := by unfold wWeight; exact one_le_pow₀ (le_max_left 1 _)
      have hnn : 0 ≤ cNorm (toCoeff 2 u.1 m) := Real.sqrt_nonneg _
      nlinarith
    have hv1 : InWiener 1 (toCoeff 2 v.1) := by
      refine Summable.of_nonneg_of_le
        (fun m => mul_nonneg (wWeight_pos 1 m).le (Real.sqrt_nonneg _))
        (fun m => mul_le_mul_of_nonneg_right (by
          unfold wWeight; have : (1 : ℝ) ≤ max 1 (qNorm m) := le_max_left 1 _; nlinarith)
          (Real.sqrt_nonneg _)) hv
    have ha_s : Summable (fun m : Wave => cNorm (toCoeff 2 u.1 m)) := by simpa [InWiener, wWeight] using hu0
    have hb_s : Summable (fun l : Wave => qNorm l * cNorm (toCoeff 2 v.1 l)) :=
      Summable.of_nonneg_of_le (fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (fun l => mul_le_mul_of_nonneg_right (qNorm_le_wWeight_one l) (Real.sqrt_nonneg _)) hv1
    have hmaj : Summable (fun l : Wave =>
        (∑' m : Wave, cNorm (toCoeff 2 u.1 m)) * (qNorm l * cNorm (toCoeff 2 v.1 l))) :=
      hb_s.mul_left _
    refine Summable.of_norm_bounded hmaj fun l => ?_
    have hsc : ‖∑ j : Fin 3, toCoeff 2 u.1 (k - l) j * ((qVec l j : ℂ) * Complex.I)‖ ≤
        cNorm (toCoeff 2 u.1 (k - l)) * qNorm l := by
      calc ‖∑ j : Fin 3, toCoeff 2 u.1 (k - l) j * ((qVec l j : ℂ) * Complex.I)‖
          ≤ ∑ j : Fin 3, ‖toCoeff 2 u.1 (k - l) j * ((qVec l j : ℂ) * Complex.I)‖ := norm_sum_le _ _
        _ = ∑ j : Fin 3, ‖toCoeff 2 u.1 (k - l) j‖ * |qVec l j| := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ Real.sqrt (∑ j : Fin 3, ‖toCoeff 2 u.1 (k - l) j‖ ^ 2) *
              Real.sqrt (∑ j : Fin 3, |qVec l j| ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
        _ = cNorm (toCoeff 2 u.1 (k - l)) * qNorm l := by
            unfold cNorm qNorm qNormSq; congr 1
            · congr 1; refine Finset.sum_congr rfl fun j _ => (Complex.normSq_eq_norm_sq _).symm
            · congr 1; refine Finset.sum_congr rfl fun j _ => sq_abs _
    have hbi : ‖toCoeff 2 v.1 l i‖ ≤ cNorm (toCoeff 2 v.1 l) := by
      unfold cNorm
      have hsq : ‖toCoeff 2 v.1 l i‖ ^ 2 ≤ ∑ j : Fin 3, Complex.normSq (toCoeff 2 v.1 l j) := by
        rw [← Complex.normSq_eq_norm_sq]
        exact Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
      calc ‖toCoeff 2 v.1 l i‖ = Real.sqrt (‖toCoeff 2 v.1 l i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (∑ j : Fin 3, Complex.normSq (toCoeff 2 v.1 l j)) := Real.sqrt_le_sqrt hsq
    have ha_le : cNorm (toCoeff 2 u.1 (k - l)) ≤ ∑' m : Wave, cNorm (toCoeff 2 u.1 m) :=
      ha_s.le_tsum (k - l) (fun _ _ => Real.sqrt_nonneg _)
    calc ‖(∑ j : Fin 3, toCoeff 2 u.1 (k - l) j * ((qVec l j : ℂ) * Complex.I)) * toCoeff 2 v.1 l i‖
        = ‖∑ j : Fin 3, toCoeff 2 u.1 (k - l) j * ((qVec l j : ℂ) * Complex.I)‖ * ‖toCoeff 2 v.1 l i‖ := norm_mul _ _
      _ ≤ (cNorm (toCoeff 2 u.1 (k - l)) * qNorm l) * cNorm (toCoeff 2 v.1 l) :=
          mul_le_mul hsc hbi (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = cNorm (toCoeff 2 u.1 (k - l)) * (qNorm l * cNorm (toCoeff 2 v.1 l)) := by ring
      _ ≤ (∑' m : Wave, cNorm (toCoeff 2 u.1 m)) * (qNorm l * cNorm (toCoeff 2 v.1 l)) :=
          mul_le_mul_of_nonneg_right ha_le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hleray_add : ∀ (h₁ h₂ : Wave → Fin 3 → ℂ) k i,
      lerayProj (fun m j => h₁ m j + h₂ m j) k i = lerayProj h₁ k i + lerayProj h₂ k i := by
    intro h₁ h₂ k i
    unfold lerayProj
    split_ifs
    · rfl
    · simp_rw [mul_add, Finset.sum_add_distrib]; ring
  have hleray_smul : ∀ (c : ℝ) (h : Wave → Fin 3 → ℂ) k i,
      lerayProj (fun m j => (c : ℂ) * h m j) k i = (c : ℂ) * lerayProj h k i := by
    intro c h k i
    unfold lerayProj
    split_ifs
    · rfl
    · have hpull : (∑ j : Fin 3, (qVec k j : ℂ) * ((c : ℂ) * h k j)) =
          (c : ℂ) * ∑ j : Fin 3, (qVec k j : ℂ) * h k j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hpull]; ring
  let bil : PhysicalWienerSpace 2 →ₗ[ℝ] PhysicalWienerSpace 2 →ₗ[ℝ] PhysicalWienerSpace 0 :=
    { toFun := fun u =>
        { toFun := fun v => ⟨raw u v, hraw_mem u v⟩
          map_add' := fun v₁ v₂ => by
            apply Subtype.ext; apply wienerSpace_ext_toCoeff; intro k i
            change toCoeff 0 (raw u (v₁ + v₂)) k i = toCoeff 0 (raw u v₁ + raw u v₂) k i
            rw [toCoeff_add, hraw_coeff, hraw_coeff, hraw_coeff, ← hleray_add]
            congr 1; ext m j; unfold convectionBilin
            have hpt : ∀ l : Wave,
                (∑ r : Fin 3, toCoeff 2 u.1 (m - l) r * ((qVec l r : ℂ) * Complex.I)) *
                    toCoeff 2 (v₁ + v₂).1 l j =
                (∑ r : Fin 3, toCoeff 2 u.1 (m - l) r * ((qVec l r : ℂ) * Complex.I)) * toCoeff 2 v₁.1 l j +
                (∑ r : Fin 3, toCoeff 2 u.1 (m - l) r * ((qVec l r : ℂ) * Complex.I)) * toCoeff 2 v₂.1 l j :=
              fun l => by change _ * toCoeff 2 (v₁.1 + v₂.1) l j = _; rw [toCoeff_add, mul_add]
            simp_rw [hpt]
            exact (hconv_summable u v₁ m j).tsum_add (hconv_summable u v₂ m j)
          map_smul' := fun c v => by
            apply Subtype.ext; apply wienerSpace_ext_toCoeff; intro k i
            change toCoeff 0 (raw u (c • v)) k i = toCoeff 0 (c • raw u v) k i
            rw [toCoeff_smul, hraw_coeff, hraw_coeff, ← hleray_smul]
            congr 1; ext m j; unfold convectionBilin
            have hpt : ∀ l : Wave,
                (∑ r : Fin 3, toCoeff 2 u.1 (m - l) r * ((qVec l r : ℂ) * Complex.I)) *
                    toCoeff 2 (c • v).1 l j =
                (c : ℂ) * ((∑ r : Fin 3, toCoeff 2 u.1 (m - l) r * ((qVec l r : ℂ) * Complex.I)) *
                    toCoeff 2 v.1 l j) :=
              fun l => by change _ * toCoeff 2 (c • v.1) l j = _; rw [toCoeff_smul]; ring
            simp_rw [hpt]
            exact tsum_mul_left }
      map_add' := fun u₁ u₂ => by
        refine LinearMap.ext fun v => Subtype.ext (wienerSpace_ext_toCoeff fun k i => ?_)
        change toCoeff 0 (raw (u₁ + u₂) v) k i = toCoeff 0 (raw u₁ v + raw u₂ v) k i
        rw [toCoeff_add, hraw_coeff, hraw_coeff, hraw_coeff, ← hleray_add]
        congr 1; ext m j; unfold convectionBilin
        have hpt : ∀ l : Wave,
            (∑ r : Fin 3, toCoeff 2 (u₁ + u₂).1 (m - l) r * ((qVec l r : ℂ) * Complex.I)) *
                toCoeff 2 v.1 l j =
            (∑ r : Fin 3, toCoeff 2 u₁.1 (m - l) r * ((qVec l r : ℂ) * Complex.I)) * toCoeff 2 v.1 l j +
            (∑ r : Fin 3, toCoeff 2 u₂.1 (m - l) r * ((qVec l r : ℂ) * Complex.I)) * toCoeff 2 v.1 l j :=
          fun l => by
            change (∑ r : Fin 3, toCoeff 2 (u₁.1 + u₂.1) (m - l) r * ((qVec l r : ℂ) * Complex.I)) * _ = _
            simp_rw [toCoeff_add, add_mul, Finset.sum_add_distrib]; ring
        simp_rw [hpt]
        exact (hconv_summable u₁ v m j).tsum_add (hconv_summable u₂ v m j)
      map_smul' := fun c u => by
        refine LinearMap.ext fun v => Subtype.ext (wienerSpace_ext_toCoeff fun k i => ?_)
        change toCoeff 0 (raw (c • u) v) k i = toCoeff 0 (c • raw u v) k i
        rw [toCoeff_smul, hraw_coeff, hraw_coeff, ← hleray_smul]
        congr 1; ext m j; unfold convectionBilin
        have hpt : ∀ l : Wave,
            (∑ r : Fin 3, toCoeff 2 (c • u).1 (m - l) r * ((qVec l r : ℂ) * Complex.I)) *
                toCoeff 2 v.1 l j =
            (c : ℂ) * ((∑ r : Fin 3, toCoeff 2 u.1 (m - l) r * ((qVec l r : ℂ) * Complex.I)) *
                toCoeff 2 v.1 l j) := fun l => by
          change (∑ r : Fin 3, toCoeff 2 (c • u.1) (m - l) r * ((qVec l r : ℂ) * Complex.I)) * _ = _
          have hpull : (∑ r : Fin 3, ((c : ℂ) * toCoeff 2 u.1 (m - l) r) * ((qVec l r : ℂ) * Complex.I)) =
              (c : ℂ) * ∑ r : Fin 3, toCoeff 2 u.1 (m - l) r * ((qVec l r : ℂ) * Complex.I) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
          simp_rw [toCoeff_smul]; rw [hpull]; ring
        simp_rw [hpt]
        exact tsum_mul_left }
  LinearMap.mkContinuous₂ bil 1 fun u v => by
    rw [one_mul]
    have hnorm := (wienerSpace_inWiener_and_norm 0 (raw u v)).2
    have hbd := (wienerSpace_leray_convection_bound u.1 v.1).2
    change ‖raw u v‖ ≤ ‖u.1‖ * ‖v.1‖
    rw [hnorm]
    have hfn : (fun k : Wave => wWeight 0 k * cNorm (toCoeff 0 (raw u v) k)) =
        fun k : Wave => cNorm (lerayProj (convectionBilin (toCoeff 2 u.1) (toCoeff 2 v.1)) k) := by
      ext k
      simp only [wWeight, pow_zero, one_mul]
      exact congrArg cNorm (funext (hraw_coeff u v k))
    rw [hfn]
    exact hbd

lemma toCoeff_lerayConvOp (u v : PhysicalWienerSpace 2) (k : Wave) (i : Fin 3) :
    toCoeff 0 (lerayConvOp u v).1 k i =
      lerayProj (convectionBilin (toCoeff 2 u.1) (toCoeff 2 v.1)) k i := by
  unfold lerayConvOp toCoeff
  simp only [LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk, wWeight, pow_zero,
    inv_one, Complex.ofReal_one, one_mul]

/-- Concrete modewise equivalence for the steady forced 3D Navier-Stokes residual on
`PhysicalWienerSpace 2 → PhysicalWienerSpace 0` (no abstract `hmode_eq` hypothesis needed). -/
theorem concrete_steady_3d_ns_residual_iff
    {nu : ℝ} (hnu : 0 < nu) (u : PhysicalWienerSpace 2) (f : PhysicalWienerSpace 0) :
    stokesOp nu hnu u + lerayConvOp u u - f = 0 ↔
      ∀ k i, ((nu * qNormSq k : ℝ) : ℂ) * toCoeff 2 u.1 k i +
        lerayProj (convectionCoeff (toCoeff 2 u.1)) k i = toCoeff 0 f.1 k i := by
  constructor
  · intro h k i
    have h0 : toCoeff 0 (stokesOp nu hnu u + lerayConvOp u u - f).1 k i = 0 := by
      rw [h]; exact toCoeff_zero 0 k i
    change toCoeff 0 ((stokesOp nu hnu u).1 + (lerayConvOp u u).1 - f.1) k i = 0 at h0
    rw [toCoeff_sub, toCoeff_add, toCoeff_stokesOp, toCoeff_lerayConvOp] at h0
    exact sub_eq_zero.mp h0
  · intro h
    apply Subtype.ext
    apply wienerSpace_ext_toCoeff
    intro k i
    change toCoeff 0 ((stokesOp nu hnu u).1 + (lerayConvOp u u).1 - f.1) k i = toCoeff 0 0 k i
    rw [toCoeff_sub, toCoeff_add, toCoeff_stokesOp, toCoeff_lerayConvOp, toCoeff_zero]
    exact sub_eq_zero.mpr (h k i)

/-- **Counterexample H2-CE1 (Why `X = Y = A_0` Fails: Unbounded Spatial Derivative on `WienerSpace 0`):**
There is no finite constant `C : ℝ` bounding the `A_0`-norm of `∂_0 u` by `C * ‖u‖_{A_0}` over
Hermitian solenoidal fields `u : WienerSpace 0`: the explicit 1-mode solenoidal pair at
`k = ±(N, 0, 0)` polarized along `e_1` has `‖u_N‖_{A_0} = 1` and `‖∂_0 u_N‖_{A_0} = 2π N → ∞`. -/
theorem wiener_a0_advection_unbounded_refutation :
    ¬ ∃ C : ℝ, ∀ u : WienerSpace 0,
      IsHermitian (toCoeff 0 u) → IsSolenoidal (toCoeff 0 u) →
      (∑' k : Wave, cNorm (derivMode 0 (toCoeff 0 u) k)) ≤ C * ‖u‖ := by
  rintro ⟨C, hC⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (C / (2 * Real.pi))
  have hN1 : 1 ≤ N + 1 := Nat.succ_pos N
  let kN : Wave := ![((N + 1 : ℕ) : ℤ), 0, 0]
  have hkN_ne : kN ≠ -kN := by
    intro h
    have h0 := congrArg (fun f : Wave => f 0) h
    simp [kN] at h0
    omega
  let vHalf : Vec3 := WithLp.toLp 2 ![0, (1 / 2 : ℂ), 0]
  have hvHalf_norm : ‖vHalf‖ = 1 / 2 := by
    rw [vec3_norm_eq_cNorm]
    unfold cNorm
    have hsum : (∑ j : Fin 3, Complex.normSq (vHalf j)) = (1 / 2 : ℝ) ^ 2 := by
      simp [Fin.sum_univ_three, vHalf, Complex.normSq_ofNat]
      norm_num
    rw [hsum, Real.sqrt_sq (by norm_num)]
  let uN : WienerSpace 0 :=
    ⟨lp.single (E := fun _ : Wave => Vec3) 1 kN vHalf +
     lp.single (E := fun _ : Wave => Vec3) 1 (-kN) vHalf⟩
  have huN_eval : ∀ k : Wave, uN.toLp k = (if k = kN then vHalf else 0) + (if k = -kN then vHalf else 0) := by
    intro k
    change (lp.single (E := fun _ : Wave => Vec3) 1 kN vHalf) k +
      (lp.single (E := fun _ : Wave => Vec3) 1 (-kN) vHalf) k = _
    rw [lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
  have hcoeff_eq : ∀ k : Wave, ∀ i : Fin 3, toCoeff 0 uN k i = uN.toLp k i := by
    intro k i; simp [toCoeff, wWeight]
  have hherm : IsHermitian (toCoeff 0 uN) := by
    intro k i
    rw [hcoeff_eq, hcoeff_eq, huN_eval, huN_eval]
    have hstar_v : star (vHalf i) = vHalf i := by
      fin_cases i <;> simp [vHalf]
    by_cases h1 : k = kN
    · subst h1
      rw [if_neg hkN_ne.symm, if_pos rfl, if_pos rfl, if_neg hkN_ne, zero_add, add_zero, hstar_v]
    · by_cases h2 : k = -kN
      · subst h2
        rw [neg_neg, if_pos rfl, if_neg hkN_ne, if_neg hkN_ne.symm, if_pos rfl,
          zero_add, add_zero, hstar_v]
      · have h1' : -k ≠ kN := fun h => h2 (by rw [← h, neg_neg])
        have h2' : -k ≠ -kN := fun h => h1 (neg_injective h)
        rw [if_neg h1', if_neg h2', if_neg h1, if_neg h2, add_zero]
        simp
  have hsol : IsSolenoidal (toCoeff 0 uN) := by
    intro k
    simp only [hcoeff_eq, huN_eval, Fin.sum_univ_three]
    by_cases h1 : k = kN
    · subst h1
      rw [if_pos rfl, if_neg hkN_ne, add_zero]
      simp [kN, qVec, vHalf]
    · by_cases h2 : k = -kN
      · subst h2
        rw [if_neg hkN_ne.symm, if_pos rfl, zero_add]
        simp [kN, qVec, vHalf]
      · rw [if_neg h1, if_neg h2, add_zero]; simp
  have hnorm_uN : ‖uN‖ ≤ 1 := by
    rw [wienerSpace_norm_eq]
    calc ‖uN.toLp‖ ≤ ‖lp.single (E := fun _ : Wave => Vec3) (p := 1) kN vHalf‖ +
          ‖lp.single (E := fun _ : Wave => Vec3) (p := 1) (-kN) vHalf‖ := norm_add_le _ _
      _ = ‖vHalf‖ + ‖vHalf‖ := by
          rw [lp.norm_single (by norm_num), lp.norm_single (by norm_num)]
      _ = 1 := by rw [hvHalf_norm]; norm_num
  -- Lower bound the `A_0` norm of `∂_0 uN` using the two modes `kN` and `-kN`.
  have hv0 : vHalf 0 = 0 := rfl
  have hv1 : vHalf 1 = (1 / 2 : ℂ) := rfl
  have hv2 : vHalf 2 = 0 := rfl
  have hqkN : qVec kN 0 = 2 * Real.pi * ((N + 1 : ℕ) : ℝ) := by simp [qVec, kN]
  have hqneg : qVec (-kN) 0 = -(2 * Real.pi * ((N + 1 : ℕ) : ℝ)) := by
    simp only [qVec, kN, Pi.neg_apply, Matrix.cons_val_zero, Int.cast_neg, Int.cast_natCast]
    ring
  have hd_kN : cNorm (derivMode 0 (toCoeff 0 uN) kN) = Real.pi * ((N + 1 : ℕ) : ℝ) := by
    have hu : toCoeff 0 uN kN = fun i => vHalf i := by
      ext i; rw [hcoeff_eq, huN_eval, if_pos rfl, if_neg hkN_ne, add_zero]
    unfold derivMode cNorm
    rw [Fin.sum_univ_three, hu]
    dsimp only
    rw [hv0, hv1, hv2, hqkN]
    simp only [mul_zero, Complex.normSq_zero, zero_add, add_zero]
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I, mul_one]
    have hhalf : Complex.normSq (1 / 2 : ℂ) = (1 / 2 : ℝ) ^ 2 := by
      simp [Complex.normSq_ofNat]; norm_num
    rw [hhalf]
    have hnn : 0 ≤ Real.pi * ((N + 1 : ℕ) : ℝ) := by positivity
    have hsq : 2 * Real.pi * ((N + 1 : ℕ) : ℝ) * (2 * Real.pi * ((N + 1 : ℕ) : ℝ)) * (1 / 2) ^ 2 =
        (Real.pi * ((N + 1 : ℕ) : ℝ)) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq hnn]
  have hd_neg : cNorm (derivMode 0 (toCoeff 0 uN) (-kN)) = Real.pi * ((N + 1 : ℕ) : ℝ) := by
    have hu : toCoeff 0 uN (-kN) = fun i => vHalf i := by
      ext i; rw [hcoeff_eq, huN_eval, if_neg hkN_ne.symm, if_pos rfl, zero_add]
    unfold derivMode cNorm
    rw [Fin.sum_univ_three, hu]
    dsimp only
    rw [hv0, hv1, hv2, hqneg]
    simp only [mul_zero, Complex.normSq_zero, zero_add, add_zero]
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I, mul_one]
    have hhalf : Complex.normSq (1 / 2 : ℂ) = (1 / 2 : ℝ) ^ 2 := by
      simp [Complex.normSq_ofNat]; norm_num
    rw [hhalf]
    have hnn : 0 ≤ Real.pi * ((N + 1 : ℕ) : ℝ) := by positivity
    have hsq : -(2 * Real.pi * ((N + 1 : ℕ) : ℝ)) * -(2 * Real.pi * ((N + 1 : ℕ) : ℝ)) * (1 / 2) ^ 2 =
        (Real.pi * ((N + 1 : ℕ) : ℝ)) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq hnn]
  have hd_zero_other : ∀ k : Wave, k ≠ kN → k ≠ -kN → cNorm (derivMode 0 (toCoeff 0 uN) k) = 0 := by
    intro k h1 h2
    have hu : ∀ i, toCoeff 0 uN k i = 0 := fun i => by rw [hcoeff_eq, huN_eval, if_neg h1, if_neg h2]; simp
    simp [derivMode, cNorm, hu]
  have hd_tsum : (∑' k : Wave, cNorm (derivMode 0 (toCoeff 0 uN) k)) =
      2 * Real.pi * ((N + 1 : ℕ) : ℝ) := by
    have hfin : (∑' k : Wave, cNorm (derivMode 0 (toCoeff 0 uN) k)) =
        ∑ k ∈ ({kN, -kN} : Finset Wave), cNorm (derivMode 0 (toCoeff 0 uN) k) := by
      refine tsum_eq_sum fun k hk => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact hd_zero_other k hk.1 hk.2
    rw [hfin, Finset.sum_pair hkN_ne, hd_kN, hd_neg]; ring
  have hbound := hC uN hherm hsol
  rw [hd_tsum] at hbound
  have hC_ge : 0 ≤ C := by
    have h0 := hC uN hherm hsol
    have hpos_lhs : 0 < 2 * Real.pi * ((N + 1 : ℕ) : ℝ) := by positivity
    have hnorm_pos : 0 ≤ ‖uN‖ := norm_nonneg uN
    by_contra hlt
    push Not at hlt
    have : C * ‖uN‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlt.le hnorm_pos
    linarith [hd_tsum]
  have hlt1 : C < 2 * Real.pi * ((N + 1 : ℕ) : ℝ) := by
    have hpi : 0 < 2 * Real.pi := by positivity
    have h1 : C < 2 * Real.pi * (N : ℝ) := (div_lt_iff₀ hpi).mp hN |>.trans_eq (mul_comm _ _)
    push_cast
    nlinarith
  have hle2 : C * ‖uN‖ ≤ C := by nlinarith
  linarith

/-- **Counterexample H2-CE2 (Asymmetric & Non-Injective Preconditioner Symmetry Leak):**
For the `Z/2`-equivariant system `F(x, y) = (x - 2, y)` (symmetry `g(x, y) = (x, -y)`, fixed subspace
`y = 0`) and symmetric seed `uBar = (1, 0)`:
1. The non-equivariant invertible preconditioner `A_asym(a, b) = (a, a + b)` pushes `T(1, 0) = (2, 1) ∉ Fix(g)`.
2. The rank-1 non-injective preconditioner `A_rank1(a, b) = (a, 0)` satisfies `A_rank1 (F(2, 1)) = 0`,
   producing a non-symmetric spurious fixed point `(2, 1) ∉ Fix(g)` of `T(u) = u - A_rank1(F u)`. -/
theorem asymmetric_preconditioner_symmetry_leak_refutation :
    let F : ℝ × ℝ → ℝ × ℝ := fun u => (u.1 - 2, u.2)
    let g : ℝ × ℝ → ℝ × ℝ := fun u => (u.1, -u.2)
    let A_asym : ℝ × ℝ → ℝ × ℝ := fun v => (v.1, v.1 + v.2)
    let A_rank1 : ℝ × ℝ → ℝ × ℝ := fun v => (v.1, 0)
    (∀ u, F (g u) = g (F u)) ∧
    g (1, 0) = (1, 0) ∧
    (let t1 := ((1 : ℝ) - (A_asym (F (1, 0))).1, (0 : ℝ) - (A_asym (F (1, 0))).2); g t1 ≠ t1) ∧
    (A_rank1 (F (2, 1)) = (0, 0) ∧ g (2, 1) ≠ (2, 1) ∧ F (2, 1) ≠ (0, 0)) := by
  refine ⟨fun u => by simp, by simp, ?_, ?_⟩
  · dsimp only
    intro h
    have h2 := congrArg Prod.snd h
    norm_num at h2
  · refine ⟨by norm_num, ?_, ?_⟩
    · intro h; have h2 := congrArg Prod.snd h; norm_num at h2
    · intro h; have h2 := congrArg Prod.snd h; norm_num at h2

/-! ## H3: Two-Space Two-Sided Block-LDU Schur Operator Isomorphism & Counterexamples -/

/-- **Positive Theorem H3a (Two-Sided Approximate-Inverse Neumann Isomorphism):**
Let `E, F` be real Banach spaces and `D : E →L[ℝ] F`, `Q : F →L[ℝ] E`.
If BOTH defects satisfy `‖id_E - Q ∘ D‖ < 1` and `‖id_F - D ∘ Q‖ < 1`, then `D` is a genuine
continuous linear bijection (both injective and surjective), `Q` is injective, and every `x : E`
obeys the explicit inverse norm bound `(1 - ‖id_E - Q ∘ D‖) * ‖x‖ ≤ ‖Q‖ * ‖D x‖`. -/
theorem two_sided_neumann_banach_isomorphism
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (D : E →L[ℝ] F) (Q : F →L[ℝ] E)
    (hL : ‖ContinuousLinearMap.id ℝ E - Q.comp D‖ < 1)
    (hR : ‖ContinuousLinearMap.id ℝ F - D.comp Q‖ < 1) :
    Function.Bijective D ∧ Function.Injective Q ∧
    ∀ x : E, (1 - ‖ContinuousLinearMap.id ℝ E - Q.comp D‖) * ‖x‖ ≤ ‖Q‖ * ‖D x‖ := by
  have hQD_unit : IsUnit (Q.comp D) := by
    have hnorm : ‖(1 : E →L[ℝ] E) - Q.comp D‖ < 1 := hL
    have heq : (1 : E →L[ℝ] E) - (1 - Q.comp D) = Q.comp D := sub_sub_cancel _ _
    have h1 := isUnit_one_sub_of_norm_lt_one (R := E →L[ℝ] E) hnorm
    rwa [heq] at h1
  have hDQ_unit : IsUnit (D.comp Q) := by
    have hnorm : ‖(1 : F →L[ℝ] F) - D.comp Q‖ < 1 := hR
    have heq : (1 : F →L[ℝ] F) - (1 - D.comp Q) = D.comp Q := sub_sub_cancel _ _
    have h1 := isUnit_one_sub_of_norm_lt_one (R := F →L[ℝ] F) hnorm
    rwa [heq] at h1
  obtain ⟨uQD, huQD⟩ := hQD_unit
  obtain ⟨uDQ, huDQ⟩ := hDQ_unit
  have hD_inj : Function.Injective D := by
    intro x₁ x₂ hDx
    have h1 : (Q.comp D) x₁ = (Q.comp D) x₂ := by simp [hDx]
    have h2 : (uQD.inv : E →L[ℝ] E) ((Q.comp D) x₁) = (uQD.inv : E →L[ℝ] E) ((Q.comp D) x₂) :=
      congrArg _ h1
    have hmul : (uQD.inv : E →L[ℝ] E).comp (Q.comp D) = ContinuousLinearMap.id ℝ E := by
      rw [← huQD]; exact uQD.inv_mul
    have hx₁ : ((uQD.inv : E →L[ℝ] E).comp (Q.comp D)) x₁ = x₁ := by rw [hmul]; rfl
    have hx₂ : ((uQD.inv : E →L[ℝ] E).comp (Q.comp D)) x₂ = x₂ := by rw [hmul]; rfl
    exact hx₁.symm.trans (h2.trans hx₂)
  have hD_surj : Function.Surjective D := by
    intro y
    refine ⟨Q ((uDQ.inv : F →L[ℝ] F) y), ?_⟩
    have hmul : (D.comp Q).comp (uDQ.inv : F →L[ℝ] F) = ContinuousLinearMap.id ℝ F := by
      rw [← huDQ]; exact uDQ.mul_inv
    have := congrArg (fun T : F →L[ℝ] F => T y) hmul
    simpa using this
  have hQ_inj : Function.Injective Q := by
    intro y₁ y₂ hQy
    have h1 : (D.comp Q) y₁ = (D.comp Q) y₂ := by simp [hQy]
    have hmul : (uDQ.inv : F →L[ℝ] F).comp (D.comp Q) = ContinuousLinearMap.id ℝ F := by
      rw [← huDQ]; exact uDQ.inv_mul
    have hy₁ : ((uDQ.inv : F →L[ℝ] F).comp (D.comp Q)) y₁ = y₁ := by rw [hmul]; rfl
    have hy₂ : ((uDQ.inv : F →L[ℝ] F).comp (D.comp Q)) y₂ = y₂ := by rw [hmul]; rfl
    exact hy₁.symm.trans ((congrArg (uDQ.inv : F →L[ℝ] F) h1).trans hy₂)
  have hbound : ∀ x : E, (1 - ‖ContinuousLinearMap.id ℝ E - Q.comp D‖) * ‖x‖ ≤ ‖Q‖ * ‖D x‖ := by
    intro x
    have htri : ‖x‖ - ‖(ContinuousLinearMap.id ℝ E - Q.comp D) x‖ ≤ ‖Q (D x)‖ := by
      have hx : x = (ContinuousLinearMap.id ℝ E - Q.comp D) x + Q (D x) := by simp
      have hle := norm_add_le ((ContinuousLinearMap.id ℝ E - Q.comp D) x) (Q (D x))
      rw [← hx] at hle
      linarith
    have h1 : ‖(ContinuousLinearMap.id ℝ E - Q.comp D) x‖ ≤
        ‖ContinuousLinearMap.id ℝ E - Q.comp D‖ * ‖x‖ :=
      (ContinuousLinearMap.id ℝ E - Q.comp D).le_opNorm x
    have h2 : ‖Q (D x)‖ ≤ ‖Q‖ * ‖D x‖ := Q.le_opNorm (D x)
    linarith
  exact ⟨⟨hD_inj, hD_surj⟩, hQ_inj, hbound⟩

/-- **Positive Theorem H3b (Two-Space Block-LDU Approximate Inverse Injectivity):**
On distinct finite/tail Banach product spaces `X_F × X_T` and `Y_F × Y_T`, the block-LDU
approximate inverse
`A_Schur (yF, yT) = (C_F (yF - J_FT (Q yT)), Q (yT - J_TF (C_F (yF - J_FT (Q yT)))))`
is genuinely injective whenever `C_F` is injective and `‖I_{Y_T} - D ∘ Q‖ < 1`. -/
theorem two_space_block_ldu_schur_injective
    {X_F X_T Y_F Y_T : Type*}
    [NormedAddCommGroup X_F] [NormedSpace ℝ X_F]
    [NormedAddCommGroup X_T] [NormedSpace ℝ X_T]
    [NormedAddCommGroup Y_F] [NormedSpace ℝ Y_F]
    [NormedAddCommGroup Y_T] [NormedSpace ℝ Y_T] [CompleteSpace Y_T]
    (J_FT : X_T →L[ℝ] Y_F) (J_TF : X_F →L[ℝ] Y_T) (D : X_T →L[ℝ] Y_T)
    (C_F : Y_F →L[ℝ] X_F) (Q : Y_T →L[ℝ] X_T)
    (hCF_inj : Function.Injective C_F)
    (hR : ‖ContinuousLinearMap.id ℝ Y_T - D.comp Q‖ < 1) :
    let A_Schur : Y_F × Y_T → X_F × X_T := fun y =>
      let xF := C_F (y.1 - J_FT (Q y.2))
      (xF, Q (y.2 - J_TF xF))
    Function.Injective A_Schur := by
  intro A_Schur
  have hQ_inj : Function.Injective Q := by
    have hnorm : ‖(1 : Y_T →L[ℝ] Y_T) - D.comp Q‖ < 1 := hR
    have heq : (1 : Y_T →L[ℝ] Y_T) - (1 - D.comp Q) = D.comp Q := sub_sub_cancel _ _
    have h1 := isUnit_one_sub_of_norm_lt_one (R := Y_T →L[ℝ] Y_T) hnorm
    rw [heq] at h1
    obtain ⟨uDQ, huDQ⟩ := h1
    intro y₁ y₂ hQy
    have h2 : (D.comp Q) y₁ = (D.comp Q) y₂ := by simp [hQy]
    have hmul : (uDQ.inv : Y_T →L[ℝ] Y_T).comp (D.comp Q) = ContinuousLinearMap.id ℝ Y_T := by
      rw [← huDQ]; exact uDQ.inv_mul
    have hy₁ : ((uDQ.inv : Y_T →L[ℝ] Y_T).comp (D.comp Q)) y₁ = y₁ := by rw [hmul]; rfl
    have hy₂ : ((uDQ.inv : Y_T →L[ℝ] Y_T).comp (D.comp Q)) y₂ = y₂ := by rw [hmul]; rfl
    exact hy₁.symm.trans ((congrArg (uDQ.inv : Y_T →L[ℝ] Y_T) h2).trans hy₂)
  intro y₁ y₂ hEq
  have h1 : C_F (y₁.1 - J_FT (Q y₁.2)) = C_F (y₂.1 - J_FT (Q y₂.2)) := congrArg Prod.fst hEq
  have h2 : Q (y₁.2 - J_TF (C_F (y₁.1 - J_FT (Q y₁.2)))) =
      Q (y₂.2 - J_TF (C_F (y₂.1 - J_FT (Q y₂.2)))) := congrArg Prod.snd hEq
  rw [h1] at h2
  have hy2 : y₁.2 = y₂.2 := sub_left_inj.mp (hQ_inj h2)
  have hy1 : y₁.1 = y₂.1 := by
    have := hCF_inj h1
    rw [hy2] at this
    exact sub_left_inj.mp this
  exact Prod.ext hy1 hy2

/-- **Counterexample H3-CE1 (Refutation of One-Sided Tail Inverse `Q D = I` on `ℝ × l^1(N)`):**
For `J_FF = 1, J_FT = 0, J_TF = 0, D = S, Q = S*, C_F = 1` on `ℝ × l^1(N)`:
the block-LDU left defect `I - A_Schur ∘ J` is IDENTICALLY ZERO, YET `‖I - D ∘ Q‖ ≥ 1`,
`A_Schur (0, e_0) = (0, 0)` (not injective), and `J` is not surjective (`(0, e_0) ∉ range J`). -/
theorem one_sided_tail_inverse_refutation_on_l1 :
    let J : ℝ × Ell1Nat → ℝ × Ell1Nat := fun x => (x.1, rightShiftCLM x.2)
    let A_Schur : ℝ × Ell1Nat → ℝ × Ell1Nat := fun y => (y.1, leftShiftCLM y.2)
    (∀ x, A_Schur (J x) = x) ∧
    (A_Schur (0, e0Ell1) = (0, 0) ∧ ((0 : ℝ), e0Ell1) ≠ (0, 0)) ∧
    (∀ x, J x ≠ (0, e0Ell1)) ∧
    1 ≤ ‖ContinuousLinearMap.id ℝ Ell1Nat - rightShiftCLM.comp leftShiftCLM‖ := by
  intro J A_Schur
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro ⟨a, u⟩
    apply Prod.ext rfl
    ext n; rfl
  · apply Prod.ext rfl
    ext n
    change (leftShiftCLM e0Ell1) n = 0
    change e0Ell1 (n + 1) = 0
    simp [e0Ell1, lp.single_apply]
  · intro h
    have h0 := congrArg (fun p : ℝ × Ell1Nat => p.2 0) h
    simp [e0Ell1, lp.single_apply] at h0
  · intro ⟨a, u⟩ h
    have h0 := congrArg (fun p : ℝ × Ell1Nat => p.2 0) h
    simp [J, rightShiftCLM, e0Ell1, lp.single_apply] at h0
  · have he0_norm : ‖e0Ell1‖ = 1 := by
      rw [e0Ell1, lp.norm_single (by norm_num)]; norm_num
    have hact : (ContinuousLinearMap.id ℝ Ell1Nat - rightShiftCLM.comp leftShiftCLM) e0Ell1 = e0Ell1 := by
      ext n
      cases n with
      | zero => simp [rightShiftCLM, leftShiftCLM, e0Ell1, lp.single_apply]
      | succ k => simp [rightShiftCLM, leftShiftCLM, e0Ell1, lp.single_apply]
    have hle := (ContinuousLinearMap.id ℝ Ell1Nat - rightShiftCLM.comp leftShiftCLM).le_opNorm e0Ell1
    rw [hact, he0_norm, mul_one] at hle
    exact hle

/-- **Counterexample H3-CE2 (Invertible Diagonal Blocks ≠ Invertible Block Operator):**
`J_FF = 1`, `D = 1` are both exact isomorphisms, yet `J(x, y) = (x + y, x + y)` has singular
Schur complement `S_F = 1 - 1 = 0` and nontrivial kernel `(1, -1)`. -/
theorem block_diagonal_invertible_singular_schur_refutation :
    let J : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + p.2, p.1 + p.2)
    J (1, -1) = (0, 0) ∧ ((1 : ℝ), (-1 : ℝ)) ≠ (0, 0) := by
  refine ⟨by norm_num, ?_⟩
  intro h; have h1 := congrArg Prod.fst h; norm_num at h1

/-! ## H4: Steady Classical `C^{1,2}` Forced 3D NS Synthesis & Hill-Floquet Growth + Refutations -/

/-- Exact constant-in-time Duhamel identity: for every `λ : ℝ` and `c : ℂ`,
`exp(-λ*(t-t0)) * c + ∫ s in t0..t, exp(-λ*(t-s)) * (λ * c) = c`. -/
lemma constant_duhamel_identity (lam t0 t : ℝ) (c : ℂ) :
    Complex.exp (-(lam : ℂ) * ((t - t0 : ℝ) : ℂ)) * c +
      ∫ s in t0..t, Complex.exp (-(lam : ℂ) * ((t - s : ℝ) : ℂ)) * ((lam : ℂ) * c) = c := by
  by_cases hlam : lam = 0
  · subst hlam; simp
  · have hlam_c : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam
    let F : ℝ → ℂ := fun s => Complex.exp (-(lam : ℂ) * ((t - s : ℝ) : ℂ)) * c
    have hF_deriv : ∀ s ∈ Set.uIcc t0 t,
        HasDerivAt F (Complex.exp (-(lam : ℂ) * ((t - s : ℝ) : ℂ)) * ((lam : ℂ) * c)) s := by
      intro s _
      have harg : HasDerivAt (fun r : ℝ => -(lam : ℂ) * ((t - r : ℝ) : ℂ)) (lam : ℂ) s := by
        have h1 : HasDerivAt (fun r : ℝ => t - r) (-1 : ℝ) s := by
          simpa [sub_eq_add_neg] using (hasDerivAt_id s).neg.const_add t
        have h2 : HasDerivAt (fun r : ℝ => ((t - r : ℝ) : ℂ)) (-1 : ℂ) s := by
          simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1
        simpa using h2.const_mul (-(lam : ℂ))
      have hexp := (Complex.hasDerivAt_exp (-(lam : ℂ) * ((t - s : ℝ) : ℂ))).scomp s harg
      simpa [F, Function.comp_def, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
        hexp.mul_const c
    have hint : IntervalIntegrable
        (fun s => Complex.exp (-(lam : ℂ) * ((t - s : ℝ) : ℂ)) * ((lam : ℂ) * c))
        MeasureTheory.volume t0 t := by
      refine Continuous.intervalIntegrable ?_ t0 t
      exact (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))).mul
        continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint
    rw [hftc]
    dsimp only [F]
    simp

/-- Full jointly `C^{1,2}` classical 3D periodic forced Navier-Stokes solution bundle on `[t0, t1] × ℝ^3`,
carrying spatial `ContDiff ℝ 2`, all 6 joint space-time `ContinuousOn` regularities (`u`, `∂_t u`,
`∂_j u`, `∂_l ∂_j u`, `p`, `∂_i p`), 1-periodicity, `HasDerivAt`-certified solenoidality, and all
pointwise time/spatial/pressure `HasDerivAt` identities together with the forced PDE balance. -/
def IsClassicalForced3DNSSolution (nu t0 t1 : ℝ)
    (a fCurve : ℝ → Wave → Fin 3 → ℂ) : Prop :=
  let u (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : ℝ := (synthVec (a t) x i).re
  let p (t : ℝ) (x : Fin 3 → ℝ) : ℝ := (synthScalar (pressureCoeff (a t)) x).re
  let F_phys (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : ℝ := (synthVec (fCurve t) x i).re
  let stDomain : Set (ℝ × (Fin 3 → ℝ)) := Set.Icc t0 t1 ×ˢ (Set.univ : Set (Fin 3 → ℝ))
  ((∀ t ∈ Set.Icc t0 t1, ∀ i, ContDiff ℝ 2 (fun x => u t x i)) ∧
   (∀ i, ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) => u tx.1 tx.2 i) stDomain) ∧
   (∀ i, ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) =>
     (synthVec (forcedNsRhsMode nu (a tx.1) (fCurve tx.1)) tx.2 i).re) stDomain) ∧
   (∀ j i, ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) =>
     (synthVec (derivMode j (a tx.1)) tx.2 i).re) stDomain) ∧
   (∀ l j i, ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) =>
     (synthVec (derivMode l (derivMode j (a tx.1))) tx.2 i).re) stDomain) ∧
   ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) => p tx.1 tx.2) stDomain ∧
   (∀ i, ContinuousOn (fun tx : ℝ × (Fin 3 → ℝ) =>
     (synthScalar (scalarDerivMode i (pressureCoeff (a tx.1))) tx.2).re) stDomain)) ∧
  (∀ t ∈ Set.Icc t0 t1, ∀ x i j,
    u t (Function.update x j (x j + 1)) i = u t x i ∧
    p t (Function.update x j (x j + 1)) = p t x) ∧
  (∀ t ∈ Set.Icc t0 t1, ∀ x,
    (∀ j, HasDerivAt (fun s => u t (Function.update x j s) j)
      ((synthVec (derivMode j (a t)) x j).re) (x j)) ∧
    (∑ j : Fin 3, (synthVec (derivMode j (a t)) x j).re) = 0) ∧
  (∀ t ∈ Set.Ioo t0 t1, ∀ x i,
    HasDerivAt (fun s => u s x i) (synthVec (forcedNsRhsMode nu (a t) (fCurve t)) x i).re t ∧
    (∀ j, HasDerivAt (fun r => u t (Function.update x j r) i)
      ((synthVec (derivMode j (a t)) x i).re) (x j)) ∧
    (∀ l j, HasDerivAt (fun r => (synthVec (derivMode j (a t)) (Function.update x l r) i).re)
      ((synthVec (derivMode l (derivMode j (a t))) x i).re) (x l)) ∧
    HasDerivAt (fun s => p t (Function.update x i s))
      (synthScalar (scalarDerivMode i (pressureCoeff (a t))) x).re (x i) ∧
    (synthVec (forcedNsRhsMode nu (a t) (fCurve t)) x i).re +
      (∑ j : Fin 3, u t x j * (synthVec (derivMode j (a t)) x i).re) +
      (synthScalar (scalarDerivMode i (pressureCoeff (a t))) x).re =
    nu * (∑ j : Fin 3, (synthVec (derivMode j (derivMode j (a t))) x i).re) + F_phys t x i)

/-- **Positive Theorem H4a (Steady `WienerSpace 2` Fixed Point to Classical `C^{1,2}` Forced 3D NS):**
Any Hermitian solenoidal `uStar : WienerSpace 2` solving the modewise steady forced Navier-Stokes
equation `(nu * qNormSq k) * a k i + lerayProj (convectionCoeff a) k i = f k i` (`nu ≥ 0`,
Hermitian solenoidal `f : WienerSpace 0`) synthesizes a genuine real, 1-periodic, divergence-free,
jointly `C^{1,2}` classical solution `(u, p)` of `∂_t u + (u · ∇) u + ∇ p = ν Δ u + F` on every
time interval `[t0, t1]` (`t0 < t1`). -/
theorem steady_wiener2_to_classical_forced_3d_ns
    {nu t0 t1 : ℝ} (hnu : 0 ≤ nu) (ht01 : t0 < t1)
    (uStar : WienerSpace 2) (f : WienerSpace 0)
    (hu_herm : IsHermitian (toCoeff 2 uStar)) (hu_sol : IsSolenoidal (toCoeff 2 uStar))
    (_hf_herm : IsHermitian (toCoeff 0 f)) (_hf_sol : IsSolenoidal (toCoeff 0 f))
    (hsteady : ∀ k i,
      ((nu * qNormSq k : ℝ) : ℂ) * toCoeff 2 uStar k i +
        lerayProj (convectionCoeff (toCoeff 2 uStar)) k i = toCoeff 0 f k i) :
    IsClassicalForced3DNSSolution nu t0 t1 (fun _ => toCoeff 2 uStar) (fun _ => toCoeff 0 f) := by
  have huW := (wienerSpace_inWiener_and_norm 2 uStar).1
  have hfW := (wienerSpace_inWiener_and_norm 0 f).1
  have hM2 : Summable (fun k => wWeight 2 k * cNorm (toCoeff 2 uStar k)) := huW
  have hMf0 : Summable (fun k => cNorm (toCoeff 0 f k)) := by simpa [InWiener, wWeight] using hfW
  have hduhamel : ∀ t ∈ Set.Icc t0 t1, ∀ k i,
      toCoeff 2 uStar k i =
        Complex.exp (-((nu * qNormSq k : ℝ) : ℂ) * ((t - t0 : ℝ) : ℂ)) * toCoeff 2 uStar k i +
          ∫ s in t0..t,
            Complex.exp (-((nu * qNormSq k : ℝ) : ℂ) * ((t - s : ℝ) : ℂ)) *
              (toCoeff 0 f k i - lerayProj (convectionCoeff (toCoeff 2 uStar)) k i) := by
    intro t _ k i
    have hdiff : toCoeff 0 f k i - lerayProj (convectionCoeff (toCoeff 2 uStar)) k i =
        ((nu * qNormSq k : ℝ) : ℂ) * toCoeff 2 uStar k i := by
      have h := hsteady k i; exact eq_sub_of_add_eq h |>.symm
    rw [hdiff]
    exact (constant_duhamel_identity (nu * qNormSq k) t0 t (toCoeff 2 uStar k i)).symm
  have hbridge := forced_duhamel_to_classical_navier_stokes_pde hnu ht01
    (a := fun _ => toCoeff 2 uStar) (f := fun _ => toCoeff 0 f)
    (M := fun k => cNorm (toCoeff 2 uStar k)) (Mf := fun k => cNorm (toCoeff 0 f k))
    (fun _ => Real.sqrt_nonneg _) hM2 (fun _ _ _ => le_refl _)
    hMf0 (fun _ _ _ => le_refl _)
    (fun _ _ => hu_herm) (fun _ _ => hu_sol)
    (fun _ _ => continuousOn_const) (fun _ _ => continuousOn_const)
    hduhamel
  refine ⟨hbridge.1, ?_, hbridge.2.2.1, ?_⟩
  · intro t _ x i j
    exact ⟨by simpa using hbridge.2.1.1 t x j i 1, by simpa using hbridge.2.1.2 t x j 1⟩
  · intro t ht x i
    have hpt := hbridge.2.2.2 t ht x i
    exact ⟨hpt.2.1, hpt.2.2.1, hpt.2.2.2.1, hpt.2.2.2.2.1, hpt.2.2.2.2.2⟩

/-- **Positive Theorem H4b (Floquet-Fourier Classical Time Differentiation & Multiplier Recurrence):**
For any `ω > 0`, `λ : ℂ` with `0 < λ.re`, and scalar space-time Fourier mode family
`Φ : ℤ → Wave → ℂ` with `∑' m, (1 + |m|) * (∑' k, ‖Φ m k‖) < ∞` (dominated by a summable temporal
majorant `M : ℤ → ℝ`), the synthesized Floquet-Fourier series
`w(t, x) = exp(λ t) * ∑' m, exp(2π i m ω t) * (∑' k, Φ m k * eChar k x)` satisfies:
1. Exact classical `HasDerivAt` in `t` multiplying each `(m, k)` mode by `λ + 2π i m ω`;
2. Exact Floquet multiplier recurrence `w(t + n / ω, x) = exp(n λ / ω) * w(t, x)` with multiplier
   `exp(λ.re / ω) > 1` and norm `‖w(t + n / ω, x)‖ = exp(n λ.re / ω) * ‖w(t, x)‖` (strictly
   growing whenever `w(t, x) ≠ 0`) for every `n : ℕ`.
(Verifying that a vector-valued Floquet series solves a linearized Navier-Stokes equation
additionally requires specifying the base flow and verifying its modewise Hill eigenvalue equation.) -/
theorem hill_floquet_classical_exponential_growth
    {omega : ℝ} (homega : 0 < omega) {lam : ℂ} (hlam : 0 < lam.re)
    (Phi : ℤ → Wave → ℂ) (M : ℤ → ℝ)
    (_hM_nn : ∀ m, 0 ≤ M m)
    (hM0 : Summable M)
    (hM1 : Summable (fun m : ℤ => |(m : ℝ)| * M m))
    (hPhi_sum : ∀ m, Summable (fun k : Wave => ‖Phi m k‖))
    (hPhi_le : ∀ m, (∑' k : Wave, ‖Phi m k‖) ≤ M m)
    (x : Fin 3 → ℝ) :
    let phiMode : ℤ → ℂ := fun m => ∑' k : Wave, Phi m k * eChar k x
    let p (t : ℝ) : ℂ := ∑' m : ℤ, phiMode m * Complex.exp ((2 * Real.pi * (m : ℝ) * omega * t : ℝ) * Complex.I)
    let w (t : ℝ) : ℂ := Complex.exp (lam * (t : ℂ)) * p t
    (∀ t : ℝ, HasDerivAt w
      (Complex.exp (lam * (t : ℂ)) *
        ∑' m : ℤ, (lam + ((2 * Real.pi * (m : ℝ) * omega : ℝ) : ℂ) * Complex.I) *
          phiMode m * Complex.exp ((2 * Real.pi * (m : ℝ) * omega * t : ℝ) * Complex.I)) t) ∧
    (1 < Real.exp (lam.re / omega)) ∧
    (∀ (t : ℝ) (n : ℕ),
      w (t + (n : ℝ) / omega) = Complex.exp (lam * (((n : ℝ) / omega : ℝ) : ℂ)) * w t ∧
      ‖w (t + (n : ℝ) / omega)‖ = Real.exp ((n : ℝ) * lam.re / omega) * ‖w t‖) := by
  intro phiMode p w
  have hphi_le : ∀ m : ℤ, ‖phiMode m‖ ≤ M m := by
    intro m
    have hsum_k : Summable (fun k : Wave => Phi m k * eChar k x) :=
      Summable.of_norm (by simpa [norm_eChar] using hPhi_sum m)
    calc ‖phiMode m‖
        ≤ ∑' k : Wave, ‖Phi m k * eChar k x‖ := norm_tsum_le_tsum_norm hsum_k.norm
      _ = ∑' k : Wave, ‖Phi m k‖ := by simp [norm_eChar]
      _ ≤ M m := hPhi_le m
  have hexp_norm : ∀ (r : ℝ), ‖Complex.exp ((r : ℂ) * Complex.I)‖ = 1 := fun r =>
    Complex.norm_exp_ofReal_mul_I r
  have hp_deriv : ∀ t : ℝ, HasDerivAt p
      (∑' m : ℤ, (((2 * Real.pi * (m : ℝ) * omega : ℝ) : ℂ) * Complex.I) *
        phiMode m * Complex.exp ((2 * Real.pi * (m : ℝ) * omega * t : ℝ) * Complex.I)) t := by
    intro t
    have hB : Summable (fun m : ℤ => (2 * Real.pi * omega) * (|(m : ℝ)| * M m)) :=
      hM1.mul_left (2 * Real.pi * omega)
    dsimp only [p]
    refine hasDerivAt_tsum (F := ℂ)
      (g := fun (m : ℤ) (r : ℝ) => phiMode m * Complex.exp ((2 * Real.pi * (m : ℝ) * omega * r : ℝ) * Complex.I))
      (g' := fun (m : ℤ) (r : ℝ) => (((2 * Real.pi * (m : ℝ) * omega : ℝ) : ℂ) * Complex.I) *
        phiMode m * Complex.exp ((2 * Real.pi * (m : ℝ) * omega * r : ℝ) * Complex.I))
      (y₀ := t) hB (fun m s => ?_) (fun m s => ?_) ?_ t
    · have hlin : HasDerivAt (fun r : ℝ => ((2 * Real.pi * (m : ℝ) * omega * r : ℝ) : ℂ) * Complex.I)
          (((2 * Real.pi * (m : ℝ) * omega : ℝ) : ℂ) * Complex.I) s := by
        have hr : HasDerivAt (fun r : ℝ => 2 * Real.pi * (m : ℝ) * omega * r)
            (2 * Real.pi * (m : ℝ) * omega) s := by
          simpa using (hasDerivAt_id s).const_mul (2 * Real.pi * (m : ℝ) * omega)
        have hc : HasDerivAt (fun r : ℝ => ((2 * Real.pi * (m : ℝ) * omega * r : ℝ) : ℂ))
            ((2 * Real.pi * (m : ℝ) * omega : ℝ) : ℂ) s := by
          simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hr
        exact hc.mul_const (Complex.I : ℂ)
      have hexp := (Complex.hasDerivAt_exp _).scomp s hlin
      simpa [Function.comp_def, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
        hexp.const_mul (phiMode m)
    · rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, hexp_norm, mul_one]
      have habs : |2 * Real.pi * (m : ℝ) * omega| = (2 * Real.pi * omega) * |(m : ℝ)| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
          abs_of_pos Real.pi_pos, abs_of_pos homega]; ring
      rw [habs, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hphi_le m) (abs_nonneg _)) (by positivity)
    · refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hM0)
      rw [norm_mul, hexp_norm, mul_one]; exact hphi_le m
  refine ⟨fun t => ?_, Real.one_lt_exp_iff.mpr (div_pos hlam homega), fun t n => ?_⟩
  · have he_deriv : HasDerivAt (fun r : ℝ => Complex.exp (lam * (r : ℂ)))
        (lam * Complex.exp (lam * (t : ℂ))) t := by
      have hlin : HasDerivAt (fun r : ℝ => lam * (r : ℂ)) lam t := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).const_mul lam
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using (Complex.hasDerivAt_exp _).scomp t hlin
    have hprod := he_deriv.mul (hp_deriv t)
    have hsum1 : Summable (fun m : ℤ =>
        lam * (phiMode m * Complex.exp ((2 * Real.pi * (m : ℝ) * omega * t : ℝ) * Complex.I))) := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
        (hM0.mul_left ‖lam‖))
      rw [norm_mul, norm_mul, hexp_norm, mul_one]
      exact mul_le_mul_of_nonneg_left (hphi_le m) (norm_nonneg _)
    have hsum2 : Summable (fun m : ℤ =>
        (((2 * Real.pi * (m : ℝ) * omega : ℝ) : ℂ) * Complex.I) * phiMode m *
          Complex.exp ((2 * Real.pi * (m : ℝ) * omega * t : ℝ) * Complex.I)) := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
        (hM1.mul_left (2 * Real.pi * omega)))
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, hexp_norm, mul_one]
      have habs : |2 * Real.pi * (m : ℝ) * omega| = (2 * Real.pi * omega) * |(m : ℝ)| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
          abs_of_pos Real.pi_pos, abs_of_pos homega]; ring
      rw [habs, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hphi_le m) (abs_nonneg _)) (by positivity)
    have hcomb : lam * Complex.exp (lam * (t : ℂ)) * p t +
        Complex.exp (lam * (t : ℂ)) *
          (∑' m : ℤ, (((2 * Real.pi * (m : ℝ) * omega : ℝ) : ℂ) * Complex.I) * phiMode m *
            Complex.exp ((2 * Real.pi * (m : ℝ) * omega * t : ℝ) * Complex.I)) =
        Complex.exp (lam * (t : ℂ)) *
          ∑' m : ℤ, (lam + ((2 * Real.pi * (m : ℝ) * omega : ℝ) : ℂ) * Complex.I) *
            phiMode m * Complex.exp ((2 * Real.pi * (m : ℝ) * omega * t : ℝ) * Complex.I) := by
      have hterm_add : (fun m : ℤ =>
          (lam + ((2 * Real.pi * (m : ℝ) * omega : ℝ) : ℂ) * Complex.I) * phiMode m *
            Complex.exp ((2 * Real.pi * (m : ℝ) * omega * t : ℝ) * Complex.I)) =
          fun m => lam * (phiMode m * Complex.exp ((2 * Real.pi * (m : ℝ) * omega * t : ℝ) * Complex.I)) +
            (((2 * Real.pi * (m : ℝ) * omega : ℝ) : ℂ) * Complex.I) * phiMode m *
              Complex.exp ((2 * Real.pi * (m : ℝ) * omega * t : ℝ) * Complex.I) := by
        ext m; ring
      rw [hterm_add, hsum1.tsum_add hsum2, tsum_mul_left]
      dsimp only [p]; ring
    rwa [hcomb] at hprod
  · have hp_per : p (t + (n : ℝ) / omega) = p t := by
      dsimp only [p]
      refine tsum_congr fun m => ?_
      congr 1
      have harg : ((2 * Real.pi * (m : ℝ) * omega * (t + (n : ℝ) / omega) : ℝ) : ℂ) * Complex.I =
          ((2 * Real.pi * (m : ℝ) * omega * t : ℝ) : ℂ) * Complex.I +
            ((m * (n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hreal : 2 * Real.pi * (m : ℝ) * omega * (t + (n : ℝ) / omega) =
            2 * Real.pi * (m : ℝ) * omega * t + ((m * (n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
          have ho : omega ≠ 0 := homega.ne'
          push_cast; field_simp [ho]
        rw [hreal]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hw_eq : w (t + (n : ℝ) / omega) =
        Complex.exp (lam * (((n : ℝ) / omega : ℝ) : ℂ)) * w t := by
      dsimp only [w]
      rw [hp_per, ← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast; ring
    refine ⟨hw_eq, ?_⟩
    rw [hw_eq, norm_mul, Complex.norm_exp]
    have hre : (lam * (((n : ℝ) / omega : ℝ) : ℂ)).re = (n : ℝ) * lam.re / omega := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      ring
    rw [hre]

/-- **Counterexample H4-CE1 (Wrong-Sign Hill Pencil Decays Exponentially):**
Flipping `+λ` to `-λ` with `λ.re > 0, ω > 0` yields Floquet multiplier modulus `exp(-λ.re / ω) < 1`. -/
theorem hill_wrong_sign_pencil_decays_refutation
    {omega : ℝ} (homega : 0 < omega) {lam : ℂ} (hlam : 0 < lam.re) :
    ‖Complex.exp (-(lam * (((1 : ℝ) / omega : ℝ) : ℂ)))‖ < 1 := by
  rw [Complex.norm_exp]
  have hre : (-(lam * (((1 : ℝ) / omega : ℝ) : ℂ))).re = -(lam.re / omega) := by
    rw [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; ring
  rw [hre]
  exact Real.exp_lt_one_iff.mpr (by linarith [div_pos hlam homega])

/-- **Counterexample H4-CE2 (Floquet `2π i ω` Ladder-Shift Non-Uniqueness):**
Shifting `(λ, m) ↦ (λ + 2π i ω r, m - r)` leaves every physical Floquet term
`exp(λ t) * exp(2π i m ω t)` identically unchanged for every `r : ℤ`. -/
theorem hill_ladder_shift_nonuniqueness_refutation (omega t : ℝ) (lam : ℂ) (m r : ℤ) :
    Complex.exp ((lam + ((2 * Real.pi * (r : ℝ) * omega : ℝ) : ℂ) * Complex.I) * (t : ℂ)) *
      Complex.exp ((2 * Real.pi * ((m - r : ℤ) : ℝ) * omega * t : ℝ) * Complex.I) =
    Complex.exp (lam * (t : ℂ)) *
      Complex.exp ((2 * Real.pi * (m : ℝ) * omega * t : ℝ) * Complex.I) := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast; ring

/-! ## H5: End-to-End Charon/Aeneas Rust Kernel → Classical `C^{1,2}` 3D Navier-Stokes PDE Theorem -/

/-- **End-to-End Theorem H5 (Charon/Aeneas Rust Kernel → Concrete Classical `C^{1,2}` 3D Periodic Navier-Stokes):**
Composes `Navier.HomPolyCapture.ArithRefinement.check_radii_polynomial_contraction_sound_end_to_end`
directly with H1 (two-space Banach radii polynomial), H2 (indexed weighted Wiener space, closed
mean-zero Hermitian solenoidal Banach subspace `PhysicalWienerSpace`, and the concrete steady 3D
Navier-Stokes operators `stokesOp` and `lerayConvOp`), and H4a (steady forced classical `C^{1,2}`
3D Navier-Stokes synthesis), using only Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`).
Whenever the Charon/Aeneas-extracted Rust function
`hom_poly.kernel.check_radii_polynomial_contraction y z1 z2 r grid_shift` returns `ok HomStatus.Ok`
on outward bounds dominating the concrete steady forced 3D Navier-Stokes residual
`stokesOp nu hnu u + lerayConvOp u u - f` and an injective preconditioner
`A : PhysicalWienerSpace 0 →L[ℝ] PhysicalWienerSpace 2`, there exists a UNIQUE
`uStar ∈ Metric.closedBall uBar (r / 2^G)` in `PhysicalWienerSpace 2` solving the forced steady
3D Navier-Stokes modewise equation, AND it synthesizes a genuine real, 1-periodic, divergence-free,
jointly `C^{1,2}` classical 3D forced Navier-Stokes solution `(u, p)`. -/
theorem aeneas_radii_polynomial_to_classical_forced_3d_navier_stokes
    (y z1 z2 r : Aeneas.Std.U128) (grid_shift : Aeneas.Std.U32)
    (h_ok : hom_poly.kernel.check_radii_polynomial_contraction y z1 z2 r grid_shift =
      Aeneas.Std.Result.ok hom_poly.kernel.HomStatus.Ok)
    {nu t0 t1 : ℝ} (hnu : 0 < nu) (ht01 : t0 < t1)
    (f : PhysicalWienerSpace 0)
    (A : PhysicalWienerSpace 0 →L[ℝ] PhysicalWienerSpace 2)
    (uBar : PhysicalWienerSpace 2)
    (hA_inj : Function.Injective A)
    (hY_bound : ‖A (stokesOp nu hnu uBar + lerayConvOp uBar uBar - f)‖ ≤
      ((y.val : ℝ) / (2 : ℝ) ^ grid_shift.val))
    (hZ1_bound :
      ‖ContinuousLinearMap.id ℝ (PhysicalWienerSpace 2) -
        A.comp (stokesOp nu hnu + lerayConvOp uBar + lerayConvOp.flip uBar)‖ ≤
      ((z1.val : ℝ) / (2 : ℝ) ^ grid_shift.val))
    (hZ2_bound : ∀ h₁ h₂ : PhysicalWienerSpace 2,
      ‖A (lerayConvOp h₁ h₂)‖ ≤ ((z2.val : ℝ) / (2 : ℝ) ^ grid_shift.val) * ‖h₁‖ * ‖h₂‖) :
    let R : ℝ := (r.val : ℝ) / (2 : ℝ) ^ grid_shift.val
    ∃! uStar : PhysicalWienerSpace 2,
      uStar ∈ Metric.closedBall uBar R ∧
      (∀ k i, ((nu * qNormSq k : ℝ) : ℂ) * toCoeff 2 uStar.1 k i +
        lerayProj (convectionCoeff (toCoeff 2 uStar.1)) k i = toCoeff 0 f.1 k i) ∧
      IsClassicalForced3DNSSolution nu t0 t1 (fun _ => toCoeff 2 uStar.1) (fun _ => toCoeff 0 f.1) := by
  intro R
  have hQ := Navier.HomPolyCapture.ArithRefinement.check_radii_polynomial_contraction_sound_end_to_end
    y z1 z2 r grid_shift h_ok
  dsimp only at hQ
  set Y0 : ℝ := (y.val : ℝ) / (2 : ℝ) ^ grid_shift.val
  set Z1 : ℝ := (z1.val : ℝ) / (2 : ℝ) ^ grid_shift.val
  set Z2 : ℝ := (z2.val : ℝ) / (2 : ℝ) ^ grid_shift.val
  have hR_pos : 0 < R := by
    have h := (Rat.cast_pos (K := ℝ)).mpr hQ.1
    simpa [R] using h
  have h_self : Y0 + Z1 * R + Z2 * R ^ 2 ≤ R := by
    have h := (Rat.cast_le (K := ℝ)).mpr hQ.2.1
    simpa [Y0, Z1, Z2, R] using h
  have h_lip : Z1 + 2 * Z2 * R < 1 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hQ.2.2
    simpa [Z1, Z2, R] using h
  have hY0_nn : 0 ≤ Y0 := by positivity
  have hZ1_nn : 0 ≤ Z1 := by positivity
  have hZ2_nn : 0 ≤ Z2 := by positivity
  have hbanach := two_space_banach_radii_polynomial (stokesOp nu hnu) lerayConvOp f A uBar
    hR_pos hY0_nn hZ1_nn hZ2_nn hY_bound hZ1_bound hZ2_bound h_self h_lip
  obtain ⟨uStar, ⟨huStar_mem, huStar_zero⟩, huStar_uniq⟩ := hbanach.2.1 hA_inj
  have huStar_pde : ∀ k i, ((nu * qNormSq k : ℝ) : ℂ) * toCoeff 2 uStar.1 k i +
      lerayProj (convectionCoeff (toCoeff 2 uStar.1)) k i = toCoeff 0 f.1 k i :=
    (concrete_steady_3d_ns_residual_iff hnu uStar f).mp huStar_zero
  have hclassical := steady_wiener2_to_classical_forced_3d_ns hnu.le ht01 uStar.1 f.1
    uStar.2.1 uStar.2.2.1 f.2.1 f.2.2.1 huStar_pde
  refine ⟨uStar, ⟨huStar_mem, huStar_pde, hclassical⟩, ?_⟩
  rintro v ⟨hv_mem, hv_pde, _⟩
  exact huStar_uniq v ⟨hv_mem, (concrete_steady_3d_ns_residual_iff hnu v f).mpr hv_pde⟩

set_option exponentiation.threshold 520 in
/-- Reusable completeness lemma for the Charon/Aeneas-extracted Rust kernel
`hom_poly.kernel.check_radii_polynomial_contraction`: any non-overflowing `U128`/`U32` tuple
satisfying the exact scaled radii-polynomial inequalities evaluates to `ok HomStatus.Ok`. -/
private lemma check_radii_polynomial_contraction_ok_of_nat
    (y z1 z2 r : Aeneas.Std.U128) (g : Aeneas.Std.U32)
    (hr : r.val ≠ 0) (hg : g.val ≤ 128)
    (h1 : 2 ^ (2 * g.val) < 2 ^ 512)
    (h2 : y.val * 2 ^ (2 * g.val) < 2 ^ 512)
    (h3 : z1.val * r.val * 2 ^ g.val < 2 ^ 512)
    (hr2 : r.val * r.val < 2 ^ 512)
    (h4 : z2.val * r.val * r.val < 2 ^ 512)
    (h5 : y.val * 2 ^ (2 * g.val) + z1.val * r.val * 2 ^ g.val + z2.val * r.val * r.val ≤
      r.val * 2 ^ (2 * g.val))
    (h6 : r.val * 2 ^ (2 * g.val) < 2 ^ 512)
    (h7 : z1.val * 2 ^ g.val + 2 * z2.val * r.val < 2 ^ (2 * g.val)) :
    hom_poly.kernel.check_radii_polynomial_contraction y z1 z2 r g =
      Aeneas.Std.Result.ok hom_poly.kernel.HomStatus.Ok := by
  open Aeneas.Std Aeneas.Std.WP Navier.HomPolyCapture.ArithRefinement in
  unfold hom_poly.kernel.check_radii_polynomial_contraction
  have hr0 : ¬ (r = 0#u128) := fun h => hr (by simp [h])
  have hg128 : ¬ (g > 128#u32) := by
    intro hgt
    have hlt : 128 < g.val := (UScalar.lt_equiv _ _).mp hgt
    omega
  rw [if_neg hr0, if_neg hg128]
  obtain ⟨g2, hg2_call, hg2_val⟩ := spec_imp_exists (U32.mul_spec (x := g) (y := 2#u32) (by scalar_tac))
  have hg2_eq : g2.val = 2 * g.val := by
    rw [hg2_val]; change g.val * 2 = 2 * g.val; ring
  rw [hg2_call, bind_tc_ok]
  obtain ⟨u, hu_call, hu_val⟩ := spec_imp_exists (u512_from_u128_spec 1#u128)
  rw [hu_call, bind_tc_ok]
  obtain ⟨o, ho_call, ho_post⟩ := spec_imp_exists (u512_shl_spec u g2)
  rw [ho_call, bind_tc_ok]
  cases o with
  | none =>
    exfalso
    have hval : u512Val u.limbs * 2 ^ g2.val = 2 ^ (2 * g.val) := by rw [hu_val, hg2_eq]; simp
    omega
  | some v =>
    dsimp only
    have hv_eq : u512Val v.limbs = 2 ^ (2 * g.val) := by rw [ho_post, hu_val, hg2_eq]; simp
    obtain ⟨u1, hu1_call, hu1_val⟩ := spec_imp_exists (u512_from_u128_spec y)
    rw [hu1_call, bind_tc_ok]
    obtain ⟨o1, ho1_call, ho1_post⟩ := spec_imp_exists (u512_shl_spec u1 g2)
    rw [ho1_call, bind_tc_ok]
    cases o1 with
    | none =>
      exfalso
      have hval : u512Val u1.limbs * 2 ^ g2.val = y.val * 2 ^ (2 * g.val) := by rw [hu1_val, hg2_eq]
      omega
    | some v1 =>
      dsimp only
      have hv1_eq : u512Val v1.limbs = y.val * 2 ^ (2 * g.val) := by rw [ho1_post, hu1_val, hg2_eq]
      obtain ⟨u2, hu2_call, hu2_val⟩ := spec_imp_exists (u512_from_u128_spec z1)
      rw [hu2_call, bind_tc_ok]
      obtain ⟨o2, ho2_call, ho2_post⟩ := spec_imp_exists (u512_mul_u128_spec u2 r)
      rw [ho2_call, bind_tc_ok]
      have hpow_ge1 : 1 ≤ 2 ^ g.val := Nat.one_le_two_pow
      have hzr_lt : z1.val * r.val < 2 ^ 512 := by
        have : z1.val * r.val ≤ z1.val * r.val * 2 ^ g.val := Nat.le_mul_of_pos_right _ hpow_ge1
        omega
      cases o2 with
      | none =>
        exfalso
        have hval : u512Val u2.limbs * r.val = z1.val * r.val := by rw [hu2_val]
        omega
      | some v2 =>
        dsimp only
        have hv2_eq : u512Val v2.limbs = z1.val * r.val := by rw [ho2_post, hu2_val]
        obtain ⟨o3, ho3_call, ho3_post⟩ := spec_imp_exists (u512_shl_spec v2 g)
        rw [ho3_call, bind_tc_ok]
        cases o3 with
        | none =>
          exfalso
          have hval : u512Val v2.limbs * 2 ^ g.val = z1.val * r.val * 2 ^ g.val := by rw [hv2_eq]
          omega
        | some v3 =>
          dsimp only
          have hv3_eq : u512Val v3.limbs = z1.val * r.val * 2 ^ g.val := by rw [ho3_post, hv2_eq]
          obtain ⟨u3, hu3_call, hu3_val⟩ := spec_imp_exists (u512_from_u128_spec r)
          rw [hu3_call, bind_tc_ok]
          obtain ⟨o4, ho4_call, ho4_post⟩ := spec_imp_exists (u512_mul_u128_spec u3 r)
          rw [ho4_call, bind_tc_ok]
          cases o4 with
          | none =>
            exfalso
            have hval : u512Val u3.limbs * r.val = r.val * r.val := by rw [hu3_val]
            omega
          | some v4 =>
            dsimp only
            have hv4_eq : u512Val v4.limbs = r.val * r.val := by rw [ho4_post, hu3_val]
            obtain ⟨o5, ho5_call, ho5_post⟩ := spec_imp_exists (u512_mul_u128_spec v4 z2)
            rw [ho5_call, bind_tc_ok]
            cases o5 with
            | none =>
              exfalso
              have hval : u512Val v4.limbs * z2.val = z2.val * r.val * r.val := by rw [hv4_eq]; ring
              omega
            | some v5 =>
              dsimp only
              have hv5_eq : u512Val v5.limbs = z2.val * r.val * r.val := by rw [ho5_post, hv4_eq]; ring
              obtain ⟨o6, ho6_call, ho6_post⟩ := spec_imp_exists (u512_add_spec v1 v3)
              rw [ho6_call, bind_tc_ok]
              cases o6 with
              | none =>
                exfalso
                have hval : u512Val v1.limbs + u512Val v3.limbs =
                    y.val * 2 ^ (2 * g.val) + z1.val * r.val * 2 ^ g.val := by rw [hv1_eq, hv3_eq]
                omega
              | some v6 =>
                dsimp only
                have hv6_eq : u512Val v6.limbs =
                    y.val * 2 ^ (2 * g.val) + z1.val * r.val * 2 ^ g.val := by
                  rw [ho6_post, hv1_eq, hv3_eq]
                obtain ⟨o7, ho7_call, ho7_post⟩ := spec_imp_exists (u512_add_spec v6 v5)
                rw [ho7_call, bind_tc_ok]
                cases o7 with
                | none =>
                  exfalso
                  have hval : u512Val v6.limbs + u512Val v5.limbs =
                      y.val * 2 ^ (2 * g.val) + z1.val * r.val * 2 ^ g.val + z2.val * r.val * r.val := by
                    rw [hv6_eq, hv5_eq]
                  omega
                | some v7 =>
                  dsimp only
                  have hv7_eq : u512Val v7.limbs =
                      y.val * 2 ^ (2 * g.val) + z1.val * r.val * 2 ^ g.val + z2.val * r.val * r.val := by
                    rw [ho7_post, hv6_eq, hv5_eq]
                  obtain ⟨o8, ho8_call, ho8_post⟩ := spec_imp_exists (u512_shl_spec u3 g2)
                  rw [ho8_call, bind_tc_ok]
                  cases o8 with
                  | none =>
                    exfalso
                    have hval : u512Val u3.limbs * 2 ^ g2.val = r.val * 2 ^ (2 * g.val) := by
                      rw [hu3_val, hg2_eq]
                    omega
                  | some v8 =>
                    dsimp only
                    have hv8_eq : u512Val v8.limbs = r.val * 2 ^ (2 * g.val) := by
                      rw [ho8_post, hu3_val, hg2_eq]
                    obtain ⟨i, hi_call, hi_post⟩ := spec_imp_exists (u512_cmp_spec v7 v8)
                    rw [hi_call, bind_tc_ok]
                    have hi_not_gt : ¬ (i > 0#i8) := by
                      intro hgt
                      have hlt : 0 < i.val := (IScalar.lt_equiv _ _).mp hgt
                      have hcmp : u512Val v8.limbs < u512Val v7.limbs := (hi_post.2.2).mp (by omega)
                      omega
                    rw [if_neg hi_not_gt]
                    obtain ⟨o9, ho9_call, ho9_post⟩ := spec_imp_exists (u512_shl_spec u2 g)
                    rw [ho9_call, bind_tc_ok]
                    cases o9 with
                    | none =>
                      exfalso
                      have hval : u512Val u2.limbs * 2 ^ g.val = z1.val * 2 ^ g.val := by rw [hu2_val]
                      omega
                    | some v9 =>
                      dsimp only
                      have hv9_eq : u512Val v9.limbs = z1.val * 2 ^ g.val := by rw [ho9_post, hu2_val]
                      obtain ⟨u4, hu4_call, hu4_val⟩ := spec_imp_exists (u512_from_u128_spec z2)
                      rw [hu4_call, bind_tc_ok]
                      obtain ⟨o10, ho10_call, ho10_post⟩ := spec_imp_exists (u512_mul_u128_spec u4 r)
                      rw [ho10_call, bind_tc_ok]
                      cases o10 with
                      | none =>
                        exfalso
                        have hval : u512Val u4.limbs * r.val = z2.val * r.val := by rw [hu4_val]
                        have hle2 : z2.val * r.val ≤ 2 * z2.val * r.val :=
                          Nat.mul_le_mul_right r.val (Nat.le_mul_of_pos_left z2.val (by decide))
                        omega
                      | some v10 =>
                        dsimp only
                        have hv10_eq : u512Val v10.limbs = z2.val * r.val := by rw [ho10_post, hu4_val]
                        obtain ⟨o11, ho11_call, ho11_post⟩ := spec_imp_exists (u512_shl_spec v10 1#u32)
                        rw [ho11_call, bind_tc_ok]
                        cases o11 with
                        | none =>
                          exfalso
                          have hval : u512Val v10.limbs * 2 ^ (1#u32).val = 2 * z2.val * r.val := by
                            rw [hv10_eq]; change z2.val * r.val * 2 = 2 * z2.val * r.val; ring
                          omega
                        | some v11 =>
                          dsimp only
                          have hv11_eq : u512Val v11.limbs = 2 * z2.val * r.val := by
                            rw [ho11_post, hv10_eq]; change z2.val * r.val * 2 = 2 * z2.val * r.val; ring
                          obtain ⟨o12, ho12_call, ho12_post⟩ := spec_imp_exists (u512_add_spec v9 v11)
                          rw [ho12_call, bind_tc_ok]
                          cases o12 with
                          | none =>
                            exfalso
                            have hval : u512Val v9.limbs + u512Val v11.limbs =
                                z1.val * 2 ^ g.val + 2 * z2.val * r.val := by rw [hv9_eq, hv11_eq]
                            omega
                          | some v12 =>
                            dsimp only
                            have hv12_eq : u512Val v12.limbs =
                                z1.val * 2 ^ g.val + 2 * z2.val * r.val := by
                              rw [ho12_post, hv9_eq, hv11_eq]
                            obtain ⟨i1, hi1_call, hi1_post⟩ := spec_imp_exists (u512_cmp_spec v12 v)
                            rw [hi1_call, bind_tc_ok]
                            have hi1_lt : ¬ (i1 ≥ 0#i8) := by
                              intro hge
                              have hge0 : 0 ≤ i1.val := (IScalar.le_equiv _ _).mp hge
                              have hcmp : u512Val v12.limbs < u512Val v.limbs := by omega
                              have hm1 : i1.val = -1 := (hi1_post.1).mpr hcmp
                              omega
                            rw [if_neg hi1_lt]

set_option exponentiation.threshold 520 in
/-- **Concrete End-to-End Instantiation H5-Ex (Unforced Zero 3D Navier-Stokes Solution via the Extracted Rust Kernel):**
Applies `aeneas_radii_polynomial_to_classical_forced_3d_navier_stokes` directly to the concrete
unforced steady 3D Navier-Stokes system at `ν = 1`, `f = 0`, `uBar = 0`, `A = stokesInvOp 1` using
the successful Rust kernel tuple `(y = 0, z1 = 0, z2 = 4, r = 1, grid_shift = 2)` (`Y0 = 0`,
`Z1 = 0`, `Z2 = 1`, `R = 1/4`). Certifies that `0` is the UNIQUE mean-zero, Hermitian, solenoidal
`WienerSpace 2` steady 3D Navier-Stokes solution in `Metric.closedBall 0 (1/4)` and synthesizes
its classical `C^{1,2}` 3D Navier-Stokes solution. -/
theorem aeneas_concrete_unforced_zero_3d_ns_uniqueness
    {t0 t1 : ℝ} (ht01 : t0 < t1) :
    hom_poly.kernel.check_radii_polynomial_contraction 0#u128 0#u128 4#u128 1#u128 2#u32 =
      Aeneas.Std.Result.ok hom_poly.kernel.HomStatus.Ok ∧
    ∃! uStar : PhysicalWienerSpace 2,
      uStar ∈ Metric.closedBall (0 : PhysicalWienerSpace 2) (1 / 4 : ℝ) ∧
      (∀ k i, ((1 * qNormSq k : ℝ) : ℂ) * toCoeff 2 uStar.1 k i +
        lerayProj (convectionCoeff (toCoeff 2 uStar.1)) k i = toCoeff 0 (0 : PhysicalWienerSpace 0).1 k i) ∧
      IsClassicalForced3DNSSolution 1 t0 t1
        (fun _ => toCoeff 2 uStar.1) (fun _ => toCoeff 0 (0 : PhysicalWienerSpace 0).1) := by
  have hpow512 : 16 < 2 ^ 512 :=
    lt_of_lt_of_le (by norm_num : 16 < 2 ^ 5) (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 5 ≤ 512))
  have h_ok : hom_poly.kernel.check_radii_polynomial_contraction 0#u128 0#u128 4#u128 1#u128 2#u32 =
      Aeneas.Std.Result.ok hom_poly.kernel.HomStatus.Ok :=
    check_radii_polynomial_contraction_ok_of_nat 0#u128 0#u128 4#u128 1#u128 2#u32
      (by decide) (by decide)
      (lt_of_eq_of_lt (by decide) hpow512)
      (lt_of_eq_of_lt (by decide) (lt_trans (by decide : 0 < 16) hpow512))
      (lt_of_eq_of_lt (by decide) (lt_trans (by decide : 0 < 16) hpow512))
      (lt_of_eq_of_lt (by decide) (lt_trans (by decide : 1 < 16) hpow512))
      (lt_of_eq_of_lt (by decide) (lt_trans (by decide : 4 < 16) hpow512))
      (by decide)
      (lt_of_eq_of_lt (by decide) hpow512)
      (by decide)
  refine ⟨h_ok, ?_⟩
  have h1pos : (0 : ℝ) < 1 := zero_lt_one
  have hY : ‖stokesInvOp 1 h1pos (stokesOp 1 h1pos 0 + lerayConvOp 0 0 - 0)‖ ≤
      ((0#u128).val : ℝ) / (2 : ℝ) ^ (2#u32).val := by
    simp
  have hZ1 : ‖ContinuousLinearMap.id ℝ (PhysicalWienerSpace 2) -
      (stokesInvOp 1 h1pos).comp (stokesOp 1 h1pos + lerayConvOp 0 + lerayConvOp.flip 0)‖ ≤
      ((0#u128).val : ℝ) / (2 : ℝ) ^ (2#u32).val := by
    have hflip0 : lerayConvOp.flip (0 : PhysicalWienerSpace 2) = 0 := by ext u; simp
    rw [map_zero, hflip0, add_zero, add_zero, stokesInvOp_comp_stokesOp, sub_self, norm_zero]
    positivity
  have hZ2 : ∀ h₁ h₂ : PhysicalWienerSpace 2,
      ‖stokesInvOp 1 h1pos (lerayConvOp h₁ h₂)‖ ≤
        (((4#u128).val : ℝ) / (2 : ℝ) ^ (2#u32).val) * ‖h₁‖ * ‖h₂‖ := by
    intro h₁ h₂
    have h4 : (((4#u128).val : ℝ) / (2 : ℝ) ^ (2#u32).val) = 1 := by norm_num
    rw [h4, one_mul]
    have hA := stokesInvOp_norm_le 1 h1pos (lerayConvOp h₁ h₂)
    rw [inv_one, one_mul] at hA
    have hB : ‖lerayConvOp h₁ h₂‖ ≤ ‖h₁‖ * ‖h₂‖ := by
      have hnorm := (wienerSpace_inWiener_and_norm 0 (lerayConvOp h₁ h₂).1).2
      have hbd := (wienerSpace_leray_convection_bound h₁.1 h₂.1).2
      change ‖(lerayConvOp h₁ h₂).1‖ ≤ ‖h₁.1‖ * ‖h₂.1‖
      rw [hnorm]
      have hfn : (fun k : Wave => wWeight 0 k * cNorm (toCoeff 0 (lerayConvOp h₁ h₂).1 k)) =
          fun k : Wave => cNorm (lerayProj (convectionBilin (toCoeff 2 h₁.1) (toCoeff 2 h₂.1)) k) := by
        ext k
        simp only [wWeight, pow_zero, one_mul]
        exact congrArg cNorm (funext (toCoeff_lerayConvOp h₁ h₂ k))
      rw [hfn]
      exact hbd
    exact le_trans hA hB
  have hres := aeneas_radii_polynomial_to_classical_forced_3d_navier_stokes
    0#u128 0#u128 4#u128 1#u128 2#u32 h_ok h1pos ht01 0 (stokesInvOp 1 h1pos) 0
    (stokesInvOp_injective 1 h1pos) hY hZ1 hZ2
  have hR : ((1#u128).val : ℝ) / (2 : ℝ) ^ (2#u32).val = (1 / 4 : ℝ) := by norm_num
  rw [hR] at hres
  exact hres

set_option exponentiation.threshold 520 in
/-- **Counterexample H5-CE1 (Inward-Rounding Saddle-Node Falsification Directly on the Extracted Rust Kernel):**
Consider the true scalar quadratic fixed-point problem `x = (9 / 32) + (31 / 32) * x^2`
(`Y_true = 9/32`, `Z1_true = 0`, `Z2_true = 31/32`). Because `4 * (9/32) * (31/32) = 279/256 > 1`,
it has **NO real fixed point** anywhere in `ℝ`.
Yet flooring `Y_true` and `Z2_true` onto the `1/16` dyadic grid (`grid_shift = 4`) gives
`y = 4#u128` (`4/16`), `z1 = 0#u128`, `z2 = 15#u128` (`15/16`), `r = 8#u128` (`1/2`), on which the
actual Charon/Aeneas-extracted Rust kernel `hom_poly.kernel.check_radii_polynomial_contraction`
returns `ok HomStatus.Ok`! This proves outward (ceiling) rounding is an indispensable soundness gate
at the Rust-to-Banach seam. -/
theorem aeneas_inward_rounding_saddle_node_falsification :
    hom_poly.kernel.check_radii_polynomial_contraction 4#u128 0#u128 15#u128 8#u128 4#u32 =
      Aeneas.Std.Result.ok hom_poly.kernel.HomStatus.Ok ∧
    (∀ x : ℝ, (9 / 32 : ℝ) + (31 / 32 : ℝ) * x ^ 2 ≠ x) := by
  have hpow512 : 4096 < 2 ^ 512 :=
    lt_of_lt_of_le (by norm_num : 4096 < 2 ^ 13) (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 13 ≤ 512))
  refine ⟨?_, ?_⟩
  · exact check_radii_polynomial_contraction_ok_of_nat 4#u128 0#u128 15#u128 8#u128 4#u32
      (by decide) (by decide)
      (lt_of_eq_of_lt (by decide) (lt_trans (by decide : 256 < 4096) hpow512))
      (lt_of_eq_of_lt (by decide) (lt_trans (by decide : 1024 < 4096) hpow512))
      (lt_of_eq_of_lt (by decide) (lt_trans (by decide : 0 < 4096) hpow512))
      (lt_of_eq_of_lt (by decide) (lt_trans (by decide : 64 < 4096) hpow512))
      (lt_of_eq_of_lt (by decide) (lt_trans (by decide : 960 < 4096) hpow512))
      (by decide)
      (lt_of_eq_of_lt (by decide) (lt_trans (by decide : 2048 < 4096) hpow512))
      (by decide)
  · intro x hx
    have hpos : (0 : ℝ) < (31 / 32 : ℝ) * (x - 16 / 31) ^ 2 + 23 / 992 := by positivity
    linarith

end BanachRadiiPolynomialBridge
end Navier
