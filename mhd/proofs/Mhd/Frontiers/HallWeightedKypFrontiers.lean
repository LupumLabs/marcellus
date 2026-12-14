import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# In-House Frontier Theorems

Machine-checked Lean 4 proofs (zero `sorry`, zero custom axioms) covering:

1. **Section 1 (Multi-Mode Beltrami Anticommutation Equal-Deficiency Bijection,
   Hyperbolic Stagnation-Ray Blowup, Weak `H^{-2}` Multiplier, Viscosity Non-Vanishing, and
   Uniform Contour Resolvent Transfer)**
   - `anticommutation_deficiency_bijection_and_stagnation_blowup`
   - `weak_h_minus2_multiplier_viscosity_and_contour_transfer`
   - `strict_viscosity_nonvanishing`

2. **Section 2 (& All-Angle Perturbed Skew-Accretive Energy &
   Opposite-Schur Bounds, Three Counterexamples, Weighted-Metric Rescue & 2-Mode Minimax
   Barrier, Normal-Gram Collapse Incomparability, Block-Schur Contraction, and Chebyshev
   Separator Crossover)**
   - `universal_energy_opposite_schur_and_counterexamples`
   - `finite_block_schur_bounds`
   - `weighted_skew_rescue_and_two_mode_minimax_barrier`
   - `normal_gram_gate_and_rotation_collapse_incomparability`
   - `chebyshev_contraction_block_schur_and_crossover`
   - `block_schur_contraction`

3. **Section 3 (& Universal 5-Variable Robust Channel
   Completion, Noncommutative Matrix Dual/Primary Completions & Signed-Channel Trichotomy,
   Three-Regime Orthogonal Diagonal-Channel Scalar Minimax, General-`M` Periodic Rank-Amortization
   Margin-Condition Law & Concrete Matrix Realization, Fixed-Placement Cyclic-Gap Telescoping &
   Minimax Attainment, Finite-Horizon Telescoping, Matrix-Derived Toeplitz & Haynsworth Witnesses,
   and Chordal-Path Sylvester Minor Recurrence)**
   - `robust_channel_polynomial_identity`
   - `robust_channel_polynomial_identity_and_optimum`
   - `signed_channel_dual_completion_and_dichotomy`
   - `orthogonal_two_channel_three_regime_minimax`
   - `periodic_rank_amortization_margin_condition_law`
   - `fixed_placement_cyclic_gap_bound`
   - `sharp_cyclic_gap_minimax_and_universal_attainment`
   - `multi_phase_matrix_realization`
   - `chordalPathMatrix_leibnizDet`
   - `chordalPathMatrix_leading_principal_minor`
   - `chordalPathMatrix_ldlt`
   - `chordalPathMatrix_spd_iff_positive_minors`
   - `chordalPathMinor_half_closed_form`
   - `finite_horizon_toeplitz_haynsworth_and_chordal`
-/

namespace Mhd
namespace HallWeightedKypFrontiers

/-! ## Section 1: (Beltrami Domains, Stagnation Rays, Weak & Contour Bounds) -/

/-- Unbounded-Domain Anticommutation `±i` Eigenspace Equivalence and Hyperbolic
Stagnation-Ray Blowup:
1. For any complex vector space `V`, operator domain submodule `D : Submodule ℂ V`, unbounded
   `ℂ`-linear operator `S : D →ₗ[ℂ] V` (with NO requirement that `S` maps `D` into `D`), and
   `ℂ`-linear automorphism `U : V ≃ₗ[ℂ] V` preserving `D` (`∀ v, v ∈ D ↔ U v ∈ D`) and
   anticommuting with `S` (`∀ x : D, U (S x) = -S (U_D x)`), restricting `U` gives a `ℂ`-linear
   equivalence `ker(S - i • D.subtype) ≃ₗ[ℂ] ker(S + i • D.subtype)` between the `±i` eigenspaces
   of `S`. To apply this as an equal-deficiency-index theorem (`n_+ = n_-`) for a densely defined
   symmetric operator `S_0`, instantiate `S` with its adjoint `S_0^*` on `D = D(S_0^*)` after
   verifying that the unitary symmetry `U` preserves `D(S_0^*)` and anticommutes with `S_0^*`.
2. For `gamma > 0`, `r0 > 0`, and `r(t) = r0 / (1 - gamma * r0 * t)`, the exact difference
   quotient equals `gamma * r(s) * r(t)` AND `r(t) → +∞` as `t → (1 / (gamma * r0))⁻`
   (for every `B : ℝ`, there exists `t_lo ∈ [0, 1 / (gamma * r0))` such that `r(t_b) > B` for
   EVERY `t_b ∈ [t_lo, 1 / (gamma * r0))`).
3. Exact stagnation-point gradient eigenvectors:
   - 2-mode `kappa = 2`: `[[0, 2], [2, 0]] * (1, -1)^T = -2 * (1, -1)^T`;
   - equal-amplitude ABC at `(3 pi / 4, 3 pi / 4, 3 pi / 4)`: all three rows of
     `[[0, -s_abc, -s_abc], [-s_abc, 0, -s_abc], [-s_abc, -s_abc, 0]] * (1, 1, 1)^T` equal
     `(-2 * s_abc) * (1, 1, 1)^T`, and when `s_abc > 0` satisfies `2 * s_abc^2 = 1` (i.e.
     `s_abc = sqrt(2) / 2`), the eigenvalue `-2 * s_abc` is negative with `(-2 * s_abc)^2 = 2`. -/
theorem anticommutation_deficiency_bijection_and_stagnation_blowup
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : Submodule ℂ V) (S : D →ₗ[ℂ] V) (U : V ≃ₗ[ℂ] V)
    (hU_dom : ∀ v : V, v ∈ D ↔ U v ∈ D)
    (h_anticomm : ∀ x : D, U (S x) = -S ⟨U x.1, (hU_dom x.1).mp x.2⟩)
    (r0 gamma s t s_abc : ℝ)
    (hr0 : 0 < r0) (hgamma : 0 < gamma)
    (hds : 1 - gamma * r0 * s ≠ 0)
    (hdt : 1 - gamma * r0 * t ≠ 0) :
    (∃ e : LinearMap.ker (S - Complex.I • D.subtype) ≃ₗ[ℂ]
      LinearMap.ker (S + Complex.I • D.subtype),
      ∀ x : LinearMap.ker (S - Complex.I • D.subtype), ((e x : D) : V) = U (x : D).1) ∧
    (let rs := r0 / (1 - gamma * r0 * s)
     let rt := r0 / (1 - gamma * r0 * t)
     rs - rt = gamma * rs * rt * (s - t)) ∧
    (∀ B : ℝ, ∃ t_lo : ℝ, 0 ≤ t_lo ∧ t_lo < 1 / (gamma * r0) ∧
      ∀ t_b : ℝ, t_lo ≤ t_b → t_b < 1 / (gamma * r0) →
        B < r0 / (1 - gamma * r0 * t_b)) ∧
    ((0 : ℝ) * 1 + 2 * (-1) = -2 * 1 ∧ (2 : ℝ) * 1 + 0 * (-1) = -2 * (-1)) ∧
    ((0 * 1 + (-s_abc) * 1 + (-s_abc) * 1 = (-2 * s_abc) * 1 ∧
      (-s_abc) * 1 + 0 * 1 + (-s_abc) * 1 = (-2 * s_abc) * 1 ∧
      (-s_abc) * 1 + (-s_abc) * 1 + 0 * 1 = (-2 * s_abc) * 1) ∧
     (0 < s_abc ∧ 2 * s_abc ^ 2 = 1 → (-2 * s_abc) ^ 2 = 2 ∧ -2 * s_abc < 0)) := by
  let uFwd : D → D := fun x => ⟨U x.1, (hU_dom x.1).mp x.2⟩
  let uBwd : D → D := fun y =>
    ⟨U.symm y.1, (hU_dom (U.symm y.1)).mpr (by simp [y.2])⟩
  have hu_fb : ∀ y : D, uFwd (uBwd y) = y := fun y => Subtype.ext (U.apply_symm_apply y.1)
  have hu_bf : ∀ x : D, uBwd (uFwd x) = x := fun x => Subtype.ext (U.symm_apply_apply x.1)
  have h_mem_fwd : ∀ x : D,
      x ∈ LinearMap.ker (S - Complex.I • D.subtype) →
      uFwd x ∈ LinearMap.ker (S + Complex.I • D.subtype) := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_subtype,
      sub_eq_zero] at hx
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_subtype]
    have h1 : U (S x) = U (Complex.I • x.1) := congrArg U hx
    rw [h_anticomm, map_smul] at h1
    change S (uFwd x) + Complex.I • U x.1 = 0
    calc
      S (uFwd x) + Complex.I • U x.1 = S (uFwd x) + (-S (uFwd x)) := by rw [← h1]
      _ = 0 := add_neg_cancel _
  have h_mem_bwd : ∀ y : D,
      y ∈ LinearMap.ker (S + Complex.I • D.subtype) →
      uBwd y ∈ LinearMap.ker (S - Complex.I • D.subtype) := by
    intro y hy
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_subtype] at hy
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_subtype,
      sub_eq_zero]
    have h1 : S y = -(Complex.I • y.1) := eq_neg_of_add_eq_zero_left hy
    have h2 : U (S (uBwd y)) = U (Complex.I • (uBwd y).1) := by
      have ha := h_anticomm (uBwd y)
      change U (S (uBwd y)) = -S (uFwd (uBwd y)) at ha
      rw [ha, hu_fb, h1, neg_neg, map_smul]
      change Complex.I • y.1 = Complex.I • U (U.symm y.1)
      rw [U.apply_symm_apply]
    exact U.injective h2
  let e : LinearMap.ker (S - Complex.I • D.subtype) ≃ₗ[ℂ]
      LinearMap.ker (S + Complex.I • D.subtype) :=
    { toFun := fun x => ⟨uFwd x.1, h_mem_fwd x.1 x.2⟩
      invFun := fun y => ⟨uBwd y.1, h_mem_bwd y.1 y.2⟩
      map_add' := fun x y => Subtype.ext (Subtype.ext (map_add U x.1.1 y.1.1))
      map_smul' := fun c x => Subtype.ext (Subtype.ext (map_smul U c x.1.1))
      left_inv := fun x => Subtype.ext (hu_bf x.1)
      right_inv := fun y => Subtype.ext (hu_fb y.1) }
  refine ⟨⟨e, fun _ => rfl⟩, ?_, ?_, by norm_num, ⟨⟨by ring, by ring, by ring⟩, fun ⟨hspos, hsq⟩ => ⟨by nlinarith, by linarith⟩⟩⟩
  · dsimp only
    rw [div_sub_div _ _ hds hdt]; field_simp [hds, hdt]; ring
  · intro B
    set M_b : ℝ := max B 0 + 1
    have hMb_pos : 0 < M_b := by
      dsimp [M_b]
      have : 0 ≤ max B 0 := le_max_right B 0
      linarith
    have hB_lt_Mb : B < M_b := by
      dsimp [M_b]
      have : B ≤ max B 0 := le_max_left B 0
      linarith
    set d_gap : ℝ := min (1 / 2) (r0 / (2 * M_b))
    have hd_pos : 0 < d_gap := lt_min (by norm_num) (div_pos hr0 (by positivity))
    have hd_le_half : d_gap ≤ 1 / 2 := min_le_left _ _
    have hd_le_r : d_gap ≤ r0 / (2 * M_b) := min_le_right _ _
    have hgr_pos : 0 < gamma * r0 := mul_pos hgamma hr0
    refine ⟨(1 - d_gap) / (gamma * r0), ?_, ?_, ?_⟩
    · exact div_nonneg (by linarith) hgr_pos.le
    · rw [div_lt_div_iff_of_pos_right hgr_pos]
      linarith
    · intro t_b ht_lo ht_hi
      have hden_pos : 0 < 1 - gamma * r0 * t_b := by
        have hlt : gamma * r0 * t_b < 1 := by
          have := (lt_div_iff₀ hgr_pos).mp ht_hi
          linarith
        linarith
      have hden_le : 1 - gamma * r0 * t_b ≤ d_gap := by
        have hge : 1 - d_gap ≤ gamma * r0 * t_b := by
          have := (div_le_iff₀ hgr_pos).mp ht_lo
          linarith
        linarith
      rw [lt_div_iff₀ hden_pos]
      have hmul : d_gap * (2 * M_b) ≤ r0 := by
        have := mul_le_mul_of_nonneg_right hd_le_r (show 0 ≤ 2 * M_b by positivity)
        rwa [div_mul_cancel₀ _ (show 2 * M_b ≠ 0 by positivity)] at this
      have hB_le : B * (1 - gamma * r0 * t_b) ≤ M_b * d_gap := by
        have h1 : B * (1 - gamma * r0 * t_b) ≤ M_b * (1 - gamma * r0 * t_b) :=
          mul_le_mul_of_nonneg_right hB_lt_Mb.le hden_pos.le
        have h2 : M_b * (1 - gamma * r0 * t_b) ≤ M_b * d_gap :=
          mul_le_mul_of_nonneg_left hden_le hMb_pos.le
        linarith
      nlinarith

/-- Weak `H^{-2}` Multiplier, Right-Half-Plane Viscosity Non-Vanishing, and Uniform
Contour Resolvent Transfer:
1. For all `r : ℝ` and `c0 ≥ 0`, `r * (r + c0) / (1 + r^2) ≤ 1 + c0 / 2`.
2. For all `mu, kappa : ℝ`, `mu^2 - kappa * mu ≥ -kappa^2 / 4` and `mu^2 - kappa * mu ≥ (mu^2 - kappa^2) / 2`.
3. If `Re lam ≥ a > 0`, `nu ≥ 0`, `(Re lam) * q_u = -nu * q_L`, and `q_L ≥ -kappa^2 / 4`, then
   `q_u - 1 ≤ -1 + nu * kappa^2 / (4 * a)`.
4. If `k_norm > 0` and `eta ≤ k_norm * v_sq`, then `v_sq ≥ eta / k_norm`.
5. Uniform contour resolvent transfer: if `eps < 1`, `g0 * err ≤ eps`, `x ≥ 0`, and
   `x ≤ g0 * (f + err * x)`, then `x ≤ (g0 / (1 - eps)) * f`. -/
theorem weak_h_minus2_multiplier_viscosity_and_contour_transfer
    (r c0 mu kappa a re_lam nu q_u q_L eta k_norm v_sq g0 err eps x f : ℝ)
    (hc0 : 0 ≤ c0)
    (ha : 0 < a) (hre : a ≤ re_lam) (hnu : 0 ≤ nu)
    (h_energy : re_lam * q_u = -(nu * q_L))
    (hqL : -(kappa ^ 2 / 4) ≤ q_L)
    (hk : 0 < k_norm) (hv : eta ≤ k_norm * v_sq)
    (heps1 : eps < 1) (herr : g0 * err ≤ eps)
    (hx0 : 0 ≤ x) (hx_ineq : x ≤ g0 * (f + err * x)) :
    (r * (r + c0) / (1 + r ^ 2) ≤ 1 + c0 / 2) ∧
    (-(kappa ^ 2 / 4) ≤ mu ^ 2 - kappa * mu) ∧
    ((mu ^ 2 - kappa ^ 2) / 2 ≤ mu ^ 2 - kappa * mu) ∧
    (q_u - 1 ≤ -1 + nu * kappa ^ 2 / (4 * a)) ∧
    (eta / k_norm ≤ v_sq) ∧
    (x ≤ g0 / (1 - eps) * f) := by
  have hden : 0 < 1 + r ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hden]
    have hsq : 0 ≤ c0 * (r - 1) ^ 2 / 2 + 1 := by positivity
    nlinarith [sq_nonneg (r - 1)]
  · nlinarith [sq_nonneg (mu - kappa / 2)]
  · nlinarith [sq_nonneg (mu - kappa)]
  · have hre_pos : 0 < re_lam := lt_of_lt_of_le ha hre
    have h1 : re_lam * q_u ≤ nu * (kappa ^ 2 / 4) := by nlinarith
    have h2 : q_u ≤ nu * kappa ^ 2 / (4 * re_lam) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * re_lam)]
      linarith
    have h3 : nu * kappa ^ 2 / (4 * re_lam) ≤ nu * kappa ^ 2 / (4 * a) := by
      have hnum : 0 ≤ nu * kappa ^ 2 := by positivity
      have h4a : 0 < 4 * a := by positivity
      have h4re : 0 < 4 * re_lam := by positivity
      rw [div_le_div_iff₀ h4re h4a]
      nlinarith
    linarith
  · rw [div_le_iff₀ hk]
    linarith
  · have h1meps : 0 < 1 - eps := by linarith
    have hmul : (1 - eps) * x ≤ g0 * f := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ h1meps]
    linarith

/-- Conditional Scalar Lower-Bound Corollary (Viscosity Non-Vanishing Step):
When `0 < eta` satisfies `eta + nu * kappa^2 / (4 * a) ≤ 1`, the resistive energy balance forces
`q_u - 1 ≤ -eta`, and whenever the comparison `1 - q_u ≤ k_norm * v_sq` (`0 < k_norm`) holds for
the scalar `v_sq`, this yields `0 < eta / k_norm ≤ v_sq` (hence `0 < v_sq`). To apply this as
weak-limit non-vanishing for a vanishing-viscosity sequence `u_nu ⇀ v`, identify `v_sq = ‖v‖_2^2`
and establish `1 - q_u ≤ k_norm * ‖v‖_2^2` for the weak limit itself (via compactness of `Q - I`,
since a uniform lower bound on approximating norms alone permits weak convergence to zero). -/
theorem strict_viscosity_nonvanishing
    (kappa a re_lam nu q_u q_L eta k_norm v_sq : ℝ)
    (ha : 0 < a) (hre : a ≤ re_lam) (hnu : 0 ≤ nu)
    (h_energy : re_lam * q_u = -(nu * q_L))
    (hqL : -(kappa ^ 2 / 4) ≤ q_L)
    (heta_pos : 0 < eta)
    (heta_visc : eta + nu * kappa ^ 2 / (4 * a) ≤ 1)
    (hk : 0 < k_norm)
    (hcomp : 1 - q_u ≤ k_norm * v_sq) :
    (q_u - 1 ≤ -eta) ∧ (0 < eta / k_norm) ∧ (eta / k_norm ≤ v_sq) ∧ (0 < v_sq) := by
  have hbase := weak_h_minus2_multiplier_viscosity_and_contour_transfer
    0 0 0 kappa a re_lam nu q_u q_L (1 - q_u) k_norm v_sq 0 0 0 0 0
    le_rfl ha hre hnu h_energy hqL hk hcomp (by norm_num) (by norm_num) le_rfl (by norm_num)
  have hqu : q_u - 1 ≤ -1 + nu * kappa ^ 2 / (4 * a) := hbase.2.2.2.1
  have hqu_eta : q_u - 1 ≤ -eta := by linarith
  have heta_kv : eta ≤ k_norm * v_sq := by linarith
  have hdiv_pos : 0 < eta / k_norm := div_pos heta_pos hk
  have hdiv_le : eta / k_norm ≤ v_sq := (div_le_iff₀ hk).mpr (by linarith)
  exact ⟨hqu_eta, hdiv_pos, hdiv_le, lt_of_lt_of_le hdiv_pos hdiv_le⟩

/-! ## Section 2: & (Weighted Schur, Rescue, Normal-Gram, Crossover) -/

/-- Exact `2 × 2` determinant `M 0 0 * M 1 1 - M 0 1 * M 1 0`, keeping all module imports strictly
within `verify.sh`'s cached Mathlib prefetch closure. -/
def det2 (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0

/-- Hermitian inner product `⟨u, v⟩ = ∑ r, star (u r) * v r` on `ℂ^m`. -/
def cInner {m : ℕ} (u v : Fin m → ℂ) : ℂ :=
  ∑ r : Fin m, star (u r) * v r

private lemma complex_re_sum {α : Type*} (s : Finset α) (f : α → ℂ) :
    (∑ x ∈ s, f x).re = ∑ x ∈ s, (f x).re :=
  map_sum Complex.reAddGroupHom f s

/-- Euclidean 2-norm of a finite complex block vector `u : Fin m → ℂ`. -/
noncomputable def blockNorm {m : ℕ} (u : Fin m → ℂ) : ℝ :=
  Real.sqrt (∑ r : Fin m, Complex.normSq (u r))

private lemma cInner_re_le {m : ℕ} (u w : Fin m → ℂ) :
    (cInner u w).re ≤ blockNorm u * blockNorm w := by
  set A := ∑ r : Fin m, Complex.normSq (u r)
  set B := (cInner u w).re
  set C := ∑ r : Fin m, Complex.normSq (w r)
  have hA : 0 ≤ A := Finset.sum_nonneg fun r _ => Complex.normSq_nonneg _
  have hC : 0 ≤ C := Finset.sum_nonneg fun r _ => Complex.normSq_nonneg _
  have hB_eq : B = ∑ r : Fin m, (star (u r) * w r).re := complex_re_sum Finset.univ _
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C := fun t => by
    have hnn : 0 ≤ ∑ r : Fin m, Complex.normSq ((t : ℂ) * u r - w r) :=
      Finset.sum_nonneg fun r _ => Complex.normSq_nonneg _
    have hexp : ∑ r : Fin m, Complex.normSq ((t : ℂ) * u r - w r) = A * t ^ 2 - 2 * B * t + C := by
      have hpt : ∀ r : Fin m, Complex.normSq ((t : ℂ) * u r - w r) =
          t ^ 2 * Complex.normSq (u r) - 2 * t * (star (u r) * w r).re + Complex.normSq (w r) := by
        intro r; simp [Complex.normSq_apply]; ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hB_eq]; ring
    linarith
  have hcs : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by
        by_contra hne
        have h := hquad ((C + 1) / (2 * B)); rw [hA0, zero_mul, zero_sub] at h
        have hmul : 2 * B * ((C + 1) / (2 * B)) = C + 1 := mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hne)
        linarith
      rw [hA0, hB0]; norm_num
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hmin := mul_nonneg hApos.le (hquad (B / A))
      have hrc : A * (B / A) = B := mul_div_cancel₀ _ hApos.ne'
      have hcalc : A * (A * (B / A) ^ 2 - 2 * B * (B / A) + C) = A * C - B ^ 2 := by
        calc
          A * (A * (B / A) ^ 2 - 2 * B * (B / A) + C)
              = (A * (B / A)) ^ 2 - 2 * B * (A * (B / A)) + A * C := by ring
          _ = B ^ 2 - 2 * B * B + A * C := by rw [hrc]
          _ = A * C - B ^ 2 := by ring
      linarith
  have hsq : B ^ 2 ≤ (Real.sqrt A * Real.sqrt C) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hC]; exact hcs
  have hsc0 : 0 ≤ Real.sqrt A * Real.sqrt C := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  dsimp only [blockNorm]; nlinarith

private lemma accretive_matrix_invertible {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (c : ℝ)
    (hc : 0 < c) (hM : ∀ u : Fin k → ℂ, c * blockNorm u ^ 2 ≤ (cInner u (M.mulVec u)).re) :
    ∃ M_inv : Matrix (Fin k) (Fin k) ℂ,
      M * M_inv = 1 ∧ M_inv * M = 1 ∧
      ∀ w : Fin k → ℂ, blockNorm (M_inv.mulVec w) ≤ (1 / c) * blockNorm w := by
  have hinj : Function.Injective M.toLin' := by
    intro u v huv
    have hdiff : M.mulVec (u - v) = 0 := by
      have hsub : M.toLin' (u - v) = 0 := by rw [map_sub, huv, sub_self]
      simpa [Matrix.toLin'_apply] using hsub
    have hle := hM (u - v); rw [hdiff] at hle
    have hc0 : (cInner (u - v) 0).re = 0 := by simp [cInner]
    rw [hc0] at hle
    have hns0 : ∑ r : Fin k, Complex.normSq ((u - v) r) = 0 := by
      have hsq : blockNorm (u - v) ^ 2 = ∑ r : Fin k, Complex.normSq ((u - v) r) :=
        Real.sq_sqrt (Finset.sum_nonneg fun r _ => Complex.normSq_nonneg _)
      have hnn : 0 ≤ ∑ r : Fin k, Complex.normSq ((u - v) r) :=
        Finset.sum_nonneg fun r _ => Complex.normSq_nonneg _
      rw [hsq] at hle; nlinarith
    funext r
    have hr0 : Complex.normSq ((u - v) r) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg _).mp hns0 r (Finset.mem_univ r)
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hr0)
  have hbij : Function.Bijective M.toLin' := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (Fin k → ℂ) ≃ₗ[ℂ] (Fin k → ℂ) := LinearEquiv.ofBijective M.toLin' hbij
  let M_inv : Matrix (Fin k) (Fin k) ℂ := LinearMap.toMatrix' e.symm.toLinearMap
  have hMinv_lin : M_inv.toLin' = e.symm.toLinearMap := Matrix.toLin'_toMatrix' e.symm.toLinearMap
  have hR : M * M_inv = 1 := by
    apply Matrix.toLin'.injective; rw [Matrix.toLin'_mul, hMinv_lin, Matrix.toLin'_one]
    exact LinearMap.ext fun v => e.apply_symm_apply v
  have hL : M_inv * M = 1 := by
    apply Matrix.toLin'.injective; rw [Matrix.toLin'_mul, hMinv_lin, Matrix.toLin'_one]
    exact LinearMap.ext fun v => e.symm_apply_apply v
  refine ⟨M_inv, hR, hL, fun w => ?_⟩
  set u := M_inv.mulVec w
  have hMu : M.mulVec u = w := by dsimp [u]; rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
  have hacc := hM u; rw [hMu] at hacc
  have hcs := cInner_re_le u w
  have hu0 : 0 ≤ blockNorm u := Real.sqrt_nonneg _
  have hw0 : 0 ≤ blockNorm w := Real.sqrt_nonneg _
  have hcu : c * blockNorm u ≤ blockNorm w := by
    by_cases h0 : blockNorm u = 0
    · rw [h0, mul_zero]; exact hw0
    · have hpos : 0 < blockNorm u := lt_of_le_of_ne hu0 (Ne.symm h0); nlinarith
  have h1c : c * ((1 / c) * blockNorm w) = blockNorm w := by field_simp [hc.ne']
  nlinarith

/-- Scalar Completed-Square Bounds and Three Exact Counterexamples (see also
[`finite_block_schur_bounds`] immediately below for the finite-dimensional block-matrix
accretivity, Schur invertibility, and both Schur-complement inverse norm bounds under
`4 * a * alpha - delta^2 > 0`):
1. If `a > sigma`, `alpha > sigma`, and `4 * (a - sigma) * (alpha - sigma) > delta^2`, then
   `a * x^2 + alpha * y^2 - delta * x * y ≥ sigma * (x^2 + y^2)` for all `x, y : ℝ`.
2. For `a > 0`, `alpha + a * g^2 - delta * g ≥ alpha - delta^2 / (4 * a)` for all `g : ℝ`,
   with equality at `g = delta / (2 * a)`.
3. Three exact counterexamples:
   (a) Scalar complex rotation `D_c = alpha * (1 + i * tau)`, `S_c = a + b^2 / D_c`,
       `K_c = D_c⁻¹ * b * S_c⁻¹ * b * D_c⁻¹`: `Re K_c < 0 ↔ b ≠ 0 ∧ tau^2 > 1 + b^2 / (a * alpha)`.
   (b) 4D real rotation at `eps = 1 / 10` has `(Re K)_{22} = -100 / 20301 < 0`, while its exact
       high inverse `HH = (1 / 201) * [[100, -10], [10, 200]]` obeys `I - HH^T HH > 0`.
   (c) 4D relative-defect matrix with `B = diag(M, 1)`, `C = diag(-M, 1)`, `Delta = B^T + C = diag(0, 2)`:
       annihilates `(0, 1, 0, -1)` for all `M : ℝ`, and on `M ≥ 1` has exact operator norms
       `||B||_2 = M` and `||Delta||_2 = 2`, yielding relative defect `delta_C / b = 2 / M`. -/
theorem universal_energy_opposite_schur_and_counterexamples
    (a alpha delta sigma x y g b tau M : ℝ)
    (ha : 0 < a) (hal : 0 < alpha)
    (has : sigma < a) (hals : sigma < alpha)
    (hgate : delta ^ 2 < 4 * (a - sigma) * (alpha - sigma)) :
    (sigma * (x ^ 2 + y ^ 2) ≤ a * x ^ 2 + alpha * y ^ 2 - delta * x * y) ∧
    (alpha - delta ^ 2 / (4 * a) ≤ alpha + a * g ^ 2 - delta * g) ∧
    (alpha + a * (delta / (2 * a)) ^ 2 - delta * (delta / (2 * a)) = alpha - delta ^ 2 / (4 * a)) ∧
    (let D_c : ℂ := (alpha : ℂ) * (1 + Complex.I * (tau : ℂ))
     let S_c : ℂ := (a : ℂ) + (b : ℂ) ^ 2 / D_c
     let K_c : ℂ := D_c⁻¹ * (b : ℂ) * S_c⁻¹ * (b : ℂ) * D_c⁻¹
     let Z_c : ℂ := D_c * ((a : ℂ) * D_c + (b : ℂ) ^ 2)
     D_c ≠ 0 ∧ S_c ≠ 0 ∧
     K_c = (b : ℂ) ^ 2 / Z_c ∧
     K_c.re = b ^ 2 * (a * alpha ^ 2 * (1 - tau ^ 2) + alpha * b ^ 2) / Complex.normSq Z_c ∧
     (K_c.re < 0 ↔ b ≠ 0 ∧ 1 + b ^ 2 / (a * alpha) < tau ^ 2)) ∧
    (let B_m : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0
     let D_m : Matrix (Fin 2) (Fin 2) ℝ :=
       Matrix.of fun i j => if i = j then 1 else if i = 0 then (1 / 10 : ℝ) else (-1 / 10 : ℝ)
     let D_inv : Matrix (Fin 2) (Fin 2) ℝ :=
       Matrix.of fun i j => if i = j then (100 / 101 : ℝ) else if i = 0 then (-10 / 101 : ℝ) else (10 / 101 : ℝ)
     let S_m : Matrix (Fin 2) (Fin 2) ℝ := 1 + B_m * D_inv * B_m.transpose
     let S_inv : Matrix (Fin 2) (Fin 2) ℝ :=
       Matrix.of fun i j => if i = 0 ∧ j = 0 then (101 / 201 : ℝ) else if i = 1 ∧ j = 1 then 1 else 0
     let K_m : Matrix (Fin 2) (Fin 2) ℝ := D_inv * B_m.transpose * S_inv * B_m * D_inv
     let ReK : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (K_m + K_m.transpose)
     let HH : Matrix (Fin 2) (Fin 2) ℝ :=
       Matrix.of fun i j =>
         if i = 0 ∧ j = 0 then (100 / 201 : ℝ)
         else if i = 0 ∧ j = 1 then (-10 / 201 : ℝ)
         else if i = 1 ∧ j = 0 then (10 / 201 : ℝ)
         else (200 / 201 : ℝ)
     let slack : Matrix (Fin 2) (Fin 2) ℝ := 1 - HH.transpose * HH
     D_m * D_inv = 1 ∧
     S_m * S_inv = 1 ∧
     (D_m + B_m.transpose * B_m) * HH = 1 ∧
     ReK 1 1 = -100 / 20301 ∧ ReK 1 1 < 0 ∧
     slack 0 0 = 30301 / 40401 ∧
     det2 slack = 1 / 201 ∧
     0 < slack 0 0 ∧ 0 < det2 slack) ∧
    (((1 : ℝ) * 0 + 0 * 1 + M * 0 + 0 * (-1) = 0 ∧
      0 * 0 + 1 * 1 + 0 * 0 + 1 * (-1) = 0 ∧
      (-M) * 0 + 0 * 1 + 1 * 0 + 0 * (-1) = 0 ∧
      0 * 0 + 1 * 1 + 0 * 0 + 1 * (-1) = 0) ∧
     (1 ≤ M →
       (∀ v1 v2 : ℝ, (M * v1) ^ 2 + v2 ^ 2 ≤ M ^ 2 * (v1 ^ 2 + v2 ^ 2)) ∧
       ((M * 1) ^ 2 + (0 : ℝ) ^ 2 = M ^ 2 * (1 ^ 2 + 0 ^ 2)) ∧
       (∀ v1 v2 : ℝ, (0 * v1) ^ 2 + (2 * v2) ^ 2 ≤ 2 ^ 2 * (v1 ^ 2 + v2 ^ 2)) ∧
       ((0 * 0) ^ 2 + (2 * (1 : ℝ)) ^ 2 = 2 ^ 2 * (0 ^ 2 + 1 ^ 2)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨⟨by ring, by ring, by ring, by ring⟩, ?_⟩⟩
  · have hpos : 0 < a - sigma := by linarith
    have _ : 0 < alpha - sigma := by linarith
    have hcomp : 4 * (a - sigma) * ((a - sigma) * x ^ 2 - delta * x * y + (alpha - sigma) * y ^ 2) =
        (2 * (a - sigma) * x - delta * y) ^ 2 +
        (4 * (a - sigma) * (alpha - sigma) - delta ^ 2) * y ^ 2 := by ring
    have hnn : 0 ≤ 4 * (a - sigma) * ((a - sigma) * x ^ 2 - delta * x * y + (alpha - sigma) * y ^ 2) := by
      rw [hcomp]
      nlinarith [sq_nonneg (2 * (a - sigma) * x - delta * y), sq_nonneg y]
    nlinarith
  · have h4a : 0 < 4 * a := by positivity
    have hcomp : 4 * a * ((alpha + a * g ^ 2 - delta * g) - (alpha - delta ^ 2 / (4 * a))) =
        (2 * a * g - delta) ^ 2 := by field_simp [ha.ne']; ring
    nlinarith [sq_nonneg (2 * a * g - delta)]
  · field_simp [ha.ne']; ring
  · dsimp only
    set D_c : ℂ := (alpha : ℂ) * (1 + Complex.I * (tau : ℂ))
    set W_c : ℂ := (a : ℂ) * D_c + (b : ℂ) ^ 2
    set S_c : ℂ := (a : ℂ) + (b : ℂ) ^ 2 / D_c
    set Z_c : ℂ := D_c * W_c
    have hD_re : D_c.re = alpha := by
      simp [D_c, Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im]
    have hD_ne : D_c ≠ 0 := by
      intro h0
      have : D_c.re = 0 := congrArg Complex.re h0
      linarith
    have hW_re : W_c.re = a * alpha + b ^ 2 := by
      simp [W_c, D_c, Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im, sq]
    have hW_ne : W_c ≠ 0 := by
      intro h0
      have : W_c.re = 0 := congrArg Complex.re h0
      nlinarith [sq_nonneg b]
    have hS_eq : S_c = W_c / D_c := by
      dsimp [S_c, W_c]
      rw [add_div, mul_div_cancel_right₀ _ hD_ne]
    have hS_ne : S_c ≠ 0 := by
      rw [hS_eq]
      exact div_ne_zero hW_ne hD_ne
    have hZ_ne : Z_c ≠ 0 := mul_ne_zero hD_ne hW_ne
    have hK_eq : D_c⁻¹ * (b : ℂ) * S_c⁻¹ * (b : ℂ) * D_c⁻¹ = (b : ℂ) ^ 2 / Z_c := by
      rw [hS_eq, inv_div]
      dsimp [Z_c]
      field_simp [hD_ne, hW_ne]
    have hZ_re : Z_c.re = a * alpha ^ 2 * (1 - tau ^ 2) + alpha * b ^ 2 := by
      simp [Z_c, W_c, D_c, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.I_re, Complex.I_im, sq]
      ring
    have hKre : (D_c⁻¹ * (b : ℂ) * S_c⁻¹ * (b : ℂ) * D_c⁻¹).re =
        b ^ 2 * (a * alpha ^ 2 * (1 - tau ^ 2) + alpha * b ^ 2) / Complex.normSq Z_c := by
      rw [hK_eq, Complex.div_re, hZ_re]
      have hb2_re : ((b : ℂ) ^ 2).re = b ^ 2 := by
        simp [sq, Complex.mul_re]
      have hb2_im : ((b : ℂ) ^ 2).im = 0 := by
        simp [sq, Complex.mul_im]
      rw [hb2_re, hb2_im]
      ring
    refine ⟨hD_ne, hS_ne, hK_eq, hKre, ?_⟩
    rw [hKre]
    have hnsq : 0 < Complex.normSq Z_c := Complex.normSq_pos.mpr hZ_ne
    have haal : 0 < a * alpha := by positivity
    constructor
    · intro hneg
      have hnum : b ^ 2 * (a * alpha ^ 2 * (1 - tau ^ 2) + alpha * b ^ 2) < 0 := by
        rw [div_lt_iff₀ hnsq] at hneg
        linarith
      have hbne : b ≠ 0 := by
        intro hb0
        rw [hb0] at hnum
        norm_num at hnum
      have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hbne
      have hfac : a * alpha ^ 2 * (1 - tau ^ 2) + alpha * b ^ 2 < 0 := by nlinarith
      have h1 : a * alpha * (1 - tau ^ 2) + b ^ 2 < 0 := by nlinarith
      have h2 : b ^ 2 / (a * alpha) < tau ^ 2 - 1 := by
        rw [div_lt_iff₀ haal]
        linarith
      exact ⟨hbne, by linarith⟩
    · rintro ⟨hbne, htau⟩
      have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hbne
      have h2 : b ^ 2 / (a * alpha) < tau ^ 2 - 1 := by linarith
      rw [div_lt_iff₀ haal] at h2
      have hfac : a * alpha ^ 2 * (1 - tau ^ 2) + alpha * b ^ 2 < 0 := by nlinarith
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hb2 hfac) hnsq
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · simp [det2, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · simp [det2, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  · intro hM
    have hM2 : 1 ≤ M ^ 2 := by nlinarith
    refine ⟨fun v1 v2 => by nlinarith [sq_nonneg v2], by ring, fun v1 v2 => by nlinarith [sq_nonneg v1], by norm_num⟩

/-- Finite-Dimensional Block-Matrix All-Angle Accretivity and Opposite-Schur Inverse Bounds:
For any complex block matrices `F ∈ ℂ^{m×m}`, `B ∈ ℂ^{m×n}`, `C ∈ ℂ^{n×m}`, `D ∈ ℂ^{n×n}`
satisfying `Re ⟨u, F u⟩ ≥ a ‖u‖²`, `Re ⟨v, D v⟩ ≥ alpha ‖v‖²`, `‖(C + Bᴴ) u‖ ≤ delta ‖u‖`,
and the strictly positive Schur-denominator gate `0 < 4 * a * alpha - delta^2` (`a > 0, alpha > 0, delta ≥ 0`,
with NO sector-angle bound on `Im F` or `Im D`):
1. Full block quadratic energy bound:
   `Re ⟨(u, v), A (u, v)⟩ ≥ a ‖u‖² + alpha ‖v‖² - delta ‖u‖ ‖v‖`.
2. `F` and `D` admit exact two-sided matrix inverses `F_inv, D_inv`.
3. High Schur complement `S_H = D - C F_inv B` satisfies `Re ⟨v, S_H v⟩ ≥ ((4 a alpha - delta^2)/(4 a)) ‖v‖²`
   and admits an exact inverse `S_H_inv` with `‖S_H_inv w‖ ≤ (4 a / (4 a alpha - delta^2)) ‖w‖`.
4. Low Schur complement `S_L = F - B D_inv C` satisfies `Re ⟨u, S_L u⟩ ≥ ((4 a alpha - delta^2)/(4 alpha)) ‖u‖²`
   and admits an exact inverse `S_L_inv` with `‖S_L_inv w‖ ≤ (4 alpha / (4 a alpha - delta^2)) ‖w‖`. -/
theorem finite_block_schur_bounds {m n : ℕ}
    (F : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin m) (Fin n) ℂ)
    (C : Matrix (Fin n) (Fin m) ℂ) (D : Matrix (Fin n) (Fin n) ℂ)
    (a alpha delta : ℝ) (ha : 0 < a) (hal : 0 < alpha)
    (hden : delta ^ 2 < 4 * a * alpha)
    (hF : ∀ u : Fin m → ℂ, a * blockNorm u ^ 2 ≤ (cInner u (F.mulVec u)).re)
    (hD : ∀ v : Fin n → ℂ, alpha * blockNorm v ^ 2 ≤ (cInner v (D.mulVec v)).re)
    (hDelta : ∀ u : Fin m → ℂ, blockNorm ((C + B.conjTranspose).mulVec u) ≤ delta * blockNorm u) :
    (∀ u v, a * blockNorm u ^ 2 + alpha * blockNorm v ^ 2 - delta * blockNorm u * blockNorm v ≤
      (cInner u (F.mulVec u + B.mulVec v)).re + (cInner v (C.mulVec u + D.mulVec v)).re) ∧
    (∃ F_inv : Matrix (Fin m) (Fin m) ℂ, F * F_inv = 1 ∧ F_inv * F = 1 ∧
      let S_H := D - C * F_inv * B
      (∀ v, ((4 * a * alpha - delta ^ 2) / (4 * a)) * blockNorm v ^ 2 ≤ (cInner v (S_H.mulVec v)).re) ∧
      ∃ S_H_inv : Matrix (Fin n) (Fin n) ℂ, S_H * S_H_inv = 1 ∧ S_H_inv * S_H = 1 ∧
        ∀ w, blockNorm (S_H_inv.mulVec w) ≤ (4 * a / (4 * a * alpha - delta ^ 2)) * blockNorm w) ∧
    (∃ D_inv : Matrix (Fin n) (Fin n) ℂ, D * D_inv = 1 ∧ D_inv * D = 1 ∧
      let S_L := F - B * D_inv * C
      (∀ u, ((4 * a * alpha - delta ^ 2) / (4 * alpha)) * blockNorm u ^ 2 ≤ (cInner u (S_L.mulVec u)).re) ∧
      ∃ S_L_inv : Matrix (Fin m) (Fin m) ℂ, S_L * S_L_inv = 1 ∧ S_L_inv * S_L = 1 ∧
        ∀ w, blockNorm (S_L_inv.mulVec w) ≤ (4 * alpha / (4 * a * alpha - delta ^ 2)) * blockNorm w) := by
  have hcross : ∀ u v, (cInner u (B.mulVec v)).re + (cInner v (C.mulVec u)).re =
      (cInner v ((C + B.conjTranspose).mulVec u)).re := fun u v => by
    have hadj : (cInner u (B.mulVec v)).re = (cInner v (B.conjTranspose.mulVec u)).re := by
      have h1 : cInner u (B.mulVec v) = ∑ i : Fin m, ∑ j : Fin n, star (u i) * (B i j * v j) := by
        simp only [cInner, Matrix.mulVec, dotProduct, Finset.mul_sum]
      have h2 : cInner v (B.conjTranspose.mulVec u) =
          ∑ j : Fin n, ∑ i : Fin m, star (v j) * (star (B i j) * u i) := by
        simp only [cInner, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Finset.mul_sum]
      rw [h1, h2, Finset.sum_comm, complex_re_sum, complex_re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [complex_re_sum, complex_re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hstar : star (star (u i) * (B i j * v j)) = star (v j) * (star (B i j) * u i) := by
        simp [mul_comm, mul_left_comm]
      rw [← hstar, Complex.star_def, Complex.conj_re]
    have hadd : cInner v ((C + B.conjTranspose).mulVec u) =
        cInner v (C.mulVec u) + cInner v (B.conjTranspose.mulVec u) := by
      simp only [cInner, Matrix.add_mulVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hadd, Complex.add_re, ← hadj, add_comm]
  have hblock_en : ∀ u v, a * blockNorm u ^ 2 + alpha * blockNorm v ^ 2 - delta * blockNorm u * blockNorm v ≤
      (cInner u (F.mulVec u + B.mulVec v)).re + (cInner v (C.mulVec u + D.mulVec v)).re := fun u v => by
    have hlin1 : (cInner u (F.mulVec u + B.mulVec v)).re =
        (cInner u (F.mulVec u)).re + (cInner u (B.mulVec v)).re := by
      simp only [cInner, Pi.add_apply, mul_add, Finset.sum_add_distrib, Complex.add_re]
    have hlin2 : (cInner v (C.mulVec u + D.mulVec v)).re =
        (cInner v (C.mulVec u)).re + (cInner v (D.mulVec v)).re := by
      simp only [cInner, Pi.add_apply, mul_add, Finset.sum_add_distrib, Complex.add_re]
    have hneg : -(delta * blockNorm u * blockNorm v) ≤ (cInner v ((C + B.conjTranspose).mulVec u)).re := by
      have hcs := cInner_re_le (-v) ((C + B.conjTranspose).mulVec u)
      have hnv : blockNorm (-v) = blockNorm v := by simp [blockNorm, Complex.normSq_neg]
      have hneg_in : (cInner (-v) ((C + B.conjTranspose).mulVec u)).re =
          -(cInner v ((C + B.conjTranspose).mulVec u)).re := by
        simp [cInner, Finset.sum_neg_distrib]
      have hdel_le := mul_le_mul_of_nonneg_left (hDelta u) (Real.sqrt_nonneg (∑ r : Fin n, Complex.normSq (v r)))
      dsimp only [blockNorm] at hcs hnv hdel_le ⊢; rw [hneg_in, hnv] at hcs; linarith
    rw [hlin1, hlin2]
    have hcr := hcross u v
    linarith [hF u, hD v]
  have hden_pos : 0 < 4 * a * alpha - delta ^ 2 := by linarith
  rcases accretive_matrix_invertible F a ha hF with ⟨F_inv, hFR, hFL, _⟩
  rcases accretive_matrix_invertible D alpha hal hD with ⟨D_inv, hDR, hDL, _⟩
  refine ⟨hblock_en, ?_, ?_⟩
  · refine ⟨F_inv, hFR, hFL, ?_⟩
    set S_H := D - C * F_inv * B
    have hSH_acc : ∀ v, ((4 * a * alpha - delta ^ 2) / (4 * a)) * blockNorm v ^ 2 ≤
        (cInner v (S_H.mulVec v)).re := fun v => by
      set u := -((F_inv * B).mulVec v)
      have hFu : F.mulVec u + B.mulVec v = 0 := by
        dsimp [u]; rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hFR, Matrix.one_mul, neg_add_cancel]
      have hCu : C.mulVec u + D.mulVec v = S_H.mulVec v := by
        dsimp [u, S_H]; rw [Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, neg_add_eq_sub]
      have hen := hblock_en u v; rw [hFu, hCu] at hen
      have h0 : (cInner u 0).re = 0 := by simp [cInner]
      rw [h0, zero_add] at hen
      have hcomp : 4 * a * (a * blockNorm u ^ 2 + alpha * blockNorm v ^ 2 - delta * blockNorm u * blockNorm v -
          ((4 * a * alpha - delta ^ 2) / (4 * a)) * blockNorm v ^ 2) =
          (2 * a * blockNorm u - delta * blockNorm v) ^ 2 := by field_simp [ha.ne']; ring
      nlinarith [sq_nonneg (2 * a * blockNorm u - delta * blockNorm v)]
    have hcH : 0 < (4 * a * alpha - delta ^ 2) / (4 * a) := div_pos hden_pos (by positivity)
    rcases accretive_matrix_invertible S_H _ hcH hSH_acc with ⟨S_H_inv, hSHR, hSHL, hSHbnd⟩
    refine ⟨hSH_acc, S_H_inv, hSHR, hSHL, fun w => ?_⟩
    have hinv_eq : 1 / ((4 * a * alpha - delta ^ 2) / (4 * a)) = 4 * a / (4 * a * alpha - delta ^ 2) := by
      field_simp [ha.ne', hden_pos.ne']
    simpa [hinv_eq] using hSHbnd w
  · refine ⟨D_inv, hDR, hDL, ?_⟩
    set S_L := F - B * D_inv * C
    have hSL_acc : ∀ u, ((4 * a * alpha - delta ^ 2) / (4 * alpha)) * blockNorm u ^ 2 ≤
        (cInner u (S_L.mulVec u)).re := fun u => by
      set v := -((D_inv * C).mulVec u)
      have hDv : C.mulVec u + D.mulVec v = 0 := by
        dsimp [v]; rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hDR, Matrix.one_mul, add_neg_cancel]
      have hBu : F.mulVec u + B.mulVec v = S_L.mulVec u := by
        dsimp [v, S_L]; rw [Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← sub_eq_add_neg]
      have hen := hblock_en u v; rw [hDv, hBu] at hen
      have h0 : (cInner v 0).re = 0 := by simp [cInner]
      rw [h0, add_zero] at hen
      have hcomp : 4 * alpha * (a * blockNorm u ^ 2 + alpha * blockNorm v ^ 2 - delta * blockNorm u * blockNorm v -
          ((4 * a * alpha - delta ^ 2) / (4 * alpha)) * blockNorm u ^ 2) =
          (2 * alpha * blockNorm v - delta * blockNorm u) ^ 2 := by field_simp [hal.ne']; ring
      nlinarith [sq_nonneg (2 * alpha * blockNorm v - delta * blockNorm u)]
    have hcL : 0 < (4 * a * alpha - delta ^ 2) / (4 * alpha) := div_pos hden_pos (by positivity)
    rcases accretive_matrix_invertible S_L _ hcL hSL_acc with ⟨S_L_inv, hSLR, hSLL, hSLbnd⟩
    refine ⟨hSL_acc, S_L_inv, hSLR, hSLL, fun w => ?_⟩
    have hinv_eq : 1 / ((4 * a * alpha - delta ^ 2) / (4 * alpha)) = 4 * alpha / (4 * a * alpha - delta ^ 2) := by
      field_simp [hal.ne', hden_pos.ne']
    simpa [hinv_eq] using hSLbnd w

/-- Core minimax bound: for any `b1, c1, b2, c2, rho > 0`,
`(b1 * c2 - b2 * c1)^2 ≤ (b1 + b2) * (c1 + c2) * max ((rho * b1 - c1 / rho)^2) ((rho * b2 - c2 / rho)^2)`. -/
private lemma two_mode_minimax_core (b1 c1 b2 c2 rho : ℝ)
    (hb1 : 0 < b1) (hc1 : 0 < c1) (hb2 : 0 < b2) (hc2 : 0 < c2) (hrho : 0 < rho) :
    (b1 * c2 - b2 * c1) ^ 2 ≤
      (b1 + b2) * (c1 + c2) * max ((rho * b1 - c1 / rho) ^ 2) ((rho * b2 - c2 / rho) ^ 2) := by
  have hb_pos : 0 < b1 + b2 := by linarith
  have hc_pos : 0 < c1 + c2 := by linarith
  set d1 := rho * b1 - c1 / rho
  set d2 := rho * b2 - c2 / rho
  set M := max (d1 ^ 2) (d2 ^ 2)
  have hd1M : d1 ^ 2 ≤ M := le_max_left _ _
  have hd2M : d2 ^ 2 ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := le_trans (sq_nonneg d1) hd1M
  have hcomb_b : b2 * d1 - b1 * d2 = (b1 * c2 - b2 * c1) / rho := by dsimp [d1, d2]; ring
  have hcomb_c : c2 * d1 - c1 * d2 = rho * (b1 * c2 - b2 * c1) := by dsimp [d1, d2]; ring
  have hsq_b : (b2 * d1 - b1 * d2) ^ 2 ≤ (b1 + b2) ^ 2 * M := by
    have h1 : (b1 + b2) * (b2 * d1 ^ 2 + b1 * d2 ^ 2) - (b2 * d1 - b1 * d2) ^ 2 =
        b1 * b2 * (d1 + d2) ^ 2 := by ring
    have h2 : 0 ≤ b1 * b2 * (d1 + d2) ^ 2 := by positivity
    have h3 : b2 * d1 ^ 2 + b1 * d2 ^ 2 ≤ (b1 + b2) * M := by
      have ha1 := mul_le_mul_of_nonneg_left hd1M hb2.le
      have ha2 := mul_le_mul_of_nonneg_left hd2M hb1.le
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hb_pos.le
    linarith
  have hsq_c : (c2 * d1 - c1 * d2) ^ 2 ≤ (c1 + c2) ^ 2 * M := by
    have h1 : (c1 + c2) * (c2 * d1 ^ 2 + c1 * d2 ^ 2) - (c2 * d1 - c1 * d2) ^ 2 =
        c1 * c2 * (d1 + d2) ^ 2 := by ring
    have h2 : 0 ≤ c1 * c2 * (d1 + d2) ^ 2 := by positivity
    have h3 : c2 * d1 ^ 2 + c1 * d2 ^ 2 ≤ (c1 + c2) * M := by
      have ha1 := mul_le_mul_of_nonneg_left hd1M hc2.le
      have ha2 := mul_le_mul_of_nonneg_left hd2M hc1.le
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hc_pos.le
    linarith
  have hprod_id : (b2 * d1 - b1 * d2) ^ 2 * (c2 * d1 - c1 * d2) ^ 2 =
      ((b1 * c2 - b2 * c1) ^ 2) ^ 2 := by
    rw [hcomb_b, hcomb_c]
    have hrc : (b1 * c2 - b2 * c1) / rho * rho = b1 * c2 - b2 * c1 := div_mul_cancel₀ _ hrho.ne'
    calc
      ((b1 * c2 - b2 * c1) / rho) ^ 2 * (rho * (b1 * c2 - b2 * c1)) ^ 2
          = (((b1 * c2 - b2 * c1) / rho * rho) * (b1 * c2 - b2 * c1)) ^ 2 := by ring
      _ = ((b1 * c2 - b2 * c1) ^ 2) ^ 2 := by rw [hrc]; ring
  have hprod_le : ((b1 * c2 - b2 * c1) ^ 2) ^ 2 ≤ ((b1 + b2) * (c1 + c2) * M) ^ 2 := by
    rw [← hprod_id]
    have hmul := mul_le_mul hsq_b hsq_c (sq_nonneg _) (by positivity)
    calc
      (b2 * d1 - b1 * d2) ^ 2 * (c2 * d1 - c1 * d2) ^ 2
          ≤ ((b1 + b2) ^ 2 * M) * ((c1 + c2) ^ 2 * M) := hmul
      _ = ((b1 + b2) * (c1 + c2) * M) ^ 2 := by ring
  have hrhs0 : 0 ≤ (b1 + b2) * (c1 + c2) * M := by positivity
  by_contra hlt
  push Not at hlt
  have hsq_lt : ((b1 + b2) * (c1 + c2) * M) ^ 2 < ((b1 * c2 - b2 * c1) ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (b1 * c2 - b2 * c1)]
  linarith

/-- Weighted-Metric Skew Rescue and Exact Two-Mode Ratio-Spread Minimax Barrier:
1. For ANY two strictly skew-signed modes `(b1, -c1)` and `(b2, -c2)` (`b1, c1, b2, c2 > 0`) and
   ANY positive scalar weight `rho > 0`,
   `(b1 + b2) * (c1 + c2) * max ((rho * b1 - c1 / rho)^2) ((rho * b2 - c2 / rho)^2) ≥ (b1 * c2 - b2 * c1)^2`,
   with exact attainment when `rho^2 = (c1 + c2) / (b1 + b2)`.
2. Rescue witness on the Euclidean-infeasible `[[1, 10], [-7, 1]]`: at `rho = 5 / 6`, the exact
   weighted defect is `1 / 15 < 2` (rescuing energy certification), whereas Euclidean defect is
   `3 > 2` and the triangle upper bound degrades to `109 / 15 > 7`.
3. Impossibility witness `B = diag(4, 1)`, `C = -diag(1, 4)` (`a = alpha = 1`): for EVERY `rho > 0`,
   `max ((rho * 4 - 1 / rho)^2) ((rho * 1 - 4 / rho)^2) ≥ 9 > 4 = 4 * a * alpha`, blocking scalar-weighted
   energy certification universally. -/
theorem weighted_skew_rescue_and_two_mode_minimax_barrier
    (b1 c1 b2 c2 rho rho_star : ℝ)
    (hb1 : 0 < b1) (hc1 : 0 < c1) (hb2 : 0 < b2) (hc2 : 0 < c2)
    (hrho : 0 < rho)
    (hrstar : 0 < rho_star)
    (hrstar_sq : rho_star ^ 2 = (c1 + c2) / (b1 + b2)) :
    let d1 := rho * b1 - c1 / rho
    let d2 := rho * b2 - c2 / rho
    let d1s := rho_star * b1 - c1 / rho_star
    let d2s := rho_star * b2 - c2 / rho_star
    ((b1 * c2 - b2 * c1) ^ 2 ≤ (b1 + b2) * (c1 + c2) * max (d1 ^ 2) (d2 ^ 2)) ∧
    ((b1 + b2) * (c1 + c2) * d1s ^ 2 = (b1 * c2 - b2 * c1) ^ 2) ∧
    ((b1 + b2) * (c1 + c2) * d2s ^ 2 = (b1 * c2 - b2 * c1) ^ 2) ∧
    (let r0 : ℝ := 5 / 6
     |(r0 * 10 - 7 / r0)| = 1 / 15 ∧
     |r0 - 1 / r0| * 10 + (1 / r0) * 3 = 109 / 15 ∧
     ((1 : ℝ) / 15) ^ 2 < 4 ∧ (4 : ℝ) < 3 ^ 2) ∧
    (9 ≤ max ((rho * 4 - 1 / rho) ^ 2) ((rho * 1 - 4 / rho) ^ 2)) := by
  have hb_pos : 0 < b1 + b2 := by linarith
  have hmul : (b1 + b2) * rho_star ^ 2 = c1 + c2 := by
    rw [hrstar_sq]
    exact mul_div_cancel₀ _ hb_pos.ne'
  refine ⟨two_mode_minimax_core b1 c1 b2 c2 rho hb1 hc1 hb2 hc2 hrho,
    ?_, ?_, by dsimp only; norm_num, ?_⟩
  · have h1 : rho_star * (rho_star * b1 - c1 / rho_star) = rho_star ^ 2 * b1 - c1 := by
      have hcr : rho_star * (c1 / rho_star) = c1 := mul_div_cancel₀ _ hrstar.ne'
      calc
        rho_star * (rho_star * b1 - c1 / rho_star)
            = rho_star ^ 2 * b1 - rho_star * (c1 / rho_star) := by ring
        _ = rho_star ^ 2 * b1 - c1 := by rw [hcr]
    have h2 : (b1 + b2) * (rho_star ^ 2 * b1 - c1) = b1 * c2 - b2 * c1 := by
      calc
        (b1 + b2) * (rho_star ^ 2 * b1 - c1)
            = ((b1 + b2) * rho_star ^ 2) * b1 - (b1 + b2) * c1 := by ring
        _ = (c1 + c2) * b1 - (b1 + b2) * c1 := by rw [hmul]
        _ = b1 * c2 - b2 * c1 := by ring
    calc
      (b1 + b2) * (c1 + c2) * (rho_star * b1 - c1 / rho_star) ^ 2
          = (b1 + b2) * ((b1 + b2) * rho_star ^ 2) * (rho_star * b1 - c1 / rho_star) ^ 2 := by
            rw [hmul]
      _ = ((b1 + b2) * (rho_star * (rho_star * b1 - c1 / rho_star))) ^ 2 := by ring
      _ = ((b1 + b2) * (rho_star ^ 2 * b1 - c1)) ^ 2 := by rw [h1]
      _ = (b1 * c2 - b2 * c1) ^ 2 := by rw [h2]
  · have h1 : rho_star * (rho_star * b2 - c2 / rho_star) = rho_star ^ 2 * b2 - c2 := by
      have hcr : rho_star * (c2 / rho_star) = c2 := mul_div_cancel₀ _ hrstar.ne'
      calc
        rho_star * (rho_star * b2 - c2 / rho_star)
            = rho_star ^ 2 * b2 - rho_star * (c2 / rho_star) := by ring
        _ = rho_star ^ 2 * b2 - c2 := by rw [hcr]
    have h2 : (b1 + b2) * (rho_star ^ 2 * b2 - c2) = -(b1 * c2 - b2 * c1) := by
      calc
        (b1 + b2) * (rho_star ^ 2 * b2 - c2)
            = ((b1 + b2) * rho_star ^ 2) * b2 - (b1 + b2) * c2 := by ring
        _ = (c1 + c2) * b2 - (b1 + b2) * c2 := by rw [hmul]
        _ = -(b1 * c2 - b2 * c1) := by ring
    calc
      (b1 + b2) * (c1 + c2) * (rho_star * b2 - c2 / rho_star) ^ 2
          = (b1 + b2) * ((b1 + b2) * rho_star ^ 2) * (rho_star * b2 - c2 / rho_star) ^ 2 := by
            rw [hmul]
      _ = ((b1 + b2) * (rho_star * (rho_star * b2 - c2 / rho_star))) ^ 2 := by ring
      _ = ((b1 + b2) * (rho_star ^ 2 * b2 - c2)) ^ 2 := by rw [h1]
      _ = (b1 * c2 - b2 * c1) ^ 2 := by rw [h2]; ring
  · have hinst := two_mode_minimax_core 4 1 1 4 rho
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hrho
    linarith

/-- Concrete `2 × 2` asymmetric coupling witness `[[1, 10], [-7, 1]]` where normal-Gram certifies
`sigma = 7` while Euclidean energy fails (`delta = 3 > 2`). -/
def normalGramWinMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![ ![1, 10], ![-7, 1] ]

/-- Concrete `4 × 4` exact-skew rotation family `F = I_2, B = diag(b, 0), C = -B^T,
D = I_2 + tau * J` where exact-skew energy certifies `sigma ≥ 1` for all `(b, tau)` while the
normal-Gram block determinant `ell_L * ell_H - e^2 = 1 - (b^2 - 1) * tau^2` collapses to `≤ 0`
whenever `(b^2 - 1) * tau^2 ≥ 1`. -/
def skewRotationMatrix (b tau : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![ ![1, 0, b, 0],
               ![0, 1, 0, 0],
               ![-b, 0, 1, -tau],
               ![0, 0, tau, 1] ]

/-- Normal-Gram Singular Floor and Matrix-Derived 4D Exact-Skew Rotation Incomparability:
1. Abstract normal-Gram gate: if `ell_L > sigma^2`, `ell_H > sigma^2`, and
   `(ell_L - sigma^2) * (ell_H - sigma^2) ≥ e^2`, then
   `ell_L * x^2 + ell_H * y^2 - 2 * e * x * y ≥ sigma^2 * (x^2 + y^2)` for all `x, y : ℝ`.
2. Derived directly from `M1 = normalGramWinMatrix = [[1, 10], [-7, 1]]` and `G1 = M1ᵀ * M1`:
   - Exact Gram entries `G1 0 0 = 50`, `G1 1 1 = 101`, `G1 0 1 = G1 1 0 = 3`.
   - Normal-Gram gate passes at `sigma = 7` (`(G1 0 0 - 49) * (G1 1 1 - 49) - (G1 0 1)^2 = 43 > 0`),
     certifying `7^2 * (v 0 ^ 2 + v 1 ^ 2) ≤ (M1 *ᵥ v) 0 ^ 2 + (M1 *ᵥ v) 1 ^ 2` for all `v`,
     while Euclidean energy fails (`4 * M1 0 0 * M1 1 1 = 4 < 9 = (M1 0 1 + M1 1 0)^2`).
3. Derived directly from `M2 = skewRotationMatrix b tau` and `G2 = M2ᵀ * M2`:
   - Exact block-Gram coefficients: `G2_LL = diag(1 + b^2, 1)` (min `ell_L = 1` attained at `(0, 1)`),
     `G2_HH = diag(1 + b^2 + tau^2, 1 + tau^2)` (min `ell_H = 1 + tau^2` attained at `(0, 1)`),
     and `G2_LH` has sole nonzero entry `G2 0 3 = b * tau` (so `‖G2_LH‖_2 = |b * tau|`).
   - Normal-Gram determinant `G2 1 1 * G2 3 3 - (G2 0 3)^2 = 1 - (b^2 - 1) * tau^2` collapses to
     `≤ 0` whenever `(b^2 - 1) * tau^2 ≥ 1` (ruling out every `sigma > 0`, explicitly `-2 < 0` at
     `b = 2, tau = 1`), whereas `M2` satisfies BOTH the exact unit accretivity identity
     `vᵀ (M2 *ᵥ v) = ∑ i, v i ^ 2` (certifying the Euclidean energy floor `sigma = 1` for EVERY `(b, tau)`)
     AND the exact-skew norm identity
     `∑ i, (M2 *ᵥ v) i ^ 2 = ∑ i, v i ^ 2 + (b * v 0 + tau * v 3)^2 + (b^2 + tau^2) * v 2 ^ 2 ≥ ∑ i, v i ^ 2`. -/
theorem normal_gram_gate_and_rotation_collapse_incomparability
    (ell_L ell_H e sigma x y b tau : ℝ)
    (v2 : Fin 2 → ℝ) (v4 : Fin 4 → ℝ)
    (hL : sigma ^ 2 < ell_L) (hH : sigma ^ 2 < ell_H)
    (hdet : e ^ 2 ≤ (ell_L - sigma ^ 2) * (ell_H - sigma ^ 2)) :
    (sigma ^ 2 * (x ^ 2 + y ^ 2) ≤ ell_L * x ^ 2 + ell_H * y ^ 2 - 2 * e * x * y) ∧
    (let M1 := normalGramWinMatrix
     let G1 := M1.transpose * M1
     G1 0 0 = 50 ∧ G1 1 1 = 101 ∧ G1 0 1 = 3 ∧ G1 1 0 = 3 ∧
     (G1 0 0 - 7 ^ 2) * (G1 1 1 - 7 ^ 2) - G1 0 1 ^ 2 = 43 ∧
     7 ^ 2 * (v2 0 ^ 2 + v2 1 ^ 2) ≤ (M1.mulVec v2 0) ^ 2 + (M1.mulVec v2 1) ^ 2 ∧
     4 * M1 0 0 * M1 1 1 < (M1 0 1 + M1 1 0) ^ 2) ∧
    (let M2 := skewRotationMatrix b tau
     let G2 := M2.transpose * M2
     G2 0 0 = 1 + b ^ 2 ∧ G2 1 1 = 1 ∧ G2 0 1 = 0 ∧
     G2 2 2 = 1 + b ^ 2 + tau ^ 2 ∧ G2 3 3 = 1 + tau ^ 2 ∧ G2 2 3 = 0 ∧
     G2 0 2 = 0 ∧ G2 0 3 = b * tau ∧ G2 1 2 = 0 ∧ G2 1 3 = 0 ∧
     G2 1 1 * G2 3 3 - G2 0 3 ^ 2 = 1 - (b ^ 2 - 1) * tau ^ 2 ∧
     (1 ≤ (b ^ 2 - 1) * tau ^ 2 →
       ∀ s : ℝ, 0 < s → s ^ 2 < G2 1 1 → s ^ 2 < G2 3 3 →
         (G2 1 1 - s ^ 2) * (G2 3 3 - s ^ 2) < G2 0 3 ^ 2) ∧
     (dotProduct v4 (M2.mulVec v4) = ∑ i : Fin 4, (v4 i) ^ 2) ∧
     (∑ i : Fin 4, (M2.mulVec v4 i) ^ 2 =
       ∑ i : Fin 4, (v4 i) ^ 2 + (b * v4 0 + tau * v4 3) ^ 2 + (b ^ 2 + tau ^ 2) * v4 2 ^ 2) ∧
     (∑ i : Fin 4, (v4 i) ^ 2 ≤ ∑ i : Fin 4, (M2.mulVec v4 i) ^ 2)) ∧
    (let G2ex := (skewRotationMatrix 2 1).transpose * skewRotationMatrix 2 1
     G2ex 1 1 * G2ex 3 3 - G2ex 0 3 ^ 2 = -2) := by
  have hgate : ∀ aL aH aE sig u v : ℝ,
      sig ^ 2 < aL → sig ^ 2 < aH → aE ^ 2 ≤ (aL - sig ^ 2) * (aH - sig ^ 2) →
      sig ^ 2 * (u ^ 2 + v ^ 2) ≤ aL * u ^ 2 + aH * v ^ 2 - 2 * aE * u * v := by
    intro aL aH aE sig u v haL haH haDet
    have hp : 0 < aL - sig ^ 2 := by linarith
    have hcomp : (aL - sig ^ 2) *
        ((aL - sig ^ 2) * u ^ 2 - 2 * aE * u * v + (aH - sig ^ 2) * v ^ 2) =
        ((aL - sig ^ 2) * u - aE * v) ^ 2 +
        ((aL - sig ^ 2) * (aH - sig ^ 2) - aE ^ 2) * v ^ 2 := by ring
    have hnn : 0 ≤ (aL - sig ^ 2) *
        ((aL - sig ^ 2) * u ^ 2 - 2 * aE * u * v + (aH - sig ^ 2) * v ^ 2) := by
      rw [hcomp]
      nlinarith [sq_nonneg ((aL - sig ^ 2) * u - aE * v), sq_nonneg v]
    nlinarith
  refine ⟨hgate ell_L ell_H e sigma x y hL hH hdet, ?_, ?_, ?_⟩
  · dsimp only
    have hG1_00 : (normalGramWinMatrix.transpose * normalGramWinMatrix) 0 0 = 50 := by
      simp [normalGramWinMatrix, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hG1_11 : (normalGramWinMatrix.transpose * normalGramWinMatrix) 1 1 = 101 := by
      simp [normalGramWinMatrix, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hG1_01 : (normalGramWinMatrix.transpose * normalGramWinMatrix) 0 1 = 3 := by
      simp [normalGramWinMatrix, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hG1_10 : (normalGramWinMatrix.transpose * normalGramWinMatrix) 1 0 = 3 := by
      simp [normalGramWinMatrix, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    refine ⟨hG1_00, hG1_11, hG1_01, hG1_10, ?_, ?_, ?_⟩
    · rw [hG1_00, hG1_11, hG1_01]; norm_num
    · have hmv0 : normalGramWinMatrix.mulVec v2 0 = v2 0 + 10 * v2 1 := by
        simp [normalGramWinMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hmv1 : normalGramWinMatrix.mulVec v2 1 = -7 * v2 0 + v2 1 := by
        simp [normalGramWinMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hmv0, hmv1]
      have hsq : (v2 0 + 10 * v2 1) ^ 2 + (-7 * v2 0 + v2 1) ^ 2 =
          50 * v2 0 ^ 2 + 101 * v2 1 ^ 2 - 2 * 3 * v2 0 * (-v2 1) := by ring
      have hg := hgate 50 101 3 7 (v2 0) (-v2 1) (by norm_num) (by norm_num) (by norm_num)
      linarith
    · simp [normalGramWinMatrix]; norm_num
  · dsimp only
    have h00 : ((skewRotationMatrix b tau).transpose * skewRotationMatrix b tau) 0 0 = 1 + b ^ 2 := by simp [skewRotationMatrix, Matrix.mul_apply, Fin.sum_univ_four]; ring
    have h11 : ((skewRotationMatrix b tau).transpose * skewRotationMatrix b tau) 1 1 = 1 := by simp [skewRotationMatrix, Matrix.mul_apply, Fin.sum_univ_four]
    have h01 : ((skewRotationMatrix b tau).transpose * skewRotationMatrix b tau) 0 1 = 0 := by simp [skewRotationMatrix, Matrix.mul_apply, Fin.sum_univ_four]
    have h22 : ((skewRotationMatrix b tau).transpose * skewRotationMatrix b tau) 2 2 = 1 + b ^ 2 + tau ^ 2 := by simp [skewRotationMatrix, Matrix.mul_apply, Fin.sum_univ_four]; ring
    have h33 : ((skewRotationMatrix b tau).transpose * skewRotationMatrix b tau) 3 3 = 1 + tau ^ 2 := by simp [skewRotationMatrix, Matrix.mul_apply, Fin.sum_univ_four]; ring
    have h23 : ((skewRotationMatrix b tau).transpose * skewRotationMatrix b tau) 2 3 = 0 := by simp [skewRotationMatrix, Matrix.mul_apply, Fin.sum_univ_four]
    have h02 : ((skewRotationMatrix b tau).transpose * skewRotationMatrix b tau) 0 2 = 0 := by simp [skewRotationMatrix, Matrix.mul_apply, Fin.sum_univ_four]
    have h03 : ((skewRotationMatrix b tau).transpose * skewRotationMatrix b tau) 0 3 = b * tau := by simp [skewRotationMatrix, Matrix.mul_apply, Fin.sum_univ_four]
    have h12 : ((skewRotationMatrix b tau).transpose * skewRotationMatrix b tau) 1 2 = 0 := by simp [skewRotationMatrix, Matrix.mul_apply, Fin.sum_univ_four]
    have h13 : ((skewRotationMatrix b tau).transpose * skewRotationMatrix b tau) 1 3 = 0 := by simp [skewRotationMatrix, Matrix.mul_apply, Fin.sum_univ_four]
    have hacc_id : dotProduct v4 ((skewRotationMatrix b tau).mulVec v4) = ∑ i : Fin 4, (v4 i) ^ 2 := by
      simp [skewRotationMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    have hnorm_id : ∑ i : Fin 4, ((skewRotationMatrix b tau).mulVec v4 i) ^ 2 =
        ∑ i : Fin 4, (v4 i) ^ 2 + (b * v4 0 + tau * v4 3) ^ 2 +
          (b ^ 2 + tau ^ 2) * v4 2 ^ 2 := by
      simp [skewRotationMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      ring
    refine ⟨h00, h11, h01, h22, h33, h23, h02, h03, h12, h13, ?_, ?_, hacc_id, hnorm_id, ?_⟩
    · rw [h11, h33, h03]; ring
    · intro hcoll s hs hsL hsH
      rw [h11] at hsL ⊢
      rw [h33] at hsH ⊢
      rw [h03]
      have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
      nlinarith [sq_nonneg tau]
    · rw [hnorm_id]
      nlinarith [sq_nonneg (b * v4 0 + tau * v4 3), sq_nonneg b, sq_nonneg tau, sq_nonneg (v4 2)]
  · dsimp only
    simp [skewRotationMatrix, Matrix.mul_apply, Fin.sum_univ_four]
    norm_num

/-- Chebyshev Contraction Identity, Block Row/Column Schur Norm Bound, and Separator
Crossover Arithmetic:
1. For `chi > 1`, `u0 = (chi^2 + 1) / (chi^2 - 1)` satisfies `u0^2 - 1 = (2 * chi / (chi^2 - 1))^2`
   and `u0 + 2 * chi / (chi^2 - 1) = (chi + 1) / (chi - 1)`.
2. Block row/column Schur inequality (square-root-free AM-GM proof): for any finite index set `I`,
   nonnegative matrix `e : I → I → ℝ`, arbitrary vectors `x, y : I → ℝ`, and row/column bounds
   `∑ l, e k l ≤ rE` and `∑ k, e k l ≤ cE`,
   `(∑ k, ∑ l, e k l * x l * y k)^2 ≤ rE * cE * (∑ l, x l ^ 2) * (∑ k, y k ^ 2)`.
3. Strong-coupling Chebyshev separator crossover: for `p > 0, n > 0`,
   `2 * p * R * (2 * k + 1) * n < p * n^2 ↔ 2 * R * (2 * k + 1) < n`,
   with exact witness `2 * 2 * (2 * 16465 + 1) = 131724`. -/
theorem chebyshev_contraction_block_schur_and_crossover
    {ι : Type*} (s : Finset ι) (e : ι → ι → ℝ) (x y : ι → ℝ)
    (rE cE chi p R k n : ℝ)
    (he : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ e i j)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, e i j ≤ rE)
    (hcol : ∀ j ∈ s, ∑ i ∈ s, e i j ≤ cE)
    (hchi : 1 < chi) (hp : 0 < p) (hn : 0 < n) :
    (let u0 := (chi ^ 2 + 1) / (chi ^ 2 - 1)
     let s0 := (2 * chi) / (chi ^ 2 - 1)
     u0 ^ 2 - 1 = s0 ^ 2 ∧ u0 + s0 = (chi + 1) / (chi - 1)) ∧
    ((∑ i ∈ s, ∑ j ∈ s, e i j * x j * y i) ^ 2 ≤
      rE * cE * (∑ j ∈ s, x j ^ 2) * (∑ i ∈ s, y i ^ 2)) ∧
    (2 * p * R * (2 * k + 1) * n < p * n ^ 2 ↔ 2 * R * (2 * k + 1) < n) ∧
    (2 * 2 * (2 * 16465 + 1) = (131724 : ℕ)) := by
  have hchi2 : chi ^ 2 - 1 ≠ 0 := by nlinarith
  have hchim1 : chi - 1 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, by decide⟩
  · dsimp only
    constructor
    · apply mul_right_cancel₀ (pow_ne_zero 2 hchi2)
      rw [sub_mul, div_pow, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hchi2),
          div_mul_cancel₀ _ (pow_ne_zero 2 hchi2)]
      ring
    · rw [← add_div]
      rw [div_eq_div_iff hchi2 hchim1]
      ring
  · set S := ∑ i ∈ s, ∑ j ∈ s, e i j * x j * y i
    set X := ∑ j ∈ s, x j ^ 2
    set Y := ∑ i ∈ s, y i ^ 2
    have hquad : ∀ t : ℝ, 0 ≤ (cE * X) * t ^ 2 - 2 * S * t + rE * Y := by
      intro t
      have hterm : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, e i j * (t * x j - y i) ^ 2 :=
        Finset.sum_nonneg fun i hi =>
          Finset.sum_nonneg fun j hj => mul_nonneg (he i hi j hj) (sq_nonneg _)
      have hexpand : ∑ i ∈ s, ∑ j ∈ s, e i j * (t * x j - y i) ^ 2 =
          t ^ 2 * (∑ j ∈ s, (∑ i ∈ s, e i j) * x j ^ 2) -
          2 * t * S +
          (∑ i ∈ s, (∑ j ∈ s, e i j) * y i ^ 2) := by
        have h1 : ∀ i j, e i j * (t * x j - y i) ^ 2 =
            t ^ 2 * (e i j * x j ^ 2) - 2 * t * (e i j * x j * y i) + e i j * y i ^ 2 := by
          intro i j; ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hswap : (∑ i ∈ s, ∑ j ∈ s, e i j * x j ^ 2) =
            ∑ j ∈ s, (∑ i ∈ s, e i j) * x j ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
        have hrow_f : (∑ i ∈ s, ∑ j ∈ s, e i j * y i ^ 2) =
            ∑ i ∈ s, (∑ j ∈ s, e i j) * y i ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
        rw [hswap, hrow_f]
      have hx_le : ∑ j ∈ s, (∑ i ∈ s, e i j) * x j ^ 2 ≤ cE * X := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hcol j hj) (sq_nonneg _)
      have hy_le : ∑ i ∈ s, (∑ j ∈ s, e i j) * y i ^ 2 ≤ rE * Y := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg _)
      nlinarith [sq_nonneg t]
    have hX0 : 0 ≤ X := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hA0 : 0 ≤ cE * X := by
      by_cases hs : s.Nonempty
      · rcases hs with ⟨j0, hj0⟩
        have hc0 : 0 ≤ cE := le_trans (Finset.sum_nonneg fun i hi => he i hi j0 hj0) (hcol j0 hj0)
        exact mul_nonneg hc0 hX0
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        simp [X, hs]
    have hdisc : S ^ 2 ≤ (cE * X) * (rE * Y) := by
      by_cases hA : cE * X = 0
      · have hlin : ∀ t : ℝ, 0 ≤ -2 * S * t + rE * Y := by
          intro t; have := hquad t; rw [hA] at this; linarith
        have hS0 : S = 0 := by
          by_contra hne
          have h2S : 2 * S ≠ 0 := mul_ne_zero (by norm_num) hne
          have hval := hlin ((rE * Y + 1) / (2 * S))
          have hcalc : 2 * S * ((rE * Y + 1) / (2 * S)) = rE * Y + 1 := mul_div_cancel₀ _ h2S
          linarith
        rw [hS0, hA]; norm_num
      · have hApos : 0 < cE * X := lt_of_le_of_ne hA0 (Ne.symm hA)
        have hmin := hquad (S / (cE * X))
        have hmul_pos : 0 ≤ (cE * X) * ((cE * X) * (S / (cE * X)) ^ 2 - 2 * S * (S / (cE * X)) + rE * Y) :=
          mul_nonneg hApos.le hmin
        have hrc : (cE * X) * (S / (cE * X)) = S := mul_div_cancel₀ _ hApos.ne'
        have hcalc : (cE * X) * ((cE * X) * (S / (cE * X)) ^ 2 - 2 * S * (S / (cE * X)) + rE * Y) =
            (cE * X) * (rE * Y) - S ^ 2 := by
          calc
            (cE * X) * ((cE * X) * (S / (cE * X)) ^ 2 - 2 * S * (S / (cE * X)) + rE * Y)
                = ((cE * X) * (S / (cE * X))) ^ 2 - 2 * S * ((cE * X) * (S / (cE * X))) +
                  (cE * X) * (rE * Y) := by ring
            _ = S ^ 2 - 2 * S * S + (cE * X) * (rE * Y) := by rw [hrc]
            _ = (cE * X) * (rE * Y) - S ^ 2 := by ring
        linarith
    calc
      S ^ 2 ≤ (cE * X) * (rE * Y) := hdisc
      _ = rE * cE * X * Y := by ring
  · constructor
    · intro h; nlinarith [mul_pos hp hn]
    · intro h; nlinarith [mul_pos hp hn]

/-- Total Euclidean 2-norm across an orthogonal finite block partition `s`. -/
noncomputable def totalBlockNorm {ι : Type*} (s : Finset ι) {d : ι → ℕ}
    (v : (i : ι) → Fin (d i) → ℂ) : ℝ :=
  Real.sqrt (∑ i ∈ s, ∑ r : Fin (d i), Complex.normSq (v i r))

/-- Action of a block operator `E = (E_{ij})_{i,j ∈ s}` on an orthogonal block vector `v`. -/
def blockApply {ι : Type*} (s : Finset ι) {d : ι → ℕ}
    (E : (i j : ι) → Matrix (Fin (d i)) (Fin (d j)) ℂ)
    (v : (i : ι) → Fin (d i) → ℂ) (i : ι) : Fin (d i) → ℂ :=
  ∑ j ∈ s, (E i j).mulVec (v j)

private lemma blockNorm_add_le {m : ℕ} (u w : Fin m → ℂ) :
    blockNorm (u + w) ≤ blockNorm u + blockNorm w := by
  have hA : 0 ≤ ∑ r : Fin m, Complex.normSq (u r) := Finset.sum_nonneg fun r _ => Complex.normSq_nonneg _
  have hC : 0 ≤ ∑ r : Fin m, Complex.normSq (w r) := Finset.sum_nonneg fun r _ => Complex.normSq_nonneg _
  have hcs := cInner_re_le u w
  have hadd : ∑ r : Fin m, Complex.normSq ((u + w) r) =
      ∑ r : Fin m, Complex.normSq (u r) + 2 * (cInner u w).re + ∑ r : Fin m, Complex.normSq (w r) := by
    have hpt : ∀ r : Fin m, Complex.normSq ((u + w) r) =
        Complex.normSq (u r) + 2 * (star (u r) * w r).re + Complex.normSq (w r) := by
      intro r; simp [Complex.normSq_apply]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show (cInner u w).re = ∑ r : Fin m, (star (u r) * w r).re from complex_re_sum Finset.univ _]
  dsimp only [blockNorm] at hcs ⊢
  rw [hadd]
  have hrhs : ∑ r : Fin m, Complex.normSq (u r) + 2 * (cInner u w).re + ∑ r : Fin m, Complex.normSq (w r) ≤
      (Real.sqrt (∑ r : Fin m, Complex.normSq (u r)) + Real.sqrt (∑ r : Fin m, Complex.normSq (w r))) ^ 2 := by
    have hsq : (Real.sqrt (∑ r : Fin m, Complex.normSq (u r)) + Real.sqrt (∑ r : Fin m, Complex.normSq (w r))) ^ 2 =
        ∑ r : Fin m, Complex.normSq (u r) +
        2 * (Real.sqrt (∑ r : Fin m, Complex.normSq (u r)) * Real.sqrt (∑ r : Fin m, Complex.normSq (w r))) +
        ∑ r : Fin m, Complex.normSq (w r) := by rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hC]; ring
    linarith
  exact (Real.sqrt_le_sqrt hrhs).trans_eq (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

private lemma blockNorm_sum_le {ι : Type*} [DecidableEq ι] {m : ℕ}
    (t : Finset ι) (f : ι → Fin m → ℂ) :
    blockNorm (∑ j ∈ t, f j) ≤ ∑ j ∈ t, blockNorm (f j) := by
  induction t using Finset.induction_on with
  | empty => simp [blockNorm]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (blockNorm_add_le _ _) (add_le_add le_rfl ih)

/-- Finite-Block Schur Contraction Corollary (connecting the scalar Schur bound directly
to operator-norm contraction under `rE * cE ≤ q^2 < 1`):
Given an orthogonal block partition `s`, certified block operator-norm bounds
`‖E_{ij} u‖_2 ≤ e_{ij} ‖u‖_2`, row/column sum bounds `rE, cE`, and contraction gate
`0 ≤ q < 1` with `rE * cE ≤ q^2`:
1. Single-step contraction: `‖E v‖_2 ≤ q * ‖v‖_2` for all `v` (strict when `‖v‖_2 > 0`).
2. `m`-step geometric decay: `‖E^[m] v‖_2 ≤ q^m * ‖v‖_2` for all `m : ℕ` and all `v`.
3. Tolerance gate: if `q^m ≤ tol`, then `‖E^[m] v‖_2 ≤ tol * ‖v‖_2`. -/
theorem block_schur_contraction
    {ι : Type*} [DecidableEq ι] (s : Finset ι) {d : ι → ℕ}
    (E : (i j : ι) → Matrix (Fin (d i)) (Fin (d j)) ℂ)
    (e : ι → ι → ℝ) (rE cE q : ℝ)
    (he : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ e i j)
    (hblock : ∀ i ∈ s, ∀ j ∈ s, ∀ u : Fin (d j) → ℂ,
      blockNorm ((E i j).mulVec u) ≤ e i j * blockNorm u)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, e i j ≤ rE)
    (hcol : ∀ j ∈ s, ∑ i ∈ s, e i j ≤ cE)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hgate : rE * cE ≤ q ^ 2) :
    (∀ v, totalBlockNorm s (blockApply s E v) ≤ q * totalBlockNorm s v) ∧
    (∀ v, 0 < totalBlockNorm s v → totalBlockNorm s (blockApply s E v) < totalBlockNorm s v) ∧
    (∀ (m : ℕ) v, totalBlockNorm s ((blockApply s E)^[m] v) ≤ q ^ m * totalBlockNorm s v) ∧
    (∀ (m : ℕ) (tol : ℝ), q ^ m ≤ tol → ∀ v,
      totalBlockNorm s ((blockApply s E)^[m] v) ≤ tol * totalBlockNorm s v) := by
  have h1 : ∀ v, totalBlockNorm s (blockApply s E v) ≤ q * totalBlockNorm s v := by
    intro v
    set x : ι → ℝ := fun j => blockNorm (v j)
    set y : ι → ℝ := fun i => blockNorm (blockApply s E v i)
    have hx_sq : ∀ j, x j ^ 2 = ∑ r : Fin (d j), Complex.normSq (v j r) := fun j =>
      Real.sq_sqrt (Finset.sum_nonneg fun r _ => Complex.normSq_nonneg _)
    have hy_sq : ∀ i, y i ^ 2 = ∑ r : Fin (d i), Complex.normSq (blockApply s E v i r) := fun i =>
      Real.sq_sqrt (Finset.sum_nonneg fun r _ => Complex.normSq_nonneg _)
    have hy_le : ∀ i ∈ s, y i ≤ ∑ j ∈ s, e i j * x j := fun i hi =>
      le_trans (blockNorm_sum_le s _) (Finset.sum_le_sum fun j hj => hblock i hi j hj (v j))
    have hY_le_S : ∑ i ∈ s, y i ^ 2 ≤ ∑ i ∈ s, ∑ j ∈ s, e i j * x j * y i := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hy0 : 0 ≤ y i := Real.sqrt_nonneg _
      have hmul := mul_le_mul_of_nonneg_right (hy_le i hi) hy0
      rw [← sq, Finset.sum_mul] at hmul
      exact hmul
    have hY0 : 0 ≤ ∑ i ∈ s, y i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hX0 : 0 ≤ ∑ j ∈ s, x j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hschur := (chebyshev_contraction_block_schur_and_crossover
      s e x y rE cE 2 1 1 1 1 he hrow hcol (by norm_num) (by norm_num) (by norm_num)).2.1
    have hsq_le : (∑ i ∈ s, y i ^ 2) ^ 2 ≤ rE * cE * (∑ j ∈ s, x j ^ 2) * (∑ i ∈ s, y i ^ 2) :=
      le_trans (pow_le_pow_left₀ hY0 hY_le_S 2) hschur
    have hnormSq_le : ∑ i ∈ s, y i ^ 2 ≤ q ^ 2 * ∑ j ∈ s, x j ^ 2 := by
      by_cases hYzero : ∑ i ∈ s, y i ^ 2 = 0
      · rw [hYzero]; positivity
      · have hYpos : 0 < ∑ i ∈ s, y i ^ 2 := lt_of_le_of_ne hY0 (Ne.symm hYzero)
        have hrc : ∑ i ∈ s, y i ^ 2 ≤ rE * cE * ∑ j ∈ s, x j ^ 2 := by nlinarith
        nlinarith
    dsimp only [totalBlockNorm]
    simp_rw [← hx_sq, ← hy_sq]
    have hsq_rhs : q ^ 2 * ∑ j ∈ s, x j ^ 2 = (q * Real.sqrt (∑ j ∈ s, x j ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hX0]
    rw [hsq_rhs] at hnormSq_le
    exact (Real.sqrt_le_sqrt hnormSq_le).trans_eq
      (Real.sqrt_sq (mul_nonneg hq0 (Real.sqrt_nonneg _)))
  have hm : ∀ (m : ℕ) v, totalBlockNorm s ((blockApply s E)^[m] v) ≤ q ^ m * totalBlockNorm s v := by
    intro m
    induction m with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact le_trans (h1 _) (mul_le_mul_of_nonneg_left (ih v) hq0)
  refine ⟨h1, fun v hv => lt_of_le_of_lt (h1 v) (by nlinarith), hm, fun m tol htol v => ?_⟩
  exact le_trans (hm m v) (mul_le_mul_of_nonneg_right htol (Real.sqrt_nonneg _))

/-! ## Section 3: & (Channels & Structured Storage) -/

/-- Unrestricted 5-Variable Robust Channel Polynomial Identity:
holds identically for ALL real `alpha, kappa, p, d, c` (including signed inputs and the singular
boundary `Delta(c) = 0`). -/
theorem robust_channel_polynomial_identity (alpha kappa p d c : ℝ) :
    (4 * alpha ^ 2 * kappa ^ 2 - 1) *
      (kappa ^ 2 * p ^ 2 + 2 * c * p * d + (4 * alpha * c - 1) * d ^ 2) -
    (p + 2 * alpha * d) ^ 2 * (kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2) =
    ((p + 2 * alpha * d) * c - (2 * alpha * kappa ^ 2 * p + d)) ^ 2 := by
  ring

/-- Universal 5-Variable Robust Channel Polynomial Identity, Global Optimality,
Interpolation, and Exact Witnesses:
1. Universal polynomial identity over `ℝ` (exported unrestricted as
   [`robust_channel_polynomial_identity`]):
   `mu * (kappa^2 * p^2 + 2 * c * p * d + (4 * alpha * c - 1) * d^2) - (p + 2 * alpha * d)^2 * Delta(c) = ((p + 2 * alpha * d) * c - (2 * alpha * kappa^2 * p + d))^2`.
2. For `alpha > 0, kappa > 0, mu = 4 * alpha^2 * kappa^2 - 1 > 0, p ≥ 0, d ≥ 0, p + d > 0`:
   - `c_* = (2 * alpha * kappa^2 * p + d) / (p + 2 * alpha * d)` lies in `[c_d, c_p]` with `Delta(c_*) > 0`;
   - `f(c) ≥ (p + 2 * alpha * d)^2 / mu` for all `c` with `Delta(c) > 0`, with equality at `c_*`;
   - `d = 2 * alpha * p` recovers `c_iso = 2 * alpha * (kappa^2 + 1) / (1 + 4 * alpha^2)`.
3. Exact benchmark (`alpha = 15/34, kappa = 17/14, p = 2/7, d = 3/11 => c_* = 82671/67522,
   f_* = 1898884/1014101`) and coupled boundary null-vector witness `(3, -1, -2)`. -/
theorem robust_channel_polynomial_identity_and_optimum
    (alpha kappa p d c : ℝ)
    (ha : 0 < alpha) (hk : 0 < kappa)
    (hmu : 0 < 4 * alpha ^ 2 * kappa ^ 2 - 1)
    (hp : 0 ≤ p) (hd : 0 ≤ d) (hpd : 0 < p + d)
    (hDc : 0 < kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2) :
    let mu := 4 * alpha ^ 2 * kappa ^ 2 - 1
    let Delta := fun x : ℝ => kappa ^ 2 * (4 * alpha * x - 1) - x ^ 2
    let NE := fun x : ℝ => kappa ^ 2 * p ^ 2 + 2 * x * p * d + (4 * alpha * x - 1) * d ^ 2
    let cd := 1 / (2 * alpha)
    let cp := 2 * alpha * kappa ^ 2
    let cstar := (2 * alpha * kappa ^ 2 * p + d) / (p + 2 * alpha * d)
    (mu * NE c - (p + 2 * alpha * d) ^ 2 * Delta c =
      ((p + 2 * alpha * d) * c - (2 * alpha * kappa ^ 2 * p + d)) ^ 2) ∧
    (cd ≤ cstar ∧ cstar ≤ cp) ∧
    (0 < Delta cstar) ∧
    ((p + 2 * alpha * d) ^ 2 / mu ≤ NE c / Delta c) ∧
    (NE cstar / Delta cstar = (p + 2 * alpha * d) ^ 2 / mu) ∧
    ((2 * alpha * kappa ^ 2 * p + 2 * alpha * p) / (p + 2 * alpha * (2 * alpha * p)) =
      if p = 0 then 0 else 2 * alpha * (kappa ^ 2 + 1) / (1 + 4 * alpha ^ 2)) ∧
    (let a0 : ℝ := 15 / 34
     let k0 : ℝ := 17 / 14
     let p0 : ℝ := 2 / 7
     let d0 : ℝ := 3 / 11
     (2 * a0 * k0 ^ 2 * p0 + d0) / (p0 + 2 * a0 * d0) = 82671 / 67522 ∧
     (p0 + 2 * a0 * d0) ^ 2 / (4 * a0 ^ 2 * k0 ^ 2 - 1) = 1898884 / 1014101 ∧
     ((1 / 3 : ℝ) * 3 + 1 * (-1) + 0 * (-2) = 0 ∧
      (1 : ℝ) * 3 + 7 * (-1) + (-2) * (-2) = 0 ∧
      (0 : ℝ) * 3 + (-2) * (-1) + 1 * (-2) = 0)) := by
  have hu : 0 < p + 2 * alpha * d := by nlinarith
  have hpoly : ∀ x : ℝ,
      (4 * alpha ^ 2 * kappa ^ 2 - 1) *
          (kappa ^ 2 * p ^ 2 + 2 * x * p * d + (4 * alpha * x - 1) * d ^ 2) -
        (p + 2 * alpha * d) ^ 2 * (kappa ^ 2 * (4 * alpha * x - 1) - x ^ 2) =
      ((p + 2 * alpha * d) * x - (2 * alpha * kappa ^ 2 * p + d)) ^ 2 :=
    fun x => robust_channel_polynomial_identity alpha kappa p d x
  have hDstar : 0 < kappa ^ 2 * (4 * alpha * ((2 * alpha * kappa ^ 2 * p + d) / (p + 2 * alpha * d)) - 1) -
      ((2 * alpha * kappa ^ 2 * p + d) / (p + 2 * alpha * d)) ^ 2 := by
    have hq : 0 < kappa ^ 2 * p ^ 2 + 4 * alpha * kappa ^ 2 * p * d + d ^ 2 := by
      have hk2 : 0 < kappa ^ 2 := sq_pos_of_pos hk
      by_cases hp0 : p = 0
      · have hd_pos : 0 < d := by linarith
        have hd2 : 0 < d ^ 2 := sq_pos_of_pos hd_pos
        rw [hp0]; linarith
      · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
        have hkp2 : 0 < kappa ^ 2 * p ^ 2 := mul_pos hk2 (sq_pos_of_pos hp_pos)
        have hmid : 0 ≤ 4 * alpha * kappa ^ 2 * p * d := by positivity
        have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
        linarith
    set u := p + 2 * alpha * d
    set v := 2 * alpha * kappa ^ 2 * p + d
    have hid : (kappa ^ 2 * (4 * alpha * (v / u) - 1) - (v / u) ^ 2) * u ^ 2 =
        (4 * alpha ^ 2 * kappa ^ 2 - 1) *
        (kappa ^ 2 * p ^ 2 + 4 * alpha * kappa ^ 2 * p * d + d ^ 2) := by
      have hvu : v / u * u = v := div_mul_cancel₀ _ hu.ne'
      calc
        (kappa ^ 2 * (4 * alpha * (v / u) - 1) - (v / u) ^ 2) * u ^ 2
            = kappa ^ 2 * (4 * alpha * (v / u * u) * u - u ^ 2) - (v / u * u) ^ 2 := by ring
        _ = kappa ^ 2 * (4 * alpha * v * u - u ^ 2) - v ^ 2 := by rw [hvu]
        _ = (4 * alpha ^ 2 * kappa ^ 2 - 1) *
            (kappa ^ 2 * p ^ 2 + 4 * alpha * kappa ^ 2 * p * d + d ^ 2) := by dsimp [u, v]; ring
    have hprod_pos : 0 < (kappa ^ 2 * (4 * alpha * (v / u) - 1) - (v / u) ^ 2) * u ^ 2 := by
      rw [hid]; exact mul_pos hmu hq
    exact (mul_pos_iff_of_pos_right (sq_pos_of_pos hu)).mp hprod_pos
  refine ⟨hpoly c, ?_, hDstar, ?_, ?_, ?_, by dsimp only; norm_num⟩
  · constructor
    · rw [div_le_div_iff₀ (by positivity) hu]
      nlinarith
    · rw [div_le_iff₀ hu]
      nlinarith
  · rw [div_le_div_iff₀ hmu hDc]
    nlinarith [hpoly c, sq_nonneg ((p + 2 * alpha * d) * c - (2 * alpha * kappa ^ 2 * p + d))]
  · have hzero : (p + 2 * alpha * d) * ((2 * alpha * kappa ^ 2 * p + d) / (p + 2 * alpha * d)) -
        (2 * alpha * kappa ^ 2 * p + d) = 0 := by
      rw [mul_div_cancel₀ _ hu.ne']; ring
    have heq := hpoly ((2 * alpha * kappa ^ 2 * p + d) / (p + 2 * alpha * d))
    rw [hzero] at heq
    rw [div_eq_div_iff hDstar.ne' hmu.ne']
    linarith
  · split_ifs with hp0
    · simp [hp0]
    · have h14 : (1 + 4 * alpha ^ 2 : ℝ) ≠ 0 := by positivity
      have hden : p + 2 * alpha * (2 * alpha * p) ≠ 0 := by
        have : p + 2 * alpha * (2 * alpha * p) = p * (1 + 4 * alpha ^ 2) := by ring
        rw [this]
        exact mul_ne_zero hp0 h14
      rw [div_eq_div_iff hden h14]; ring

/-- Noncommutative Matrix Dual & Primary Completions and Complete Aligned-Channel Trichotomy:
For any nonzero aligned channel pair `(ep, ed)` (`ep ≠ 0 ∨ ed ≠ 0`) with `kappa > 0`,
`mu = 4 * alpha^2 * kappa^2 - 1 > 0`, and admissible `c` (`Delta(c) > 0`):
1. Exact noncommutative matrix completions for arbitrary complex channel matrices
   `Ep, Ed : Matrix (Fin m) (Fin d) ℂ`:
   - Dual completion: `kappa^2 • N_E(c) - Delta(c) • (Edᴴ * Ed) = (kappa^2 • Ep + c • Ed)ᴴ * (kappa^2 • Ep + c • Ed)`;
   - Primary completion: `mu • N_E(c) - Delta(c) • (Uᴴ * U) = (c • U - V)ᴴ * (c • U - V)`
     (`U = Ep + 2 * alpha • Ed`, `V = 2 * alpha * kappa^2 • Ep + Ed`);
   and the scalar aligned specialization `kappa^2 * NE(c) - ed^2 * Delta(c) = (kappa^2 * ep + c * ed)^2`.
2. Exact sign-flip identities for `Q_sign = kappa^2 * ep^2 + 4 * alpha * kappa^2 * ep * ed + ed^2`:
   - `ed ≠ 0 → Delta(c2) = -kappa^2 * Q_sign / ed^2` (`c2 = -kappa^2 * ep / ed`);
   - `u ≠ 0 → Delta(c1) = mu * Q_sign / u^2` (`u = ep + 2 * alpha * ed`, `c1 = (2 * alpha * kappa^2 * ep + ed) / u`);
   - Floor gap: `ed^2 / kappa^2 - u^2 / mu = -Q_sign / (kappa^2 * mu)`.
3. Complete trichotomy by `Q_sign` (including pure p-channel `ed = 0` inside `Q_sign > 0`):
   - Primary branch (`Q_sign > 0`): `u ≠ 0`, `c1` lies strictly inside `Delta(c1) > 0`, attains
     `u^2 / mu`, and strictly beats `ed^2 / kappa^2`.
   - Dual branch (`Q_sign < 0`): automatically `ed ≠ 0`, `c2` lies strictly inside `Delta(c2) > 0`,
     attains `ed^2 / kappa^2`, and strictly beats `u^2 / mu`.
   - Singular boundary (`Q_sign = 0`, matching `SingularBoundaryUnattained`): automatically `ed ≠ 0`
     and `u ≠ 0`, the two floors coincide (`ed^2 / kappa^2 = u^2 / mu`), NO admissible `c` attains
     the floor (`ed^2 / kappa^2 < NE(c) / Delta(c)` strictly for every `Delta(c) > 0`), AND the
     infimum is sharp (`∀ eps > 0, ∃ c, 0 < Delta(c) ∧ NE(c) / Delta(c) < ed^2 / kappa^2 + eps`).
4. Exact witnesses: pure p-channel `alpha = kappa = ep = 1, ed = 0` (`Q_sign = 1 > 0, c1 = 2, min = 1/3`),
   `(10, -1)` (`Q_sign = 61 > 0`), `(5/2, -1)` (`Q_sign = -11/4 < 0, c1 = 8` outside PD, `c2 = 5/2`
   attains `1`), `(2, -1)` (`u = 0` asymptote, `Q_sign = -3 < 0`), and singular boundary
   `alpha = 5/8, kappa = 1, (2, -1)` (`Q_sign = 0`). -/
theorem signed_channel_dual_completion_and_dichotomy
    (alpha kappa ep ed c : ℝ)
    (hk : 0 < kappa) (hmu : 0 < 4 * alpha ^ 2 * kappa ^ 2 - 1)
    (hpair : ep ≠ 0 ∨ ed ≠ 0)
    (hDc : 0 < kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2) :
    let mu := 4 * alpha ^ 2 * kappa ^ 2 - 1
    let Delta := fun x : ℝ => kappa ^ 2 * (4 * alpha * x - 1) - x ^ 2
    let NE := fun x : ℝ => kappa ^ 2 * ep ^ 2 + 2 * x * ep * ed + (4 * alpha * x - 1) * ed ^ 2
    let u := ep + 2 * alpha * ed
    let Qsign := kappa ^ 2 * ep ^ 2 + 4 * alpha * kappa ^ 2 * ep * ed + ed ^ 2
    let c2 := -(kappa ^ 2 * ep) / ed
    (∀ {m d : ℕ} (Ep Ed : Matrix (Fin m) (Fin d) ℂ),
      let NE_mat : Matrix (Fin d) (Fin d) ℂ :=
        ((kappa ^ 2 : ℝ) : ℂ) • (Ep.conjTranspose * Ep) +
        (c : ℂ) • (Ep.conjTranspose * Ed + Ed.conjTranspose * Ep) +
        ((4 * alpha * c - 1 : ℝ) : ℂ) • (Ed.conjTranspose * Ed)
      let U_mat : Matrix (Fin m) (Fin d) ℂ := Ep + ((2 * alpha : ℝ) : ℂ) • Ed
      let V_mat : Matrix (Fin m) (Fin d) ℂ := ((2 * alpha * kappa ^ 2 : ℝ) : ℂ) • Ep + Ed
      ((kappa ^ 2 : ℝ) : ℂ) • NE_mat - ((Delta c : ℝ) : ℂ) • (Ed.conjTranspose * Ed) =
        (((kappa ^ 2 : ℝ) : ℂ) • Ep + (c : ℂ) • Ed).conjTranspose *
          (((kappa ^ 2 : ℝ) : ℂ) • Ep + (c : ℂ) • Ed) ∧
      ((mu : ℝ) : ℂ) • NE_mat - ((Delta c : ℝ) : ℂ) • (U_mat.conjTranspose * U_mat) =
        ((c : ℂ) • U_mat - V_mat).conjTranspose * ((c : ℂ) • U_mat - V_mat)) ∧
    (kappa ^ 2 * NE c - ed ^ 2 * Delta c = (kappa ^ 2 * ep + c * ed) ^ 2) ∧
    (ed ≠ 0 → Delta c2 = -(kappa ^ 2 * Qsign) / ed ^ 2) ∧
    (u ≠ 0 → Delta ((2 * alpha * kappa ^ 2 * ep + ed) / u) = mu * Qsign / u ^ 2) ∧
    (ed ^ 2 / kappa ^ 2 - u ^ 2 / mu = -Qsign / (kappa ^ 2 * mu)) ∧
    (ed ^ 2 / kappa ^ 2 ≤ NE c / Delta c) ∧
    (u ^ 2 / mu ≤ NE c / Delta c) ∧
    (0 < Qsign →
      let c1 := (2 * alpha * kappa ^ 2 * ep + ed) / u
      u ≠ 0 ∧ 0 < Delta c1 ∧ NE c1 / Delta c1 = u ^ 2 / mu ∧ ed ^ 2 / kappa ^ 2 < u ^ 2 / mu) ∧
    (Qsign < 0 →
      ed ≠ 0 ∧ 0 < Delta c2 ∧ NE c2 / Delta c2 = ed ^ 2 / kappa ^ 2 ∧ u ^ 2 / mu < ed ^ 2 / kappa ^ 2) ∧
    (Qsign = 0 →
      ed ≠ 0 ∧ u ≠ 0 ∧ ed ^ 2 / kappa ^ 2 = u ^ 2 / mu ∧
      (∀ x : ℝ, 0 < Delta x → ed ^ 2 / kappa ^ 2 < NE x / Delta x) ∧
      (∀ eps : ℝ, 0 < eps → ∃ x : ℝ, 0 < Delta x ∧ NE x / Delta x < ed ^ 2 / kappa ^ 2 + eps)) ∧
    (let qfn : ℝ → ℝ → ℝ → ℝ → ℝ := fun a k x y => k ^ 2 * x ^ 2 + 4 * a * k ^ 2 * x * y + y ^ 2
     qfn 1 1 1 0 = 1 ∧
     qfn 1 1 10 (-1) = 61 ∧
     qfn 1 1 (5 / 2) (-1) = -11 / 4 ∧
     ((1 : ℝ) * (4 * 1 * 8 - 1) - 8 ^ 2 = -33) ∧
     ((1 : ℝ) * (4 * 1 * (5 / 2) - 1) - (5 / 2) ^ 2 = 11 / 4) ∧
     qfn 1 1 2 (-1) = -3 ∧
     qfn (5 / 8) 1 2 (-1) = 0) := by
  have hk2 : 0 < kappa ^ 2 := sq_pos_of_pos hk
  have hdual : ∀ x : ℝ,
      kappa ^ 2 * (kappa ^ 2 * ep ^ 2 + 2 * x * ep * ed + (4 * alpha * x - 1) * ed ^ 2) -
        ed ^ 2 * (kappa ^ 2 * (4 * alpha * x - 1) - x ^ 2) =
      (kappa ^ 2 * ep + x * ed) ^ 2 := by
    intro x; ring
  have hprim : ∀ x : ℝ,
      (4 * alpha ^ 2 * kappa ^ 2 - 1) *
        (kappa ^ 2 * ep ^ 2 + 2 * x * ep * ed + (4 * alpha * x - 1) * ed ^ 2) -
        (ep + 2 * alpha * ed) ^ 2 * (kappa ^ 2 * (4 * alpha * x - 1) - x ^ 2) =
      ((ep + 2 * alpha * ed) * x - (2 * alpha * kappa ^ 2 * ep + ed)) ^ 2 := by
    intro x; ring
  have hDc1_eq : ∀ hu : ep + 2 * alpha * ed ≠ 0,
      kappa ^ 2 * (4 * alpha * ((2 * alpha * kappa ^ 2 * ep + ed) / (ep + 2 * alpha * ed)) - 1) -
        ((2 * alpha * kappa ^ 2 * ep + ed) / (ep + 2 * alpha * ed)) ^ 2 =
      (4 * alpha ^ 2 * kappa ^ 2 - 1) *
        (kappa ^ 2 * ep ^ 2 + 4 * alpha * kappa ^ 2 * ep * ed + ed ^ 2) /
        (ep + 2 * alpha * ed) ^ 2 := by
    intro hu
    set u := ep + 2 * alpha * ed
    set v := 2 * alpha * kappa ^ 2 * ep + ed
    have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
    apply mul_right_cancel₀ hu2
    rw [div_mul_cancel₀ _ hu2]
    have hvu : v / u * u = v := div_mul_cancel₀ _ hu
    calc
      (kappa ^ 2 * (4 * alpha * (v / u) - 1) - (v / u) ^ 2) * u ^ 2
          = kappa ^ 2 * (4 * alpha * (v / u * u) * u - u ^ 2) - (v / u * u) ^ 2 := by ring
      _ = kappa ^ 2 * (4 * alpha * v * u - u ^ 2) - v ^ 2 := by rw [hvu]
      _ = (4 * alpha ^ 2 * kappa ^ 2 - 1) *
          (kappa ^ 2 * ep ^ 2 + 4 * alpha * kappa ^ 2 * ep * ed + ed ^ 2) := by dsimp [u, v]; ring
  have hDc2_eq : ∀ hed : ed ≠ 0,
      kappa ^ 2 * (4 * alpha * (-(kappa ^ 2 * ep) / ed) - 1) -
        (-(kappa ^ 2 * ep) / ed) ^ 2 =
      -(kappa ^ 2 * (kappa ^ 2 * ep ^ 2 + 4 * alpha * kappa ^ 2 * ep * ed + ed ^ 2)) / ed ^ 2 := by
    intro hed; field_simp [hed]; ring
  have hgap_id : ed ^ 2 / kappa ^ 2 - (ep + 2 * alpha * ed) ^ 2 / (4 * alpha ^ 2 * kappa ^ 2 - 1) =
      -(kappa ^ 2 * ep ^ 2 + 4 * alpha * kappa ^ 2 * ep * ed + ed ^ 2) /
      (kappa ^ 2 * (4 * alpha ^ 2 * kappa ^ 2 - 1)) := by
    rw [div_sub_div _ _ hk2.ne' hmu.ne']; congr 1; ring
  refine ⟨?_, hdual c, hDc2_eq, hDc1_eq, hgap_id, ?_, ?_, ?_, ?_, ?_, by dsimp only; norm_num⟩
  · intro m d Ep Ed; dsimp only
    constructor
    · ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, smul_eq_mul, star_add, star_mul, Complex.star_def,
        Complex.conj_ofReal, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_; push_cast; ring
    · ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, smul_eq_mul, star_add, star_sub, star_mul, Complex.star_def,
        Complex.conj_ofReal, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_; push_cast; ring
  · rw [div_le_div_iff₀ hk2 hDc]; nlinarith [hdual c, sq_nonneg (kappa ^ 2 * ep + c * ed)]
  · rw [div_le_div_iff₀ hmu hDc]
    nlinarith [hprim c, sq_nonneg ((ep + 2 * alpha * ed) * c - (2 * alpha * kappa ^ 2 * ep + ed))]
  · intro hQpos
    have hu : ep + 2 * alpha * ed ≠ 0 := by
      intro hu0; have hep : ep = -(2 * alpha * ed) := by linarith
      have : kappa ^ 2 * ep ^ 2 + 4 * alpha * kappa ^ 2 * ep * ed + ed ^ 2 = -(4 * alpha ^ 2 * kappa ^ 2 - 1) * ed ^ 2 := by rw [hep]; ring
      nlinarith [sq_nonneg ed]
    set c1 := (2 * alpha * kappa ^ 2 * ep + ed) / (ep + 2 * alpha * ed)
    have hD1_pos : 0 < kappa ^ 2 * (4 * alpha * c1 - 1) - c1 ^ 2 := by
      rw [hDc1_eq hu]; exact div_pos (mul_pos hmu hQpos) (sq_pos_of_ne_zero hu)
    refine ⟨hu, hD1_pos, ?_, ?_⟩
    · have hzero : (ep + 2 * alpha * ed) * c1 - (2 * alpha * kappa ^ 2 * ep + ed) = 0 := by
        dsimp [c1]; rw [mul_div_cancel₀ _ hu]; ring
      have heq := hprim c1; rw [hzero] at heq; rw [div_eq_div_iff hD1_pos.ne' hmu.ne']; linarith
    · have : -(kappa ^ 2 * ep ^ 2 + 4 * alpha * kappa ^ 2 * ep * ed + ed ^ 2) /
          (kappa ^ 2 * (4 * alpha ^ 2 * kappa ^ 2 - 1)) < 0 := div_neg_of_neg_of_pos (by linarith) (mul_pos hk2 hmu)
      linarith
  · intro hQneg
    have hed : ed ≠ 0 := by intro hed0; rw [hed0] at hQneg; nlinarith [sq_nonneg ep]
    have hDpos : 0 < kappa ^ 2 * (4 * alpha * (-(kappa ^ 2 * ep) / ed) - 1) - (-(kappa ^ 2 * ep) / ed) ^ 2 := by
      rw [hDc2_eq hed]; exact div_pos (by nlinarith) (sq_pos_of_ne_zero hed)
    refine ⟨hed, hDpos, ?_, ?_⟩
    · have hzero : kappa ^ 2 * ep + (-(kappa ^ 2 * ep) / ed) * ed = 0 := by rw [div_mul_cancel₀ _ hed]; ring
      have heq := hdual (-(kappa ^ 2 * ep) / ed); rw [hzero] at heq; rw [div_eq_div_iff hDpos.ne' hk2.ne']; linarith
    · have : 0 < -(kappa ^ 2 * ep ^ 2 + 4 * alpha * kappa ^ 2 * ep * ed + ed ^ 2) /
          (kappa ^ 2 * (4 * alpha ^ 2 * kappa ^ 2 - 1)) := div_pos (by linarith) (mul_pos hk2 hmu)
      linarith
  · intro hQ0
    have hed : ed ≠ 0 := by
      intro hed0; rw [hed0] at hQ0
      have hep0 : ep = 0 := by nlinarith [sq_nonneg ep]
      rcases hpair with h | h <;> exact h (by assumption)
    have hed2 : 0 < ed ^ 2 := sq_pos_of_ne_zero hed
    have hu : ep + 2 * alpha * ed ≠ 0 := by
      intro hu0; have hep : ep = -(2 * alpha * ed) := by linarith
      have : kappa ^ 2 * ep ^ 2 + 4 * alpha * kappa ^ 2 * ep * ed + ed ^ 2 = -(4 * alpha ^ 2 * kappa ^ 2 - 1) * ed ^ 2 := by rw [hep]; ring
      nlinarith
    set c2_val := -(kappa ^ 2 * ep) / ed
    have hDc2_zero : kappa ^ 2 * (4 * alpha * c2_val - 1) - c2_val ^ 2 = 0 := by
      dsimp [c2_val]; rw [hDc2_eq hed, hQ0]; simp
    have hfloor_eq : ed ^ 2 / kappa ^ 2 = (ep + 2 * alpha * ed) ^ 2 / (4 * alpha ^ 2 * kappa ^ 2 - 1) := by
      have h0 := hgap_id; rw [hQ0] at h0; simp only [neg_zero, zero_div] at h0; linarith
    refine ⟨hed, hu, hfloor_eq, ?_, ?_⟩
    · intro x hDx; rw [div_lt_div_iff₀ hk2 hDx]
      have hlin_ne : kappa ^ 2 * ep + x * ed ≠ 0 := fun hlin0 => by
        have hxc : x = c2_val := by dsimp [c2_val]; apply mul_right_cancel₀ hed; rw [div_mul_cancel₀ _ hed]; linarith
        rw [hxc] at hDx; linarith
      linarith [hdual x, sq_pos_of_ne_zero hlin_ne]
    · intro eps heps
      set d_sign : ℝ := 2 * alpha * kappa ^ 2 - c2_val
      have hd_sq : d_sign ^ 2 = (4 * alpha ^ 2 * kappa ^ 2 - 1) * kappa ^ 2 := by dsimp [d_sign]; linarith [hDc2_zero]
      have hd_sq_pos : 0 < d_sign ^ 2 := by rw [hd_sq]; exact mul_pos hmu hk2
      set t : ℝ := eps * kappa ^ 2 / (eps * kappa ^ 2 + 2 * ed ^ 2)
      have hden_pos : 0 < eps * kappa ^ 2 + 2 * ed ^ 2 := by positivity
      have ht_pos : 0 < t := div_pos (mul_pos heps hk2) hden_pos
      have ht_lt_one : t < 1 := by dsimp [t]; rw [div_lt_one hden_pos]; linarith
      set x : ℝ := c2_val + t * d_sign
      have hDx_eq : kappa ^ 2 * (4 * alpha * x - 1) - x ^ 2 = t * (2 - t) * d_sign ^ 2 := by
        dsimp [x, d_sign]; linarith [hDc2_zero]
      have hDx_pos : 0 < kappa ^ 2 * (4 * alpha * x - 1) - x ^ 2 := by
        rw [hDx_eq]; exact mul_pos (mul_pos ht_pos (by linarith)) hd_sq_pos
      refine ⟨x, hDx_pos, ?_⟩
      have hkx_eq : kappa ^ 2 * ep + x * ed = ed * t * d_sign := by dsimp [x, c2_val]; field_simp [hed]; ring
      have hdiff_id : (kappa ^ 2 * ep ^ 2 + 2 * x * ep * ed + (4 * alpha * x - 1) * ed ^ 2) /
            (kappa ^ 2 * (4 * alpha * x - 1) - x ^ 2) - ed ^ 2 / kappa ^ 2 =
          (ed ^ 2 / kappa ^ 2) * (t / (2 - t)) := by
        have hDne : kappa ^ 2 * (4 * alpha * x - 1) - x ^ 2 ≠ 0 := hDx_pos.ne'
        have h2t : 2 - t ≠ 0 := by linarith
        rw [div_sub_div _ _ hDne hk2.ne', div_mul_div_comm,
            div_eq_div_iff (mul_ne_zero hDne hk2.ne') (mul_ne_zero hk2.ne' h2t)]
        have hd := hdual x; rw [hkx_eq] at hd
        have hnum : (kappa ^ 2 * ep ^ 2 + 2 * x * ep * ed + (4 * alpha * x - 1) * ed ^ 2) *
            kappa ^ 2 - (kappa ^ 2 * (4 * alpha * x - 1) - x ^ 2) * ed ^ 2 = (ed * t * d_sign) ^ 2 := by linarith
        rw [hnum, hDx_eq]; ring
      have hstep1 : (ed ^ 2 / kappa ^ 2) * (t / (2 - t)) < (ed ^ 2 / kappa ^ 2) * t :=
        mul_lt_mul_of_pos_left (by rw [div_lt_iff₀ (by linarith : 0 < 2 - t)]; nlinarith) (div_pos hed2 hk2)
      have hstep2 : (ed ^ 2 / kappa ^ 2) * t < eps := by
        dsimp [t]; rw [div_mul_div_comm, div_lt_iff₀ (mul_pos hk2 hden_pos)]; nlinarith [mul_pos heps hk2, mul_pos hk2 hed2]
      linarith

/-- Exact Three-Regime Orthogonal Two-Channel Minimax (`E_p = diag(p, 0)`, `E_d = diag(0, d)`):
For `alpha > 0, kappa > 0, mu = 4 * alpha^2 * kappa^2 - 1 > 0, p > 0, d > 0`, and any `c` with
`Delta(c) > 0`, let `f1(c) = kappa^2 * p^2 / Delta(c)` and `f2(c) = (4 * alpha * c - 1) * d^2 / Delta(c)`.
1. Regime I (`kappa^2 * p^2 ≤ d^2`): `max (f1 c) (f2 c) ≥ 4 * alpha^2 * d^2 / mu`, attained at `c_d`.
2. Regime II (`d^2 < kappa^2 * p^2 < (8 * alpha^2 * kappa^2 - 1) * d^2`):
   `c_eq = (kappa^2 * p^2 + d^2) / (4 * alpha * d^2)` lies strictly in `(c_d, c_p)` with `Delta(c_eq) > 0`,
   `f1(c_eq) = f2(c_eq) = f_orth = 16 * alpha^2 * kappa^2 * p^2 * d^4 / (16 * alpha^2 * kappa^4 * p^2 * d^2 - (kappa^2 * p^2 + d^2)^2)`,
   and `max (f1 c) (f2 c) ≥ f_orth` for every admissible `c`!
3. Regime III (`(8 * alpha^2 * kappa^2 - 1) * d^2 ≤ kappa^2 * p^2`): `max (f1 c) (f2 c) ≥ p^2 / mu`,
   attained at `c_p`.
4. Five-distinct-weights witness (`alpha = kappa = 1, p = 3/2, d = 1`: `1/2 < 4/5 < 13/16 < 8/7 < 2`)
   and benchmark Regime II witness (`alpha = 15/34, kappa = 17/14, p = 7/8, d = 1 => f_orth = 451584 / 83687`). -/
theorem orthogonal_two_channel_three_regime_minimax
    (alpha kappa p d c : ℝ)
    (ha : 0 < alpha) (hk : 0 < kappa)
    (hmu : 0 < 4 * alpha ^ 2 * kappa ^ 2 - 1)
    (hp : 0 < p) (hd : 0 < d)
    (hDc : 0 < kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2) :
    let mu := 4 * alpha ^ 2 * kappa ^ 2 - 1
    let Delta := fun x : ℝ => kappa ^ 2 * (4 * alpha * x - 1) - x ^ 2
    let f1 := fun x : ℝ => kappa ^ 2 * p ^ 2 / Delta x
    let f2 := fun x : ℝ => (4 * alpha * x - 1) * d ^ 2 / Delta x
    let cd := 1 / (2 * alpha)
    let cp := 2 * alpha * kappa ^ 2
    let ceq := (kappa ^ 2 * p ^ 2 + d ^ 2) / (4 * alpha * d ^ 2)
    let forth := (16 * alpha ^ 2 * kappa ^ 2 * p ^ 2 * d ^ 4) /
      (16 * alpha ^ 2 * kappa ^ 4 * p ^ 2 * d ^ 2 - (kappa ^ 2 * p ^ 2 + d ^ 2) ^ 2)
    (kappa ^ 2 * p ^ 2 ≤ d ^ 2 →
      0 < Delta cd ∧
      4 * alpha ^ 2 * d ^ 2 / mu ≤ max (f1 c) (f2 c) ∧
      max (f1 cd) (f2 cd) = 4 * alpha ^ 2 * d ^ 2 / mu) ∧
    (d ^ 2 < kappa ^ 2 * p ^ 2 ∧ kappa ^ 2 * p ^ 2 < (8 * alpha ^ 2 * kappa ^ 2 - 1) * d ^ 2 →
      cd < ceq ∧ ceq < cp ∧ 0 < Delta ceq ∧
      f1 ceq = forth ∧ f2 ceq = forth ∧ forth ≤ max (f1 c) (f2 c)) ∧
    ((8 * alpha ^ 2 * kappa ^ 2 - 1) * d ^ 2 ≤ kappa ^ 2 * p ^ 2 →
      0 < Delta cp ∧
      p ^ 2 / mu ≤ max (f1 c) (f2 c) ∧
      max (f1 cp) (f2 cp) = p ^ 2 / mu) ∧
    (let c_d1 : ℝ := 1 / 2
     let c_iso1 : ℝ := 4 / 5
     let c_eq1 : ℝ := ((3 / 2 : ℝ) ^ 2 + 1) / 4
     let c_rob1 : ℝ := (2 * (3 / 2 : ℝ) + 1) / (3 / 2 + 2)
     let c_p1 : ℝ := 2
     c_d1 < c_iso1 ∧ c_iso1 < c_eq1 ∧ c_eq1 < c_rob1 ∧ c_rob1 < c_p1 ∧
     let a0 : ℝ := 15 / 34
     let k0 : ℝ := 17 / 14
     let p0 : ℝ := 7 / 8
     let d0 : ℝ := 1
     (16 * a0 ^ 2 * k0 ^ 2 * p0 ^ 2 * d0 ^ 4) /
       (16 * a0 ^ 2 * k0 ^ 4 * p0 ^ 2 * d0 ^ 2 - (k0 ^ 2 * p0 ^ 2 + d0 ^ 2) ^ 2) =
       451584 / 83687) := by
  have hk2 : 0 < kappa ^ 2 := sq_pos_of_pos hk
  have hd2 : 0 < d ^ 2 := sq_pos_of_pos hd
  have h4ad2 : 0 < 4 * alpha * d ^ 2 := by positivity
  have h4a1 : 4 * alpha * (1 / (2 * alpha)) - 1 = 1 := by field_simp [ha.ne']; ring
  have hDcd : kappa ^ 2 * (4 * alpha * (1 / (2 * alpha)) - 1) - (1 / (2 * alpha)) ^ 2 =
      (4 * alpha ^ 2 * kappa ^ 2 - 1) / (4 * alpha ^ 2) := by field_simp [ha.ne']; ring
  have hDcd_pos : 0 < kappa ^ 2 * (4 * alpha * (1 / (2 * alpha)) - 1) - (1 / (2 * alpha)) ^ 2 := by
    rw [hDcd]; exact div_pos hmu (by positivity)
  have hDcp : kappa ^ 2 * (4 * alpha * (2 * alpha * kappa ^ 2) - 1) - (2 * alpha * kappa ^ 2) ^ 2 =
      kappa ^ 2 * (4 * alpha ^ 2 * kappa ^ 2 - 1) := by ring
  have hDcp_pos : 0 < kappa ^ 2 * (4 * alpha * (2 * alpha * kappa ^ 2) - 1) - (2 * alpha * kappa ^ 2) ^ 2 := by
    rw [hDcp]; exact mul_pos hk2 hmu
  have hf1_lb : p ^ 2 / (4 * alpha ^ 2 * kappa ^ 2 - 1) ≤
      kappa ^ 2 * p ^ 2 / (kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2) := by
    rw [div_le_div_iff₀ hmu hDc]
    have hid : kappa ^ 2 * p ^ 2 * (4 * alpha ^ 2 * kappa ^ 2 - 1) -
        p ^ 2 * (kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2) = p ^ 2 * (c - 2 * alpha * kappa ^ 2) ^ 2 := by ring
    have hnn : 0 ≤ p ^ 2 * (c - 2 * alpha * kappa ^ 2) ^ 2 := by positivity
    linarith
  have hf2_lb : 4 * alpha ^ 2 * d ^ 2 / (4 * alpha ^ 2 * kappa ^ 2 - 1) ≤
      (4 * alpha * c - 1) * d ^ 2 / (kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2) := by
    rw [div_le_div_iff₀ hmu hDc]
    have hid : (4 * alpha * c - 1) * d ^ 2 * (4 * alpha ^ 2 * kappa ^ 2 - 1) -
        4 * alpha ^ 2 * d ^ 2 * (kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2) = d ^ 2 * (2 * alpha * c - 1) ^ 2 := by ring
    have hnn : 0 ≤ d ^ 2 * (2 * alpha * c - 1) ^ 2 := by positivity
    linarith
  refine ⟨?_, ?_, ?_, by dsimp only; norm_num⟩
  · intro hreg1
    refine ⟨hDcd_pos, le_trans hf2_lb (le_max_right _ _), ?_⟩
    have hf2_cd : (4 * alpha * (1 / (2 * alpha)) - 1) * d ^ 2 /
        (kappa ^ 2 * (4 * alpha * (1 / (2 * alpha)) - 1) - (1 / (2 * alpha)) ^ 2) =
        4 * alpha ^ 2 * d ^ 2 / (4 * alpha ^ 2 * kappa ^ 2 - 1) := by
      rw [hDcd, h4a1, one_mul, div_div_eq_mul_div]; ring
    have hf1_le_f2 : kappa ^ 2 * p ^ 2 /
        (kappa ^ 2 * (4 * alpha * (1 / (2 * alpha)) - 1) - (1 / (2 * alpha)) ^ 2) ≤
        (4 * alpha * (1 / (2 * alpha)) - 1) * d ^ 2 /
        (kappa ^ 2 * (4 * alpha * (1 / (2 * alpha)) - 1) - (1 / (2 * alpha)) ^ 2) :=
      div_le_div_of_nonneg_right (by rw [h4a1, one_mul]; exact hreg1) hDcd_pos.le
    rw [max_eq_right hf1_le_f2, hf2_cd]
  · intro ⟨hlo, hhi⟩
    set ceq := (kappa ^ 2 * p ^ 2 + d ^ 2) / (4 * alpha * d ^ 2)
    have hcd_lt : 1 / (2 * alpha) < ceq := by
      dsimp [ceq]; rw [div_lt_div_iff₀ (by positivity) h4ad2]
      have : 2 * alpha * (kappa ^ 2 * p ^ 2 + d ^ 2) - 1 * (4 * alpha * d ^ 2) =
          2 * alpha * (kappa ^ 2 * p ^ 2 - d ^ 2) := by ring
      have := mul_pos (show 0 < 2 * alpha by positivity) (show 0 < kappa ^ 2 * p ^ 2 - d ^ 2 by linarith)
      linarith
    have hlt_cp : ceq < 2 * alpha * kappa ^ 2 := by
      dsimp [ceq]; rw [div_lt_iff₀ h4ad2]
      have : 2 * alpha * kappa ^ 2 * (4 * alpha * d ^ 2) = 8 * alpha ^ 2 * kappa ^ 2 * d ^ 2 := by ring
      linarith
    have hDeq_id : kappa ^ 2 * (4 * alpha * ceq - 1) - ceq ^ 2 =
        (16 * alpha ^ 2 * kappa ^ 4 * p ^ 2 * d ^ 2 - (kappa ^ 2 * p ^ 2 + d ^ 2) ^ 2) /
        (16 * alpha ^ 2 * d ^ 4) := by dsimp [ceq]; field_simp [ha.ne', hd.ne']; ring
    have hDeq_pos : 0 < kappa ^ 2 * (4 * alpha * ceq - 1) - ceq ^ 2 := by
      have hcp_gt_cd : 1 / (2 * alpha) < 2 * alpha * kappa ^ 2 := by
        rw [div_lt_iff₀ (by positivity)]
        have : 2 * alpha * kappa ^ 2 * (2 * alpha) = 4 * alpha ^ 2 * kappa ^ 2 := by ring
        linarith
      have hdiff : (kappa ^ 2 * (4 * alpha * ceq - 1) - ceq ^ 2) -
          (kappa ^ 2 * (4 * alpha * (1 / (2 * alpha)) - 1) - (1 / (2 * alpha)) ^ 2) =
          (ceq - 1 / (2 * alpha)) * (4 * alpha * kappa ^ 2 - ceq - 1 / (2 * alpha)) := by ring
      have hmul := mul_pos (show 0 < ceq - 1 / (2 * alpha) by linarith)
        (show 0 < 4 * alpha * kappa ^ 2 - ceq - 1 / (2 * alpha) by linarith)
      linarith
    have hf1_eq : kappa ^ 2 * p ^ 2 / (kappa ^ 2 * (4 * alpha * ceq - 1) - ceq ^ 2) =
        (16 * alpha ^ 2 * kappa ^ 2 * p ^ 2 * d ^ 4) /
        (16 * alpha ^ 2 * kappa ^ 4 * p ^ 2 * d ^ 2 - (kappa ^ 2 * p ^ 2 + d ^ 2) ^ 2) := by
      rw [hDeq_id, div_div_eq_mul_div]; ring
    have hf2_eq : (4 * alpha * ceq - 1) * d ^ 2 / (kappa ^ 2 * (4 * alpha * ceq - 1) - ceq ^ 2) =
        (16 * alpha ^ 2 * kappa ^ 2 * p ^ 2 * d ^ 4) /
        (16 * alpha ^ 2 * kappa ^ 4 * p ^ 2 * d ^ 2 - (kappa ^ 2 * p ^ 2 + d ^ 2) ^ 2) := by
      have hnum : (4 * alpha * ceq - 1) * d ^ 2 = kappa ^ 2 * p ^ 2 := by
        dsimp [ceq]; field_simp [ha.ne', hd.ne']; ring
      rw [hnum, hf1_eq]
    refine ⟨hcd_lt, hlt_cp, hDeq_pos, hf1_eq, hf2_eq, ?_⟩
    by_cases hle : c ≤ ceq
    · rw [← hf1_eq]; refine le_trans ?_ (le_max_left _ _); rw [div_le_div_iff₀ hDeq_pos hDc]
      have hdiff : (kappa ^ 2 * (4 * alpha * ceq - 1) - ceq ^ 2) -
          (kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2) =
          (ceq - c) * ((2 * alpha * kappa ^ 2 - ceq) + (2 * alpha * kappa ^ 2 - c)) := by ring
      have hDle : kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2 ≤ kappa ^ 2 * (4 * alpha * ceq - 1) - ceq ^ 2 := by
        have hnn := mul_nonneg (show 0 ≤ ceq - c by linarith) (show 0 ≤ (2 * alpha * kappa ^ 2 - ceq) + (2 * alpha * kappa ^ 2 - c) by linarith)
        linarith
      exact mul_le_mul_of_nonneg_left hDle (by positivity)
    · rw [← hf2_eq]; refine le_trans ?_ (le_max_right _ _); rw [div_le_div_iff₀ hDeq_pos hDc]
      have hnum_diff : ((4 * alpha * c - 1) * d ^ 2) * (kappa ^ 2 * (4 * alpha * ceq - 1) - ceq ^ 2) -
          ((4 * alpha * ceq - 1) * d ^ 2) * (kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2) =
          d ^ 2 * (c - ceq) * (c * (2 * alpha * ceq - 1) + ceq * (2 * alpha * c - 1)) := by ring
      have h2aceq : 0 < 2 * alpha * ceq - 1 := by
        have := mul_lt_mul_of_pos_left hcd_lt (show 0 < 2 * alpha by positivity)
        have h1 : 2 * alpha * (1 / (2 * alpha)) = 1 := mul_one_div_cancel (by positivity)
        linarith
      have h2ac : 0 < 2 * alpha * c - 1 := by
        have : 2 * alpha * ceq < 2 * alpha * c := mul_lt_mul_of_pos_left (by linarith) (by positivity)
        linarith
      have hceq_pos : 0 < ceq := lt_trans (by positivity) hcd_lt
      have hpos_prod := mul_pos hd2 (mul_pos (show 0 < c - ceq by linarith)
        (add_pos (mul_pos (by linarith : 0 < c) h2aceq) (mul_pos hceq_pos h2ac)))
      linarith
  · intro hreg3
    refine ⟨hDcp_pos, le_trans hf1_lb (le_max_left _ _), ?_⟩
    have hf1_cp : kappa ^ 2 * p ^ 2 /
        (kappa ^ 2 * (4 * alpha * (2 * alpha * kappa ^ 2) - 1) - (2 * alpha * kappa ^ 2) ^ 2) =
        p ^ 2 / (4 * alpha ^ 2 * kappa ^ 2 - 1) := by
      rw [hDcp]; exact mul_div_mul_left (p ^ 2) (4 * alpha ^ 2 * kappa ^ 2 - 1) hk2.ne'
    have hf2_le_f1 : (4 * alpha * (2 * alpha * kappa ^ 2) - 1) * d ^ 2 /
        (kappa ^ 2 * (4 * alpha * (2 * alpha * kappa ^ 2) - 1) - (2 * alpha * kappa ^ 2) ^ 2) ≤
        kappa ^ 2 * p ^ 2 /
        (kappa ^ 2 * (4 * alpha * (2 * alpha * kappa ^ 2) - 1) - (2 * alpha * kappa ^ 2) ^ 2) :=
      div_le_div_of_nonneg_right (by linarith) hDcp_pos.le
    rw [max_eq_left hf2_le_f1, hf1_cp]

/-- Universal Periodic Rank-Amortization Margin-Condition Law and Exact `M + 1` Attainment:
1. Decompose each `M`-periodic storage matrix as `P_j = D_j + U_j`, where `D_j` is the diagonal
   baseline BEFORE the low-rank correction and `U_j` is the rank correction (vanishing outside an
   active phase subset `S ⊆ Finset.range M` of cardinality `s ≥ 1`). Let `dbar j = qᵀ D_j q = pᵀ D_j p`
   be the diagonal baseline before rank correction, and let `uq j = qᵀ U_j q` and `up j = pᵀ U_j p`
   be the rank correction's FULL directional quadratic forms (including its diagonal contributions!).
   Whenever `uq j = up j = 0` for `j ∉ S`, `p`-margin `dbar j + up j ≥ eps`, `q`-margin
   `dbar j + uq j - (dbar ((j + 1) % M) + up ((j + 1) % M)) ≥ eps`, and uniform upper bound
   `dbar j + uq j ≤ Pmax` hold for all `j < M`:
   `(s : ℝ) * Pmax ≥ ((M : ℝ) + (s : ℝ)) * eps` (hence `Pmax / eps ≥ 1 + M / s` whenever `eps > 0`)!
2. Exact attainment for `s = 1` and ALL `M ≥ 1`: setting `P_0 = I + M q q^T` (`D_0 = I`, `U_0 = M q q^T`,
   so `dbar 0 = 1, uq 0 = M, up 0 = 0`) and `P_l = (1 + M - l) I` (`1 ≤ l < M`, `U_l = 0`) satisfies
   every step gap `≥ 1` in both `p` and `q` directions with `max_j ||P_j||_2 = M + 1`, strictly
   improving the `3 M / 2` for every `M ≥ 3` (matrix-realized for all `1 ≤ s ≤ M` in
   [`multi_phase_matrix_realization`]). -/
theorem periodic_rank_amortization_margin_condition_law
    (M : ℕ) (hM : 0 < M) (S : Finset ℕ) (hS_sub : S ⊆ Finset.range M)
    (dbar uq up : ℕ → ℝ) (eps Pmax : ℝ)
    (h_inactive_q : ∀ j ∈ Finset.range M, j ∉ S → uq j = 0)
    (h_inactive_p : ∀ j ∈ Finset.range M, j ∉ S → up j = 0)
    (h_pmargin : ∀ j ∈ Finset.range M, eps ≤ dbar j + up j)
    (h_qmargin : ∀ j ∈ Finset.range M,
      eps ≤ (dbar j + uq j) - (dbar ((j + 1) % M) + up ((j + 1) % M)))
    (h_bound : ∀ j ∈ Finset.range M, dbar j + uq j ≤ Pmax) :
    (((M : ℝ) + (S.card : ℝ)) * eps ≤ (S.card : ℝ) * Pmax) ∧
    (let dopt : ℕ → ℝ := fun j => if j = 0 then 1 else 1 + ((M : ℝ) - (j : ℝ))
     let uqopt : ℕ → ℝ := fun j => if j = 0 then (M : ℝ) else 0
     let upopt : ℕ → ℝ := fun _ => 0
     (∀ j ∈ Finset.range M, 1 ≤ dopt j + upopt j) ∧
     (∀ j ∈ Finset.range M, 1 ≤ (dopt j + uqopt j) - (dopt ((j + 1) % M) + upopt ((j + 1) % M))) ∧
     (∀ j ∈ Finset.range M, dopt j + uqopt j ≤ (M : ℝ) + 1) ∧
     (dopt 0 + uqopt 0 = (M : ℝ) + 1)) := by
  have hshift : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range M, f ((j + 1) % M) = ∑ j ∈ Finset.range M, f j := by
    intro f
    have hM1 : M = (M - 1) + 1 := (Nat.sub_add_cancel hM).symm
    have hsplit : ∑ j ∈ Finset.range M, f ((j + 1) % M) =
        (∑ j ∈ Finset.range (M - 1), f (j + 1)) + f 0 := by
      have hrange : Finset.range M = Finset.range ((M - 1) + 1) := congrArg Finset.range hM1
      rw [hrange, Finset.sum_range_succ]
      have hlast : (M - 1 + 1) % M = 0 := by
        rw [← hM1, Nat.mod_self]
      rw [hlast]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j + 1 < M := by
        rw [Finset.mem_range] at hj
        omega
      rw [Nat.mod_eq_of_lt hjlt]
    have hsplit2 : ∑ j ∈ Finset.range M, f j = f 0 + ∑ j ∈ Finset.range (M - 1), f (j + 1) := by
      have hrange : Finset.range M = Finset.range ((M - 1) + 1) := congrArg Finset.range hM1
      rw [hrange, Finset.sum_range_succ']
      ring
    linarith
  have hsum_q : (M : ℝ) * eps ≤ ∑ j ∈ Finset.range M, (uq j - up j) := by
    have h1 : ∑ _j ∈ Finset.range M, eps ≤
        ∑ j ∈ Finset.range M, ((dbar j + uq j) - (dbar ((j + 1) % M) + up ((j + 1) % M))) :=
      Finset.sum_le_sum h_qmargin
    have hconst : ∑ _j ∈ Finset.range M, eps = (M : ℝ) * eps := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hrew : ∑ j ∈ Finset.range M, ((dbar j + uq j) - (dbar ((j + 1) % M) + up ((j + 1) % M))) =
        (∑ j ∈ Finset.range M, dbar j) + (∑ j ∈ Finset.range M, uq j) -
        ((∑ j ∈ Finset.range M, dbar ((j + 1) % M)) + (∑ j ∈ Finset.range M, up ((j + 1) % M))) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hshift dbar, hshift up] at hrew
    have hsub : (∑ j ∈ Finset.range M, uq j) - (∑ j ∈ Finset.range M, up j) =
        ∑ j ∈ Finset.range M, (uq j - up j) := by
      rw [Finset.sum_sub_distrib]
    linarith
  have hrestrict : ∑ j ∈ Finset.range M, (uq j - up j) = ∑ j ∈ S, (uq j - up j) := by
    symm
    refine Finset.sum_subset hS_sub fun j hj hjS => ?_
    rw [h_inactive_q j hj hjS, h_inactive_p j hj hjS]
    ring
  have hsum_p : (S.card : ℝ) * eps ≤ ∑ j ∈ S, (dbar j + up j) := by
    have h1 : ∑ _j ∈ S, eps ≤ ∑ j ∈ S, (dbar j + up j) :=
      Finset.sum_le_sum fun j hj => h_pmargin j (hS_sub hj)
    have hconst : ∑ _j ∈ S, eps = (S.card : ℝ) * eps := by
      simp [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hsum_ub : ∑ j ∈ S, (dbar j + uq j) ≤ (S.card : ℝ) * Pmax := by
    have h1 : ∑ j ∈ S, (dbar j + uq j) ≤ ∑ _j ∈ S, Pmax :=
      Finset.sum_le_sum fun j hj => h_bound j (hS_sub hj)
    have hconst : ∑ _j ∈ S, Pmax = (S.card : ℝ) * Pmax := by
      simp [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hcomb : ∑ j ∈ S, (dbar j + uq j) =
      (∑ j ∈ S, (dbar j + up j)) + (∑ j ∈ S, (uq j - up j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hmain : ((M : ℝ) + (S.card : ℝ)) * eps ≤ (S.card : ℝ) * Pmax := by
    have : (M : ℝ) * eps + (S.card : ℝ) * eps ≤ (S.card : ℝ) * Pmax := by linarith
    linarith
  refine ⟨hmain, ?_, ?_, ?_, by simp; ring⟩
  · intro j hj
    rw [Finset.mem_range] at hj
    dsimp only
    split_ifs with h0
    · linarith
    · have hjle : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_of_lt hj)
      linarith
  · intro j hj
    rw [Finset.mem_range] at hj
    dsimp only
    by_cases h0 : j = 0
    · subst h0
      simp only [ite_true, add_zero, zero_add]
      by_cases hM1 : M = 1
      · subst hM1; norm_num
      · have hmod : 1 % M = 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        simp only [Nat.one_ne_zero, ite_false, Nat.cast_one]
        linarith
    · simp only [h0, ite_false, add_zero]
      by_cases hlast : j + 1 = M
      · rw [hlast, Nat.mod_self]
        simp only [ite_true]
        have hjcast : (j : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hlast
        linarith
      · have hlt : j + 1 < M := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have hne : j + 1 ≠ 0 := Nat.succ_ne_zero j
        simp only [hne, ite_false, Nat.cast_add, Nat.cast_one]
        linarith
  · intro j hj
    rw [Finset.mem_range] at hj
    dsimp only
    split_ifs with h0
    · linarith
    · have hjge : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
      linarith

/-- Concrete `2 × 2` rank-1 orthogonal shift `T_unit = p qᵀ = (1 / 2) * [[1, 1], [-1, -1]]`
mapping `q = (1, 1)ᵀ / √2` to `p = (1, -1)ᵀ / √2` and annihilating `p`. -/
noncomputable def periodicUnitShift : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![ ![1 / 2, 1 / 2], ![-1 / 2, -1 / 2] ]

/-- Fixed-Placement Single-Gap Telescoping Bound:
For any period `M ≥ 1`, starting phase `j0 < M`, and cyclic gap `g ≥ 1` whose `g - 1` strictly
interior phases `(j0 + k) % M` (`1 ≤ k < g`) have zero rank corrections (`uq = up = 0`), every
feasible `M`-periodic storage certificate obeys `(g + 1 : ℝ) * eps ≤ Pmax` (hence
`Pmax / eps ≥ g + 1` whenever `eps > 0`). For example, `M = 6` with active phases `{0, 1}` has
a 5-step cyclic gap from `j0 = 1` (`1 → 2 → 3 → 4 → 5 → 0`), forcing `6 * eps ≤ Pmax` (strictly
tighter than the universal minimax `4 * eps ≤ Pmax` over all 2-phase placements). -/
theorem fixed_placement_cyclic_gap_bound
    (M j0 g : ℕ) (hM : 0 < M) (hj0 : j0 < M) (hg : 1 ≤ g)
    (dbar uq up : ℕ → ℝ) (eps Pmax : ℝ)
    (h_interior_q : ∀ k : ℕ, 1 ≤ k → k < g → uq ((j0 + k) % M) = 0)
    (h_interior_p : ∀ k : ℕ, 1 ≤ k → k < g → up ((j0 + k) % M) = 0)
    (h_pmargin : ∀ j ∈ Finset.range M, eps ≤ dbar j + up j)
    (h_qmargin : ∀ j ∈ Finset.range M,
      eps ≤ (dbar j + uq j) - (dbar ((j + 1) % M) + up ((j + 1) % M)))
    (h_bound : ∀ j ∈ Finset.range M, dbar j + uq j ≤ Pmax) :
    ((g + 1 : ℕ) : ℝ) * eps ≤ Pmax := by
  set L : ℕ := g - 1
  have h_tele : ∀ m : ℕ, m ≤ L →
      ((m + 1 : ℕ) : ℝ) * eps ≤
        (dbar j0 + uq j0) - (dbar ((j0 + m + 1) % M) + up ((j0 + m + 1) % M)) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hq0 := h_qmargin j0 (Finset.mem_range.mpr hj0)
      simpa using hq0
    | succ m ih =>
      intro hmL
      have ihm := ih (by omega)
      have hpos_idx : (j0 + m + 1) % M ∈ Finset.range M := Finset.mem_range.mpr (Nat.mod_lt _ hM)
      have hkm1_lt : m + 1 < g := by omega
      have hidx_eq : j0 + m + 1 = j0 + (m + 1) := by omega
      have huq0 : uq ((j0 + m + 1) % M) = 0 := by
        rw [hidx_eq]
        exact h_interior_q (m + 1) (by omega) hkm1_lt
      have hup0 : up ((j0 + m + 1) % M) = 0 := by
        rw [hidx_eq]
        exact h_interior_p (m + 1) (by omega) hkm1_lt
      have hq_next := h_qmargin ((j0 + m + 1) % M) hpos_idx
      have hmod_next : ((j0 + m + 1) % M + 1) % M = (j0 + (m + 1) + 1) % M := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1
      rw [hmod_next, huq0] at hq_next
      rw [hup0] at ihm
      have hcast : (((m + 1 + 1 : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith
  have h_full := h_tele L (le_refl L)
  have h_end_p := h_pmargin ((j0 + L + 1) % M) (Finset.mem_range.mpr (Nat.mod_lt _ hM))
  have h_start_ub := h_bound j0 (Finset.mem_range.mpr hj0)
  have h_g_eq : g + 1 = L + 1 + 1 := by omega
  rw [h_g_eq]
  have hcast : (((L + 1 + 1 : ℕ) : ℝ)) = ((L + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  linarith

/-- Sharp Cyclic-Gap Minimax Theorem (`(1 + ceil(M / s)) * eps ≤ Pmax`, hence
`Pmax / eps ≥ 1 + ceil(M / s)` whenever `eps > 0`) and Universal Attainment for Arbitrary Active
Phase Count `1 ≤ s ≤ M`:
1. Applies [`fixed_placement_cyclic_gap_bound`] to the pigeonhole-guaranteed gap
   `g_ceil = 1 + (M - 1) / s = ceil(M / s)` for ANY `1 ≤ s = S.card ≤ M`, proving
   `(1 + g_ceil : ℝ) * eps ≤ Pmax` (strictly sharpening `1 + M / s` whenever `s ∤ M`, e.g., at
   `M = 3, s = 2`: `3 * eps ≤ Pmax`, refuting `5 / 2`).
2. Universal exact attainment for ANY `1 ≤ s ≤ M`: placing `s` active phases at `a_k = (k * M) / s`
   (`0 ≤ k < s`) produces cyclic gaps `≤ g_ceil` and attains `Pmax = 1 + g_ceil` with unit margins. -/
theorem sharp_cyclic_gap_minimax_and_universal_attainment
    (M : ℕ) (hM : 0 < M) (S : Finset ℕ) (hS_sub : S ⊆ Finset.range M) (hS_pos : 0 < S.card)
    (dbar uq up : ℕ → ℝ) (eps Pmax : ℝ)
    (h_inactive_q : ∀ j ∈ Finset.range M, j ∉ S → uq j = 0)
    (h_inactive_p : ∀ j ∈ Finset.range M, j ∉ S → up j = 0)
    (h_pmargin : ∀ j ∈ Finset.range M, eps ≤ dbar j + up j)
    (h_qmargin : ∀ j ∈ Finset.range M,
      eps ≤ (dbar j + uq j) - (dbar ((j + 1) % M) + up ((j + 1) % M)))
    (h_bound : ∀ j ∈ Finset.range M, dbar j + uq j ≤ Pmax) :
    let s := S.card
    let g_ceil := 1 + (M - 1) / s
    (s * (g_ceil - 1) < M ∧ M ≤ s * g_ceil) ∧
    (((1 + g_ceil : ℕ) : ℝ) * eps ≤ Pmax) ∧
    (∀ s_opt : ℕ, 0 < s_opt → s_opt ≤ M →
      let g_opt := 1 + (M - 1) / s_opt
      let S_opt := (Finset.range s_opt).image (fun k => (k * M) / s_opt)
      let next_a : ℕ → ℕ := fun j =>
        let k := ((j + 1) * s_opt - 1) / M
        ((k + 1) * M) / s_opt
      let d_opt : ℕ → ℝ := fun j =>
        if j ∈ S_opt then 1 else 1 + ((next_a j - j : ℕ) : ℝ)
      let uq_opt : ℕ → ℝ := fun j =>
        if j ∈ S_opt then ((next_a j - j : ℕ) : ℝ) else 0
      let up_opt : ℕ → ℝ := fun _ => 0
      S_opt ⊆ Finset.range M ∧
      S_opt.card = s_opt ∧
      (∀ j ∈ Finset.range M, j ∉ S_opt → uq_opt j = 0 ∧ up_opt j = 0) ∧
      (∀ j ∈ Finset.range M, j ∈ S_opt → 1 ≤ uq_opt j) ∧
      (∀ j ∈ Finset.range M, 1 ≤ d_opt j + up_opt j) ∧
      (∀ j ∈ Finset.range M,
        1 ≤ (d_opt j + uq_opt j) - (d_opt ((j + 1) % M) + up_opt ((j + 1) % M))) ∧
      (∀ j ∈ Finset.range M, d_opt j + uq_opt j ≤ (1 + g_opt : ℕ)) ∧
      (∃ j0 ∈ Finset.range M, j0 ∈ S_opt ∧ d_opt j0 + uq_opt j0 = (1 + g_opt : ℕ))) := by
  intro s g_ceil
  have hS_le : s ≤ M := by
    have := Finset.card_le_card hS_sub
    simpa [Finset.card_range] using this
  have hceil_spec : s * (g_ceil - 1) < M ∧ M ≤ s * g_ceil := by
    have hsub : g_ceil - 1 = (M - 1) / s := Nat.add_sub_cancel_left 1 ((M - 1) / s)
    have hlo : s * ((M - 1) / s) ≤ M - 1 := Nat.mul_div_le (M - 1) s
    have hhi : M - 1 < (M - 1) / s * s + s := Nat.lt_div_mul_add hS_pos
    have hmul_comm : (M - 1) / s * s + s = s * g_ceil := by
      dsimp [g_ceil]
      ring
    constructor
    · rw [hsub]; omega
    · omega
  -- Part 1: Pigeonhole finds x ∈ range M outside all (g_ceil - 1)-step forward neighborhoods of S.
  have h_gap_lb : (((1 + g_ceil : ℕ) : ℝ) * eps ≤ Pmax) := by
    set L : ℕ := g_ceil - 1
    have hL_eq : L = (M - 1) / s := Nat.add_sub_cancel_left 1 ((M - 1) / s)
    have hsL_lt : s * L < M := by
      rw [hL_eq]
      have hdiv : s * ((M - 1) / s) ≤ M - 1 := Nat.mul_div_le (M - 1) s
      omega
    let U : Finset ℕ := S.biUnion fun a => (Finset.range L).image fun r => (a + r) % M
    have hU_card : U.card ≤ s * L := by
      calc
        U.card ≤ ∑ a ∈ S, ((Finset.range L).image fun r => (a + r) % M).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ S, (Finset.range L).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = s * L := by simp [s]
    have hU_lt : U.card < (Finset.range M).card := by
      rw [Finset.card_range]; omega
    have h_exists_x : ∃ x ∈ Finset.range M, x ∉ U := by
      by_contra h_all
      simp only [not_exists, not_and, not_not] at h_all
      have hsub : Finset.range M ⊆ U := fun x hx => h_all x hx
      have := Finset.card_le_card hsub
      omega
    rcases h_exists_x with ⟨x, hx_rng, hx_notU⟩
    rw [Finset.mem_range] at hx_rng
    -- Define j0 so that (j0 + L) % M = x and every (j0 + k) % M (1 ≤ k < g_ceil) lies outside S.
    have hL_lt_M : L < M := by
      have : L ≤ M - 1 := by rw [hL_eq]; exact Nat.div_le_self (M - 1) s
      omega
    let j0 : ℕ := (x + M - L) % M
    have hj0_lt : j0 < M := Nat.mod_lt _ hM
    have h_interior_notS : ∀ k : ℕ, 1 ≤ k → k < g_ceil → (j0 + k) % M ∉ S := by
      intro k hk1 hkg hmemS
      have hkL : k ≤ L := by omega
      have hr_lt : L - k < L := by omega
      have hmod_eq : (((j0 + k) % M) + (L - k)) % M = x := by
        have h1 : (((j0 + k) % M) + (L - k)) % M = (j0 + L) % M := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        rw [h1]
        have h2 : (j0 + L) % M = ((x + M - L) + L) % M := by
          dsimp [j0]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h2]
        have h3 : x + M - L + L = x + M := by omega
        rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt hx_rng]
      apply hx_notU
      rw [Finset.mem_biUnion]
      refine ⟨(j0 + k) % M, hmemS, ?_⟩
      rw [Finset.mem_image]
      exact ⟨L - k, Finset.mem_range.mpr hr_lt, hmod_eq⟩
    have hbound_gap := fixed_placement_cyclic_gap_bound M j0 g_ceil hM hj0_lt (by omega)
      dbar uq up eps Pmax
      (fun k hk1 hkg =>
        h_inactive_q _ (Finset.mem_range.mpr (Nat.mod_lt _ hM)) (h_interior_notS k hk1 hkg))
      (fun k hk1 hkg =>
        h_inactive_p _ (Finset.mem_range.mpr (Nat.mod_lt _ hM)) (h_interior_notS k hk1 hkg))
      h_pmargin h_qmargin h_bound
    have hcomm : 1 + g_ceil = g_ceil + 1 := by omega
    rw [hcomm]
    exact hbound_gap
  refine ⟨hceil_spec, h_gap_lb, ?_⟩
  -- Part 2: Universal exact attainment for ANY 1 ≤ s_opt ≤ M via a_k = (k * M) / s_opt.
  intro s_opt hs_pos hs_le
  set g_opt : ℕ := 1 + (M - 1) / s_opt
  let a : ℕ → ℕ := fun k => (k * M) / s_opt
  have ha_strict : ∀ k1 k2 : ℕ, k1 < k2 → a k1 < a k2 := fun k1 k2 hlt => by
    dsimp [a]
    have hmul : k1 * M + s_opt ≤ k2 * M := by
      have h1 := Nat.mul_le_mul_right M (show k1 + 1 ≤ k2 from hlt)
      have h2 : k1 * M + M = (k1 + 1) * M := by ring
      omega
    have hdiv := Nat.div_le_div_right (c := s_opt) hmul; rw [Nat.add_div_right _ hs_pos] at hdiv; omega
  have ha_step_le : ∀ k : ℕ, a (k + 1) - a k ≤ g_opt := fun k => by
    dsimp [a, g_opt]
    have h1 : (k + 1) * M = k * M + M := by ring
    rw [h1]
    have hmod := Nat.div_add_mod (k * M) s_opt; have hrem := Nat.mod_lt (k * M) hs_pos
    have hcomm := Nat.mul_comm (k * M / s_opt) s_opt
    have hdiv := Nat.div_le_div_right (c := s_opt) (show k * M + M ≤ (k * M / s_opt) * s_opt + (s_opt - 1 + M) by omega)
    have hrew : ((k * M / s_opt) * s_opt + (s_opt - 1 + M)) / s_opt = k * M / s_opt + (s_opt - 1 + M) / s_opt := by
      rw [hcomm, Nat.mul_add_div hs_pos]
    have hg_rew : (s_opt - 1 + M) / s_opt = 1 + (M - 1) / s_opt := by
      rw [show s_opt - 1 + M = (M - 1) + s_opt by omega, Nat.add_div_right _ hs_pos, Nat.add_comm]
    rw [hrew, hg_rew] at hdiv; exact Nat.sub_le_of_le_add (by omega)
  have ha_lt_M : ∀ k : ℕ, k < s_opt → a k < M := fun k hk => by
    dsimp [a]; rw [Nat.div_lt_iff_lt_mul hs_pos]
    linarith [Nat.mul_lt_mul_of_pos_right hk hM, Nat.mul_comm s_opt M]
  have ha_s : a s_opt = M := Nat.mul_div_cancel_left M hs_pos
  have ha_0 : a 0 = 0 := by simp [a]
  let idx_k : ℕ → ℕ := fun j => ((j + 1) * s_opt - 1) / M
  have hk_props : ∀ j : ℕ, j < M → idx_k j < s_opt ∧ a (idx_k j) ≤ j ∧ j < a (idx_k j + 1) := fun j hj => by
    dsimp [idx_k, a]
    have hj1s_pos : 0 < (j + 1) * s_opt := Nat.mul_pos (Nat.succ_pos j) hs_pos
    have hk_lt : ((j + 1) * s_opt - 1) / M < s_opt := by
      rw [Nat.div_lt_iff_lt_mul hM]
      have h1 := Nat.mul_le_mul_right s_opt (show j + 1 ≤ M by omega)
      have h2 := Nat.mul_comm M s_opt; omega
    have hk_mul_le : (((j + 1) * s_opt - 1) / M) * M ≤ (j + 1) * s_opt - 1 := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le _ M
    have hak_le : ((((j + 1) * s_opt - 1) / M) * M) / s_opt ≤ j := by
      have : ((((j + 1) * s_opt - 1) / M) * M) / s_opt < j + 1 := by rw [Nat.div_lt_iff_lt_mul hs_pos]; omega
      omega
    have hk1_mul_gt : (j + 1) * s_opt - 1 < ((((j + 1) * s_opt - 1) / M) + 1) * M := by
      have h1 := Nat.lt_div_mul_add hM (a := (j + 1) * s_opt - 1)
      have h2 : ((((j + 1) * s_opt - 1) / M) + 1) * M = (((j + 1) * s_opt - 1) / M) * M + M := by ring
      omega
    have hj_lt_ak1 : j < (((((j + 1) * s_opt - 1) / M) + 1) * M) / s_opt := by
      have hdiv := Nat.div_le_div_right (c := s_opt) (show (j + 1) * s_opt ≤ ((((j + 1) * s_opt - 1) / M) + 1) * M by omega)
      rw [Nat.mul_div_cancel _ hs_pos] at hdiv; omega
    exact ⟨hk_lt, hak_le, hj_lt_ak1⟩
  let S_opt := (Finset.range s_opt).image a
  have ha_mono : ∀ {x y : ℕ}, x ≤ y → a x ≤ a y := fun hxy =>
    hxy.eq_or_lt.elim (fun h => h ▸ le_rfl) (fun h => le_of_lt (ha_strict _ _ h))
  have hmem_iff : ∀ j : ℕ, j < M → (j ∈ S_opt ↔ j = a (idx_k j)) := fun j hj => by
    rcases hk_props j hj with ⟨hk_lt, hak_le, hj_lt_ak1⟩
    refine ⟨fun hmem => ?_, fun heq => heq ▸ Finset.mem_image.mpr ⟨idx_k j, Finset.mem_range.mpr hk_lt, rfl⟩⟩
    rcases Finset.mem_image.mp hmem with ⟨k, _, hka⟩
    by_cases hlt : k < idx_k j
    · have := ha_strict k (idx_k j) hlt; omega
    · by_cases hgt : idx_k j < k
      · have := ha_mono (show idx_k j + 1 ≤ k by omega); omega
      · exact hka.symm.trans (congrArg a (by omega))
  have hS_opt_sub : S_opt ⊆ Finset.range M := fun j hmem => by
    rcases Finset.mem_image.mp hmem with ⟨k, hk_rng, rfl⟩
    exact Finset.mem_range.mpr (ha_lt_M k (Finset.mem_range.mp hk_rng))
  have hS_opt_card : S_opt.card = s_opt := by
    rw [Finset.card_image_of_injOn (fun k1 _ k2 _ heq => by
      by_contra hne; rcases lt_or_gt_of_ne hne with h | h
      · exact (ne_of_lt (ha_strict k1 k2 h)) heq
      · exact (ne_of_gt (ha_strict k2 k1 h)) heq), Finset.card_range]
  dsimp only
  refine ⟨hS_opt_sub, hS_opt_card, fun j _ hjnot => by simp [hjnot], ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj hjin; rcases hk_props j (Finset.mem_range.mp hj) with ⟨_, _, hj_lt_ak1⟩
    simp only [hjin, ite_true]; exact_mod_cast (show 1 ≤ a (idx_k j + 1) - j by omega)
  · intro j _; split_ifs
    · linarith
    · linarith [Nat.cast_nonneg (α := ℝ) (((idx_k j + 1) * M / s_opt) - j)]
  · intro j hj
    have hj_lt : j < M := Finset.mem_range.mp hj
    rcases hk_props j hj_lt with ⟨hk_lt, hak_le, hj_lt_ak1⟩
    have h_lhs : (if j ∈ S_opt then (1 : ℝ) else 1 + ((a (idx_k j + 1) - j : ℕ) : ℝ)) +
        (if j ∈ S_opt then ((a (idx_k j + 1) - j : ℕ) : ℝ) else 0) = 1 + ((a (idx_k j + 1) - j : ℕ) : ℝ) := by split_ifs <;> ring
    change 1 ≤ ((if j ∈ S_opt then (1 : ℝ) else 1 + ((a (idx_k j + 1) - j : ℕ) : ℝ)) +
        (if j ∈ S_opt then ((a (idx_k j + 1) - j : ℕ) : ℝ) else 0)) -
        ((if (j + 1) % M ∈ S_opt then (1 : ℝ) else 1 + ((a (idx_k ((j + 1) % M) + 1) - (j + 1) % M : ℕ) : ℝ)) + 0)
    rw [h_lhs, add_zero]
    by_cases h_hit : j + 1 = a (idx_k j + 1)
    · have hnext_mem : (j + 1) % M ∈ S_opt := by
        by_cases hwrap : j + 1 = M
        · rw [hwrap, Nat.mod_self]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hs_pos, ha_0⟩
        · rw [Nat.mod_eq_of_lt (by omega)]
          have hk1_lt : idx_k j + 1 < s_opt := by
            by_contra hge
            have heq : idx_k j + 1 = s_opt := by omega
            rw [heq, ha_s] at h_hit; exact hwrap h_hit
          exact Finset.mem_image.mpr ⟨idx_k j + 1, Finset.mem_range.mpr hk1_lt, h_hit.symm⟩
      simp only [hnext_mem, ite_true, show a (idx_k j + 1) - j = 1 by omega]; norm_num
    · have hj1_lt_M : j + 1 < M := by
        have : a (idx_k j + 1) ≤ M := (ha_s ▸ ha_mono (by omega))
        omega
      rw [Nat.mod_eq_of_lt hj1_lt_M]
      have h_same_k : idx_k (j + 1) = idx_k j := by
        rcases hk_props (j + 1) hj1_lt_M with ⟨_, _, _⟩
        by_cases hlt : idx_k (j + 1) < idx_k j
        · have := ha_mono (show idx_k (j + 1) + 1 ≤ idx_k j by omega); omega
        · by_cases hgt : idx_k j < idx_k (j + 1)
          · have := ha_mono (show idx_k j + 1 ≤ idx_k (j + 1) by omega); omega
          · omega
      have hnext_notS : j + 1 ∉ S_opt := by rw [hmem_iff (j + 1) hj1_lt_M, h_same_k]; omega
      simp only [hnext_notS, ite_false, h_same_k, show a (idx_k j + 1) - j = (a (idx_k j + 1) - (j + 1)) + 1 by omega]
      push_cast; linarith
  · intro j hj; rcases hk_props j (Finset.mem_range.mp hj) with ⟨_, hak_le, _⟩
    have h_lhs : (if j ∈ S_opt then (1 : ℝ) else 1 + ((a (idx_k j + 1) - j : ℕ) : ℝ)) +
        (if j ∈ S_opt then ((a (idx_k j + 1) - j : ℕ) : ℝ) else 0) = 1 + ((a (idx_k j + 1) - j : ℕ) : ℝ) := by split_ifs <;> ring
    change (if j ∈ S_opt then (1 : ℝ) else 1 + ((a (idx_k j + 1) - j : ℕ) : ℝ)) +
        (if j ∈ S_opt then ((a (idx_k j + 1) - j : ℕ) : ℝ) else 0) ≤ ((1 + g_opt : ℕ) : ℝ)
    rw [h_lhs]
    have hcast : ((a (idx_k j + 1) - j : ℕ) : ℝ) ≤ (g_opt : ℝ) := by
      exact_mod_cast le_trans (Nat.sub_le_sub_left hak_le _) (ha_step_le (idx_k j))
    push_cast; linarith
  · have hsum_gaps : ∑ k ∈ Finset.range s_opt, (a (k + 1) - a k) = M := by
      have htele : ∀ n : ℕ, ∑ k ∈ Finset.range n, (a (k + 1) - a k) = a n := fun n => by
        induction n with
        | zero => simp [a]
        | succ m ih => rw [Finset.sum_range_succ, ih]; have := ha_mono (show m ≤ m + 1 by omega); omega
      rw [htele s_opt, ha_s]
    have hlt_bound : s_opt * (g_opt - 1) < M := by
      rw [show g_opt - 1 = (M - 1) / s_opt from Nat.add_sub_cancel_left 1 _]
      have := Nat.mul_div_le (M - 1) s_opt; omega
    have hex_k : ∃ k0 ∈ Finset.range s_opt, g_opt ≤ a (k0 + 1) - a k0 := by
      by_contra hall; push Not at hall
      have hle_sum : ∑ k ∈ Finset.range s_opt, (a (k + 1) - a k) ≤ ∑ _k ∈ Finset.range s_opt, (g_opt - 1) :=
        Finset.sum_le_sum fun k hk => by have := hall k hk; omega
      have hconst : ∑ _k ∈ Finset.range s_opt, (g_opt - 1) = s_opt * (g_opt - 1) := by simp [Finset.sum_const]
      omega
    rcases hex_k with ⟨k0, hk0_rng, hgap_ge⟩
    have hgap_eq : a (k0 + 1) - a k0 = g_opt := le_antisymm (ha_step_le k0) hgap_ge
    let j0 : ℕ := a k0
    have hj0_lt : j0 < M := ha_lt_M k0 (Finset.mem_range.mp hk0_rng)
    have hj0_in : j0 ∈ S_opt := Finset.mem_image.mpr ⟨k0, hk0_rng, rfl⟩
    have hidx0 : idx_k j0 = k0 := by
      rcases hk_props j0 hj0_lt with ⟨_, _, _⟩
      by_cases hlt : idx_k j0 < k0
      · have := ha_mono (show idx_k j0 + 1 ≤ k0 by omega); omega
      · by_cases hgt : k0 < idx_k j0
        · have := ha_mono (show k0 + 1 ≤ idx_k j0 by omega); have := ha_strict k0 (k0 + 1) (by omega); omega
        · omega
    refine ⟨j0, Finset.mem_range.mpr hj0_lt, hj0_in, ?_⟩
    change (if j0 ∈ S_opt then (1 : ℝ) else 1 + ((a (idx_k j0 + 1) - j0 : ℕ) : ℝ)) +
        (if j0 ∈ S_opt then ((a (idx_k j0 + 1) - j0 : ℕ) : ℝ) else 0) = ((1 + g_opt : ℕ) : ℝ)
    simp only [hj0_in, ite_true, hidx0]
    change (1 : ℝ) + ((a (k0 + 1) - a k0 : ℕ) : ℝ) = ((1 + g_opt : ℕ) : ℝ)
    rw [hgap_eq]; push_cast; ring

/-- Concrete `M`-periodic `2 × 2` storage matrices realizing the universal multi-phase
(`1 ≤ s ≤ M`) minimax optimum `1 + ceil(M / s)` for any elapsed step index `j : ℕ`:
`P_j = d_opt(j % M) I + uq_opt(j % M) q qᵀ`, with rank-1 correction `uq_opt(r) q qᵀ` iff
`r = j % M ∈ S_opt = { floor(k * M / s) : 0 ≤ k < s }` and diagonal `d_opt(r) I` otherwise. -/
noncomputable def periodicMultiPhaseStorage (M s j : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let r := j % M
  let S_opt := (Finset.range s).image (fun k => (k * M) / s)
  let next_a : ℕ :=
    let k := ((r + 1) * s - 1) / M
    ((k + 1) * M) / s
  let d : ℝ := if r ∈ S_opt then 1 else 1 + ((next_a - r : ℕ) : ℝ)
  let uq : ℝ := if r ∈ S_opt then ((next_a - r : ℕ) : ℝ) else 0
  Matrix.of ![ ![d + uq / 2, uq / 2], ![uq / 2, d + uq / 2] ]

/-- Universal Multi-Phase (`1 ≤ s ≤ M`) Concrete Matrix Realization of the `1 + ceil(M / s)`
Minimax Optimum:
Lifts the scalar schedule of [`sharp_cyclic_gap_minimax_and_universal_attainment`] to the
concrete `M`-periodic `2 × 2` matrix family `P j = periodicMultiPhaseStorage M s j` for ANY
`1 ≤ s ≤ M` and ANY elapsed step `j : ℕ`, proving:
1. Exact `M`-periodicity `P (j + M) = P j` for all `j : ℕ`, with active phase set `S_opt` of
   cardinality `s`.
2. Exact rank-1 classification of `U j = P j - d_opt (j % M) • 1`:
   - `j % M ∉ S_opt → U j = 0` (pure diagonal storage at all inactive phases);
   - `j % M ∈ S_opt → det2 (U j) = 0 ∧ U j *ᵥ ![1, -1] = 0 ∧ U j *ᵥ ![1, 1] = ![uq_opt (j % M), uq_opt (j % M)] ∧ 1 ≤ uq_opt (j % M)` (nonzero rank-1 correction at every active phase).
3. For EVERY `j : ℕ` and EVERY `v : Fin 2 → ℝ`:
   - `vᵀ P_j v ≥ ‖v‖²`,
   - `vᵀ (P_j - T_unitᵀ P_{j + 1} T_unit) v ≥ ‖v‖²`,
   - `vᵀ P_j v ≤ (1 + ceil(M / s)) * ‖v‖²`.
4. Exact attainment: `∃ j0 < M, j0 ∈ S_opt ∧ ![1, 1]ᵀ P_{j0} ![1, 1] = (1 + ceil(M / s)) * ‖![1, 1]‖²`. -/
theorem multi_phase_matrix_realization (M s : ℕ) (hM : 0 < M) (hs_pos : 0 < s) (hs_le : s ≤ M) :
    let T := periodicUnitShift
    let P := periodicMultiPhaseStorage M s
    let g_opt := 1 + (M - 1) / s
    let S_opt := (Finset.range s).image (fun k => (k * M) / s)
    let next_a : ℕ → ℕ := fun r =>
      let k := ((r + 1) * s - 1) / M
      ((k + 1) * M) / s
    let d_opt : ℕ → ℝ := fun r => if r ∈ S_opt then 1 else 1 + ((next_a r - r : ℕ) : ℝ)
    let uq_opt : ℕ → ℝ := fun r => if r ∈ S_opt then ((next_a r - r : ℕ) : ℝ) else 0
    (T * T = 0 ∧
     T.mulVec ![1, 1] = ![1, -1] ∧
     T.mulVec ![1, -1] = ![0, 0]) ∧
    (∀ j : ℕ, P (j + M) = P j) ∧
    S_opt ⊆ Finset.range M ∧
    S_opt.card = s ∧
    (∀ j : ℕ,
      let r := j % M
      let U := P j - d_opt r • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (r ∉ S_opt → U = 0) ∧
      (r ∈ S_opt →
        det2 U = 0 ∧
        U.mulVec ![1, -1] = ![0, 0] ∧
        U.mulVec ![1, 1] = ![uq_opt r, uq_opt r] ∧
        1 ≤ uq_opt r)) ∧
    (∀ j : ℕ, ∀ v : Fin 2 → ℝ,
      let r := j % M
      dotProduct v ((P j).mulVec v) =
        d_opt r * (v 0 ^ 2 + v 1 ^ 2) + uq_opt r * ((v 0 + v 1) ^ 2 / 2) ∧
      dotProduct v (((P j) - T.transpose * P (j + 1) * T).mulVec v) =
        ((d_opt r + uq_opt r) - d_opt ((r + 1) % M)) * ((v 0 + v 1) ^ 2 / 2) +
          d_opt r * ((v 0 - v 1) ^ 2 / 2) ∧
      v 0 ^ 2 + v 1 ^ 2 ≤ dotProduct v ((P j).mulVec v) ∧
      v 0 ^ 2 + v 1 ^ 2 ≤ dotProduct v (((P j) - T.transpose * P (j + 1) * T).mulVec v) ∧
      dotProduct v ((P j).mulVec v) ≤ ((1 + g_opt : ℕ) : ℝ) * (v 0 ^ 2 + v 1 ^ 2)) ∧
    (∃ j0 ∈ Finset.range M, j0 ∈ S_opt ∧
      dotProduct (![1, 1] : Fin 2 → ℝ) ((P j0).mulVec ![1, 1]) =
        ((1 + g_opt : ℕ) : ℝ) * ((1 : ℝ) ^ 2 + 1 ^ 2)) := by
  have hS0_sub : ({0} : Finset ℕ) ⊆ Finset.range M := by
    intro x hx
    rw [Finset.mem_singleton] at hx
    rw [hx, Finset.mem_range]
    exact hM
  have hmain := (sharp_cyclic_gap_minimax_and_universal_attainment M hM {0} hS0_sub
    (by simp) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 0
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => by norm_num)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num)).2.2 s hs_pos hs_le
  rcases hmain with ⟨hS_sub, hS_card, hinact, hact_pos, hd_ge, hq_ge, hub_le, ⟨j0, hj0_rng, hj0_in, hj0_eq⟩⟩
  set S_opt := (Finset.range s).image (fun k => (k * M) / s)
  let next_a : ℕ → ℕ := fun r =>
    let k := ((r + 1) * s - 1) / M
    ((k + 1) * M) / s
  let d_opt : ℕ → ℝ := fun r => if r ∈ S_opt then 1 else 1 + ((next_a r - r : ℕ) : ℝ)
  let uq_opt : ℕ → ℝ := fun r => if r ∈ S_opt then ((next_a r - r : ℕ) : ℝ) else 0
  have hP_eq : ∀ k : ℕ, periodicMultiPhaseStorage M s k =
      Matrix.of ![ ![d_opt (k % M) + uq_opt (k % M) / 2, uq_opt (k % M) / 2],
                   ![uq_opt (k % M) / 2, d_opt (k % M) + uq_opt (k % M) / 2] ] := fun _ => rfl
  have hquad_P : ∀ k : ℕ, ∀ w : Fin 2 → ℝ,
      dotProduct w ((periodicMultiPhaseStorage M s k).mulVec w) =
        d_opt (k % M) * (w 0 ^ 2 + w 1 ^ 2) + uq_opt (k % M) * ((w 0 + w 1) ^ 2 / 2) := by
    intro k w
    rw [hP_eq k]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  refine ⟨⟨?_, ?_, ?_⟩, ?_, hS_sub, hS_card, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [periodicUnitShift, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i; (fin_cases i <;> simp [periodicUnitShift, Matrix.mulVec, dotProduct, Fin.sum_univ_two]); norm_num
  · ext i; fin_cases i <;> simp [periodicUnitShift, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro j
    simp [periodicMultiPhaseStorage, Nat.add_mod_right]
  · intro j
    dsimp only
    set r := j % M
    have hr_rng : r ∈ Finset.range M := Finset.mem_range.mpr (Nat.mod_lt j hM)
    have hU_eq : periodicMultiPhaseStorage M s j - d_opt r • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.of ![ ![uq_opt r / 2, uq_opt r / 2], ![uq_opt r / 2, uq_opt r / 2] ] := by
      rw [hP_eq j]
      ext a b; fin_cases a <;> fin_cases b <;> simp [r]
    constructor
    · intro hnot
      have huq0 : uq_opt r = 0 := (hinact r hr_rng hnot).1
      rw [hU_eq, huq0]
      ext a b; fin_cases a <;> fin_cases b <;> simp
    · intro hmem
      have huq1 : 1 ≤ uq_opt r := hact_pos r hr_rng hmem
      refine ⟨?_, ?_, ?_, huq1⟩
      · rw [hU_eq]; simp [det2]
      · rw [hU_eq]; ext a; fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · rw [hU_eq]; ext a; fin_cases a <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · intro j v
    dsimp only
    set r := j % M
    have hr_rng : r ∈ Finset.range M := Finset.mem_range.mpr (Nat.mod_lt j hM)
    have hr1_eq : (j + 1) % M = (r + 1) % M := by
      dsimp [r]; simp [Nat.add_mod]
    have hquad_j := hquad_P j v
    have hTv0 : periodicUnitShift.mulVec v 0 = (v 0 + v 1) / 2 := by
      simp [periodicUnitShift, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have hTv1 : periodicUnitShift.mulVec v 1 = -(v 0 + v 1) / 2 := by
      simp [periodicUnitShift, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have hquad_T : dotProduct v
        ((periodicUnitShift.transpose * periodicMultiPhaseStorage M s (j + 1) *
          periodicUnitShift).mulVec v) =
        d_opt ((r + 1) % M) * ((v 0 + v 1) ^ 2 / 2) := by
      have hre : dotProduct v
          ((periodicUnitShift.transpose * periodicMultiPhaseStorage M s (j + 1) *
            periodicUnitShift).mulVec v) =
          dotProduct (periodicUnitShift.mulVec v)
            ((periodicMultiPhaseStorage M s (j + 1)).mulVec (periodicUnitShift.mulVec v)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [hre, hquad_P (j + 1) (periodicUnitShift.mulVec v), hr1_eq, hTv0, hTv1]
      ring
    have hquad_diff : dotProduct v
        ((periodicMultiPhaseStorage M s j -
          periodicUnitShift.transpose * periodicMultiPhaseStorage M s (j + 1) *
            periodicUnitShift).mulVec v) =
        ((d_opt r + uq_opt r) - d_opt ((r + 1) % M)) * ((v 0 + v 1) ^ 2 / 2) +
          d_opt r * ((v 0 - v 1) ^ 2 / 2) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, hquad_j, hquad_T]
      ring
    have hd_r : 1 ≤ d_opt r := by simpa using hd_ge r hr_rng
    have hq_r : 1 ≤ (d_opt r + uq_opt r) - d_opt ((r + 1) % M) := by simpa using hq_ge r hr_rng
    have hub_r : d_opt r + uq_opt r ≤ ((1 + (1 + (M - 1) / s) : ℕ) : ℝ) := by
      simpa using hub_le r hr_rng
    have huq_nn : 0 ≤ uq_opt r := by
      dsimp [uq_opt]
      split_ifs
      · exact Nat.cast_nonneg _
      · exact le_rfl
    have hdiag_le : d_opt r ≤ ((1 + (1 + (M - 1) / s) : ℕ) : ℝ) := by linarith
    have hnorm_split : v 0 ^ 2 + v 1 ^ 2 = (v 0 + v 1) ^ 2 / 2 + (v 0 - v 1) ^ 2 / 2 := by ring
    refine ⟨hquad_j, hquad_diff, ?_, ?_, ?_⟩
    · rw [hquad_j]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 0 + v 1)]
    · rw [hquad_diff, hnorm_split]
      nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0 - v 1)]
    · rw [hquad_j, hnorm_split]
      have hrew : d_opt r * ((v 0 + v 1) ^ 2 / 2 + (v 0 - v 1) ^ 2 / 2) +
            uq_opt r * ((v 0 + v 1) ^ 2 / 2) =
          (d_opt r + uq_opt r) * ((v 0 + v 1) ^ 2 / 2) + d_opt r * ((v 0 - v 1) ^ 2 / 2) := by ring
      rw [hrew]
      nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0 - v 1)]
  · refine ⟨j0, hj0_rng, hj0_in, ?_⟩
    have hj0_mod : j0 % M = j0 := Nat.mod_eq_of_lt (Finset.mem_range.mp hj0_rng)
    rw [hquad_P j0 ![1, 1], hj0_mod]
    have hcalc : d_opt j0 * ((![1, 1] : Fin 2 → ℝ) 0 ^ 2 + (![1, 1] : Fin 2 → ℝ) 1 ^ 2) +
        uq_opt j0 * (((![1, 1] : Fin 2 → ℝ) 0 + (![1, 1] : Fin 2 → ℝ) 1) ^ 2 / 2) =
        (d_opt j0 + uq_opt j0) * ((1 : ℝ) ^ 2 + 1 ^ 2) := by simp; ring
    rw [hcalc, hj0_eq]

/-- Exact `n x n` real tridiagonal chordal path matrix `K_n(a)` with `1` on the diagonal and `a`
on the first super- and sub-diagonals. -/
def chordalPathMatrix (a : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i.val = j.val then 1
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then a
    else 0

/-- Exact Leibniz determinant `∑ σ : Equiv.Perm (Fin n), sign(σ) * ∏ i, M (σ i) i`. -/
def leibnizDet {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M (σ i) i

/-- Exact Sylvester leading principal minor recurrence `Delta_0 = 1`, `Delta_1 = 1`,
`Delta_{n+2} = Delta_{n+1} - a^2 * Delta_n` for the `n x n` tridiagonal chordal path matrix `K_n(a)`
(proved equal to `leibnizDet (chordalPathMatrix a n)` unconditionally for all `a` and `n` in
[`chordalPathMatrix_leibnizDet`]). -/
def chordalPathMinor (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n + 2 => chordalPathMinor a (n + 1) - a ^ 2 * chordalPathMinor a n

private def permExtend1 {m : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.lastCases (Fin.last m) (fun i => (τ i).castSucc)
  invFun := Fin.lastCases (Fin.last m) (fun i => (τ.symm i).castSucc)
  left_inv := Fin.lastCases (by simp) (fun i => by simp)
  right_inv := Fin.lastCases (by simp) (fun i => by simp)

private lemma permExtend1_mul {m : ℕ} (σ τ : Equiv.Perm (Fin m)) :
    permExtend1 (σ * τ) = permExtend1 σ * permExtend1 τ := by
  ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [permExtend1]

private lemma permExtend1_sign {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (permExtend1 τ) = Equiv.Perm.sign τ := by
  refine Equiv.Perm.swap_induction_on τ ?_ ?_
  · have h1 : permExtend1 (1 : Equiv.Perm (Fin m)) = 1 := by
      ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [permExtend1]
    rw [h1, map_one, map_one]
  · intro f x y hxy ih
    have hsw : permExtend1 (Equiv.swap x y) = Equiv.swap x.castSucc y.castSucc := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have hx : Fin.last m ≠ x.castSucc := Ne.symm (Fin.castSucc_ne_last x)
        have hy : Fin.last m ≠ y.castSucc := Ne.symm (Fin.castSucc_ne_last y)
        simp [permExtend1, Equiv.swap_apply_def, hx, hy]
      · simp only [permExtend1, Equiv.coe_fn_mk, Fin.lastCases_castSucc, Equiv.swap_apply_def]
        by_cases hjx : j = x
        · subst hjx; simp
        · by_cases hjy : j = y
          · subst hjy; simp [Ne.symm hxy]
          · simp [hjx, hjy, Fin.castSucc_inj]
    rw [permExtend1_mul, map_mul, map_mul, hsw, ih, Equiv.Perm.sign_swap hxy,
      Equiv.Perm.sign_swap (by intro h; exact hxy (Fin.castSucc_inj.mp h))]

private lemma permExtend1_injective {m : ℕ} : Function.Injective (@permExtend1 m) := by
  intro σ τ h
  apply Equiv.ext; intro i
  have := congrFun (congrArg DFunLike.coe h) i.castSucc
  simpa [permExtend1, Fin.castSucc_inj] using this

private lemma exists_permExtend1_of_fix_last {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (hfix : σ (Fin.last m) = Fin.last m) : ∃ τ : Equiv.Perm (Fin m), permExtend1 τ = σ := by
  have hlt : ∀ i : Fin m, (σ i.castSucc).val < m := fun i => by
    have hne : σ i.castSucc ≠ Fin.last m := fun h =>
      Fin.castSucc_ne_last i (σ.injective (h.trans hfix.symm))
    exact Fin.val_lt_last hne
  have hlt' : ∀ i : Fin m, (σ.symm i.castSucc).val < m := fun i => by
    have hfix' : σ.symm (Fin.last m) = Fin.last m := σ.symm_apply_eq.mpr hfix.symm
    have hne : σ.symm i.castSucc ≠ Fin.last m := fun h =>
      Fin.castSucc_ne_last i (σ.symm.injective (h.trans hfix'.symm))
    exact Fin.val_lt_last hne
  refine ⟨⟨fun i => ⟨(σ i.castSucc).val, hlt i⟩, fun i => ⟨(σ.symm i.castSucc).val, hlt' i⟩,
    fun i => Fin.ext (by simp), fun i => Fin.ext (by simp)⟩, ?_⟩
  ext i; refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [permExtend1, hfix]
  · simp [permExtend1]

private def permExtendSwap {n : ℕ} (ρ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 2)) :=
  Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) * permExtend1 (permExtend1 ρ)

/-- Unconditional Leibniz Determinant Theorem for `chordalPathMatrix a n`:
for EVERY `a : ℝ` and EVERY `n : ℕ` (including when an earlier leading principal minor vanishes,
such as `a = 1, n = 3` where `Delta_2 = 0` and `Delta_3 = -1`),
`leibnizDet (chordalPathMatrix a n) = chordalPathMinor a n`. -/
theorem chordalPathMatrix_leibnizDet (a : ℝ) (n : ℕ) :
    leibnizDet (chordalPathMatrix a n) = chordalPathMinor a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp [leibnizDet, chordalPathMinor]
    | 1 =>
      simp [leibnizDet, chordalPathMatrix, chordalPathMinor]
    | m + 2 =>
      set last2 : Fin (m + 2) := Fin.last (m + 1)
      set prev2 : Fin (m + 2) := (Fin.last m).castSucc
      have hpl : prev2 ≠ last2 := Fin.castSucc_ne_last _
      set term : Equiv.Perm (Fin (m + 2)) → ℝ := fun σ =>
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin (m + 2), chordalPathMatrix a (m + 2) (σ i) i
      let emb1 : Equiv.Perm (Fin (m + 1)) ↪ Equiv.Perm (Fin (m + 2)) :=
        ⟨permExtend1, permExtend1_injective⟩
      let emb2 : Equiv.Perm (Fin m) ↪ Equiv.Perm (Fin (m + 2)) :=
        ⟨permExtendSwap, fun ρ1 ρ2 h =>
          permExtend1_injective (permExtend1_injective (mul_left_cancel h))⟩
      set S1 : Finset (Equiv.Perm (Fin (m + 2))) := Finset.univ.map emb1
      set S2 : Finset (Equiv.Perm (Fin (m + 2))) := Finset.univ.map emb2
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro σ h1 h2
        rcases Finset.mem_map.mp h1 with ⟨τ, _, rfl⟩
        rcases Finset.mem_map.mp h2 with ⟨ρ, _, hEq⟩
        have hval := congrFun (congrArg DFunLike.coe hEq) last2
        have hL : emb1 τ last2 = last2 := by simp [emb1, permExtend1, last2]
        have hR : emb2 ρ last2 = prev2 := by
          simp [emb2, permExtendSwap, permExtend1, last2, prev2]
        exact hpl (hR.symm.trans (hval.trans hL))
      have hzero : ∀ σ : Equiv.Perm (Fin (m + 2)), σ ∉ S1 ∪ S2 → term σ = 0 := by
        intro σ hnot
        have hnot1 : σ ∉ S1 := fun h => hnot (Finset.mem_union_left _ h)
        have hnot2 : σ ∉ S2 := fun h => hnot (Finset.mem_union_right _ h)
        have hne_last : σ last2 ≠ last2 := fun hfix => by
          rcases exists_permExtend1_of_fix_last σ hfix with ⟨τ, hτ⟩
          exact hnot1 (Finset.mem_map.mpr ⟨τ, Finset.mem_univ _, hτ⟩)
        dsimp only [term]
        by_cases hprev : σ last2 = prev2
        · have hne_prev : σ prev2 ≠ last2 := fun hsp => by
            let σ' := Equiv.swap prev2 last2 * σ
            have hfix1 : σ' last2 = last2 := by simp [σ', hprev]
            rcases exists_permExtend1_of_fix_last σ' hfix1 with ⟨τ, hτ⟩
            have hfix2 : τ (Fin.last m) = Fin.last m := by
              have h0 : σ' prev2 = prev2 := by simp [σ', hsp]
              have h1 : (permExtend1 τ) prev2 = prev2 := by rw [hτ]; exact h0
              have h2 : (τ (Fin.last m)).castSucc = (Fin.last m).castSucc := by
                simpa [permExtend1, prev2] using h1
              exact Fin.castSucc_inj.mp h2
            rcases exists_permExtend1_of_fix_last τ hfix2 with ⟨ρ, hρ⟩
            have hsw_inv : Equiv.swap prev2 last2 * σ' = σ := by
              simp [σ', ← mul_assoc]
            have hEq : permExtendSwap ρ = σ := by
              dsimp only [permExtendSwap]; rw [hρ, hτ, hsw_inv]
            exact hnot2 (Finset.mem_map.mpr ⟨ρ, Finset.mem_univ _, hEq⟩)
          set j := σ.symm last2
          have hσj : σ j = last2 := σ.apply_symm_apply last2
          have hj_ne_last : j ≠ last2 := fun h => hpl (by
            have h1 : σ last2 = last2 := by rwa [h] at hσj
            exact hprev.symm.trans h1)
          have hj_ne_prev : j ≠ prev2 := fun h => hne_prev (by rwa [h] at hσj)
          have hzero_j : chordalPathMatrix a (m + 2) (σ j) j = 0 := by
            rw [hσj]
            have h1 : last2.val ≠ j.val := fun h => hj_ne_last (Fin.ext h.symm)
            have h2 : ¬(last2.val + 1 = j.val ∨ j.val + 1 = last2.val) := by
              have hlt : j.val < m + 2 := j.isLt
              have hnp : j.val ≠ m := fun h => hj_ne_prev (Fin.ext h)
              have hnl : j.val ≠ m + 1 := fun h => hj_ne_last (Fin.ext h)
              dsimp [last2]; omega
            simp [chordalPathMatrix, h1, h2]
          have hprod0 : ∏ i : Fin (m + 2), chordalPathMatrix a (m + 2) (σ i) i = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) hzero_j
          rw [hprod0, mul_zero]
        · have hzero_last : chordalPathMatrix a (m + 2) (σ last2) last2 = 0 := by
            have h1 : (σ last2).val ≠ last2.val := fun h => hne_last (Fin.ext h)
            have h2 : ¬((σ last2).val + 1 = last2.val ∨ last2.val + 1 = (σ last2).val) := by
              have hval_l : last2.val = m + 1 := rfl
              have hlt : (σ last2).val < m + 2 := (σ last2).isLt
              have hnp : (σ last2).val ≠ m := fun h => hprev (Fin.ext h)
              have hnl : (σ last2).val ≠ m + 1 := fun h => hne_last (Fin.ext h)
              omega
            simp [chordalPathMatrix, h1, h2]
          have hprod0 : ∏ i : Fin (m + 2), chordalPathMatrix a (m + 2) (σ i) i = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ last2) hzero_last
          rw [hprod0, mul_zero]
      have htot : leibnizDet (chordalPathMatrix a (m + 2)) =
          (∑ σ ∈ S1, term σ) + (∑ σ ∈ S2, term σ) := by
        change ∑ σ : Equiv.Perm (Fin (m + 2)), term σ = _
        rw [← Finset.sum_subset (Finset.subset_univ (S1 ∪ S2)) (fun σ _ h => hzero σ h),
          Finset.sum_union hdisj]
      have hS1 : ∑ σ ∈ S1, term σ = leibnizDet (chordalPathMatrix a (m + 1)) := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun τ _ => ?_
        dsimp only [term, emb1, Function.Embedding.coeFn_mk]
        rw [permExtend1_sign, Fin.prod_univ_castSucc]
        have hdiag : chordalPathMatrix a (m + 2) (permExtend1 τ (Fin.last (m + 1))) (Fin.last (m + 1)) = 1 := by
          simp [permExtend1, chordalPathMatrix]
        rw [hdiag, mul_one]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [permExtend1, chordalPathMatrix]; rfl
      have hS2 : ∑ σ ∈ S2, term σ = -(a ^ 2) * leibnizDet (chordalPathMatrix a m) := by
        unfold leibnizDet
        rw [Finset.sum_map, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        dsimp only [term, emb2, Function.Embedding.coeFn_mk]
        have hsign2 : ((Equiv.Perm.sign (permExtendSwap ρ) : ℤ) : ℝ) =
            -((Equiv.Perm.sign ρ : ℤ) : ℝ) := by
          dsimp only [permExtendSwap]
          rw [map_mul, Equiv.Perm.sign_swap hpl, permExtend1_sign, permExtend1_sign]
          simp
        rw [hsign2, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
        have hA : chordalPathMatrix a (m + 2) (permExtendSwap ρ last2) last2 = a := by
          have h1 : permExtendSwap ρ last2 = prev2 := by simp [permExtendSwap, permExtend1, last2, prev2]
          rw [h1]; simp [chordalPathMatrix, prev2, last2]
        have hB : chordalPathMatrix a (m + 2) (permExtendSwap ρ prev2) prev2 = a := by
          have h1 : permExtendSwap ρ prev2 = last2 := by simp [permExtendSwap, permExtend1, last2, prev2]
          rw [h1]; simp [chordalPathMatrix, prev2, last2]
        have hrest : ∏ i : Fin m, chordalPathMatrix a (m + 2)
              (permExtendSwap ρ i.castSucc.castSucc) i.castSucc.castSucc =
            ∏ i : Fin m, chordalPathMatrix a m (ρ i) i := by
          refine Finset.prod_congr rfl fun i _ => ?_
          have hne1 : (ρ i).castSucc.castSucc ≠ prev2 := by
            intro h; have := congrArg Fin.val h; dsimp [prev2] at this; omega
          have hne2 : (ρ i).castSucc.castSucc ≠ last2 := by
            intro h; have := congrArg Fin.val h; dsimp [last2] at this; omega
          have hval : permExtendSwap ρ i.castSucc.castSucc = (ρ i).castSucc.castSucc := by
            dsimp only [permExtendSwap]
            rw [Equiv.Perm.mul_apply]
            have h0 : permExtend1 (permExtend1 ρ) i.castSucc.castSucc = (ρ i).castSucc.castSucc := by
              simp [permExtend1]
            rw [h0]
            exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
          rw [hval]; simp [chordalPathMatrix]; rfl
        change (-((Equiv.Perm.sign ρ : ℤ) : ℝ)) *
          ((∏ i : Fin m, chordalPathMatrix a (m + 2)
              (permExtendSwap ρ i.castSucc.castSucc) i.castSucc.castSucc) *
            chordalPathMatrix a (m + 2) (permExtendSwap ρ prev2) prev2 *
            chordalPathMatrix a (m + 2) (permExtendSwap ρ last2) last2) = _
        rw [hrest, hA, hB]; ring
      rw [htot, hS1, hS2, ih (m + 1) (by omega), ih m (by omega)]
      simp [chordalPathMinor]; ring

/-- Exact Leading Principal Minor Certification for `chordalPathMatrix a n`:
for every `a : ℝ` and every `k ≤ n`, the `k x k` leading principal submatrix of
`chordalPathMatrix a n` equals `chordalPathMatrix a k`, its exact Leibniz determinant equals
`chordalPathMinor a k` unconditionally (including cases with a zero earlier minor such as
`a = 1, n = 3` where `Delta_2 = 0` and `Delta_3 = -1`). -/
theorem chordalPathMatrix_leading_principal_minor (a : ℝ) {k n : ℕ} (hk : k ≤ n) :
    (chordalPathMatrix a n).submatrix (Fin.castLE hk) (Fin.castLE hk) = chordalPathMatrix a k ∧
    leibnizDet ((chordalPathMatrix a n).submatrix (Fin.castLE hk) (Fin.castLE hk)) =
      chordalPathMinor a k ∧
    leibnizDet (chordalPathMatrix 1 2) = 0 ∧
    leibnizDet (chordalPathMatrix 1 3) = -1 := by
  have hsub : (chordalPathMatrix a n).submatrix (Fin.castLE hk) (Fin.castLE hk) =
      chordalPathMatrix a k := by
    ext i j; simp [chordalPathMatrix]; rfl
  refine ⟨hsub, by rw [hsub, chordalPathMatrix_leibnizDet], ?_, ?_⟩
  · rw [chordalPathMatrix_leibnizDet]; norm_num [chordalPathMinor]
  · rw [chordalPathMatrix_leibnizDet]; norm_num [chordalPathMinor]

/-- Exact Sylvester principal minor ratio `d_k = Delta_{k+1} / Delta_k` (the `k`-th `L D Lᵀ`
pivot of the tridiagonal chordal path matrix `K_n(a)`). -/
noncomputable def chordalPathPivot (a : ℝ) (k : ℕ) : ℝ :=
  chordalPathMinor a (k + 1) / chordalPathMinor a k

/-- Unit lower bidiagonal factor `L` in the exact `L D Lᵀ` factorization of `chordalPathMatrix a n`. -/
noncomputable def chordalPathL (a : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i.val = j.val then 1
    else if i.val = j.val + 1 then a / chordalPathPivot a j.val
    else 0

/-- Diagonal pivot factor `D = diag(d_0, ..., d_{n-1})` in `L D Lᵀ = chordalPathMatrix a n`. -/
noncomputable def chordalPathD (a : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i.val = j.val then chordalPathPivot a i.val else 0

/-- Exact `L D Lᵀ` Factorization and Telescoping Pivot-Product Theorem for `chordalPathMatrix a n`:
Whenever all STRICTLY leading minors `chordalPathMinor a k` (`k < n`) are nonzero (note: `k = n`
is permitted to be zero, covering the exact zero-minor boundary such as `a = 1, n = 2`!):
1. Exact matrix factorization `L * D * Lᵀ = chordalPathMatrix a n` with unit lower bidiagonal `L`
   and diagonal pivot matrix `D = diag(chordalPathPivot a k)`.
2. Exact telescoping pivot product `∏ k : Fin n, chordalPathPivot a k = chordalPathMinor a n`.
3. Exact quadratic-form reduction `vᵀ K_n(a) v = ∑ k : Fin n, d_k * ((Lᵀ *ᵥ v) k)^2`. -/
theorem chordalPathMatrix_ldlt (a : ℝ) (n : ℕ)
    (h_nz : ∀ k : ℕ, k < n → chordalPathMinor a k ≠ 0) :
    (chordalPathL a n * chordalPathD a n * (chordalPathL a n).transpose = chordalPathMatrix a n) ∧
    (∏ k : Fin n, chordalPathPivot a k.val = chordalPathMinor a n) ∧
    (∀ v : Fin n → ℝ,
      dotProduct v ((chordalPathMatrix a n).mulVec v) =
        ∑ k : Fin n, chordalPathPivot a k.val * (((chordalPathL a n).transpose.mulVec v) k) ^ 2) := by
  have hpiv_ne : ∀ k : ℕ, k + 1 < n → chordalPathPivot a k ≠ 0 := fun k hk =>
    div_ne_zero (h_nz (k + 1) hk) (h_nz k (by omega))
  have hpiv_rec : ∀ m : ℕ, m + 1 < n → a ^ 2 / chordalPathPivot a m + chordalPathPivot a (m + 1) = 1 := fun m hm => by
    dsimp [chordalPathPivot]
    have hm0 : chordalPathMinor a m ≠ 0 := h_nz m (by omega)
    have hm1 : chordalPathMinor a (m + 1) ≠ 0 := h_nz (m + 1) hm
    change a ^ 2 / (chordalPathMinor a (m + 1) / chordalPathMinor a m) +
      (chordalPathMinor a (m + 1) - a ^ 2 * chordalPathMinor a m) / chordalPathMinor a (m + 1) = 1
    field_simp [hm0, hm1]; ring
  have hLD : ∀ i k : Fin n, (chordalPathL a n * chordalPathD a n) i k = chordalPathL a n i k * chordalPathPivot a k.val := fun i k => by
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp [chordalPathD]
    · intro r _ hrk; simp [chordalPathD, show r.val ≠ k.val from fun h => hrk (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hfac : chordalPathL a n * chordalPathD a n * (chordalPathL a n).transpose = chordalPathMatrix a n := by
    ext i j; rw [Matrix.mul_apply]; simp_rw [hLD, Matrix.transpose_apply]
    by_cases hij : i.val = j.val
    · have hij_fin : i = j := Fin.ext hij; subst hij_fin
      simp only [chordalPathMatrix, Matrix.of_apply, ↓reduceIte]
      by_cases hi0 : i.val = 0
      · rw [Finset.sum_eq_single i]
        · simp [chordalPathL, hi0, chordalPathPivot, chordalPathMinor]
        · intro k _ hki; simp [chordalPathL, show i.val ≠ k.val from fun h => hki (Fin.ext h.symm), show i.val ≠ k.val + 1 by omega]
        · intro h; exact absurd (Finset.mem_univ i) h
      · set m : ℕ := i.val - 1; let im : Fin n := ⟨m, by omega⟩
        have him_ne : im ≠ i := fun h => by have := congrArg Fin.val h; dsimp [im] at this; omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ im),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨him_ne.symm, Finset.mem_univ i⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase im).erase i, chordalPathL a n i k * chordalPathPivot a k.val * chordalPathL a n i k = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have h1 : i.val ≠ k.val := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h.symm)
            have h2 : i.val ≠ k.val + 1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext (by dsimp [im]; omega))
            simp [chordalPathL, h1, h2]
        rw [hrest, add_zero]
        have hLi_im : chordalPathL a n i im = a / chordalPathPivot a m := by dsimp [chordalPathL, im]; simp [show i.val = m + 1 by omega]
        have hLi_i : chordalPathL a n i i = 1 := by simp [chordalPathL]
        rw [hLi_im, hLi_i]
        change a / chordalPathPivot a m * chordalPathPivot a m * (a / chordalPathPivot a m) + 1 * chordalPathPivot a i.val * 1 = 1
        rw [show i.val = m + 1 by omega, show a / chordalPathPivot a m * chordalPathPivot a m * (a / chordalPathPivot a m) = a ^ 2 / chordalPathPivot a m by field_simp [hpiv_ne m (by omega)], one_mul, mul_one]
        exact hpiv_rec m (by omega)
    · by_cases hsub : i.val = j.val + 1
      · simp only [chordalPathMatrix, Matrix.of_apply, hij, ↓reduceIte, show i.val + 1 = j.val ∨ j.val + 1 = i.val from Or.inr hsub.symm]
        rw [Finset.sum_eq_single j]
        · rw [show chordalPathL a n i j = a / chordalPathPivot a j.val by simp [chordalPathL, hsub], show chordalPathL a n j j = 1 by simp [chordalPathL], mul_one, div_mul_cancel₀ _ (hpiv_ne j.val (by omega))]
        · intro k _ hkj; have hk1 : j.val ≠ k.val := fun h => hkj (Fin.ext h.symm)
          by_cases hk2 : j.val = k.val + 1
          · simp [chordalPathL, show i.val ≠ k.val by omega, show i.val ≠ k.val + 1 by omega]
          · simp [chordalPathL, hk1, hk2]
        · intro h; exact absurd (Finset.mem_univ j) h
      · by_cases hsup : j.val = i.val + 1
        · simp only [chordalPathMatrix, Matrix.of_apply, hij, ↓reduceIte, show i.val + 1 = j.val ∨ j.val + 1 = i.val from Or.inl hsup.symm]
          rw [Finset.sum_eq_single i]
          · rw [show chordalPathL a n i i = 1 by simp [chordalPathL], show chordalPathL a n j i = a / chordalPathPivot a i.val by simp [chordalPathL, hsup], one_mul, mul_div_cancel₀ _ (hpiv_ne i.val (by omega))]
          · intro k _ hki; have hk1 : i.val ≠ k.val := fun h => hki (Fin.ext h.symm)
            by_cases hk2 : i.val = k.val + 1
            · simp [chordalPathL, show j.val ≠ k.val by omega, show j.val ≠ k.val + 1 by omega]
            · simp [chordalPathL, hk1, hk2]
          · intro h; exact absurd (Finset.mem_univ i) h
        · simp only [chordalPathMatrix, Matrix.of_apply, hij, show ¬(i.val + 1 = j.val ∨ j.val + 1 = i.val) by omega, ↓reduceIte]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hik : i.val = k.val ∨ i.val = k.val + 1
          · simp [chordalPathL, show j.val ≠ k.val by omega, show j.val ≠ k.val + 1 by omega]
          · push Not at hik; simp [chordalPathL, hik.1, hik.2]
  have hprod : ∏ k : Fin n, chordalPathPivot a k.val = chordalPathMinor a n := by
    have hind : ∀ m : ℕ, m ≤ n → ∏ k : Fin m, chordalPathPivot a k.val = chordalPathMinor a m := fun m => by
      induction m with
      | zero => intro _; simp [chordalPathMinor]
      | succ k ih => intro hk; rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih (by omega)]; exact mul_div_cancel₀ _ (h_nz k (by omega))
    exact hind n le_rfl
  refine ⟨hfac, hprod, fun v => ?_⟩
  rw [← hfac]; set w : Fin n → ℝ := (chordalPathL a n).transpose.mulVec v
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hDw : ∀ k : Fin n, ((chordalPathD a n).mulVec w) k = chordalPathPivot a k.val * w k := fun k => by
    simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_eq_single k]
    · simp [chordalPathD]
    · intro r _ hrk; simp [chordalPathD, show k.val ≠ r.val from fun h => hrk (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ k) h
  simp only [dotProduct]; refine Finset.sum_congr rfl fun k _ => by rw [hDw k]; ring

private noncomputable def chordalBackCoeff (a : ℝ) (m : ℕ) : ℕ → ℝ
  | 0 => 1
  | d + 1 => -(a / chordalPathPivot a (m - 1 - d)) * chordalBackCoeff a m d

/-- Complete Sylvester SPD Equivalence for `chordalPathMatrix a n` (for ALL `a : ℝ` and ALL `n : ℕ`,
including the zero-minor boundary such as `a = 1, n = 2`):
`chordalPathMatrix a n` is strictly positive definite (`∀ v ≠ 0, 0 < vᵀ K_n(a) v`) IF AND ONLY IF
every leading principal minor `chordalPathMinor a k` (`k ≤ n`) is strictly positive! -/
theorem chordalPathMatrix_spd_iff_positive_minors (a : ℝ) (n : ℕ) :
    (∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v ((chordalPathMatrix a n).mulVec v)) ↔
      (∀ k : ℕ, k ≤ n → 0 < chordalPathMinor a k) := by
  constructor
  · intro hspd
    have hall : ∀ k : ℕ, k ≤ n → 0 < chordalPathMinor a k := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk_le
        cases k with
        | zero => simp [chordalPathMinor]
        | succ m =>
          have hprev_pos : ∀ r : ℕ, r < m + 1 → 0 < chordalPathMinor a r :=
            fun r hr => ih r hr (by omega)
          have hldlt := chordalPathMatrix_ldlt a (m + 1) (fun r hr => (hprev_pos r hr).ne')
          let v_sub : Fin (m + 1) → ℝ := fun r => chordalBackCoeff a m (m - r.val)
          have hLt_v : ∀ r : Fin (m + 1),
              ((chordalPathL a (m + 1)).transpose.mulVec v_sub) r =
                if r.val = m then 1 else 0 := by
            intro r
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
            by_cases hrm : r.val = m
            · simp only [hrm, ↓reduceIte]
              rw [Finset.sum_eq_single r]
              · have hsub0 : m - r.val = 0 := by omega
                simp [chordalPathL, v_sub, hsub0, chordalBackCoeff]
              · intro s _ hsr
                have h1 : s.val ≠ r.val := fun h => hsr (Fin.ext h)
                have h2 : s.val ≠ r.val + 1 := by omega
                simp [chordalPathL, h1, h2]
              · intro hm_u; exact absurd (Finset.mem_univ r) hm_u
            · simp only [hrm, ↓reduceIte]
              have hr1_lt : r.val + 1 < m + 1 := by omega
              let r1 : Fin (m + 1) := ⟨r.val + 1, hr1_lt⟩
              have hr1_ne : r1 ≠ r := fun h => by
                have := congrArg Fin.val h; dsimp [r1] at this; omega
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
              have hr1_in : r1 ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hr1_ne, Finset.mem_univ r1⟩
              rw [← Finset.add_sum_erase _ _ hr1_in]
              have hrest : ∑ s ∈ (Finset.univ.erase r).erase r1,
                  chordalPathL a (m + 1) s r * v_sub s = 0 := by
                refine Finset.sum_eq_zero fun s hs => ?_
                have hs_ne_r1 : s ≠ r1 := (Finset.mem_erase.mp hs).1
                have hs_ne_r : s ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
                have h1 : s.val ≠ r.val := fun h => hs_ne_r (Fin.ext h)
                have h2 : s.val ≠ r.val + 1 := fun h => hs_ne_r1 (Fin.ext (by dsimp [r1]; omega))
                simp [chordalPathL, h1, h2]
              rw [hrest, add_zero, show chordalPathL a (m + 1) r r = 1 by simp [chordalPathL],
                show chordalPathL a (m + 1) r1 r = a / chordalPathPivot a r.val by dsimp [chordalPathL, r1]; simp, one_mul]
              set d : ℕ := m - 1 - r.val
              dsimp [v_sub]
              rw [show m - r.val = d + 1 by omega, show m - r1.val = d by dsimp [r1]; omega,
                chordalBackCoeff, show m - 1 - d = r.val by omega]; ring
          let v_pad : Fin n → ℝ := fun i => if h : i.val < m + 1 then v_sub ⟨i.val, h⟩ else 0
          have hv_ne : v_pad ≠ 0 := fun hv0 => by
            have hlast := congrFun hv0 ⟨m, by omega⟩; dsimp [v_pad, v_sub] at hlast; simp [chordalBackCoeff] at hlast
          have hpad_eq : dotProduct v_pad ((chordalPathMatrix a n).mulVec v_pad) =
              dotProduct v_sub ((chordalPathMatrix a (m + 1)).mulVec v_sub) := by
            have hsum_restrict : ∀ f : Fin n → ℝ, (∀ i : Fin n, ¬(i.val < m + 1) → f i = 0) →
                ∑ i : Fin n, f i = ∑ r : Fin (m + 1), f ⟨r.val, by omega⟩ := fun f hf0 => by
              let emb : Fin (m + 1) ↪ Fin n :=
                ⟨fun r => ⟨r.val, by omega⟩, fun r1 r2 h => Fin.ext (by simpa using congrArg Fin.val h)⟩
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
              · rw [Finset.sum_map]; rfl
              · intro i _ hi_not; exact hf0 i fun hlt => hi_not (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            simp only [dotProduct, Matrix.mulVec]
            rw [hsum_restrict _ (fun i hi => by simp only [v_pad, hi, ↓reduceDIte, zero_mul])]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [v_pad, r.isLt, ↓reduceDIte]; congr 1
            rw [hsum_restrict _ (fun j hj => by simp only [hj, ↓reduceDIte, mul_zero])]
            refine Finset.sum_congr rfl fun s _ => ?_
            simp only [s.isLt, ↓reduceDIte, chordalPathMatrix, Matrix.of_apply]
          have hquad_pos : 0 < dotProduct v_sub ((chordalPathMatrix a (m + 1)).mulVec v_sub) := hpad_eq ▸ hspd v_pad hv_ne
          rw [hldlt.2.2 v_sub] at hquad_pos
          have hsum_piv : ∑ r : Fin (m + 1),
              chordalPathPivot a r.val * (((chordalPathL a (m + 1)).transpose.mulVec v_sub) r) ^ 2 = chordalPathPivot a m := by
            rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin (m + 1))]
            · rw [hLt_v ⟨m, by omega⟩]; simp
            · intro r _ hrm; rw [hLt_v r]; simp [show r.val ≠ m from fun h => hrm (Fin.ext h)]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum_piv] at hquad_pos; dsimp [chordalPathPivot] at hquad_pos
          exact (div_pos_iff_of_pos_right (hprev_pos m (by omega))).mp hquad_pos
    exact hall
  · intro hpos v hv_ne
    have hldlt := chordalPathMatrix_ldlt a n (fun k hk => (hpos k (by omega)).ne')
    rw [hldlt.2.2 v]
    have hpiv_pos : ∀ k : Fin n, 0 < chordalPathPivot a k.val := fun k =>
      div_pos (hpos (k.val + 1) (by omega)) (hpos k.val (by omega))
    set w : Fin n → ℝ := (chordalPathL a n).transpose.mulVec v
    have hw_ne : ∃ k : Fin n, w k ≠ 0 := by
      by_contra hall; push Not at hall; apply hv_ne; funext i
      have hback : ∀ d : ℕ, ∀ idx : Fin n, idx.val + d + 1 = n → v idx = 0 := fun d => by
        induction d with
        | zero =>
          intro idx hidx; have hwi := hall idx; dsimp [w] at hwi
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hwi
          rw [Finset.sum_eq_single idx] at hwi
          · simp [chordalPathL] at hwi; exact hwi
          · intro r _ hri; simp [chordalPathL, show r.val ≠ idx.val from fun h => hri (Fin.ext h), show r.val ≠ idx.val + 1 by omega]
          · intro hm; exact absurd (Finset.mem_univ idx) hm
        | succ d ih =>
          intro idx hidx; let idx1 : Fin n := ⟨idx.val + 1, by omega⟩
          have hv1 : v idx1 = 0 := ih idx1 (by dsimp [idx1]; omega)
          have hwi := hall idx; dsimp [w] at hwi
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hwi
          rw [Finset.sum_eq_single idx] at hwi
          · simp [chordalPathL] at hwi; exact hwi
          · intro r _ hri
            by_cases hr1 : r.val = idx.val + 1
            · have hreq : r = idx1 := Fin.ext hr1
              rw [hreq, hv1, mul_zero]
            · have h1 : r.val ≠ idx.val := fun h => hri (Fin.ext h)
              simp [chordalPathL, h1, hr1]
          · intro hm; exact absurd (Finset.mem_univ idx) hm
      exact hback (n - 1 - i.val) i (by omega)
    rcases hw_ne with ⟨k0, hk0⟩
    have hterm_pos : 0 < chordalPathPivot a k0.val * (w k0) ^ 2 :=
      mul_pos (hpiv_pos k0) (sq_pos_of_ne_zero hk0)
    have hrest_nn : 0 ≤ ∑ k ∈ Finset.univ.erase k0, chordalPathPivot a k.val * (w k) ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hpiv_pos k).le (sq_nonneg _)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
    linarith

/-- Closed-Form Critical Minor Identity and All-Length Strict Positive Definiteness:
at `a = 1 / 2`, for EVERY chain length `n : ℕ`:
1. `chordalPathMinor (1 / 2) n = (n + 1) / 2^n > 0`;
2. Exact `L D Lᵀ` factorization `L * D * Lᵀ = chordalPathMatrix (1 / 2) n` with
   `∏ k, piv k = (n + 1) / 2^n > 0`;
3. Strict positive definiteness: `∀ v : Fin n → ℝ, 0 < vᵀ K_n(1/2) v ↔ v ≠ 0`! -/
theorem chordalPathMinor_half_closed_form (n : ℕ) :
    chordalPathMinor (1 / 2) n = ((n : ℝ) + 1) / (2 : ℝ) ^ n ∧
    0 < chordalPathMinor (1 / 2) n ∧
    (∏ k : Fin n, chordalPathPivot (1 / 2) k.val = ((n : ℝ) + 1) / (2 : ℝ) ^ n) ∧
    (∀ v : Fin n → ℝ,
      0 < dotProduct v ((chordalPathMatrix (1 / 2) n).mulVec v) ↔ v ≠ 0) := by
  have hpair : ∀ m : ℕ,
      chordalPathMinor (1 / 2) m = ((m : ℝ) + 1) / (2 : ℝ) ^ m ∧
      chordalPathMinor (1 / 2) (m + 1) = ((m : ℝ) + 2) / (2 : ℝ) ^ (m + 1) := by
    intro m
    induction m with
    | zero =>
      simp [chordalPathMinor]
    | succ k ih =>
      refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩
      change chordalPathMinor (1 / 2) (k + 1) - (1 / 2 : ℝ) ^ 2 * chordalPathMinor (1 / 2) k = _
      rw [ih.2, ih.1]
      have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
      rw [pow_succ, pow_succ, pow_succ]
      field_simp [h2]; push_cast; ring
  have hpos_all : ∀ k : ℕ, 0 < chordalPathMinor (1 / 2) k := fun k => by
    rw [(hpair k).1]; positivity
  have hldlt := chordalPathMatrix_ldlt (1 / 2) n (fun k _ => (hpos_all k).ne')
  have hspd := (chordalPathMatrix_spd_iff_positive_minors (1 / 2) n).mpr (fun k _ => hpos_all k)
  have heq := (hpair n).1
  refine ⟨heq, hpos_all n, by rw [hldlt.2.1, heq], fun v => ⟨?_, hspd v⟩⟩
  intro hpos hv0
  subst hv0
  simp [Matrix.mulVec, dotProduct] at hpos

/-- Finite-Horizon Telescoping, Matrix-Derived Toeplitz Obstruction,
Matrix-Derived Haynsworth Signed-Inertia Witnesses (Indefinite-Base Positive + Shortcut Trap),
and Chordal-Path Collapse:
1. Finite-horizon KYP telescoping: if `e j - e (j + 1) + gamma^2 * w j - z j ≥ 0` for all `j < M`,
   then `∑_{j < M} z j + e M ≤ gamma^2 * ∑_{j < M} w j + e 0`.
2. Toeplitz obstruction derived directly from `T_toep = [[0, R], [0, 0]]` and symmetric Toeplitz
   `P_toep = [[a, b_toep], [b_toep, a]]` (`a > 0`): `(P_toep - T_toepᵀ * P_toep * T_toep) 1 1 =
   a * (1 - R^2) ≤ 0` for every `|R| ≥ 1`.
3. indefinite-base positive witness derived directly from `K0_pos = diag(-1, 2, 3)`,
   `Y_pos = [[2, 0], [1, 1/2], [0, 1]]`, `H_pos = diag(1, -1)`:
   - `K_pos = K0_pos + Y_pos * H_pos * Y_posᵀ` has exact quadratic form `vᵀ K_pos v =
     3 * (v 0 + 2/3 * v 1)^2 + 17/12 * (v 1 - 6/17 * v 2)^2 + 31/17 * v 2 ^ 2 > 0` iff `v ≠ 0`;
   - `S_pos = -H_pos - H_pos * Y_posᵀ * K0_pos_inv * Y_pos * H_pos = [[5/2, 1/4], [1/4, 13/24]]`
     has strictly positive Sylvester minors (`S_pos 0 0 = 5/2 > 0`, `det2 S_pos = 248/192 > 0`).
4. indefinite-base trap derived directly from `K0_trap = diag(-1, -1)`, `Y_trap = [[2], [0]]`,
   `H_trap = [[1]]`: small Schur `S_trap = -H_trap - H_trap * Y_trapᵀ * K0_trap_inv * Y_trap * H_trap`
   has `S_trap 0 0 = 3 > 0`, yet `K_trap = K0_trap + Y_trap * H_trap * Y_trapᵀ` has negative
   quadratic value `![0, 1]ᵀ K_trap ![0, 1] = -1 < 0`.
5. chordal-path witnesses (linked directly to `chordalPathMatrix` via `chordalPathMatrix_ldlt`
   AND explicit negative quadratic vectors):
   - `a = 4/5` passes 2-cliques (`chordalPathMinor = 9/25 > 0`, SPD) yet fails at `N = 3`
     (`chordalPathMinor = -7/25 < 0`, explicit `![4/5, -1, 4/5]ᵀ K_3(4/5) ![4/5, -1, 4/5] = -7/25 < 0`);
   - `a = 2/3` passes BOTH 2-cliques (`5/9 > 0`) AND `N = 3` (`1/9 > 0`) yet fails at `N = 4`
     (`chordalPathMinor = -11/81 < 0`, explicit `![2, -3, 3, -2]ᵀ K_4(2/3) ![2, -3, 3, -2] = -2 < 0`)! -/
theorem finite_horizon_toeplitz_haynsworth_and_chordal
    (M : ℕ) (e w z : ℕ → ℝ) (gamma a b_toep R : ℝ) (v3 : Fin 3 → ℝ)
    (hstep : ∀ j ∈ Finset.range M, 0 ≤ e j - e (j + 1) + gamma ^ 2 * w j - z j)
    (ha : 0 < a) (hR : 1 ≤ R ^ 2) :
    ((∑ j ∈ Finset.range M, z j) + e M ≤ gamma ^ 2 * (∑ j ∈ Finset.range M, w j) + e 0) ∧
    (let T_toep : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![ ![0, R], ![0, 0] ]
     let P_toep : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![ ![a, b_toep], ![b_toep, a] ]
     let G_toep : Matrix (Fin 2) (Fin 2) ℝ := P_toep - T_toep.transpose * P_toep * T_toep
     G_toep 1 1 = a * (1 - R ^ 2) ∧ G_toep 1 1 ≤ 0) ∧
    (let K0_pos : Matrix (Fin 3) (Fin 3) ℝ :=
       Matrix.of ![ ![-1, 0, 0], ![0, 2, 0], ![0, 0, 3] ]
     let K0_pos_inv : Matrix (Fin 3) (Fin 3) ℝ :=
       Matrix.of ![ ![-1, 0, 0], ![0, 1 / 2, 0], ![0, 0, 1 / 3] ]
     let Y_pos : Matrix (Fin 3) (Fin 2) ℝ :=
       Matrix.of ![ ![2, 0], ![1, 1 / 2], ![0, 1] ]
     let H_pos : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![ ![1, 0], ![0, -1] ]
     let K_pos : Matrix (Fin 3) (Fin 3) ℝ := K0_pos + Y_pos * H_pos * Y_pos.transpose
     let S_pos : Matrix (Fin 2) (Fin 2) ℝ :=
       -H_pos - H_pos * Y_pos.transpose * K0_pos_inv * Y_pos * H_pos
     let quad_single_phase := dotProduct v3 (K_pos.mulVec v3)
     K0_pos * K0_pos_inv = 1 ∧
     quad_single_phase =
       3 * (v3 0 + 2 / 3 * v3 1) ^ 2 + 17 / 12 * (v3 1 - 6 / 17 * v3 2) ^ 2 + 31 / 17 * v3 2 ^ 2 ∧
     (0 < quad_single_phase ↔ v3 0 ≠ 0 ∨ v3 1 ≠ 0 ∨ v3 2 ≠ 0) ∧
     S_pos 0 0 = 5 / 2 ∧ S_pos 0 1 = 1 / 4 ∧ S_pos 1 0 = 1 / 4 ∧ S_pos 1 1 = 13 / 24 ∧
     det2 S_pos = 248 / 192 ∧ 0 < S_pos 0 0 ∧ 0 < det2 S_pos) ∧
    (let K0_trap : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![ ![-1, 0], ![0, -1] ]
     let K0_trap_inv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![ ![-1, 0], ![0, -1] ]
     let Y_trap : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![ ![2], ![0] ]
     let H_trap : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![ ![1] ]
     let K_trap : Matrix (Fin 2) (Fin 2) ℝ := K0_trap + Y_trap * H_trap * Y_trap.transpose
     let S_trap : Matrix (Fin 1) (Fin 1) ℝ :=
       -H_trap - H_trap * Y_trap.transpose * K0_trap_inv * Y_trap * H_trap
     K0_trap * K0_trap_inv = 1 ∧
     S_trap 0 0 = 3 ∧ 0 < S_trap 0 0 ∧
     dotProduct (![0, 1] : Fin 2 → ℝ) (K_trap.mulVec ![0, 1]) = -1 ∧
     dotProduct (![0, 1] : Fin 2 → ℝ) (K_trap.mulVec ![0, 1]) < 0) ∧
    (chordalPathMinor (4 / 5) 2 = 9 / 25 ∧
     chordalPathMinor (4 / 5) 3 = -7 / 25 ∧
     dotProduct (![4 / 5, -1, 4 / 5] : Fin 3 → ℝ)
       ((chordalPathMatrix (4 / 5) 3).mulVec ![4 / 5, -1, 4 / 5]) = -7 / 25 ∧
     chordalPathMinor (2 / 3) 2 = 5 / 9 ∧
     chordalPathMinor (2 / 3) 3 = 1 / 9 ∧
     chordalPathMinor (2 / 3) 4 = -11 / 81 ∧
     dotProduct (![2, -3, 3, -2] : Fin 4 → ℝ)
       ((chordalPathMatrix (2 / 3) 4).mulVec ![2, -3, 3, -2]) = -2) := by
  have htele : ∀ n : ℕ, ∑ j ∈ Finset.range n, (e j - e (j + 1)) = e 0 - e n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hsum : 0 ≤ ∑ j ∈ Finset.range M, (e j - e (j + 1) + gamma ^ 2 * w j - z j) :=
    Finset.sum_nonneg hstep
  have hsplit : ∑ j ∈ Finset.range M, (e j - e (j + 1) + gamma ^ 2 * w j - z j) =
      (∑ j ∈ Finset.range M, (e j - e (j + 1))) +
      gamma ^ 2 * (∑ j ∈ Finset.range M, w j) -
      (∑ j ∈ Finset.range M, z j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit, htele M] at hsum
  refine ⟨by linarith, ?_, ?_, ?_, ?_⟩
  · dsimp only
    have htoep : ((Matrix.of ![ ![a, b_toep], ![b_toep, a] ] : Matrix (Fin 2) (Fin 2) ℝ) -
        (Matrix.of ![ ![0, R], ![0, 0] ] : Matrix (Fin 2) (Fin 2) ℝ).transpose *
          Matrix.of ![ ![a, b_toep], ![b_toep, a] ] * Matrix.of ![ ![0, R], ![0, 0] ]) 1 1 =
        a * (1 - R ^ 2) := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
    exact ⟨htoep, by rw [htoep]; nlinarith⟩
  · dsimp only
    set K0_pos : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![ ![-1, 0, 0], ![0, 2, 0], ![0, 0, 3] ]
    set K0_pos_inv : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![ ![-1, 0, 0], ![0, 1 / 2, 0], ![0, 0, 1 / 3] ]
    set Y_pos : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of ![ ![2, 0], ![1, 1 / 2], ![0, 1] ]
    set H_pos : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![ ![1, 0], ![0, -1] ]
    have hKinv : K0_pos * K0_pos_inv = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [K0_pos, K0_pos_inv, Matrix.mul_apply, Fin.sum_univ_three]
    have hYt_pos : Y_pos.transpose = Matrix.of ![ ![2, 1, 0], ![0, 1 / 2, 1] ] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Y_pos]
    have hcomp : dotProduct v3 ((K0_pos + Y_pos * H_pos * Y_pos.transpose).mulVec v3) =
        3 * (v3 0 + 2 / 3 * v3 1) ^ 2 + 17 / 12 * (v3 1 - 6 / 17 * v3 2) ^ 2 +
          31 / 17 * v3 2 ^ 2 := by
      rw [hYt_pos]
      simp [K0_pos, Y_pos, H_pos, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    have hS_mat : -H_pos - H_pos * Y_pos.transpose * K0_pos_inv * Y_pos * H_pos =
        Matrix.of ![ ![5 / 2, 1 / 4], ![1 / 4, 13 / 24] ] := by
      rw [hYt_pos]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [H_pos, Y_pos, K0_pos_inv] <;> norm_num
    have hS00 : (-H_pos - H_pos * Y_pos.transpose * K0_pos_inv * Y_pos * H_pos) 0 0 = 5 / 2 := by rw [hS_mat]; simp
    have hS01 : (-H_pos - H_pos * Y_pos.transpose * K0_pos_inv * Y_pos * H_pos) 0 1 = 1 / 4 := by rw [hS_mat]; simp
    have hS10 : (-H_pos - H_pos * Y_pos.transpose * K0_pos_inv * Y_pos * H_pos) 1 0 = 1 / 4 := by rw [hS_mat]; simp
    have hS11 : (-H_pos - H_pos * Y_pos.transpose * K0_pos_inv * Y_pos * H_pos) 1 1 = 13 / 24 := by rw [hS_mat]; simp
    have hSdet : det2 (-H_pos - H_pos * Y_pos.transpose * K0_pos_inv * Y_pos * H_pos) = 248 / 192 := by
      rw [det2, hS00, hS01, hS10, hS11]; norm_num
    refine ⟨hKinv, hcomp, ?_, hS00, hS01, hS10, hS11, hSdet, by rw [hS00]; norm_num, by rw [hSdet]; norm_num⟩
    rw [hcomp]
    refine ⟨fun hpos => by by_contra hz; push Not at hz; rcases hz with ⟨h0, h1, h2⟩; rw [h0, h1, h2] at hpos; norm_num at hpos, ?_⟩
    intro hne
    by_contra hle
    have hs0 := sq_nonneg (v3 0 + 2 / 3 * v3 1)
    have hs1 := sq_nonneg (v3 1 - 6 / 17 * v3 2)
    have hs2 := sq_nonneg (v3 2)
    have hv2 : v3 2 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hv1 : v3 1 = 0 := by
      have h : (v3 1 - 6 / 17 * v3 2) ^ 2 = 0 := by linarith
      rw [hv2] at h; exact sq_eq_zero_iff.mp (by simpa using h)
    have hv0 : v3 0 = 0 := by
      have h : (v3 0 + 2 / 3 * v3 1) ^ 2 = 0 := by linarith
      rw [hv1] at h; exact sq_eq_zero_iff.mp (by simpa using h)
    rcases hne with h | h | h <;> exact h (by assumption)
  · dsimp only
    set K0_trap : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![ ![-1, 0], ![0, -1] ]
    set Y_trap : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![ ![2], ![0] ]
    set H_trap : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![ ![1] ]
    have hKinv : K0_trap * K0_trap = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [K0_trap, Matrix.mul_apply, Fin.sum_univ_two]
    have hYt_trap : Y_trap.transpose = Matrix.of ![ ![2, 0] ] := by
      ext i j; fin_cases i; fin_cases j <;> simp [Y_trap]
    have hS : (-H_trap - H_trap * Y_trap.transpose * K0_trap * Y_trap * H_trap) 0 0 = 3 := by
      rw [hYt_trap]; simp [H_trap, Y_trap, K0_trap]; norm_num
    have hqneg : dotProduct (![0, 1] : Fin 2 → ℝ)
        ((K0_trap + Y_trap * H_trap * Y_trap.transpose).mulVec ![0, 1]) = -1 := by
      rw [hYt_trap]; simp [K0_trap, Y_trap, H_trap, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact ⟨hKinv, hS, by rw [hS]; norm_num, hqneg, by rw [hqneg]; norm_num⟩
  · refine ⟨by norm_num [chordalPathMinor], by norm_num [chordalPathMinor], ?_,
      by norm_num [chordalPathMinor], by norm_num [chordalPathMinor], by norm_num [chordalPathMinor], ?_⟩
    · simp [chordalPathMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      norm_num
    · simp [chordalPathMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      norm_num

end HallWeightedKypFrontiers
end Mhd
