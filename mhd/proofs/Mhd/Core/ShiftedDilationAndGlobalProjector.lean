import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tier-B Frontier: Shifted Signed-Dilation Gap, Global Rank-1 Blind Contraction, and Factor-DAG Moments

Mechanizes three hard Tier-B theorems from tests their exact boundaries with five
explicit falsifying counterexamples:

1. **Shifted Signed-Dilation Gap (`shifted_signed_dilation_gap`, `shifted_signed_dilation_schur_cert`)**:
   Proves Rump (2026) Part II generalized singular-value lower bound `σ_{min,H}(A) ≥ s - ε` from
   `B_H - s G = L S Lᵀ + R` (`#{k | S k < 0} ≤ n`, `|zᵀ R z| ≤ ε zᵀ G z`) via Grassmann's
   dimension formula on `U ∩ ker(P_- Lᵀ)` without ever forming `Aᵀ H A`, without eigenvalues, and
   without even requiring `L` to be square or invertible; bridges directly to symmetric weighted-`ℓ∞`
   rowwise residual certification.
2. **Global Rank-1 Orientation Projector & 3-Stage Blind Contraction
   (`global_projector_blind_orthogonality`, `spd_be_stage_dissipation`,
   `three_stage_be_blind_contraction_sharp`, `three_stage_be_blind_contraction`)**:
   Proves exact blind-mode invariance when `⟨p, j⟩_h = 0`, exact per-stage BE dissipation,
   the sharp piecewise contraction `a / (max 1 (6 a) + a)` (hitting `1/7` for all `a ≥ 1/6`),
   and the uniform `a / (1 + 7 a)` bound.
3. **Exact 6-Moment Covariance Identity for `48/24` Factor-DAG Braginskii Tensor
   (`trilinear_factor_dag_moments_identity`)**:
   Proves that the 11-edge trilinear + axis decomposition reproduces all 6 symmetric moments of
   `k_p I + (k_l - k_p) (b ⊗ b) / ‖b‖²` identically, justifying `verify_braginskii_factor_dag_u256`.
4. **Five Falsifying Counterexamples**:
   - `shifted_dilation_needs_negative_count_le_n`: `n + 1` negative signs in `S` admit `A = 0`.
   - `shifted_dilation_asymmetric_R_breaks_row_bound`: asymmetric `R` violates quadratic bound despite
     small weighted row norm.
   - `global_projector_collapses_aligned_background`: dropping `⟨p, j⟩_h = 0` annihilates `j`.
   - `three_stage_stiff_splitting_ceiling_lt_one`: non-commuting SPD stages retain `> 1/2` energy
     for every `κ > 0` (`λ_min ≥ 1/4`), proving the stiff saturation ceiling `< 1` is unavoidable.
   - `wide_stencil_periodic_aliasing_zero_action`: unwrapped offset `n` gives positive moment yet
     identically zero periodic graph action.
-/

namespace Mhd.ShiftedDilationAndGlobalProjector

open scoped BigOperators

noncomputable section

/-! ## Section 1: Shifted Signed-Dilation Gap Without Squaring `Aᵀ H A` -/

/-- Symmetric dilation quadratic form `zᵀ B_H z = 2 ⟨v, H A u⟩` on `z = (u, v)`. -/
def dilationQuad {n : ℕ} (h : Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (z : Fin n ⊕ Fin n → ℝ) : ℝ :=
  2 * ∑ i, h i * z (Sum.inr i) * ∑ j, A i j * z (Sum.inl j)

/-- Block-diagonal metric quadratic form `zᵀ G z = ‖u‖_h² + ‖v‖_h²` on `z = (u, v)`. -/
def metricQuad {n : ℕ} (h : Fin n → ℝ) (z : Fin n ⊕ Fin n → ℝ) : ℝ :=
  (∑ i, h i * (z (Sum.inl i)) ^ 2) + ∑ i, h i * (z (Sum.inr i)) ^ 2

/-- Congruence quadratic form `zᵀ (L S Lᵀ) z = ∑_k S_k (∑_a L_{a,k} z_a)²`. -/
def congruenceQuad {n m : ℕ} (L : (Fin n ⊕ Fin n) → Fin m → ℝ) (S : Fin m → ℝ)
    (z : Fin n ⊕ Fin n → ℝ) : ℝ :=
  ∑ k, S k * (∑ a, L a k * z a) ^ 2

/-- Remainder quadratic form `zᵀ R z`. -/
def remQuad {n : ℕ} (R : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℝ)
    (z : Fin n ⊕ Fin n → ℝ) : ℝ :=
  ∑ a, z a * ∑ b, R a b * z b

private lemma sum_weighted_sq_pos_of_ne_zero {n : ℕ} (h x : Fin n → ℝ)
    (hh : ∀ i, 0 < h i) (hx : x ≠ 0) : 0 < ∑ i, h i * (x i) ^ 2 := by
  have hex : ∃ i, x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext hall)
  rcases hex with ⟨i0, hi0⟩
  have hterm : 0 < h i0 * (x i0) ^ 2 := mul_pos (hh i0) (sq_pos_of_ne_zero hi0)
  have hle : h i0 * (x i0) ^ 2 ≤ ∑ i, h i * (x i) ^ 2 :=
    Finset.single_le_sum (fun i _ => mul_nonneg (le_of_lt (hh i)) (sq_nonneg _)) (Finset.mem_univ i0)
  linarith

private lemma metricQuad_pos_of_ne_zero {n : ℕ} (h : Fin n → ℝ) (z : Fin n ⊕ Fin n → ℝ)
    (hh : ∀ i, 0 < h i) (hz : z ≠ 0) : 0 < metricQuad h z := by
  unfold metricQuad
  have h1 : 0 ≤ ∑ i, h i * (z (Sum.inl i)) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hh i)) (sq_nonneg _)
  have h2 : 0 ≤ ∑ i, h i * (z (Sum.inr i)) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hh i)) (sq_nonneg _)
  by_cases hu : (fun i => z (Sum.inl i)) = 0
  · have hv : (fun i => z (Sum.inr i)) ≠ 0 := by
      intro hv0
      apply hz; funext a
      cases a with
      | inl i => exact congrFun hu i
      | inr i => exact congrFun hv0 i
    have hp := sum_weighted_sq_pos_of_ne_zero h _ hh hv
    linarith
  · have hp := sum_weighted_sq_pos_of_ne_zero h _ hh hu
    linarith

private lemma weighted_cauchy_schwarz_sq {n : ℕ} (h u v : Fin n → ℝ) (hh : ∀ i, 0 < h i) :
    (∑ i, h i * u i * v i) ^ 2 ≤
      (∑ i, h i * (u i) ^ 2) * ∑ i, h i * (v i) ^ 2 := by
  have hrew :
      ∑ i, h i * u i * v i =
      ∑ i, (Real.sqrt (h i) * u i) * (Real.sqrt (h i) * v i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsq : Real.sqrt (h i) * Real.sqrt (h i) = h i := Real.mul_self_sqrt (le_of_lt (hh i))
    calc h i * u i * v i = (Real.sqrt (h i) * Real.sqrt (h i)) * u i * v i := by rw [hsq]
      _ = (Real.sqrt (h i) * u i) * (Real.sqrt (h i) * v i) := by ring
  rw [hrew]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun i => Real.sqrt (h i) * u i) (fun i => Real.sqrt (h i) * v i)
  have hleft : ∑ i, (Real.sqrt (h i) * u i) ^ 2 = ∑ i, h i * (u i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (le_of_lt (hh i))]
  have hright : ∑ i, (Real.sqrt (h i) * v i) ^ 2 = ∑ i, h i * (v i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (le_of_lt (hh i))]
  rw [hleft, hright] at hcs
  exact hcs

/-- **Shifted Signed-Dilation Gap Theorem (Rump 2026 Part II, without `Aᵀ H A`)**:
If `B_H - s G = L S Lᵀ + R` where `S` has at most `n` negative entries (`L` need not be square or
invertible!) and `|zᵀ R z| ≤ ε zᵀ G z`, then for every `x : Fin n → ℝ`,
`(s - ε)² ‖x‖_h² ≤ ‖A x‖_h²`. -/
theorem shifted_signed_dilation_gap {n m : ℕ}
    (h : Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (L : (Fin n ⊕ Fin n) → Fin m → ℝ) (S : Fin m → ℝ)
    (R : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℝ)
    (s eps : ℝ)
    (hh : ∀ i, 0 < h i) (hgap : eps ≤ s)
    (hneg : (Finset.univ.filter (fun k : Fin m => S k < 0)).card ≤ n)
    (hsplit : ∀ z, dilationQuad h A z - s * metricQuad h z =
      congruenceQuad L S z + remQuad R z)
    (hrem : ∀ z, |remQuad R z| ≤ eps * metricQuad h z) :
    ∀ x : Fin n → ℝ,
      (s - eps) ^ 2 * (∑ i, h i * (x i) ^ 2) ≤ ∑ i, h i * (∑ j, A i j * x j) ^ 2 := by
  intro x
  set δ : ℝ := s - eps
  have hδ_nn : 0 ≤ δ := sub_nonneg.mpr hgap
  by_cases hδ0 : δ = 0
  · rw [hδ0]; norm_num
    exact Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hh i)) (sq_nonneg _)
  have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nn (Ne.symm hδ0)
  by_cases hx0 : x = 0
  · subst hx0; simp
  by_contra hlt
  push Not at hlt
  -- Construct `(n + 1)`-dimensional subspace `U = { (t • x, y) : t ∈ ℝ, y ∈ ℝ^n }`.
  let φ : ℝ × (Fin n → ℝ) →ₗ[ℝ] (Fin n ⊕ Fin n → ℝ) :=
    { toFun := fun p => Sum.elim (p.1 • x) p.2
      map_add' := fun p q => by
        funext a; cases a with
        | inl i => simp [add_smul]
        | inr i => simp
      map_smul' := fun r p => by
        funext a; cases a with
        | inl i => simp [mul_smul]
        | inr i => simp }
  have hφ_inj : Function.Injective φ := by
    intro p q hpq
    have h2 : p.2 = q.2 := by
      funext i
      have := congrFun hpq (Sum.inr i)
      simpa [φ] using this
    have h1x : p.1 • x = q.1 • x := by
      funext i
      have := congrFun hpq (Sum.inl i)
      simpa [φ] using this
    have h1 : p.1 = q.1 := by
      have hex : ∃ i, x i ≠ 0 := by
        by_contra hall; push Not at hall; exact hx0 (funext hall)
      rcases hex with ⟨i0, hi0⟩
      have hi := congrFun h1x i0
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      exact mul_right_cancel₀ hi0 hi
    exact Prod.ext h1 h2
  let U : Submodule ℝ (Fin n ⊕ Fin n → ℝ) := LinearMap.range φ
  have hU_dim : Module.finrank ℝ U = 1 + n := by
    rw [LinearMap.finrank_range_of_inj hφ_inj, Module.finrank_prod, Module.finrank_self,
      Module.finrank_fin_fun]
  -- Construct `K = ker(P_- Lᵀ)` where `P_-` selects negative entries of `S`.
  let NegIdx := { k : Fin m // S k < 0 }
  let ψ : (Fin n ⊕ Fin n → ℝ) →ₗ[ℝ] (NegIdx → ℝ) :=
    { toFun := fun z k => ∑ a, L a k.1 * z a
      map_add' := fun z w => by
        funext k; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r z => by
        funext k
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring }
  let K : Submodule ℝ (Fin n ⊕ Fin n → ℝ) := LinearMap.ker ψ
  have htot_dim : Module.finrank ℝ (Fin n ⊕ Fin n → ℝ) = n + n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]
  have hNeg_card : Fintype.card NegIdx ≤ n := by
    simpa [NegIdx, Fintype.card_subtype] using hneg
  have hK_dim : n ≤ Module.finrank ℝ K := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    have hrange_le : Module.finrank ℝ (LinearMap.range ψ) ≤ n := by
      calc Module.finrank ℝ (LinearMap.range ψ)
          ≤ Module.finrank ℝ (NegIdx → ℝ) := Submodule.finrank_le _
        _ = Fintype.card NegIdx := Module.finrank_fintype_fun_eq_card ℝ
        _ ≤ n := hNeg_card
    have : Module.finrank ℝ (LinearMap.range ψ) + Module.finrank ℝ K = n + n := by
      rw [hrn, htot_dim]
    omega
  -- By Grassmann's formula, `dim(U ⊓ K) ≥ 1`, yielding a nonzero vector `z ∈ U ⊓ K`.
  have hinf_pos : 0 < Module.finrank ℝ (U ⊓ K : Submodule ℝ (Fin n ⊕ Fin n → ℝ)) := by
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq U K
    have hsup_le : Module.finrank ℝ (U ⊔ K : Submodule ℝ (Fin n ⊕ Fin n → ℝ)) ≤ n + n := by
      calc Module.finrank ℝ (U ⊔ K : Submodule ℝ (Fin n ⊕ Fin n → ℝ))
          ≤ Module.finrank ℝ (Fin n ⊕ Fin n → ℝ) := Submodule.finrank_le _
        _ = n + n := htot_dim
    omega
  have hinf_ne_bot : (U ⊓ K : Submodule ℝ (Fin n ⊕ Fin n → ℝ)) ≠ ⊥ := by
    intro hbot
    rw [hbot] at hinf_pos
    simp at hinf_pos
  obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne_bot
  rcases hz_mem with ⟨hzU, hzK⟩
  -- Lower bound from `z ∈ K`: every negative `S k` multiplies `0`, so `zᵀ (L S Lᵀ) z ≥ 0`.
  have hcong_nn : 0 ≤ congruenceQuad L S z := by
    unfold congruenceQuad
    apply Finset.sum_nonneg
    intro k _
    by_cases hSk : S k < 0
    · have hk0 : ∑ a, L a k * z a = 0 := by
        have hψ0 : ψ z = 0 := LinearMap.mem_ker.mp hzK
        exact congrFun hψ0 ⟨k, hSk⟩
      rw [hk0]; norm_num
    · have hSk_nn : 0 ≤ S k := le_of_not_gt hSk
      exact mul_nonneg hSk_nn (sq_nonneg _)
  have hrem_lb : -eps * metricQuad h z ≤ remQuad R z := by
    have := (abs_le.mp (hrem z)).1
    linarith
  have hlower : -eps * metricQuad h z ≤ dilationQuad h A z - s * metricQuad h z := by
    rw [hsplit z]; linarith
  -- Strict upper bound from `z = (t • x, y) ∈ U`: `zᵀ (B_H - s G) z < -eps zᵀ G z`.
  rcases hzU with ⟨⟨t, y⟩, rfl⟩
  have hG_pos : 0 < metricQuad h (φ (t, y)) := metricQuad_pos_of_ne_zero h _ hh hz_ne
  have hAx_lin : ∀ i, ∑ j, A i j * (φ (t, y)) (Sum.inl j) = t * ∑ j, A i j * x j := by
    intro i
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hdil_eq : dilationQuad h A (φ (t, y)) =
      2 * t * ∑ i, h i * y i * (∑ j, A i j * x j) := by
    unfold dilationQuad
    rw [mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hAx_lin i]
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr]
    ring
  have hmet_eq : metricQuad h (φ (t, y)) =
      t ^ 2 * (∑ i, h i * (x i) ^ 2) + ∑ i, h i * (y i) ^ 2 := by
    unfold metricQuad
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr,
      Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  have hupper_strict : dilationQuad h A (φ (t, y)) < δ * metricQuad h (φ (t, y)) := by
    set nx2 : ℝ := ∑ i, h i * (x i) ^ 2
    set ny2 : ℝ := ∑ i, h i * (y i) ^ 2
    set nAx2 : ℝ := ∑ i, h i * (∑ j, A i j * x j) ^ 2
    have hnx2_pos : 0 < nx2 := sum_weighted_sq_pos_of_ne_zero h x hh hx0
    have hny2_nn : 0 ≤ ny2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hh i)) (sq_nonneg _)
    by_cases ht0 : t = 0
    · have hG0 : 0 < metricQuad h (φ (0, y)) := ht0 ▸ hG_pos
      rw [hdil_eq, ht0]; norm_num
      exact mul_pos hδ_pos hG0
    · by_cases hy0 : ny2 = 0
      · have hy_all : ∀ i, y i = 0 := by
          intro i
          have hle : h i * (y i) ^ 2 ≤ ny2 :=
            Finset.single_le_sum (fun j _ => mul_nonneg (le_of_lt (hh j)) (sq_nonneg _))
              (Finset.mem_univ i)
          have hsq0 : (y i) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) (hh i)
          exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
        have hzero : dilationQuad h A (φ (t, y)) = 0 := by
          rw [hdil_eq]
          simp [hy_all]
        rw [hzero]
        exact mul_pos hδ_pos hG_pos
      · have hny2_pos : 0 < ny2 := lt_of_le_of_ne hny2_nn (Ne.symm hy0)
        have ht2_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
        have hcs := weighted_cauchy_schwarz_sq h y (fun i => ∑ j, A i j * x j) hh
        have hsq_lt : (dilationQuad h A (φ (t, y))) ^ 2 < (δ * metricQuad h (φ (t, y))) ^ 2 := by
          have h1 : (dilationQuad h A (φ (t, y))) ^ 2 ≤ 4 * t ^ 2 * ny2 * nAx2 := by
            rw [hdil_eq, mul_pow, mul_pow]
            have hmul : (2 : ℝ) ^ 2 * t ^ 2 * (∑ i, h i * y i * ∑ j, A i j * x j) ^ 2 ≤
                (2 : ℝ) ^ 2 * t ^ 2 * (ny2 * nAx2) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
            linarith
          have h2 : 4 * t ^ 2 * ny2 * nAx2 < 4 * t ^ 2 * ny2 * (δ ^ 2 * nx2) :=
            mul_lt_mul_of_pos_left hlt (by positivity)
          have h3 : 4 * t ^ 2 * ny2 * (δ ^ 2 * nx2) ≤ (δ * (t ^ 2 * nx2 + ny2)) ^ 2 := by
            have hsq : 0 ≤ (δ * (t ^ 2 * nx2 - ny2)) ^ 2 := sq_nonneg _
            nlinarith
          rw [hmet_eq]
          linarith
        have hpos_rhs : 0 < δ * metricQuad h (φ (t, y)) := mul_pos hδ_pos hG_pos
        nlinarith
  -- Combine strict upper bound with lower bound for contradiction.
  linarith

/-- Symmetric weighted-`ℓ∞` row bound certifies the quadratic remainder bound
`|zᵀ R z| ≤ ε zᵀ G z` required by `shifted_signed_dilation_gap`. -/
lemma symmetric_weighted_row_bound_imp_remQuad {n : ℕ}
    (h : Fin n → ℝ) (R : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℝ)
    (w : Fin n ⊕ Fin n → ℝ) (eps : ℝ)
    (hw : ∀ a, 0 < w a)
    (hsym : ∀ a b, R a b = R b a)
    (hrow : ∀ a, ∑ b, |R a b| * w b ≤ eps * (Sum.elim h h a) * w a) :
    ∀ z : Fin n ⊕ Fin n → ℝ, |remQuad R z| ≤ eps * metricQuad h z := by
  intro z
  have hstep1 : |remQuad R z| ≤ ∑ a, ∑ b, |R a b| * (|z a| * |z b|) := by
    unfold remQuad
    calc |∑ a, z a * ∑ b, R a b * z b|
        ≤ ∑ a, |z a * ∑ b, R a b * z b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, |z a| * ∑ b, |R a b * z b| := by
          apply Finset.sum_le_sum; intro a _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ = ∑ a, ∑ b, |R a b| * (|z a| * |z b|) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by rw [abs_mul]; ring
  -- Weighted AM-GM: `|z a| * |z b| ≤ (1/2) * (w b / w a * z_a^2 + w a / w b * z_b^2)`.
  have hamgm : ∀ a b, |z a| * |z b| ≤
      (w b / w a * (z a) ^ 2 + w a / w b * (z b) ^ 2) / 2 := by
    intro a b
    have hwa : 0 < w a := hw a
    have hwb : 0 < w b := hw b
    have hsq : 0 ≤ (w b * |z a| - w a * |z b|) ^ 2 := sq_nonneg _
    have hprod : 2 * (w a * w b) * (|z a| * |z b|) ≤
        w b ^ 2 * (z a) ^ 2 + w a ^ 2 * (z b) ^ 2 := by
      have hza : |z a| ^ 2 = (z a) ^ 2 := sq_abs _
      have hzb : |z b| ^ 2 = (z b) ^ 2 := sq_abs _
      nlinarith
    have hden : 0 < 2 * (w a * w b) := by positivity
    rw [le_div_iff₀ (by positivity)]
    have hrew : (w b / w a * (z a) ^ 2 + w a / w b * (z b) ^ 2) * (w a * w b) =
        w b ^ 2 * (z a) ^ 2 + w a ^ 2 * (z b) ^ 2 := by
      have hwa_ne : w a ≠ 0 := ne_of_gt hwa
      have hwb_ne : w b ≠ 0 := ne_of_gt hwb
      field_simp [hwa_ne, hwb_ne]
    nlinarith
  have hstep2 : ∑ a, ∑ b, |R a b| * (|z a| * |z b|) ≤
      ∑ a, (z a) ^ 2 / w a * (∑ b, |R a b| * w b) := by
    have hbound : ∑ a, ∑ b, |R a b| * (|z a| * |z b|) ≤
        (∑ a, ∑ b, |R a b| * (w b / w a * (z a) ^ 2) / 2) +
        (∑ a, ∑ b, |R a b| * (w a / w b * (z b) ^ 2) / 2) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro a _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro b _
      have := mul_le_mul_of_nonneg_left (hamgm a b) (abs_nonneg (R a b))
      linarith
    have hsym_sum :
        (∑ a, ∑ b, |R a b| * (w a / w b * (z b) ^ 2) / 2) =
        (∑ a, ∑ b, |R a b| * (w b / w a * (z a) ^ 2) / 2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hsym b a]
    have hcombine :
        (∑ a, ∑ b, |R a b| * (w b / w a * (z a) ^ 2) / 2) +
        (∑ a, ∑ b, |R a b| * (w b / w a * (z a) ^ 2) / 2) =
        ∑ a, (z a) ^ 2 / w a * (∑ b, |R a b| * w b) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    linarith
  have hstep3 : ∑ a, (z a) ^ 2 / w a * (∑ b, |R a b| * w b) ≤ eps * metricQuad h z := by
    calc ∑ a, (z a) ^ 2 / w a * (∑ b, |R a b| * w b)
        ≤ ∑ a, (z a) ^ 2 / w a * (eps * (Sum.elim h h a) * w a) := by
          apply Finset.sum_le_sum; intro a _
          exact mul_le_mul_of_nonneg_left (hrow a)
            (div_nonneg (sq_nonneg _) (le_of_lt (hw a)))
      _ = eps * ∑ a, (Sum.elim h h a) * (z a) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hwa : w a ≠ 0 := ne_of_gt (hw a)
          field_simp [hwa]
      _ = eps * metricQuad h z := by
          unfold metricQuad
          rw [Fintype.sum_sum_type]
          simp
  exact le_trans hstep1 (le_trans hstep2 hstep3)

/-- **Tier-1 First-Order Shifted Signed-Dilation Certificate**:
Symmetric weighted-`ℓ∞` row bounds `∑_b |R a b| w_b ≤ ε G_{aa} w_a` on `R = B_H - s G - L S Lᵀ`
with `#{k | S k < 0} ≤ n` directly certify `σ_{min,H}(A) ≥ s - ε` without squaring `Aᵀ H A`. -/
theorem shifted_signed_dilation_schur_cert {n m : ℕ}
    (h : Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (L : (Fin n ⊕ Fin n) → Fin m → ℝ) (S : Fin m → ℝ)
    (R : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℝ)
    (w : Fin n ⊕ Fin n → ℝ) (s eps : ℝ)
    (hh : ∀ i, 0 < h i) (hw : ∀ a, 0 < w a) (hgap : eps ≤ s)
    (hneg : (Finset.univ.filter (fun k : Fin m => S k < 0)).card ≤ n)
    (hsym : ∀ a b, R a b = R b a)
    (hsplit : ∀ z, dilationQuad h A z - s * metricQuad h z =
      congruenceQuad L S z + remQuad R z)
    (hrow : ∀ a, ∑ b, |R a b| * w b ≤ eps * (Sum.elim h h a) * w a) :
    ∀ x : Fin n → ℝ,
      (s - eps) ^ 2 * (∑ i, h i * (x i) ^ 2) ≤ ∑ i, h i * (∑ j, A i j * x j) ^ 2 :=
  shifted_signed_dilation_gap h A L S R s eps hh hgap hneg hsplit
    (symmetric_weighted_row_bound_imp_remQuad h R w eps hw hsym hrow)

/-! ## Section 2: Global Rank-1 Orientation Projector & 3-Stage Blind Contraction -/

/-- Weighted inner product `⟨u, v⟩_h = ∑_i h_i u_i v_i`. -/
def wdot {n : ℕ} (h u v : Fin n → ℝ) : ℝ := ∑ i, h i * u i * v i

/-- Weighted squared norm `‖u‖_h² = ∑_i h_i u_i²`. -/
def wnormSq {n : ℕ} (h u : Fin n → ℝ) : ℝ := ∑ i, h i * (u i) ^ 2

/-- Global rank-1 orientation projector `Q_p(j) = j - (⟨p, j⟩_h / ‖p‖_h²) p` (identity if `p = 0`). -/
def globalProj {n : ℕ} (h p j : Fin n → ℝ) : Fin n → ℝ :=
  if wnormSq h p = 0 then j
  else fun i => j i - (wdot h p j / wnormSq h p) * p i

/-- **Blind-Space Invariance of Global Rank-1 Projector**:
Whenever `j` is `h`-orthogonal to `p`, `Q_p(j) = j` identically. -/
theorem global_projector_blind_orthogonality {n : ℕ} (h p j : Fin n → ℝ)
    (horth : wdot h p j = 0) : globalProj h p j = j := by
  unfold globalProj
  split_ifs with h0
  · rfl
  · funext i; simp [horth]

/-- Matrix-vector product `(B v)_i = ∑_j B_{ij} v_j`. -/
def matVec {n : ℕ} (B : Fin n → Fin n → ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, B i j * v j

/-- Exact single-stage backward-Euler energy dissipation identity:
if `c_prev - c_next = κ B c_next`, then
`‖c_prev‖_h² - ‖c_next‖_h² = ‖c_prev - c_next‖_h² + 2 κ ⟨c_next, B c_next⟩_h`. -/
theorem spd_be_stage_dissipation {n : ℕ} (h : Fin n → ℝ) (B : Fin n → Fin n → ℝ)
    (c_prev c_next : Fin n → ℝ) (κ : ℝ)
    (hbe : ∀ i, c_prev i - c_next i = κ * matVec B c_next i) :
    wnormSq h c_prev - wnormSq h c_next =
      wnormSq h (fun i => c_prev i - c_next i) + 2 * κ * wdot h c_next (matVec B c_next) := by
  unfold wnormSq wdot
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := hbe i
  have hcp : c_prev i = c_next i + κ * matVec B c_next i := by linarith
  dsimp only
  rw [hcp]
  ring

private lemma psd_bilinear_triangle {n : ℕ} (h : Fin n → ℝ) (B : Fin n → Fin n → ℝ)
    (hsym : ∀ u v, wdot h u (matVec B v) = wdot h v (matVec B u))
    (hpsd : ∀ u, 0 ≤ wdot h u (matVec B u))
    (u w : Fin n → ℝ) :
    wdot h (fun i => u i + w i) (matVec B (fun i => u i + w i)) ≤
      2 * wdot h u (matVec B u) + 2 * wdot h w (matVec B w) := by
  have hlin : ∀ a b : Fin n → ℝ,
      wdot h (fun i => a i + b i) (matVec B (fun i => a i + b i)) =
      wdot h a (matVec B a) + 2 * wdot h a (matVec B b) + wdot h b (matVec B b) := by
    intro a b
    have hmb : ∀ i, matVec B (fun j => a j + b j) i = matVec B a i + matVec B b i := by
      intro i; unfold matVec
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hexp :
        wdot h (fun i => a i + b i) (matVec B (fun i => a i + b i)) =
        wdot h a (matVec B a) + wdot h a (matVec B b) +
        wdot h b (matVec B a) + wdot h b (matVec B b) := by
      unfold wdot
      simp_rw [hmb, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, hsym b a]
    ring
  have hdiff : 0 ≤ wdot h (fun i => u i + (-w i)) (matVec B (fun i => u i + (-w i))) := hpsd _
  have hneg : wdot h u (matVec B (fun i => -w i)) = -wdot h u (matVec B w) := by
    unfold wdot matVec
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsum : ∑ j, B i j * -w j = -(∑ j, B i j * w j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]; ring
  have hneg2 : wdot h (fun i => -w i) (matVec B (fun i => -w i)) = wdot h w (matVec B w) := by
    unfold wdot matVec
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsum : ∑ j, B i j * -w j = -(∑ j, B i j * w j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]; ring
  have h1 := hlin u w
  have h2 := hlin u (fun i => -w i)
  rw [hneg, hneg2] at h2
  linarith

/-- **Sharp Piecewise 3-Stage BE Blind-Mode Contraction Theorem**:
For three `h`-symmetric PSD operators `B_0, B_1, B_2` with `∑_a ⟨v, B_a v⟩_h = λ ‖v‖_h²`
(`λ > 0, κ > 0`) and three BE stages `c_0 → c_1 → c_2 → c_3`, putting `a = κ λ`,
the exact relative energy loss satisfies
`a / (max 1 (6 a) + a) * ‖c_0‖_h² ≤ ‖c_0‖_h² - ‖c_3‖_h²`
(yielding `a / (1 + a)` for `a ≤ 1/6` and the full stiff floor `1/7` for EVERY `a ≥ 1/6`). -/
theorem three_stage_be_blind_contraction_sharp {n : ℕ}
    (h : Fin n → ℝ) (B0 B1 B2 : Fin n → Fin n → ℝ)
    (c0 c1 c2 c3 : Fin n → ℝ) (κ lam : ℝ)
    (hh : ∀ i, 0 < h i) (hκ : 0 < κ) (hlam : 0 < lam)
    (hsym0 : ∀ u v, wdot h u (matVec B0 v) = wdot h v (matVec B0 u))
    (hsym1 : ∀ u v, wdot h u (matVec B1 v) = wdot h v (matVec B1 u))
    (hpsd0 : ∀ u, 0 ≤ wdot h u (matVec B0 u))
    (hpsd1 : ∀ u, 0 ≤ wdot h u (matVec B1 u))
    (hpsd2 : ∀ u, 0 ≤ wdot h u (matVec B2 u))
    (hsumB : ∀ u, wdot h u (matVec B0 u) + wdot h u (matVec B1 u) + wdot h u (matVec B2 u) =
      lam * wnormSq h u)
    (hbe0 : ∀ i, c0 i - c1 i = κ * matVec B0 c1 i)
    (hbe1 : ∀ i, c1 i - c2 i = κ * matVec B1 c2 i)
    (hbe2 : ∀ i, c2 i - c3 i = κ * matVec B2 c3 i) :
    (κ * lam) / (max 1 (6 * (κ * lam)) + κ * lam) * wnormSq h c0 ≤
      wnormSq h c0 - wnormSq h c3 := by
  set a : ℝ := κ * lam
  have ha : 0 < a := mul_pos hκ hlam
  set δ0 : Fin n → ℝ := fun i => c0 i - c1 i
  set δ1 : Fin n → ℝ := fun i => c1 i - c2 i
  set δ2 : Fin n → ℝ := fun i => c2 i - c3 i
  set Sδ : ℝ := wnormSq h δ0 + wnormSq h δ1 + wnormSq h δ2
  set SB : ℝ := wdot h c1 (matVec B0 c1) + wdot h c2 (matVec B1 c2) + wdot h c3 (matVec B2 c3)
  set L : ℝ := wnormSq h c0 - wnormSq h c3
  have hd0 := spd_be_stage_dissipation h B0 c0 c1 κ hbe0
  have hd1 := spd_be_stage_dissipation h B1 c1 c2 κ hbe1
  have hd2 := spd_be_stage_dissipation h B2 c2 c3 κ hbe2
  have hL_eq : L = Sδ + 2 * κ * SB := by linarith
  have hSδ_nn : 0 ≤ Sδ := by
    have p0 : 0 ≤ wnormSq h δ0 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hh i)) (sq_nonneg _)
    have p1 : 0 ≤ wnormSq h δ1 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hh i)) (sq_nonneg _)
    have p2 : 0 ≤ wnormSq h δ2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hh i)) (sq_nonneg _)
    linarith
  have hSB_nn : 0 ≤ SB := by linarith [hpsd0 c1, hpsd1 c2, hpsd2 c3]
  -- Each `B_j ≤ lam * I` since all three are PSD and sum to `lam * I`.
  have hB0_le : ∀ u, wdot h u (matVec B0 u) ≤ lam * wnormSq h u := fun u => by
    linarith [hsumB u, hpsd1 u, hpsd2 u]
  have hB1_le : ∀ u, wdot h u (matVec B1 u) ≤ lam * wnormSq h u := fun u => by
    linarith [hsumB u, hpsd0 u, hpsd2 u]
  -- Split `c3 = c1 + (c3 - c1)` and `c3 = c2 + (c3 - c2)` in the PSD forms.
  have htri0 : wdot h c3 (matVec B0 c3) ≤
      2 * wdot h c1 (matVec B0 c1) + 2 * wdot h (fun i => c3 i - c1 i)
        (matVec B0 (fun i => c3 i - c1 i)) := by
    have heq : c3 = fun i => c1 i + (c3 i - c1 i) := by funext i; ring
    conv_lhs => rw [heq]
    exact psd_bilinear_triangle h B0 hsym0 hpsd0 c1 (fun i => c3 i - c1 i)
  have htri1 : wdot h c3 (matVec B1 c3) ≤
      2 * wdot h c2 (matVec B1 c2) + 2 * wdot h (fun i => c3 i - c2 i)
        (matVec B1 (fun i => c3 i - c2 i)) := by
    have heq : c3 = fun i => c2 i + (c3 i - c2 i) := by funext i; ring
    conv_lhs => rw [heq]
    exact psd_bilinear_triangle h B1 hsym1 hpsd1 c2 (fun i => c3 i - c2 i)
  -- Exact chain norm bound: `‖c3 - c1‖² + ‖c3 - c2‖² ≤ 2 ‖δ1‖² + 3 ‖δ2‖² ≤ 3 Sδ`.
  have hchain : wnormSq h (fun i => c3 i - c1 i) + wnormSq h (fun i => c3 i - c2 i) ≤ 3 * Sδ := by
    have h1 : wnormSq h (fun i => c3 i - c1 i) ≤ 2 * wnormSq h δ1 + 2 * wnormSq h δ2 := by
      unfold wnormSq
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro i _
      have hsq : 0 ≤ h i * (δ1 i - δ2 i) ^ 2 := mul_nonneg (le_of_lt (hh i)) (sq_nonneg _)
      have hsum : c3 i - c1 i = -(δ1 i + δ2 i) := by dsimp [δ1, δ2]; ring
      dsimp only
      rw [hsum]
      nlinarith
    have h2 : wnormSq h (fun i => c3 i - c2 i) = wnormSq h δ2 := by
      unfold wnormSq
      refine Finset.sum_congr rfl fun i _ => ?_
      have hneg : c3 i - c2 i = -δ2 i := by dsimp [δ2]; ring
      dsimp only
      rw [hneg]; ring
    have h0_nn : 0 ≤ wnormSq h δ0 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hh i)) (sq_nonneg _)
    have h1_nn : 0 ≤ wnormSq h δ1 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hh i)) (sq_nonneg _)
    linarith
  have hv_bound : a * wnormSq h c3 ≤ 2 * κ * SB + 6 * a * Sδ := by
    have h1 : lam * wnormSq h c3 ≤
        2 * SB + 2 * lam * (wnormSq h (fun i => c3 i - c1 i) + wnormSq h (fun i => c3 i - c2 i)) := by
      have h2 := hsumB c3
      have h3 := hB0_le (fun i => c3 i - c1 i)
      have h4 := hB1_le (fun i => c3 i - c2 i)
      have h5 := hpsd2 c3
      linarith
    have h6 : lam * wnormSq h c3 ≤ 2 * SB + 6 * lam * Sδ := by nlinarith
    have h7 := mul_le_mul_of_nonneg_left h6 (le_of_lt hκ)
    dsimp [a]
    nlinarith
  -- Bound `2 κ SB + 6 a Sδ ≤ max 1 (6 a) * (Sδ + 2 κ SB) = max 1 (6 a) * L`.
  have hmax_bound : a * wnormSq h c3 ≤ max 1 (6 * a) * L := by
    have h1 : 1 ≤ max 1 (6 * a) := le_max_left _ _
    have h2 : 6 * a ≤ max 1 (6 * a) := le_max_right _ _
    have hκSB : 0 ≤ 2 * κ * SB := by positivity
    have h3 : 2 * κ * SB ≤ max 1 (6 * a) * (2 * κ * SB) := by nlinarith
    have h4 : 6 * a * Sδ ≤ max 1 (6 * a) * Sδ := by nlinarith
    rw [hL_eq]
    linarith
  have hden_pos : 0 < max 1 (6 * a) + a := by
    have : (1 : ℝ) ≤ max 1 (6 * a) := le_max_left _ _
    linarith
  have hcore : a * wnormSq h c0 ≤ (max 1 (6 * a) + a) * L := by
    have hc0 : wnormSq h c0 = L + wnormSq h c3 := by dsimp [L]; ring
    rw [hc0]
    nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  linarith

/-- **Uniform 3-Stage Relative Blind Contraction Corollary**:
`a / (1 + 7 a) * ‖c_0‖_h² ≤ ‖c_0‖_h² - ‖c_3‖_h²` for all `a = κ λ > 0`. -/
theorem three_stage_be_blind_contraction {n : ℕ}
    (h : Fin n → ℝ) (B0 B1 B2 : Fin n → Fin n → ℝ)
    (c0 c1 c2 c3 : Fin n → ℝ) (κ lam : ℝ)
    (hh : ∀ i, 0 < h i) (hκ : 0 < κ) (hlam : 0 < lam)
    (hsym0 : ∀ u v, wdot h u (matVec B0 v) = wdot h v (matVec B0 u))
    (hsym1 : ∀ u v, wdot h u (matVec B1 v) = wdot h v (matVec B1 u))
    (hpsd0 : ∀ u, 0 ≤ wdot h u (matVec B0 u))
    (hpsd1 : ∀ u, 0 ≤ wdot h u (matVec B1 u))
    (hpsd2 : ∀ u, 0 ≤ wdot h u (matVec B2 u))
    (hsumB : ∀ u, wdot h u (matVec B0 u) + wdot h u (matVec B1 u) + wdot h u (matVec B2 u) =
      lam * wnormSq h u)
    (hbe0 : ∀ i, c0 i - c1 i = κ * matVec B0 c1 i)
    (hbe1 : ∀ i, c1 i - c2 i = κ * matVec B1 c2 i)
    (hbe2 : ∀ i, c2 i - c3 i = κ * matVec B2 c3 i) :
    (κ * lam) / (1 + 7 * (κ * lam)) * wnormSq h c0 ≤
      wnormSq h c0 - wnormSq h c3 := by
  have hsharp := three_stage_be_blind_contraction_sharp h B0 B1 B2 c0 c1 c2 c3 κ lam
    hh hκ hlam hsym0 hsym1 hpsd0 hpsd1 hpsd2 hsumB hbe0 hbe1 hbe2
  set a : ℝ := κ * lam
  have ha : 0 < a := mul_pos hκ hlam
  have hmax_le : max 1 (6 * a) + a ≤ 1 + 7 * a := by
    have : max 1 (6 * a) ≤ 1 + 6 * a := max_le (by linarith) (by linarith)
    linarith
  have hden1 : 0 < max 1 (6 * a) + a := by
    have : (1 : ℝ) ≤ max 1 (6 * a) := le_max_left _ _
    linarith
  have hfrac : a / (1 + 7 * a) ≤ a / (max 1 (6 * a) + a) :=
    div_le_div_of_nonneg_left (le_of_lt ha) hden1 hmax_le
  have hc0_nn : 0 ≤ wnormSq h c0 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hh i)) (sq_nonneg _)
  exact le_trans (mul_le_mul_of_nonneg_right hfrac hc0_nn) hsharp

/-! ## Section 3: Exact 6-Moment Covariance Identity for `48/24` Factor-DAG Braginskii Tensor -/

/-- **Trilinear + Axis Covariance Identity (justifies `verify_braginskii_factor_dag_u256`)**:
For any target `u_r = m_r + p_r` (`r ∈ {0, 1, 2}`) with `u_r = a * b_r / (d * h_r)` and trilinear
corner probabilities `w(ε) = ∏_r (ε_r ? p_r : 1 - p_r)` (`ε ∈ {0, 1}^3`), the 8 trilinear corners
plus the 3 axis variance compensators reproduce all 6 symmetric moments of
`k_p I + (k_l - k_p) (b ⊗ b) / ‖b‖²` identically. -/
theorem trilinear_factor_dag_moments_identity
    (b h m p : Fin 3 → ℝ) (a d kp kl : ℝ)
    (ha : a ≠ 0) (hd : d ≠ 0) (hh : ∀ r, h r ≠ 0)
    (hss : (b 0) ^ 2 + (b 1) ^ 2 + (b 2) ^ 2 ≠ 0)
    (hmp : ∀ r, m r + p r = a * b r / (d * h r)) :
    let ss : ℝ := (b 0) ^ 2 + (b 1) ^ 2 + (b 2) ^ 2
    let cfac : ℝ := (kl - kp) * d ^ 2 / (a ^ 2 * ss)
    let bitOf : (Bool × Bool × Bool) → Fin 3 → Bool := fun ⟨e0, e1, e2⟩ r =>
      match r with
      | ⟨0, _⟩ => e0
      | ⟨1, _⟩ => e1
      | ⟨2, _⟩ => e2
    let wCorner : (Bool × Bool × Bool) → ℝ := fun ε =>
      cfac * ∏ r : Fin 3, (if bitOf ε r then p r else 1 - p r)
    let vCorner : (Bool × Bool × Bool) → Fin 3 → ℝ := fun ε r =>
      m r + if bitOf ε r then 1 else 0
    let wAxis : Fin 3 → ℝ := fun r =>
      (kp - (kl - kp) * d ^ 2 * (h r) ^ 2 * p r * (1 - p r) / (a ^ 2 * ss)) / (h r) ^ 2
    ∀ r s : Fin 3,
      (∑ ε : Bool × Bool × Bool, wCorner ε * (h r * vCorner ε r) * (h s * vCorner ε s)) +
      (if r = s then wAxis r * (h r) ^ 2 else 0) =
      (if r = s then kp else 0) + (kl - kp) * b r * b s / ss := by
  dsimp only
  set ss : ℝ := (b 0) ^ 2 + (b 1) ^ 2 + (b 2) ^ 2
  set cfac : ℝ := (kl - kp) * d ^ 2 / (a ^ 2 * ss)
  let bitOf : (Bool × Bool × Bool) → Fin 3 → Bool := fun ⟨e0, e1, e2⟩ r =>
    match r with
    | ⟨0, _⟩ => e0
    | ⟨1, _⟩ => e1
    | ⟨2, _⟩ => e2
  -- Elementary 3-bit Bernoulli sum identities for mean `m + p` and covariance `diag(p (1 - p))`.
  have hbernoulli : ∀ r s : Fin 3,
      (∑ ε : Bool × Bool × Bool,
        (∏ t : Fin 3, (if bitOf ε t then p t else 1 - p t)) *
        (m r + if bitOf ε r then 1 else 0) * (m s + if bitOf ε s then 1 else 0)) =
      (m r + p r) * (m s + p s) + if r = s then p r * (1 - p r) else 0 := by
    intro r s
    fin_cases r <;> fin_cases s <;>
    · simp [Fintype.sum_prod_type, Fin.prod_univ_three, bitOf]
      ring
  intro r s
  have hcorner :
      (∑ ε : Bool × Bool × Bool,
        (cfac * ∏ t : Fin 3, (if bitOf ε t then p t else 1 - p t)) *
        (h r * (m r + if bitOf ε r then 1 else 0)) * (h s * (m s + if bitOf ε s then 1 else 0))) =
      cfac * h r * h s * ((m r + p r) * (m s + p s) + if r = s then p r * (1 - p r) else 0) := by
    rw [← hbernoulli r s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ε _ => by ring
  rw [hcorner, hmp r, hmp s]
  have hhr : h r ≠ 0 := hh r
  have hhs : h s ≠ 0 := hh s
  by_cases hrs : r = s
  · subst hrs
    simp only [ite_true]
    dsimp [cfac]
    field_simp [ha, hd, hhr, hss]
    ring
  · simp only [hrs, ite_false, add_zero]
    dsimp [cfac]
    field_simp [ha, hd, hhr, hhs, hss]
    ring

/-! ## Section 4: Five Falsifying Counterexamples Testing Exact Hypothesis Boundaries -/

/-- **Counterexample D1 (Sharpness of Negative-Sign Count `≤ n`)**:
For `n = 1` and `m = 2`, allowing `n + 1 = 2` negative signs `S = (-1, -1)` lets the singular
zero matrix `A = 0` satisfy `B_H - s G = L S Lᵀ` with `R = 0` for every `s > 0`. -/
theorem shifted_dilation_needs_negative_count_le_n (s : ℝ) (hs : 0 < s) :
    let h : Fin 1 → ℝ := fun _ => 1
    let A : Fin 1 → Fin 1 → ℝ := fun _ _ => 0
    let L : (Fin 1 ⊕ Fin 1) → Fin 2 → ℝ := fun a k =>
      if a = Sum.inl 0 ∧ k = 0 then Real.sqrt s
      else if a = Sum.inr 0 ∧ k = 1 then Real.sqrt s
      else 0
    let S : Fin 2 → ℝ := fun _ => -1
    (∀ z, dilationQuad h A z - s * metricQuad h z = congruenceQuad L S z) ∧
    (∑ i, h i * (∑ j, A i j * (1 : ℝ)) ^ 2) = 0 := by
  dsimp only
  constructor
  · intro z
    unfold dilationQuad metricQuad congruenceQuad
    simp [Fin.sum_univ_two, Fintype.sum_sum_type]
    have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt (le_of_lt hs)
    nlinarith [mul_pow (Real.sqrt s) (z (Sum.inl 0)) 2,
               mul_pow (Real.sqrt s) (z (Sum.inr 0)) 2]
  · simp

/-- **Counterexample D2 (Asymmetric `R` Breaks Weighted Row-Sum Quadratic Bound)**:
On `2` coordinates with `h = 1`, the asymmetric matrix `R = [[0, 1], [0, 0]]` satisfies the
weighted-`ℓ∞` row bound `∑_b |R a b| w_b ≤ (1/10) w_a` with `w = (10, 1)`, yet `z = (1, 1)` gives
`|zᵀ R z| = 1 > (1/10) * zᵀ G z = 1/5` (proving symmetry or two-sided Schur is indispensable). -/
theorem shifted_dilation_asymmetric_R_breaks_row_bound :
    let h : Fin 1 → ℝ := fun _ => 1
    let R : (Fin 1 ⊕ Fin 1) → (Fin 1 ⊕ Fin 1) → ℝ := fun a b =>
      match a, b with
      | Sum.inl _, Sum.inr _ => 1
      | _, _ => 0
    let w : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ => 10) (fun _ => 1)
    let z : Fin 1 ⊕ Fin 1 → ℝ := fun _ => 1
    (∀ a, 0 < w a) ∧
    (∀ a, ∑ b, |R a b| * w b ≤ (1 / 10 : ℝ) * (Sum.elim h h a) * w a) ∧
    (1 / 10 : ℝ) * metricQuad h z < |remQuad R z| := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro a; cases a with
    | inl i => fin_cases i; norm_num
    | inr i => fin_cases i; norm_num
  · intro a; cases a with
    | inl i =>
      fin_cases i; simp [Fintype.sum_sum_type]
    | inr i =>
      fin_cases i; simp
  · unfold metricQuad remQuad
    simp [Fintype.sum_sum_type]
    norm_num

/-- **Counterexample G1 (Global Projector Requires `⟨p, j⟩_h = 0`)**:
For any `h > 0` and any nonzero current `j`, choosing aligned background `p = j` gives
`globalProj h p j = 0` identically (proving orthogonality cannot be dropped on arbitrary
nonuniform backgrounds). -/
theorem global_projector_collapses_aligned_background {n : ℕ}
    (h j : Fin n → ℝ) (hh : ∀ i, 0 < h i) (hj : j ≠ 0) :
    globalProj h j j = 0 := by
  have hpos : 0 < wnormSq h j := sum_weighted_sq_pos_of_ne_zero h j hh hj
  have hne : wnormSq h j ≠ 0 := ne_of_gt hpos
  have hdot : wdot h j j = wnormSq h j := by
    unfold wdot wnormSq
    refine Finset.sum_congr rfl fun i _ => by ring
  unfold globalProj
  rw [if_neg hne, hdot, div_self hne]
  funext i; simp

/-- **Counterexample G2 (Stiff Saturation Ceiling `< 1` Is Unavoidable for Operator-Split BE)**:
On `ℝ²` with `B0 = [[1, 0], [0, 0]]`, `B1 = [[1/2, 1/2], [1/2, 1/2]]`, `B2 = 0`:
`B0 + B1 + B2` is strictly SPD (`⟨v, (B0 + B1) v⟩ ≥ (1/4) ‖v‖²`), yet starting from `c0 = (0, 1)`,
exact 3-stage BE retains `‖c3‖² = 1/2 + 1 / (2 (1 + κ)²) > 1/2` for EVERY `κ > 0` (relative loss
strictly `< 1/2` even as `κ → ∞`). -/
theorem three_stage_stiff_splitting_ceiling_lt_one (κ : ℝ) (hκ : 0 < κ) :
    let h : Fin 2 → ℝ := fun _ => 1
    let B0 : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 0]]
    let B1 : Fin 2 → Fin 2 → ℝ := ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]]
    let B2 : Fin 2 → Fin 2 → ℝ := fun _ _ => 0
    let c0 : Fin 2 → ℝ := ![0, 1]
    let c1 : Fin 2 → ℝ := ![0, 1]
    let c2 : Fin 2 → ℝ := ![-κ / (2 * (1 + κ)), (2 + κ) / (2 * (1 + κ))]
    let c3 : Fin 2 → ℝ := c2
    (∀ v, (1 / 4 : ℝ) * wnormSq h v ≤
      wdot h v (matVec B0 v) + wdot h v (matVec B1 v) + wdot h v (matVec B2 v)) ∧
    (∀ i, c0 i - c1 i = κ * matVec B0 c1 i) ∧
    (∀ i, c1 i - c2 i = κ * matVec B1 c2 i) ∧
    (∀ i, c2 i - c3 i = κ * matVec B2 c3 i) ∧
    wnormSq h c0 - wnormSq h c3 < (1 / 2 : ℝ) * wnormSq h c0 := by
  dsimp only
  have h1κ : 0 < 1 + κ := by linarith
  have h1κ_ne : 1 + κ ≠ 0 := ne_of_gt h1κ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v
    unfold wnormSq wdot matVec
    simp [Fin.sum_univ_two]
    have hsq : 0 ≤ (v 0 + 2 * v 1 / 3) ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg (v 0 + v 1 / 2), sq_nonneg (v 1)]
  · intro i; fin_cases i <;> simp [matVec]
  · intro i; fin_cases i <;>
    · simp [matVec, Fin.sum_univ_two]
      field_simp [h1κ_ne]
      ring
  · intro i; fin_cases i <;> simp [matVec]
  · unfold wnormSq
    simp [Fin.sum_univ_two]
    have hsq : (-κ / (2 * (1 + κ))) ^ 2 + ((2 + κ) / (2 * (1 + κ))) ^ 2 =
        1 / 2 + 1 / (2 * (1 + κ) ^ 2) := by
      field_simp [h1κ_ne]
      ring
    rw [hsq]
    have hpos : (0 : ℝ) < 1 / (2 * (1 + κ) ^ 2) := by positivity
    linarith

/-- **Counterexample W1 (Periodic Wide-Stencil Aliasing Gives Positive Moment Yet Zero Action)**:
On a periodic `n`-cell ring (`n ≥ 1`), an unwrapped offset `Δ = n` has strictly positive unwrapped
second moment `w * (n * h)² > 0`, yet identically zero periodic graph action `g * (T i - T ((i + n) % n)) = 0`. -/
theorem wide_stencil_periodic_aliasing_zero_action {n : ℕ} (hn : 0 < n)
    (w h g : ℝ) (hw : 0 < w) (hh : 0 < h) (T : Fin n → ℝ) (i : Fin n) :
    0 < w * ((n : ℝ) * h) ^ 2 ∧
    g * (T i - T ⟨(i.1 + n) % n, Nat.mod_lt _ hn⟩) = 0 := by
  constructor
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  · have hidx : (⟨(i.1 + n) % n, Nat.mod_lt _ hn⟩ : Fin n) = i := by
      ext
      simp [Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    rw [hidx, sub_self, mul_zero]

end

end Mhd.ShiftedDilationAndGlobalProjector
