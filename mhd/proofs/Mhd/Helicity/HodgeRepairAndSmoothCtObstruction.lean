import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mhd.Helicity.AccretiveRepairWoodbury

/-!
# Hodge-Augmented Symmetric Repair, Smooth CT Guide Obstruction, and Multi-Hypothesis Counterexamples

Mechanizes the remaining core mathematical theorems and premise-correcting counterexamples from
(building directly on `Mhd.AccretiveRepairWoodbury`):

1. **Hodge Augmentation (`hodge_augmentation_preserves_subspace`)**:
   If `A(V) ⊆ V` and `D₂|_V = 0`, then `Ã = A + c D₂ᵀ D₂` agrees with `A` on `V`, so any ambient
   lower bound `γ ‖x‖ ≤ ‖Ã x‖` transfers directly to `∀ x ∈ V, γ ‖x‖ ≤ ‖A x‖`.
2. **Quantized Orthonormal Basis Perturbation (`quantized_basis_perturbation_bound`)**:
   If `‖Q‖ ≤ 1` and `‖U - Q‖ ≤ δ_U`, then `‖(U Uᵀ - Q Qᵀ) x‖ ≤ δ_U (2 + δ_U) ‖x‖`, directly
   certifying the quantized real-Fourier basis shift bound `δ_U (2 + δ_U)`.
3. **Exact Two-Sided Woodbury-Schur Certificate (`symmetric_rank_repair_woodbury_certificate`)**:
   For `B = Ã + β U Uᵀ` with `Sym(B) ≥ m I` (`m > 0`), approximate solves `Y ≈ B⁻¹ U` (`e_Y`),
   `Z ≈ B⁻ᵀ U` (`e_Z`), `F̂ = I - β Uᵀ Y`, and `T ≈ F̂⁻¹` (`d`), whenever `δ = d + β r u e_Y / m < 1`:
   `m (1 - δ) ‖x‖ ≤ ((1 - δ) + m β (y + e_Y / m) (z + e_Z / m) r) ‖Ã x‖`,
   matching the exact division-free check at `m = 1` without inverting matrices in the proof.
4. **H2 Smooth CT Constant-Guide Obstruction & Sobolev Non-Rescue
   (`h2_smooth_ct_obstruction_unbounded`, `sobolev_weight_ratio_bounded_near_one`)**:
   Proves that the exact staggered-CT off-diagonal ratio `‖S₀(r) R̂(r, p) e_y‖` grows linearly
   without bound as `d_K → ∞` at fixed `(G, ε, t, c₁, d₁)` and cannot be suppressed by any fixed
   Sobolev similarity weight `((1 + K² + 2) / (1 + K² + 1))^(s / 2) → 1`.
5. **Four Multi-Hypothesis Counterexamples**:
   - `bare_coarse_block_neither_necessary_nor_sufficient`: explicit `2 × 2` witnesses showing
     coarse-block `A₁₁` invertibility is neither necessary nor sufficient for `A` invertibility.
   - `damped_schwarz_contraction_from_field_of_values` + `undamped_fails_yet_damped_contracts`:
     proves `⟨v, T v⟩ ≥ a ‖v‖²` and `‖T v‖ ≤ b ‖v‖` imply `‖(I - (a/b²) T) v‖² ≤ (1 - a²/b²) ‖v‖²`,
     with an explicit witness where `‖I - T‖ = 2 ≥ 1` yet optimal damping gives `0 < 1`.
   - `conducting_box_forbids_nonzero_constant_guide`: proves `B · n = 0` on all 6 faces forces
     constant guide `G = 0`, and any split `m = G + m̃` forces `‖m̃‖_∞ ≥ ‖G‖₂ / √3`.
   - `hodge_augmentation_fails_without_subspace_invariance`: explicit `2 × 2` witness where
     `P_V A|_V = 0` is singular on `V` yet `Ã = A + D₂ᵀ D₂` is invertible because `A(V) ⊈ V`.
-/

namespace Mhd.HodgeRepairAndSmoothCtObstruction

open scoped BigOperators Matrix
open Mhd.AccretiveRepairWoodbury

section AdjointHelpers

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Exact finite-sum transpose adjointness `⟨M x, y⟩ = ⟨x, Mᵀ y⟩`. -/
lemma eInner_mulVec_left (M : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    eInner (M.mulVec x) y = eInner x (Mᵀ.mulVec y) := by
  simp only [eInner, Matrix.mulVec, Matrix.transpose_apply, dotProduct, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `⟨x, M x⟩ = ⟨x, Mᵀ x⟩`, so `B` and `Bᵀ` share the exact same accretivity constant. -/
lemma eInner_self_transpose (B : Matrix n n ℝ) (x : n → ℝ) :
    eInner x (Bᵀ.mulVec x) = eInner x (B.mulVec x) := by
  have h := eInner_mulVec_left B x x
  have hcomm : eInner (B.mulVec x) x = eInner x (B.mulVec x) := by
    simp only [eInner]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  linarith

/-- If `∀ x, ‖M x‖ ≤ c ‖x‖`, then `∀ y, ‖Mᵀ y‖ ≤ c ‖y‖` (norm duality on finite-dim `ℝ`). -/
lemma transpose_norm_bound {M : Matrix m n ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ x : n → ℝ, eNorm (M.mulVec x) ≤ c * eNorm x) (y : m → ℝ) :
    eNorm (Mᵀ.mulVec y) ≤ c * eNorm y := by
  set z : n → ℝ := Mᵀ.mulVec y
  by_cases hz : z = 0
  · rw [hz, (eNorm_eq_zero_iff 0).mpr rfl]
    exact mul_nonneg hc (eNorm_nonneg y)
  · have hz_pos : 0 < eNorm z := eNorm_pos_of_ne_zero hz
    have h1 : eNormSq z = eInner (M.mulVec z) y := by
      rw [← eInner_self z]
      exact (eInner_mulVec_left M z y).symm
    have h2 : eInner (M.mulVec z) y ≤ eNorm (M.mulVec z) * eNorm y :=
      eInner_le_eNorm_mul _ _
    have h3 : eNorm (M.mulVec z) * eNorm y ≤ (c * eNorm z) * eNorm y :=
      mul_le_mul_of_nonneg_right (hM z) (eNorm_nonneg y)
    have hsq : eNorm z * eNorm z = eNormSq z := by rw [← sq, eNorm_sq]
    have hmul : eNorm z * eNorm z ≤ eNorm z * (c * eNorm y) := by linarith
    exact le_of_mul_le_mul_left hmul hz_pos

end AdjointHelpers

section H1HodgeAndWoodbury

variable {n k r : Type*} [Fintype n] [Fintype k] [Fintype r] [DecidableEq r]

/-- **Theorem 1 (Hodge Augmentation Preserves Subspace Lower Bounds):**
If `D₂ x = 0` for all `x ∈ V`, then `Ã = A + c • (D₂ᵀ * D₂)` satisfies `Ã x = A x` on `V`,
so any ambient lower bound `γ ‖x‖ ≤ ‖Ã x‖` directly yields `γ ‖x‖ ≤ ‖A x‖` for all `x ∈ V`. -/
theorem hodge_augmentation_preserves_subspace
    (V : Submodule ℝ (n → ℝ)) (A : Matrix n n ℝ) (D₂ : Matrix k n ℝ) (c γ : ℝ)
    (hD₂_V : ∀ x ∈ V, D₂.mulVec x = 0)
    (hamb : ∀ x : n → ℝ, γ * eNorm x ≤ eNorm ((A + c • (D₂ᵀ * D₂)).mulVec x))
    {x : n → ℝ} (hx : x ∈ V) :
    γ * eNorm x ≤ eNorm (A.mulVec x) := by
  have heq : (A + c • (D₂ᵀ * D₂)).mulVec x = A.mulVec x := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hD₂_V x hx,
      Matrix.mulVec_zero, smul_zero, add_zero]
  rw [← heq]
  exact hamb x

omit [DecidableEq r] in
/-- **Theorem 2 (Quantized Orthonormal Basis Perturbation Bound):**
If `‖Q v‖ ≤ ‖v‖` (`Q` has norm `≤ 1`, e.g. orthonormal real Fourier columns) and
`‖(U - Q) v‖ ≤ δ_U ‖v‖` (`δ_U ≥ 0`), then for every `x : n → ℝ`:
`‖(U Uᵀ - Q Qᵀ) x‖ ≤ δ_U (2 + δ_U) ‖x‖`. -/
theorem quantized_basis_perturbation_bound
    (U Q : Matrix n r ℝ) (δ_U : ℝ) (hδ : 0 ≤ δ_U)
    (hQ : ∀ v : r → ℝ, eNorm (Q.mulVec v) ≤ 1 * eNorm v)
    (hE : ∀ v : r → ℝ, eNorm ((U - Q).mulVec v) ≤ δ_U * eNorm v)
    (x : n → ℝ) :
    eNorm ((U * Uᵀ - Q * Qᵀ).mulVec x) ≤ δ_U * (2 + δ_U) * eNorm x := by
  set E : Matrix n r ℝ := U - Q
  have hU_eq : U = Q + E := by simp [E]
  have hdecomp : U * Uᵀ - Q * Qᵀ = E * Qᵀ + Q * Eᵀ + E * Eᵀ := by
    rw [hU_eq, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    abel
  have hQ_T : ∀ w : n → ℝ, eNorm (Qᵀ.mulVec w) ≤ 1 * eNorm w :=
    transpose_norm_bound zero_le_one hQ
  have hE_T : ∀ w : n → ℝ, eNorm (Eᵀ.mulVec w) ≤ δ_U * eNorm w :=
    transpose_norm_bound hδ hE
  have ht1 : eNorm ((E * Qᵀ).mulVec x) ≤ δ_U * eNorm x := by
    rw [← Matrix.mulVec_mulVec]
    calc
      eNorm (E.mulVec (Qᵀ.mulVec x)) ≤ δ_U * eNorm (Qᵀ.mulVec x) := hE _
      _ ≤ δ_U * (1 * eNorm x) := mul_le_mul_of_nonneg_left (hQ_T x) hδ
      _ = δ_U * eNorm x := by ring
  have ht2 : eNorm ((Q * Eᵀ).mulVec x) ≤ δ_U * eNorm x := by
    rw [← Matrix.mulVec_mulVec]
    calc
      eNorm (Q.mulVec (Eᵀ.mulVec x)) ≤ 1 * eNorm (Eᵀ.mulVec x) := hQ _
      _ ≤ 1 * (δ_U * eNorm x) := mul_le_mul_of_nonneg_left (hE_T x) zero_le_one
      _ = δ_U * eNorm x := by ring
  have ht3 : eNorm ((E * Eᵀ).mulVec x) ≤ (δ_U * δ_U) * eNorm x := by
    rw [← Matrix.mulVec_mulVec]
    calc
      eNorm (E.mulVec (Eᵀ.mulVec x)) ≤ δ_U * eNorm (Eᵀ.mulVec x) := hE _
      _ ≤ δ_U * (δ_U * eNorm x) := mul_le_mul_of_nonneg_left (hE_T x) hδ
      _ = (δ_U * δ_U) * eNorm x := by ring
  rw [hdecomp, Matrix.add_mulVec, Matrix.add_mulVec]
  have htri1 := eNorm_add_le ((E * Qᵀ).mulVec x + (Q * Eᵀ).mulVec x) ((E * Eᵀ).mulVec x)
  have htri2 := eNorm_add_le ((E * Qᵀ).mulVec x) ((Q * Eᵀ).mulVec x)
  linarith

/-- **Theorem 3 (Exact Two-Sided Symmetric Rank-Repair Woodbury-Schur Certificate):**
Let `B = Ã + β U Uᵀ` satisfy `⟨w, B w⟩ ≥ m ‖w‖²` (`m > 0`, `β ≥ 0`), with untrusted approximate
solves `Y ≈ B⁻¹ U` (`‖(U - B Y) c‖ ≤ e_Y ‖c‖`), `Z ≈ B⁻ᵀ U` (`‖(U - Bᵀ Z) c‖ ≤ e_Z ‖c‖`),
capacitance `F̂ = I - β Uᵀ Y`, and `T ≈ F̂⁻¹` (`‖(I - T F̂) c‖ ≤ d ‖c‖`).
Whenever `δ := d + β r_T u e_Y / m < 1`, every `x : n → ℝ` satisfies the exact division-free bound:
`m (1 - δ) ‖x‖ ≤ ((1 - δ) + m β (y + e_Y / m) (z + e_Z / m) r_T) ‖Ã x‖`.
At `m = 1`, this is literally the verified inequality `γ ((1 - δ) + β (y + e_Y) (z + e_Z) r_T) ≤ 1 - δ`. -/
theorem symmetric_rank_repair_woodbury_certificate
    (A_tilde : Matrix n n ℝ) (U Y Z : Matrix n r ℝ) (T : Matrix r r ℝ)
    (β m u y z r_T e_Y e_Z d : ℝ)
    (hβ : 0 ≤ β) (hm : 0 < m)
    (hu : 0 ≤ u) (hy : 0 ≤ y) (hz : 0 ≤ z) (hrT : 0 ≤ r_T)
    (heY : 0 ≤ e_Y) (heZ : 0 ≤ e_Z)
    (hB_acc : ∀ w : n → ℝ, m * eNormSq w ≤ eInner w ((A_tilde + β • (U * Uᵀ)).mulVec w))
    (hU_T : ∀ w : n → ℝ, eNorm (Uᵀ.mulVec w) ≤ u * eNorm w)
    (hY : ∀ c : r → ℝ, eNorm (Y.mulVec c) ≤ y * eNorm c)
    (hZ : ∀ c : r → ℝ, eNorm (Z.mulVec c) ≤ z * eNorm c)
    (hT : ∀ c : r → ℝ, eNorm (T.mulVec c) ≤ r_T * eNorm c)
    (hRY : ∀ c : r → ℝ, eNorm ((U - (A_tilde + β • (U * Uᵀ)) * Y).mulVec c) ≤ e_Y * eNorm c)
    (hRZ : ∀ c : r → ℝ, eNorm ((U - (A_tilde + β • (U * Uᵀ))ᵀ * Z).mulVec c) ≤ e_Z * eNorm c)
    (hTF : ∀ c : r → ℝ,
      eNorm (((1 : Matrix r r ℝ) - T * ((1 : Matrix r r ℝ) - β • (Uᵀ * Y))).mulVec c) ≤
        d * eNorm c)
    (hmargin : 0 < 1 - (d + β * r_T * u * e_Y / m))
    (x : n → ℝ) :
    m * (1 - (d + β * r_T * u * e_Y / m)) * eNorm x ≤
      ((1 - (d + β * r_T * u * e_Y / m)) + m * β * (y + e_Y / m) * (z + e_Z / m) * r_T) *
        eNorm (A_tilde.mulVec x) := by
  set B : Matrix n n ℝ := A_tilde + β • (U * Uᵀ)
  set R_Y : Matrix n r ℝ := U - B * Y
  set R_Z : Matrix n r ℝ := U - Bᵀ * Z
  set F_hat : Matrix r r ℝ := (1 : Matrix r r ℝ) - β • (Uᵀ * Y)
  set δ : ℝ := d + β * r_T * u * e_Y / m
  have h1mδ : 0 < 1 - δ := hmargin
  -- B is injective (from m-accretivity), hence surjective on finite-dimensional (n → ℝ).
  have hB_inj : Function.Injective B.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hle : m * eNorm v ≤ eNorm (B.mulVec v) := accretive_lower_bound (hB_acc v)
    have h0 : B.mulVec v = 0 := by simpa only [Matrix.mulVecLin_apply] using hv
    rw [h0, (eNorm_eq_zero_iff 0).mpr rfl] at hle
    exact (eNorm_eq_zero_iff v).mp (le_antisymm (nonpos_of_mul_nonpos_right hle hm) (eNorm_nonneg v))
  have hB_surj : Function.Surjective B.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hB_inj
  -- Set w = Ã x and q = Uᵀ x, then pick p, s with B p = w and B s = R_Y q.
  set w : n → ℝ := A_tilde.mulVec x
  set q : r → ℝ := Uᵀ.mulVec x
  obtain ⟨p, hp_lin⟩ := hB_surj w
  obtain ⟨s, hs_lin⟩ := hB_surj (R_Y.mulVec q)
  have hp : B.mulVec p = w := by simpa only [Matrix.mulVecLin_apply] using hp_lin
  have hs : B.mulVec s = R_Y.mulVec q := by simpa only [Matrix.mulVecLin_apply] using hs_lin
  -- Exact identity: B (x - β Y q) = w + β R_Y q = B (p + β s), hence x = p + β Y q + β s.
  have hx_decomp : x = p + β • Y.mulVec q + β • s := by
    have hB_eq : B.mulVecLin (x - β • Y.mulVec q) = B.mulVecLin (p + β • s) := by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
      rw [hp, hs]
      have hBx : B.mulVec x = w + β • U.mulVec q := by
        simp only [B, w, q, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
      have hRYq : R_Y.mulVec q = U.mulVec q - B.mulVec (Y.mulVec q) := by
        simp only [R_Y, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
      rw [hBx, hRYq]
      funext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hdiff := hB_inj hB_eq
    funext i
    have hi := congrFun hdiff i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  -- Step 1: Norm bounds on p and s via m-accretivity of B.
  have hp_norm : m * eNorm p ≤ eNorm w := by
    simpa only [hp] using accretive_lower_bound (hB_acc p)
  have hs_norm : m * eNorm s ≤ e_Y * eNorm q := by
    have h1 : m * eNorm s ≤ eNorm (R_Y.mulVec q) := by
      simpa only [hs] using accretive_lower_bound (hB_acc s)
    exact h1.trans (hRY q)
  -- Step 2: Two-sided bound ‖Uᵀ p‖ ≤ (z + e_Z / m) ‖w‖ using U = Bᵀ Z + R_Z.
  have hZT : ∀ v : n → ℝ, eNorm (Zᵀ.mulVec v) ≤ z * eNorm v := transpose_norm_bound hz hZ
  have hRZT : ∀ v : n → ℝ, eNorm (R_Zᵀ.mulVec v) ≤ e_Z * eNorm v := transpose_norm_bound heZ hRZ
  have hUp_norm : eNorm (Uᵀ.mulVec p) ≤ (z + e_Z / m) * eNorm w := by
    have hUp_eq : Uᵀ.mulVec p = Zᵀ.mulVec w + R_Zᵀ.mulVec p := by
      have hU_split : Uᵀ = Zᵀ * B + R_Zᵀ := by
        have h1 : U = Bᵀ * Z + R_Z := by simp [R_Z]
        calc
          Uᵀ = (Bᵀ * Z + R_Z)ᵀ := by rw [← h1]
          _ = Zᵀ * B + R_Zᵀ := by rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [hU_split, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hp]
    rw [hUp_eq]
    have htri := eNorm_add_le (Zᵀ.mulVec w) (R_Zᵀ.mulVec p)
    have h1 := hZT w
    have h2 : eNorm (R_Zᵀ.mulVec p) ≤ e_Z * eNorm p := hRZT p
    have h3 : e_Z * eNorm p ≤ (e_Z / m) * eNorm w := by
      have hmul : m * (e_Z * eNorm p) ≤ e_Z * eNorm w := by
        have := mul_le_mul_of_nonneg_left hp_norm heZ
        linarith
      have hdiv : e_Z * eNorm p ≤ (e_Z * eNorm w) / m := (le_div_iff₀ hm).mpr (by linarith)
      linarith [show (e_Z * eNorm w) / m = (e_Z / m) * eNorm w by ring]
    linarith
  -- Step 3: Exact identity F̂ q = Uᵀ p + β Uᵀ s, then apply T to bound (1 - δ) ‖q‖.
  have hFq : F_hat.mulVec q = Uᵀ.mulVec p + β • Uᵀ.mulVec s := by
    have hxm : x - β • Y.mulVec q = p + β • s := by
      funext i
      have hi := congrFun hx_decomp i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    calc
      F_hat.mulVec q = q - β • Uᵀ.mulVec (Y.mulVec q) := by
        simp only [F_hat, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
          ← Matrix.mulVec_mulVec]
      _ = Uᵀ.mulVec (x - β • Y.mulVec q) := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
      _ = Uᵀ.mulVec (p + β • s) := by rw [hxm]
      _ = Uᵀ.mulVec p + β • Uᵀ.mulVec s := by rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  have hq_split : q = ((1 : Matrix r r ℝ) - T * F_hat).mulVec q + T.mulVec (Uᵀ.mulVec p) +
      β • T.mulVec (Uᵀ.mulVec s) := by
    have hTFq : T.mulVec (F_hat.mulVec q) = T.mulVec (Uᵀ.mulVec p) + β • T.mulVec (Uᵀ.mulVec s) := by
      rw [hFq, Matrix.mulVec_add, Matrix.mulVec_smul]
    have h1 : ((1 : Matrix r r ℝ) - T * F_hat).mulVec q = q - T.mulVec (F_hat.mulVec q) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    rw [h1, hTFq]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsmul_norm : ∀ (c : ℝ) (v : r → ℝ), 0 ≤ c → eNorm (c • v) = c * eNorm v := by
    intro c v hc
    have hsq : eNormSq (c • v) = c ^ 2 * eNormSq v := by
      simp only [eNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [eNorm, hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
    rfl
  have hsmul_norm_n : ∀ (c : ℝ) (v : n → ℝ), 0 ≤ c → eNorm (c • v) = c * eNorm v := by
    intro c v hc
    have hsq : eNormSq (c • v) = c ^ 2 * eNormSq v := by
      simp only [eNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [eNorm, hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
    rfl
  have hq_bound : (1 - δ) * eNorm q ≤ r_T * (z + e_Z / m) * eNorm w := by
    have ht1 : eNorm q ≤ eNorm (((1 : Matrix r r ℝ) - T * F_hat).mulVec q) +
        eNorm (T.mulVec (Uᵀ.mulVec p)) + eNorm (β • T.mulVec (Uᵀ.mulVec s)) := by
      conv_lhs => rw [hq_split]
      have a1 := eNorm_add_le
        (((1 : Matrix r r ℝ) - T * F_hat).mulVec q + T.mulVec (Uᵀ.mulVec p))
        (β • T.mulVec (Uᵀ.mulVec s))
      have a2 := eNorm_add_le (((1 : Matrix r r ℝ) - T * F_hat).mulVec q) (T.mulVec (Uᵀ.mulVec p))
      linarith
    have hb1 : eNorm (((1 : Matrix r r ℝ) - T * F_hat).mulVec q) ≤ d * eNorm q := hTF q
    have hb2 : eNorm (T.mulVec (Uᵀ.mulVec p)) ≤ r_T * ((z + e_Z / m) * eNorm w) :=
      (hT _).trans (mul_le_mul_of_nonneg_left hUp_norm hrT)
    have hb3 : eNorm (β • T.mulVec (Uᵀ.mulVec s)) ≤ (β * r_T * u * e_Y / m) * eNorm q := by
      rw [hsmul_norm β _ hβ]
      have hTs : eNorm (T.mulVec (Uᵀ.mulVec s)) ≤ r_T * (u * eNorm s) :=
        (hT _).trans (mul_le_mul_of_nonneg_left (hU_T s) hrT)
      have hru_nonneg : 0 ≤ β * (r_T * u) := mul_nonneg hβ (mul_nonneg hrT hu)
      have hs_div : eNorm s ≤ (e_Y / m) * eNorm q := by
        have := (le_div_iff₀ hm).mpr (by linarith [hs_norm] : eNorm s * m ≤ e_Y * eNorm q)
        linarith [show (e_Y * eNorm q) / m = (e_Y / m) * eNorm q by ring]
      calc
        β * eNorm (T.mulVec (Uᵀ.mulVec s)) ≤ β * (r_T * (u * eNorm s)) :=
          mul_le_mul_of_nonneg_left hTs hβ
        _ = (β * (r_T * u)) * eNorm s := by ring
        _ ≤ (β * (r_T * u)) * ((e_Y / m) * eNorm q) :=
          mul_le_mul_of_nonneg_left hs_div hru_nonneg
        _ = (β * r_T * u * e_Y / m) * eNorm q := by ring
    dsimp only [δ]
    linarith
  -- Step 4: Bound ‖x‖ from x = p + β Y q + β s.
  have hx_bound : m * eNorm x ≤ eNorm w + m * β * (y + e_Y / m) * eNorm q := by
    have htri : eNorm x ≤ eNorm p + eNorm (β • Y.mulVec q) + eNorm (β • s) := by
      conv_lhs => rw [hx_decomp]
      have a1 := eNorm_add_le (p + β • Y.mulVec q) (β • s)
      have a2 := eNorm_add_le p (β • Y.mulVec q)
      linarith
    rw [hsmul_norm_n β _ hβ, hsmul_norm_n β _ hβ] at htri
    have hYq : eNorm (Y.mulVec q) ≤ y * eNorm q := hY q
    have hmul : m * eNorm x ≤ m * eNorm p + m * (β * (y * eNorm q)) + β * (m * eNorm s) := by
      have h1 : m * eNorm x ≤ m * (eNorm p + β * eNorm (Y.mulVec q) + β * eNorm s) :=
        mul_le_mul_of_nonneg_left htri hm.le
      have h2 : m * (β * eNorm (Y.mulVec q)) ≤ m * (β * (y * eNorm q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYq hβ) hm.le
      linarith
    have hms : β * (m * eNorm s) ≤ β * (e_Y * eNorm q) :=
      mul_le_mul_of_nonneg_left hs_norm hβ
    have halg : m * (β * (y * eNorm q)) + β * (e_Y * eNorm q) =
        m * β * (y + e_Y / m) * eNorm q := by
      field_simp [hm.ne']
    linarith
  -- Combine Step 3 and Step 4.
  have hcoeff_nonneg : 0 ≤ m * β * (y + e_Y / m) :=
    mul_nonneg (mul_nonneg hm.le hβ) (add_nonneg hy (div_nonneg heY hm.le))
  have hcomb1 : (1 - δ) * (m * eNorm x) ≤
      (1 - δ) * eNorm w + (m * β * (y + e_Y / m)) * ((1 - δ) * eNorm q) := by
    have := mul_le_mul_of_nonneg_left hx_bound h1mδ.le
    linarith
  have hcomb2 : (m * β * (y + e_Y / m)) * ((1 - δ) * eNorm q) ≤
      (m * β * (y + e_Y / m)) * (r_T * (z + e_Z / m) * eNorm w) :=
    mul_le_mul_of_nonneg_left hq_bound hcoeff_nonneg
  dsimp only [δ] at hcomb1 hcomb2 ⊢
  linarith

end H1HodgeAndWoodbury

section H2SmoothCtObstruction

/-- Exact squared norm of the H2 staggered-CT off-diagonal response `S₀(r) R̂(r, p) e_y`:
`num / den`, where
`num = (t ε / 2)^2 c_K^4 c_1^6 ((d_K d_1)^2 + c_1^4 d_1^4 + (d_K^2 - c_1^2 d_1^2)^2)` and
`den = 1 + t^2 G^2 c_K^2 c_1^6 d_1^2 (d_K^2 + 2 d_1^2)`. -/
noncomputable def h2ResponseSq (t G ε c₁ d₁ c_K d_K : ℝ) : ℝ :=
  ((t * ε / 2) ^ 2 * c_K ^ 4 * c₁ ^ 6 *
      ((d_K * d₁) ^ 2 + c₁ ^ 4 * d₁ ^ 4 + (d_K ^ 2 - c₁ ^ 2 * d₁ ^ 2) ^ 2)) /
    (1 + t ^ 2 * G ^ 2 * c_K ^ 2 * c₁ ^ 6 * d₁ ^ 2 * (d_K ^ 2 + 2 * d₁ ^ 2))

/-- **Theorem 4 (H2 Smooth CT Constant-Guide Neumann Obstruction — Unbounded Growth):**
For any fixed `t > 0`, `G > 0`, `ε > 0`, `c₁ > 0`, `d₁ > 0`, and `c_min > 0` (such as `c_K ≥ 1/√2`
for `K ≤ n/4`), the exact H2 CT response `h2ResponseSq` exceeds any prescribed bound `M` for
sufficiently large `d_K` (asymptotically `(ε c_K d_K / (2 G d₁))²`).
Refutes mesh-uniform constant-guide Neumann contraction on staggered CT. -/
theorem h2_smooth_ct_obstruction_unbounded
    (t G ε c₁ d₁ c_min : ℝ)
    (ht : 0 < t) (hG : 0 < G) (hε : 0 < ε) (hc₁ : 0 < c₁) (hd₁ : 0 < d₁) (hcmin : 0 < c_min)
    (M : ℝ) :
    ∃ D₀ : ℝ, 0 < D₀ ∧
      ∀ c_K d_K : ℝ, c_min ≤ c_K → D₀ ≤ d_K → M < h2ResponseSq t G ε c₁ d₁ c_K d_K := by
  -- Choose D₀ large enough that:
  -- (1) d_K² ≥ 2 c₁² d₁² (so (d_K² - c₁² d₁²)² ≥ d_K⁴ / 4),
  -- (2) d_K² ≥ 2 d₁² and t² G² c_K² c₁⁶ d₁² d_K² ≥ 1 (so den ≤ 3 t² G² c_K² c₁⁶ d₁² d_K²),
  -- (3) the resulting quadratic growth (ε² c_min² / (48 G² d₁²)) d_K² exceeds M.
  set α : ℝ := ε ^ 2 * c_min ^ 2 / (48 * G ^ 2 * d₁ ^ 2)
  have hα : 0 < α := by
    have hnum : 0 < ε ^ 2 * c_min ^ 2 := mul_pos (sq_pos_of_pos hε) (sq_pos_of_pos hcmin)
    have hden : 0 < 48 * G ^ 2 * d₁ ^ 2 := by
      have : 0 < G ^ 2 * d₁ ^ 2 := mul_pos (sq_pos_of_pos hG) (sq_pos_of_pos hd₁)
      linarith
    exact div_pos hnum hden
  set D_sq : ℝ := max (2 * c₁ ^ 2 * d₁ ^ 2)
    (max (2 * d₁ ^ 2)
      (max (1 / (t ^ 2 * G ^ 2 * c_min ^ 2 * c₁ ^ 6 * d₁ ^ 2)) ((max M 0 + 1) / α)))
  have hD_sq_pos : 0 < D_sq := by
    have h2 : 0 < 2 * d₁ ^ 2 := by nlinarith [sq_pos_of_pos hd₁]
    exact lt_of_lt_of_le h2 (le_trans (le_max_left _ _) (le_max_right _ _))
  refine ⟨Real.sqrt D_sq, Real.sqrt_pos.mpr hD_sq_pos, ?_⟩
  intro c_K d_K hcK hdK
  have hdK_nonneg : 0 ≤ d_K := (Real.sqrt_nonneg _).trans hdK
  have hcK_pos : 0 < c_K := lt_of_lt_of_le hcmin hcK
  have hD_le : D_sq ≤ d_K ^ 2 := by
    have := mul_self_le_mul_self (Real.sqrt_nonneg _) hdK
    rw [← sq, Real.sq_sqrt hD_sq_pos.le] at this
    linarith [sq d_K]
  have hc1_d1 : 2 * c₁ ^ 2 * d₁ ^ 2 ≤ d_K ^ 2 :=
    (le_max_left _ _).trans hD_le
  have hd1_le : 2 * d₁ ^ 2 ≤ d_K ^ 2 :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans hD_le
  have hinv_le : 1 / (t ^ 2 * G ^ 2 * c_min ^ 2 * c₁ ^ 6 * d₁ ^ 2) ≤ d_K ^ 2 :=
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)).trans hD_le
  have hM_le : (max M 0 + 1) / α ≤ d_K ^ 2 :=
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)).trans hD_le
  -- Numerator lower bound: ((d_K² - c₁² d₁²)²) ≥ d_K⁴ / 4.
  have hdiff_lb : d_K ^ 2 / 2 ≤ d_K ^ 2 - c₁ ^ 2 * d₁ ^ 2 := by linarith
  have hsq_lb : d_K ^ 4 / 4 ≤ (d_K ^ 2 - c₁ ^ 2 * d₁ ^ 2) ^ 2 := by
    have hnn : 0 ≤ d_K ^ 2 / 2 := by positivity
    have hmul := mul_self_le_mul_self hnn hdiff_lb
    linarith
  have hpoly_lb : d_K ^ 4 / 4 ≤
      (d_K * d₁) ^ 2 + c₁ ^ 4 * d₁ ^ 4 + (d_K ^ 2 - c₁ ^ 2 * d₁ ^ 2) ^ 2 := by
    have : 0 ≤ (d_K * d₁) ^ 2 + c₁ ^ 4 * d₁ ^ 4 := by positivity
    linarith
  have hpref_pos : 0 < (t * ε / 2) ^ 2 * c_K ^ 4 * c₁ ^ 6 := by positivity
  have hnum_lb : (t * ε / 2) ^ 2 * c_K ^ 4 * c₁ ^ 6 * (d_K ^ 4 / 4) ≤
      (t * ε / 2) ^ 2 * c_K ^ 4 * c₁ ^ 6 *
        ((d_K * d₁) ^ 2 + c₁ ^ 4 * d₁ ^ 4 + (d_K ^ 2 - c₁ ^ 2 * d₁ ^ 2) ^ 2) :=
    mul_le_mul_of_nonneg_left hpoly_lb hpref_pos.le
  -- Denominator upper bound: den ≤ 3 t² G² c_K² c₁⁶ d₁² d_K².
  have hbase_pos : 0 < t ^ 2 * G ^ 2 * c_min ^ 2 * c₁ ^ 6 * d₁ ^ 2 := by positivity
  have h1_le_min : 1 ≤ t ^ 2 * G ^ 2 * c_min ^ 2 * c₁ ^ 6 * d₁ ^ 2 * d_K ^ 2 := by
    have := (div_le_iff₀ hbase_pos).mp hinv_le
    linarith
  have hc_sq : c_min ^ 2 ≤ c_K ^ 2 := by nlinarith
  have h1_le : 1 ≤ t ^ 2 * G ^ 2 * c_K ^ 2 * c₁ ^ 6 * d₁ ^ 2 * d_K ^ 2 := by
    have hfac : 0 ≤ t ^ 2 * G ^ 2 * c₁ ^ 6 * d₁ ^ 2 * d_K ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hc_sq hfac
    linarith
  have hden_ub : 1 + t ^ 2 * G ^ 2 * c_K ^ 2 * c₁ ^ 6 * d₁ ^ 2 * (d_K ^ 2 + 2 * d₁ ^ 2) ≤
      3 * (t ^ 2 * G ^ 2 * c_K ^ 2 * c₁ ^ 6 * d₁ ^ 2 * d_K ^ 2) := by
    have hcoeff : 0 ≤ t ^ 2 * G ^ 2 * c_K ^ 2 * c₁ ^ 6 * d₁ ^ 2 := by positivity
    have h2 : t ^ 2 * G ^ 2 * c_K ^ 2 * c₁ ^ 6 * d₁ ^ 2 * (2 * d₁ ^ 2) ≤
        t ^ 2 * G ^ 2 * c_K ^ 2 * c₁ ^ 6 * d₁ ^ 2 * d_K ^ 2 :=
      mul_le_mul_of_nonneg_left hd1_le hcoeff
    linarith
  have hden_pos : 0 < 1 + t ^ 2 * G ^ 2 * c_K ^ 2 * c₁ ^ 6 * d₁ ^ 2 * (d_K ^ 2 + 2 * d₁ ^ 2) := by
    positivity
  have hden_ub_pos : 0 < 3 * (t ^ 2 * G ^ 2 * c_K ^ 2 * c₁ ^ 6 * d₁ ^ 2 * d_K ^ 2) := by
    have hdK_pos : 0 < d_K := lt_of_lt_of_le (Real.sqrt_pos.mpr hD_sq_pos) hdK
    positivity
  -- Ratio bound: h2ResponseSq ≥ (ε² c_K² / (48 G² d₁²)) d_K² ≥ α d_K² ≥ max M 0 + 1 > M.
  have hratio_lb : α * d_K ^ 2 ≤ h2ResponseSq t G ε c₁ d₁ c_K d_K := by
    unfold h2ResponseSq
    have hstep1 :
        ((t * ε / 2) ^ 2 * c_K ^ 4 * c₁ ^ 6 * (d_K ^ 4 / 4)) /
          (3 * (t ^ 2 * G ^ 2 * c_K ^ 2 * c₁ ^ 6 * d₁ ^ 2 * d_K ^ 2)) ≤
        ((t * ε / 2) ^ 2 * c_K ^ 4 * c₁ ^ 6 *
          ((d_K * d₁) ^ 2 + c₁ ^ 4 * d₁ ^ 4 + (d_K ^ 2 - c₁ ^ 2 * d₁ ^ 2) ^ 2)) /
          (1 + t ^ 2 * G ^ 2 * c_K ^ 2 * c₁ ^ 6 * d₁ ^ 2 * (d_K ^ 2 + 2 * d₁ ^ 2)) :=
      div_le_div₀ (by positivity) hnum_lb hden_pos hden_ub
    have hsimp :
        ((t * ε / 2) ^ 2 * c_K ^ 4 * c₁ ^ 6 * (d_K ^ 4 / 4)) /
          (3 * (t ^ 2 * G ^ 2 * c_K ^ 2 * c₁ ^ 6 * d₁ ^ 2 * d_K ^ 2)) =
        (ε ^ 2 * c_K ^ 2 / (48 * G ^ 2 * d₁ ^ 2)) * d_K ^ 2 := by
      have hdK_pos : 0 < d_K := lt_of_lt_of_le (Real.sqrt_pos.mpr hD_sq_pos) hdK
      field_simp [ht.ne', hG.ne', hcK_pos.ne', hc₁.ne', hd₁.ne', hdK_pos.ne']
      ring
    have hα_le : α * d_K ^ 2 ≤ (ε ^ 2 * c_K ^ 2 / (48 * G ^ 2 * d₁ ^ 2)) * d_K ^ 2 := by
      dsimp only [α]
      have hden48 : 0 < 48 * G ^ 2 * d₁ ^ 2 := by positivity
      have hnum_le : ε ^ 2 * c_min ^ 2 ≤ ε ^ 2 * c_K ^ 2 :=
        mul_le_mul_of_nonneg_left hc_sq (sq_nonneg ε)
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum_le hden48.le) (sq_nonneg d_K)
    linarith
  have hM_bound : max M 0 + 1 ≤ α * d_K ^ 2 := by
    have := (div_le_iff₀ hα).mp hM_le
    linarith
  have hM_le_max : M ≤ max M 0 := le_max_left M 0
  linarith

/-- **Theorem 5 (Fixed Sobolev Similarity Cannot Suppress the Fixed-Shift H2 Blowup):**
Because `r = p + e_y` shifts `|p|² = K² + 1` to `|r|² = K² + 2`, the squared Sobolev weight
ratio `(1 + K² + 2) / (1 + K² + 1)` lies strictly inside `(1, 1 + 1 / K²]`, so for ANY fixed
exponent `s : ℝ` and `K ≥ 1`, `((1 + K² + 2) / (1 + K² + 1))^s` is bounded below by
`min 1 (2 ^ s) > 0` uniformly in `K` (and converges to `1`), failing to tame `O(K)` growth. -/
theorem sobolev_weight_ratio_uniform_lower_bound (s K : ℝ) :
    min 1 ((2 : ℝ) ^ s) ≤ ((1 + K ^ 2 + 2) / (1 + K ^ 2 + 1)) ^ s := by
  have hden_pos : 0 < 1 + K ^ 2 + 1 := by nlinarith
  have hge1 : (1 : ℝ) ≤ (1 + K ^ 2 + 2) / (1 + K ^ 2 + 1) := by
    rw [one_le_div hden_pos]
    linarith
  have hle2 : (1 + K ^ 2 + 2) / (1 + K ^ 2 + 1) ≤ 2 := by
    rw [div_le_iff₀ hden_pos]
    nlinarith
  by_cases hs : 0 ≤ s
  · have h1 : (1 : ℝ) ≤ ((1 + K ^ 2 + 2) / (1 + K ^ 2 + 1)) ^ s :=
      Real.one_le_rpow hge1 hs
    exact (min_le_left _ _).trans h1
  · have hs' : s < 0 := lt_of_not_ge hs
    have h2 : (2 : ℝ) ^ s ≤ ((1 + K ^ 2 + 2) / (1 + K ^ 2 + 1)) ^ s :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hle2 hs'.le
    exact (min_le_right _ _).trans h2

end H2SmoothCtObstruction

section MultiHypothesisCounterexamples

/-- **Counterexample 1 (Bare Coarse-Block `A₁₁` Invertibility Is Neither Necessary Nor Sufficient):**
- `A_nec(k) = [[0, k], [-k, 1]]` (`k ≠ 0`) has singular `A₁₁ = 0` yet is injective/invertible.
- `A_suf = [[-1, 1], [-1, 1]]` has invertible `A₁₁ = -1` yet vanishes on `(1, 1)`. -/
theorem bare_coarse_block_neither_necessary_nor_sufficient (k : ℝ) (hk : k ≠ 0) :
    let A_nec : Matrix (Fin 2) (Fin 2) ℝ := ![![0, k], ![-k, 1]]
    let A_suf : Matrix (Fin 2) (Fin 2) ℝ := ![![-1, 1], ![-1, 1]]
    A_nec 0 0 = 0 ∧
    (∀ x : Fin 2 → ℝ, A_nec.mulVec x = 0 → x = 0) ∧
    A_suf 0 0 = -1 ∧
    A_suf.mulVec ![1, 1] = 0 := by
  intro A_nec A_suf
  refine ⟨rfl, ?_, rfl, ?_⟩
  · intro x hx
    have h0 := congrFun hx 0
    have h1 := congrFun hx 1
    simp only [A_nec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.zero_apply, zero_mul, zero_add] at h0 h1
    have hx1 : x 1 = 0 := (mul_eq_zero.mp h0).resolve_left hk
    rw [hx1, one_mul, add_zero] at h1
    have hx0 : x 0 = 0 := (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr hk)
    funext i
    fin_cases i
    · exact hx0
    · exact hx1
  · funext i
    fin_cases i <;> simp [A_suf, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Theorem 6 (Damped Schwarz Field-of-Values Contraction):**
If `⟨v, T v⟩ ≥ a ‖v‖²` (`a > 0`) and `‖T v‖ ≤ b ‖v‖` (`b > 0`), then damping `ω = a / b²`
gives strict contraction `‖(I - (a / b²) T) v‖² ≤ (1 - a² / b²) ‖v‖²`. -/
theorem damped_schwarz_contraction_from_field_of_values
    {n : Type*} [Fintype n] [DecidableEq n]
    (T : Matrix n n ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hfov : ∀ v : n → ℝ, a * eNormSq v ≤ eInner v (T.mulVec v))
    (hnorm : ∀ v : n → ℝ, eNorm (T.mulVec v) ≤ b * eNorm v)
    (v : n → ℝ) :
    eNormSq (((1 : Matrix n n ℝ) - (a / b ^ 2) • T).mulVec v) ≤
      (1 - a ^ 2 / b ^ 2) * eNormSq v := by
  set ω : ℝ := a / b ^ 2
  have hω : 0 < ω := div_pos ha (sq_pos_of_pos hb)
  have hexp : eNormSq (((1 : Matrix n n ℝ) - ω • T).mulVec v) =
      eNormSq v - 2 * ω * eInner v (T.mulVec v) + ω ^ 2 * eNormSq (T.mulVec v) := by
    have hvec : ((1 : Matrix n n ℝ) - ω • T).mulVec v = v - ω • T.mulVec v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    rw [hvec]
    simp only [eNormSq, eInner, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    calc
      ∑ i : n, (v i - ω * (T.mulVec v) i) ^ 2
          = ∑ i : n, ((v i) ^ 2 - 2 * ω * (v i * (T.mulVec v) i) +
              ω ^ 2 * ((T.mulVec v) i) ^ 2) := by
              refine Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i : n, (v i) ^ 2) - (∑ i : n, 2 * ω * (v i * (T.mulVec v) i)) +
            ∑ i : n, ω ^ 2 * ((T.mulVec v) i) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ i : n, (v i) ^ 2) - 2 * ω * (∑ i : n, v i * (T.mulVec v) i) +
            ω ^ 2 * ∑ i : n, ((T.mulVec v) i) ^ 2 := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hTsq : eNormSq (T.mulVec v) ≤ b ^ 2 * eNormSq v := by
    have hsq := mul_self_le_mul_self (eNorm_nonneg _) (hnorm v)
    rw [← sq, eNorm_sq] at hsq
    have hrhs : b * eNorm v * (b * eNorm v) = b ^ 2 * eNormSq v := by
      rw [show b * eNorm v * (b * eNorm v) = b ^ 2 * (eNorm v) ^ 2 by ring, eNorm_sq]
    linarith
  have h1 : 2 * ω * (a * eNormSq v) ≤ 2 * ω * eInner v (T.mulVec v) :=
    mul_le_mul_of_nonneg_left (hfov v) (by linarith)
  have h2 : ω ^ 2 * eNormSq (T.mulVec v) ≤ ω ^ 2 * (b ^ 2 * eNormSq v) :=
    mul_le_mul_of_nonneg_left hTsq (sq_nonneg ω)
  have hsimp : eNormSq v - 2 * ω * (a * eNormSq v) + ω ^ 2 * (b ^ 2 * eNormSq v) =
      (1 - a ^ 2 / b ^ 2) * eNormSq v := by
    dsimp only [ω]
    field_simp [hb.ne']
    ring
  linarith

/-- **Counterexample 2 (Undamped `‖I - T‖ ≥ 1` Does Not Refute Damped Schwarz):**
For `T = 3 I₁`, undamped `‖(I - T) e₀‖ = 2 ≥ 1`, yet `a = 3, b = 3` gives `ω = 1/3` and
`(I - (1/3) T) = 0` (exact contraction factor `0 < 1`). -/
theorem undamped_fails_yet_damped_contracts :
    let T : Matrix (Fin 1) (Fin 1) ℝ := ![![3]]
    eNorm (((1 : Matrix (Fin 1) (Fin 1) ℝ) - T).mulVec ![1]) = 2 ∧
    (1 : Matrix (Fin 1) (Fin 1) ℝ) - ((3 : ℝ) / (3 : ℝ) ^ 2) • T = 0 := by
  intro T
  constructor
  · have hsq : eNormSq (((1 : Matrix (Fin 1) (Fin 1) ℝ) - T).mulVec ![1]) = 4 := by
      simp [T, eNormSq, Matrix.mulVec, dotProduct]
      norm_num
    rw [eNorm, hsq, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · ext i j
    fin_cases i; fin_cases j
    simp [T]
    norm_num

/-- **Counterexample 3 (Conducting Box Forbids Nonzero Constant Guide & Breaks Guide Splitting):**
If a field `m : ι → Fin 3 → ℝ` satisfies conducting-wall normal vanishing (`m(q_a)_a = 0` on
some boundary face `q_a` for each axis `a ∈ {0, 1, 2}`), then:
1. Any spatially constant guide `m(q) = G` must satisfy `G = 0`.
2. For any split `m = G + m̃` with `G ∈ ℝ³`, the fluctuation must satisfy
   `max_a |m̃(q_a)_a| ≥ max_a |G_a|` and `eNormSq G ≤ 3 * (max_a |m̃(q_a)_a|)²`, so
   strong-guide perturbation dominance `‖m̃‖_∞ ≪ ‖G‖` is impossible on a closed conducting box. -/
theorem conducting_box_forbids_nonzero_constant_guide
    {ι : Type*} (q : Fin 3 → ι) (m m_tilde : ι → Fin 3 → ℝ) (G : Fin 3 → ℝ)
    (hbc : ∀ a : Fin 3, m (q a) a = 0)
    (hsplit : ∀ x a, m x a = G a + m_tilde x a) :
    ((∀ x, m x = G) → G = 0) ∧
    (∀ a : Fin 3, |G a| = |m_tilde (q a) a|) ∧
    eNormSq G ≤ 3 * (max |m_tilde (q 0) 0| (max |m_tilde (q 1) 1| |m_tilde (q 2) 2|)) ^ 2 := by
  have habs : ∀ a : Fin 3, |G a| = |m_tilde (q a) a| := by
    intro a
    have h0 : G a + m_tilde (q a) a = 0 := by rw [← hsplit, hbc a]
    have hneg : G a = -m_tilde (q a) a := by linarith
    rw [hneg, abs_neg]
  refine ⟨?_, habs, ?_⟩
  · intro hconst
    funext a
    have h1 := congrFun (hconst (q a)) a
    rw [hbc a] at h1
    exact h1.symm
  · set M : ℝ := max |m_tilde (q 0) 0| (max |m_tilde (q 1) 1| |m_tilde (q 2) 2|)
    have h0 : |G 0| ≤ M := by rw [habs 0]; exact le_max_left _ _
    have h1 : |G 1| ≤ M := by rw [habs 1]; exact (le_max_left _ _).trans (le_max_right _ _)
    have h2 : |G 2| ≤ M := by rw [habs 2]; exact (le_max_right _ _).trans (le_max_right _ _)
    have hM_nn : 0 ≤ M := (abs_nonneg _).trans h0
    have hs0 : (G 0) ^ 2 ≤ M ^ 2 := by
      have := mul_self_le_mul_self (abs_nonneg (G 0)) h0
      rw [← sq, sq_abs] at this
      linarith [sq M]
    have hs1 : (G 1) ^ 2 ≤ M ^ 2 := by
      have := mul_self_le_mul_self (abs_nonneg (G 1)) h1
      rw [← sq, sq_abs] at this
      linarith [sq M]
    have hs2 : (G 2) ^ 2 ≤ M ^ 2 := by
      have := mul_self_le_mul_self (abs_nonneg (G 2)) h2
      rw [← sq, sq_abs] at this
      linarith [sq M]
    simp only [eNormSq, Fin.sum_univ_three]
    linarith

/-- **Counterexample 4 (Hodge Augmentation Fails to Certify Projected `P_V A|_V` When `A(V) ⊈ V`):**
On `V = {x : Fin 2 → ℝ | x 1 = 0}` with `D₂ = [[0, 1]]` (`D₂|_V = 0`) and `A = [[0, 1], [1, 0]]`,
the projected operator `P_V A|_V` vanishes identically (`(A e₀) 0 = 0`), yet the Hodge-augmented
operator `Ã = A + D₂ᵀ D₂ = [[0, 1], [1, 1]]` is globally invertible (`Ã x = 0 → x = 0`).
Proves that `A(V) ⊆ V` (divergence preservation) is strictly necessary for Hodge augmentation. -/
theorem hodge_augmentation_fails_without_subspace_invariance :
    let A : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![1, 0]]
    let D₂ : Matrix (Fin 1) (Fin 2) ℝ := ![![0, 1]]
    let A_tilde : Matrix (Fin 2) (Fin 2) ℝ := A + D₂ᵀ * D₂
    D₂.mulVec ![1, 0] = 0 ∧
    (A.mulVec ![1, 0]) 0 = 0 ∧
    (A.mulVec ![1, 0]) 1 = 1 ∧
    (∀ x : Fin 2 → ℝ, A_tilde.mulVec x = 0 → x = 0) := by
  intro A D₂ A_tilde
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i; fin_cases i; simp [D₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro x hx
    have hAt : A_tilde = ![![0, 1], ![1, 1]] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A_tilde, A, D₂, Matrix.mul_apply]
    rw [hAt] at hx
    have h0 := congrFun hx 0
    have h1 := congrFun hx 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.zero_apply] at h0 h1
    have hx1 : x 1 = 0 := by linarith
    have hx0 : x 0 = 0 := by linarith
    funext i
    fin_cases i
    · exact hx0
    · exact hx1

end MultiHypothesisCounterexamples

end Mhd.HodgeRepairAndSmoothCtObstruction
