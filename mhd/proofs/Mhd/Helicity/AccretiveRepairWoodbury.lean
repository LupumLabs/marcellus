import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rank-`r` Accretive Repair and Inexact Woodbury-Schur Lower Bounds

Mechanizes the mathematical foundation of low-rank accretive repair (`A = B + U Vᵀ`) for
stiff, nonnormal, indefinite-symmetric-part operators (such as variable-background 3D Hall-CT
Jacobians restricted to the divergence-free zero-mean subspace `S`), together with five
explicit witnesses and sharp falsifying counterexamples proving every hypothesis is necessary:

1. **Elementary Euclidean Norms and Accretivity (`accretive_lower_bound`,
   `accretive_perturbation`)**:
   If `m ‖u‖² ≤ ⟨u, B u⟩`, then `m ‖u‖ ≤ ‖B u‖` without squaring `Bᵀ B`.
2. **Inexact Subspace Woodbury-Schur Lower Bound (`woodbury_accretive_repair_subspace_bound`,
   `woodbury_accretive_repair_full_space`, `woodbury_accretive_repair_exact_solve`,
   `woodbury_accretive_repair_injective_on_subspace`)**:
   For any subspace `S ≤ (n → ℝ)`, any `m`-accretive-on-`S` base `B` (`m > 0`), any rank-`r`
   repair `A = B + U Vᵀ`, any column witness `W : Matrix n r ℝ` mapping into `S` with solve
   defect `R = B W - U` and capacitance `C = I_r + Vᵀ W` satisfying `α_C ‖z‖ ≤ ‖C z‖`, if
   `m * α_C - ‖V‖ * ‖R‖ > 0` then for every `x ∈ S`:
   `(m * α_C - ‖V‖ * ‖R‖) * ‖x‖ ≤ (α_C + ‖W‖ * ‖V‖) * ‖A x‖`.
3. **Negative-Inertia Repair Rank Lower Bound (`repair_rank_ge_neg_subspace_dim`)**:
   If `⟨x, A x⟩ < 0` on all nonzero `x` in a subspace `S` with `finrank S > |r|`, then NO
   rank-`r` repair `B = A - U Vᵀ` can be accretive on `S`.
4. **Constructive Indefinite-`Sym(A)` Witness (`indefinite_nonnormal_certified_by_rank1_repair`)**:
   Explicit strongly nonnormal `2 × 2` matrix `A = [[-1, 4], [-4, 1]]` (indefinite `Sym(A)`)
   certified invertible with an explicit positive lower bound via rank-1 accretive repair.
5. **Four Sharp Falsifying Counterexamples**:
   - `omitting_capacitance_allows_singular_A`: `B = I₂` (`m = 1`), exact `R = 0`, yet `C = 0`
     admits singular `A = diag(0, 1)`.
   - `inexact_residual_margin_is_sharp`: `m = 1, α_C = 1, ‖V‖ = 1, ‖R‖ = 1` hits the exact
     threshold `m * α_C - ‖V‖ * ‖R‖ = 0` on singular `A = 0`.
   - `well_conditioned_2d_indefinite_defeats_all_rank1_repairs`: `A = [[-1, 10], [-10, -1]]`
     has `‖A x‖² = 101 ‖x‖²` (well-conditioned), yet defeats EVERY rank-1 repair while a rank-2
     repair succeeds.
   - `subspace_leakage_of_W_breaks_restricted_bound`: `B` is `1`-accretive on `S = span{e₀}`,
     `R = 0` exact, `C = I₁` (`α_C = 1`), yet `W ∉ S` produces singular `A e₀ = 0` on `S`,
     proving `∀ z, W z ∈ S` (e.g. `div(W z) = 0`) is strictly necessary for restricted bounds.
-/

namespace Mhd.AccretiveRepairWoodbury

open scoped BigOperators Matrix

section EuclideanCore

variable {ι : Type*} [Fintype ι]

/-- Standard finite-dimensional Euclidean inner product `∑ i, x i * y i`. -/
def eInner (x y : ι → ℝ) : ℝ :=
  ∑ i : ι, x i * y i

/-- Squared Euclidean norm `∑ i, (x i)^2`. -/
def eNormSq (x : ι → ℝ) : ℝ :=
  ∑ i : ι, (x i) ^ 2

/-- Euclidean norm `√(∑ i, (x i)^2)`. -/
noncomputable def eNorm (x : ι → ℝ) : ℝ :=
  Real.sqrt (eNormSq x)

lemma eInner_self (x : ι → ℝ) : eInner x x = eNormSq x := by
  simp only [eInner, eNormSq, sq]

lemma eNormSq_nonneg (x : ι → ℝ) : 0 ≤ eNormSq x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

lemma eNorm_nonneg (x : ι → ℝ) : 0 ≤ eNorm x :=
  Real.sqrt_nonneg _

lemma eNorm_sq (x : ι → ℝ) : (eNorm x) ^ 2 = eNormSq x :=
  Real.sq_sqrt (eNormSq_nonneg x)

lemma eNormSq_eq_zero_iff (x : ι → ℝ) : eNormSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hle : (x i) ^ 2 ≤ eNormSq x :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  · intro h
    subst h
    simp [eNormSq]

lemma eNorm_eq_zero_iff (x : ι → ℝ) : eNorm x = 0 ↔ x = 0 := by
  rw [eNorm, Real.sqrt_eq_zero (eNormSq_nonneg x), eNormSq_eq_zero_iff]

lemma eNorm_pos_of_ne_zero {x : ι → ℝ} (hx : x ≠ 0) : 0 < eNorm x := by
  have hne : eNorm x ≠ 0 := mt (eNorm_eq_zero_iff x).mp hx
  exact lt_of_le_of_ne (eNorm_nonneg x) hne.symm

lemma eNorm_neg (x : ι → ℝ) : eNorm (-x) = eNorm x := by
  simp only [eNorm, eNormSq, Pi.neg_apply, neg_sq]

/-- Exact finite-sum Cauchy-Schwarz inequality `|⟨x, y⟩| ≤ ‖x‖ ‖y‖`. -/
lemma abs_eInner_le (x y : ι → ℝ) : |eInner x y| ≤ eNorm x * eNorm y := by
  have hsq : (eInner x y) ^ 2 ≤ eNormSq x * eNormSq y := by
    simpa [eInner, eNormSq] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) x y)
  have hprod_nonneg : 0 ≤ eNorm x * eNorm y := mul_nonneg (eNorm_nonneg x) (eNorm_nonneg y)
  have hsq' : (eInner x y) ^ 2 ≤ (eNorm x * eNorm y) ^ 2 := by
    rw [mul_pow, eNorm_sq, eNorm_sq]
    exact hsq
  exact abs_le_of_sq_le_sq hsq' hprod_nonneg

lemma eInner_le_eNorm_mul (x y : ι → ℝ) : eInner x y ≤ eNorm x * eNorm y :=
  (le_abs_self _).trans (abs_eInner_le x y)

/-- Euclidean triangle inequality `‖x + y‖ ≤ ‖x‖ + ‖y‖`. -/
lemma eNorm_add_le (x y : ι → ℝ) : eNorm (x + y) ≤ eNorm x + eNorm y := by
  have hsq : eNormSq (x + y) ≤ (eNorm x + eNorm y) ^ 2 := by
    have hexp : eNormSq (x + y) = eNormSq x + 2 * eInner x y + eNormSq y := by
      simp only [eNormSq, eInner, Pi.add_apply]
      calc
        ∑ i : ι, (x i + y i) ^ 2
            = ∑ i : ι, ((x i) ^ 2 + 2 * (x i * y i) + (y i) ^ 2) := by
                refine Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i : ι, (x i) ^ 2) + (∑ i : ι, 2 * (x i * y i)) + ∑ i : ι, (y i) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = (∑ i : ι, (x i) ^ 2) + 2 * (∑ i : ι, x i * y i) + ∑ i : ι, (y i) ^ 2 := by
              rw [← Finset.mul_sum]
    rw [hexp, add_sq, eNorm_sq, eNorm_sq]
    linarith [eInner_le_eNorm_mul x y]
  have hrhs : 0 ≤ eNorm x + eNorm y := add_nonneg (eNorm_nonneg x) (eNorm_nonneg y)
  have hsq' : (eNorm (x + y)) ^ 2 ≤ (eNorm x + eNorm y) ^ 2 := by
    rw [eNorm_sq]
    exact hsq
  exact le_of_sq_le_sq hsq' hrhs

lemma eNorm_sub_le (x y : ι → ℝ) : eNorm (x - y) ≤ eNorm x + eNorm y := by
  rw [sub_eq_add_neg]
  exact (eNorm_add_le x (-y)).trans (by rw [eNorm_neg])

/-- **Theorem 1 (Accretive lower bound without squaring):**
If `m ‖u‖² ≤ ⟨u, B u⟩`, then `m ‖u‖ ≤ ‖B u‖`. -/
theorem accretive_lower_bound {B : Matrix ι ι ℝ} {m : ℝ} {u : ι → ℝ}
    (hacc : m * eNormSq u ≤ eInner u (B.mulVec u)) :
    m * eNorm u ≤ eNorm (B.mulVec u) := by
  by_cases hu : u = 0
  · subst hu
    have h0 : eNorm (0 : ι → ℝ) = 0 := (eNorm_eq_zero_iff 0).mpr rfl
    rw [h0, mul_zero]
    exact eNorm_nonneg _
  · have hpos : 0 < eNorm u := eNorm_pos_of_ne_zero hu
    have hcs : eInner u (B.mulVec u) ≤ eNorm u * eNorm (B.mulVec u) :=
      eInner_le_eNorm_mul u (B.mulVec u)
    have hmul : m * (eNorm u * eNorm u) ≤ eNorm u * eNorm (B.mulVec u) := by
      have hsq : eNorm u * eNorm u = eNormSq u := by rw [← sq, eNorm_sq]
      rw [hsq]
      exact hacc.trans hcs
    have hmul' : eNorm u * (m * eNorm u) ≤ eNorm u * eNorm (B.mulVec u) := by
      linarith
    exact le_of_mul_le_mul_left hmul' hpos

/-- **Theorem 2 (Accretive perturbation stability):**
If `B` is `m`-accretive and `‖E u‖ ≤ ε ‖u‖`, then `B + E` is `(m - ε)`-accretive. -/
theorem accretive_perturbation {B E : Matrix ι ι ℝ} {m ε : ℝ} {u : ι → ℝ}
    (hB : m * eNormSq u ≤ eInner u (B.mulVec u))
    (hE : eNorm (E.mulVec u) ≤ ε * eNorm u) :
    (m - ε) * eNormSq u ≤ eInner u ((B + E).mulVec u) := by
  have hsplit : eInner u ((B + E).mulVec u) = eInner u (B.mulVec u) + eInner u (E.mulVec u) := by
    simp only [eInner, Matrix.add_mulVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hE_abs : |eInner u (E.mulVec u)| ≤ ε * eNormSq u := by
    calc
      |eInner u (E.mulVec u)| ≤ eNorm u * eNorm (E.mulVec u) := abs_eInner_le u (E.mulVec u)
      _ ≤ eNorm u * (ε * eNorm u) := mul_le_mul_of_nonneg_left hE (eNorm_nonneg u)
      _ = ε * eNormSq u := by rw [← mul_assoc, mul_comm (eNorm u) ε, mul_assoc, ← sq, eNorm_sq]
  have hE_lo : -(ε * eNormSq u) ≤ eInner u (E.mulVec u) := neg_le_of_abs_le hE_abs
  rw [hsplit]
  linarith

end EuclideanCore

section WoodburyAccretiveRepair

variable {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]

/-- **Theorem 3 (Inexact Subspace Woodbury-Schur Lower Bound):**
Let `S ≤ (n → ℝ)` be any linear subspace (e.g. divergence-free zero-mean face fluxes),
`A = B + U Vᵀ` on `S`, `B` be `m`-accretive on `S` (`m > 0`), and `W : Matrix n r ℝ`
be an approximate solve witness (`B W ≈ U`, defect `R = B W - U`) whose columns lie in `S`
(`∀ z, W.mulVec z ∈ S`) with capacitance `C = I_r + Vᵀ W` bounded below by `α_C > 0`.
If `m * α_C - normV * normR > 0`, then for every `x ∈ S`:
`(m * α_C - normV * normR) * ‖x‖ ≤ (α_C + normW * normV) * ‖A x‖`. -/
theorem woodbury_accretive_repair_subspace_bound
    (S : Submodule ℝ (n → ℝ))
    (A B : Matrix n n ℝ) (U V W : Matrix n r ℝ)
    (m α_C normV normW normR : ℝ)
    (hm : 0 < m) (hV_nonneg : 0 ≤ normV) (hW_nonneg : 0 ≤ normW) (hR_nonneg : 0 ≤ normR)
    (hsplit : ∀ x ∈ S, A.mulVec x = (B + U * Vᵀ).mulVec x)
    (hB_acc : ∀ u ∈ S, m * eNormSq u ≤ eInner u (B.mulVec u))
    (hW_sub : ∀ z : r → ℝ, W.mulVec z ∈ S)
    (hV_bound : ∀ u : n → ℝ, eNorm (Vᵀ.mulVec u) ≤ normV * eNorm u)
    (hW_bound : ∀ z : r → ℝ, eNorm (W.mulVec z) ≤ normW * eNorm z)
    (hR_bound : ∀ z : r → ℝ, eNorm ((B * W - U).mulVec z) ≤ normR * eNorm z)
    (hC_bound : ∀ z : r → ℝ, α_C * eNorm z ≤ eNorm (((1 : Matrix r r ℝ) + Vᵀ * W).mulVec z))
    (hmargin : 0 < m * α_C - normV * normR)
    {x : n → ℝ} (hx : x ∈ S) :
    (m * α_C - normV * normR) * eNorm x ≤ (α_C + normW * normV) * eNorm (A.mulVec x) := by
  set y : n → ℝ := A.mulVec x
  set z : r → ℝ := Vᵀ.mulVec x
  set u : n → ℝ := x + W.mulVec z
  have hu_mem : u ∈ S := S.add_mem hx (hW_sub z)
  -- Exact algebraic identity 1: B u = y + R z, where R = B W - U.
  have hBu : B.mulVec u = y + (B * W - U).mulVec z := by
    have hy : y = B.mulVec x + U.mulVec z := by
      calc
        y = (B + U * Vᵀ).mulVec x := hsplit x hx
        _ = B.mulVec x + (U * Vᵀ).mulVec x := Matrix.add_mulVec B (U * Vᵀ) x
        _ = B.mulVec x + U.mulVec z := by rw [← Matrix.mulVec_mulVec]
    have hR : (B * W - U).mulVec z = B.mulVec (W.mulVec z) - U.mulVec z := by
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
    calc
      B.mulVec u = B.mulVec x + B.mulVec (W.mulVec z) := Matrix.mulVec_add B x (W.mulVec z)
      _ = (B.mulVec x + U.mulVec z) + (B.mulVec (W.mulVec z) - U.mulVec z) := by
            funext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
      _ = y + (B * W - U).mulVec z := by rw [hy, hR]
  -- Exact algebraic identity 2: Vᵀ u = C z, where C = I_r + Vᵀ W.
  have hVu : Vᵀ.mulVec u = ((1 : Matrix r r ℝ) + Vᵀ * W).mulVec z := by
    calc
      Vᵀ.mulVec u = Vᵀ.mulVec x + Vᵀ.mulVec (W.mulVec z) := Matrix.mulVec_add Vᵀ x (W.mulVec z)
      _ = (1 : Matrix r r ℝ).mulVec z + (Vᵀ * W).mulVec z := by
            rw [Matrix.one_mulVec, Matrix.mulVec_mulVec]
      _ = ((1 : Matrix r r ℝ) + Vᵀ * W).mulVec z := by rw [Matrix.add_mulVec]
  -- Inequality 1: m ‖u‖ ≤ ‖y‖ + normR ‖z‖.
  have hI1 : m * eNorm u ≤ eNorm y + normR * eNorm z := by
    have hacc_u : m * eNorm u ≤ eNorm (B.mulVec u) :=
      accretive_lower_bound (hB_acc u hu_mem)
    have htri : eNorm (y + (B * W - U).mulVec z) ≤ eNorm y + eNorm ((B * W - U).mulVec z) :=
      eNorm_add_le _ _
    have hR_z : eNorm ((B * W - U).mulVec z) ≤ normR * eNorm z := hR_bound z
    rw [hBu] at hacc_u
    linarith
  -- Inequality 2: α_C ‖z‖ ≤ normV ‖u‖.
  have hI2 : α_C * eNorm z ≤ normV * eNorm u := by
    calc
      α_C * eNorm z ≤ eNorm (((1 : Matrix r r ℝ) + Vᵀ * W).mulVec z) := hC_bound z
      _ = eNorm (Vᵀ.mulVec u) := by rw [hVu]
      _ ≤ normV * eNorm u := hV_bound u
  -- Combine I1 and I2 to bound ‖z‖ in terms of ‖y‖: Δ ‖z‖ ≤ normV ‖y‖.
  have hz_bound : (m * α_C - normV * normR) * eNorm z ≤ normV * eNorm y := by
    have h1 : m * (α_C * eNorm z) ≤ m * (normV * eNorm u) :=
      mul_le_mul_of_nonneg_left hI2 hm.le
    have h2 : normV * (m * eNorm u) ≤ normV * (eNorm y + normR * eNorm z) :=
      mul_le_mul_of_nonneg_left hI1 hV_nonneg
    nlinarith
  -- Bound ‖u‖ in terms of ‖y‖: Δ ‖u‖ ≤ α_C ‖y‖.
  have hu_bound : (m * α_C - normV * normR) * eNorm u ≤ α_C * eNorm y := by
    have hstep1 : m * ((m * α_C - normV * normR) * eNorm u) ≤
        (m * α_C - normV * normR) * (eNorm y + normR * eNorm z) := by
      have := mul_le_mul_of_nonneg_left hI1 hmargin.le
      linarith
    have hRz : normR * ((m * α_C - normV * normR) * eNorm z) ≤ normR * (normV * eNorm y) :=
      mul_le_mul_of_nonneg_left hz_bound hR_nonneg
    have hstep2 : (m * α_C - normV * normR) * (eNorm y + normR * eNorm z) ≤
        m * (α_C * eNorm y) := by
      linarith
    exact le_of_mul_le_mul_left (hstep1.trans hstep2) hm
  -- Triangle inequality: ‖x‖ = ‖u - W z‖ ≤ ‖u‖ + normW ‖z‖.
  have hx_le : eNorm x ≤ eNorm u + normW * eNorm z := by
    have hx_eq : x = u - W.mulVec z := by
      funext i; simp only [u, Pi.add_apply, Pi.sub_apply]; ring
    have htri : eNorm (u - W.mulVec z) ≤ eNorm u + eNorm (W.mulVec z) := eNorm_sub_le _ _
    have hW_z : eNorm (W.mulVec z) ≤ normW * eNorm z := hW_bound z
    rw [hx_eq]
    linarith
  have hfinal : (m * α_C - normV * normR) * eNorm x ≤
      (m * α_C - normV * normR) * (eNorm u + normW * eNorm z) :=
    mul_le_mul_of_nonneg_left hx_le hmargin.le
  calc
    (m * α_C - normV * normR) * eNorm x
        ≤ (m * α_C - normV * normR) * eNorm u + normW * ((m * α_C - normV * normR) * eNorm z) := by
            linarith
    _ ≤ α_C * eNorm y + normW * (normV * eNorm y) :=
          add_le_add hu_bound (mul_le_mul_of_nonneg_left hz_bound hW_nonneg)
    _ = (α_C + normW * normV) * eNorm y := by ring

/-- **Corollary 3a (Full-space Woodbury-Schur lower bound):**
Specialization of `woodbury_accretive_repair_subspace_bound` to `S = ⊤`. -/
theorem woodbury_accretive_repair_full_space
    (A B : Matrix n n ℝ) (U V W : Matrix n r ℝ)
    (m α_C normV normW normR : ℝ)
    (hm : 0 < m) (hV_nonneg : 0 ≤ normV) (hW_nonneg : 0 ≤ normW) (hR_nonneg : 0 ≤ normR)
    (hsplit : A = B + U * Vᵀ)
    (hB_acc : ∀ u : n → ℝ, m * eNormSq u ≤ eInner u (B.mulVec u))
    (hV_bound : ∀ u : n → ℝ, eNorm (Vᵀ.mulVec u) ≤ normV * eNorm u)
    (hW_bound : ∀ z : r → ℝ, eNorm (W.mulVec z) ≤ normW * eNorm z)
    (hR_bound : ∀ z : r → ℝ, eNorm ((B * W - U).mulVec z) ≤ normR * eNorm z)
    (hC_bound : ∀ z : r → ℝ, α_C * eNorm z ≤ eNorm (((1 : Matrix r r ℝ) + Vᵀ * W).mulVec z))
    (hmargin : 0 < m * α_C - normV * normR)
    (x : n → ℝ) :
    (m * α_C - normV * normR) * eNorm x ≤ (α_C + normW * normV) * eNorm (A.mulVec x) :=
  woodbury_accretive_repair_subspace_bound ⊤ A B U V W m α_C normV normW normR
    hm hV_nonneg hW_nonneg hR_nonneg
    (fun x _ => by rw [hsplit])
    (fun u _ => hB_acc u)
    (fun _ => Submodule.mem_top)
    hV_bound hW_bound hR_bound hC_bound hmargin Submodule.mem_top

/-- **Corollary 3b (Exact solve `B W = U` specialization):**
When `R = B W - U = 0`, `m * α_C * ‖x‖ ≤ (α_C + ‖W‖ * ‖V‖) * ‖A x‖`. -/
theorem woodbury_accretive_repair_exact_solve
    (S : Submodule ℝ (n → ℝ))
    (A B : Matrix n n ℝ) (U V W : Matrix n r ℝ)
    (m α_C normV normW : ℝ)
    (hm : 0 < m) (hα : 0 < α_C) (hV_nonneg : 0 ≤ normV) (hW_nonneg : 0 ≤ normW)
    (hsplit : ∀ x ∈ S, A.mulVec x = (B + U * Vᵀ).mulVec x)
    (hB_acc : ∀ u ∈ S, m * eNormSq u ≤ eInner u (B.mulVec u))
    (hW_sub : ∀ z : r → ℝ, W.mulVec z ∈ S)
    (hBW : B * W = U)
    (hV_bound : ∀ u : n → ℝ, eNorm (Vᵀ.mulVec u) ≤ normV * eNorm u)
    (hW_bound : ∀ z : r → ℝ, eNorm (W.mulVec z) ≤ normW * eNorm z)
    (hC_bound : ∀ z : r → ℝ, α_C * eNorm z ≤ eNorm (((1 : Matrix r r ℝ) + Vᵀ * W).mulVec z))
    {x : n → ℝ} (hx : x ∈ S) :
    (m * α_C) * eNorm x ≤ (α_C + normW * normV) * eNorm (A.mulVec x) := by
  have h := woodbury_accretive_repair_subspace_bound S A B U V W m α_C normV normW 0
    hm hV_nonneg hW_nonneg le_rfl hsplit hB_acc hW_sub hV_bound hW_bound
    (fun z => by
      rw [hBW, sub_self, Matrix.zero_mulVec, zero_mul]
      exact ((eNorm_eq_zero_iff 0).mpr rfl).le)
    hC_bound (by nlinarith) hx
  simpa using h

/-- **Corollary 3c (Injectivity on `S`):**
Every certified subspace Woodbury-Schur repair guarantees `A` is injective on `S`. -/
theorem woodbury_accretive_repair_injective_on_subspace
    (S : Submodule ℝ (n → ℝ))
    (A B : Matrix n n ℝ) (U V W : Matrix n r ℝ)
    (m α_C normV normW normR : ℝ)
    (hm : 0 < m) (hV_nonneg : 0 ≤ normV) (hW_nonneg : 0 ≤ normW) (hR_nonneg : 0 ≤ normR)
    (hsplit : ∀ x ∈ S, A.mulVec x = (B + U * Vᵀ).mulVec x)
    (hB_acc : ∀ u ∈ S, m * eNormSq u ≤ eInner u (B.mulVec u))
    (hW_sub : ∀ z : r → ℝ, W.mulVec z ∈ S)
    (hV_bound : ∀ u : n → ℝ, eNorm (Vᵀ.mulVec u) ≤ normV * eNorm u)
    (hW_bound : ∀ z : r → ℝ, eNorm (W.mulVec z) ≤ normW * eNorm z)
    (hR_bound : ∀ z : r → ℝ, eNorm ((B * W - U).mulVec z) ≤ normR * eNorm z)
    (hC_bound : ∀ z : r → ℝ, α_C * eNorm z ≤ eNorm (((1 : Matrix r r ℝ) + Vᵀ * W).mulVec z))
    (hmargin : 0 < m * α_C - normV * normR)
    {x : n → ℝ} (hx : x ∈ S) (hAx : A.mulVec x = 0) :
    x = 0 := by
  have hle := woodbury_accretive_repair_subspace_bound S A B U V W m α_C normV normW normR
    hm hV_nonneg hW_nonneg hR_nonneg hsplit hB_acc hW_sub hV_bound hW_bound hR_bound hC_bound hmargin hx
  rw [hAx, (eNorm_eq_zero_iff 0).mpr rfl, mul_zero] at hle
  have h0 : eNorm x ≤ 0 := nonpos_of_mul_nonpos_right hle hmargin
  exact (eNorm_eq_zero_iff x).mp (le_antisymm h0 (eNorm_nonneg x))

end WoodburyAccretiveRepair

section RepairRankLowerBound

variable {n r : Type*} [Fintype n] [Fintype r]

/-- **Theorem 4 (Negative-Inertia Repair Rank Lower Bound):**
If `⟨x, A x⟩ < 0` on every nonzero `x` in a subspace `S` with `finrank S > |r|`, then
NO rank-`r` modification `B = A - U Vᵀ` can be nonnegative-accretive on `S`: there always
exists `x ∈ S \ {0}` with `Vᵀ x = 0` and `⟨x, B x⟩ = ⟨x, A x⟩ < 0`. -/
theorem repair_rank_ge_neg_subspace_dim
    (A : Matrix n n ℝ) (S : Submodule ℝ (n → ℝ))
    (hdim : Fintype.card r < Module.finrank ℝ S)
    (hneg : ∀ x ∈ S, x ≠ 0 → eInner x (A.mulVec x) < 0)
    (U V : Matrix n r ℝ) :
    ∃ x ∈ S, x ≠ 0 ∧ eInner x ((A - U * Vᵀ).mulVec x) < 0 := by
  let f : S →ₗ[ℝ] (r → ℝ) := (Matrix.mulVecLin Vᵀ).comp S.subtype
  have hlt : Module.finrank ℝ (r → ℝ) < Module.finrank ℝ S := by
    simpa only [Module.finrank_pi] using hdim
  have hker_ne : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hlt
  obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨y.1, y.2, fun h0 => hy_ne (Subtype.ext h0), ?_⟩
  have hVy : Vᵀ.mulVec y.1 = 0 := by
    change f y = 0 at hy_mem
    simpa only [f, LinearMap.comp_apply, Submodule.coe_subtype, Matrix.mulVecLin_apply] using hy_mem
  have hBy : (A - U * Vᵀ).mulVec y.1 = A.mulVec y.1 := by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hVy, Matrix.mulVec_zero, sub_zero]
  rw [hBy]
  exact hneg y.1 y.2 (fun h0 => hy_ne (Subtype.ext h0))

end RepairRankLowerBound

section WitnessesAndCounterexamples

/-- **Witness 1 (Indefinite Nonnormal `2 × 2` Operator Certified by Rank-1 Accretive Repair):**
`A = [[-1, 4], [-4, 1]]` has indefinite symmetric part `Sym(A) = diag(-1, 1)` (`⟨e₀, A e₀⟩ = -1 < 0`),
so naive coercivity fails. Rank-1 repair `U = [2, 0]ᵀ, V = [-1, 0]ᵀ` produces `1`-accretive
`B = [[1, 4], [-4, 1]]` with exact solve `W = [2/17, 8/17]ᵀ` (`B W = U`), capacitance `C = 15/17`,
and certifies `(15 / 17) * ‖x‖ ≤ (15 / 17 + 1) * ‖A x‖` for all `x : Fin 2 → ℝ`. -/
theorem indefinite_nonnormal_certified_by_rank1_repair :
    let A : Matrix (Fin 2) (Fin 2) ℝ := ![![-1, 4], ![-4, 1]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 4], ![-4, 1]]
    let U : Matrix (Fin 2) (Fin 1) ℝ := ![![2], ![0]]
    let V : Matrix (Fin 2) (Fin 1) ℝ := ![![-1], ![0]]
    let W : Matrix (Fin 2) (Fin 1) ℝ := ![![2 / 17], ![8 / 17]]
    eInner (![1, 0]) (A.mulVec ![1, 0]) = -1 ∧
    (∀ x : Fin 2 → ℝ,
      (15 / 17 : ℝ) * eNorm x ≤ (15 / 17 + 1) * eNorm (A.mulVec x)) ∧
    A = B + U * Vᵀ ∧ B * W = U := by
  intro A B U V W
  have hA_neg : eInner (![1, 0]) (A.mulVec ![1, 0]) = -1 := by
    simp [A, eInner, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hsplit : A = B + U * Vᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, U, V, Matrix.mul_apply]
    norm_num
  have hBW : B * W = U := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, W, U, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hB_acc : ∀ u : Fin 2 → ℝ, (1 : ℝ) * eNormSq u ≤ eInner u (B.mulVec u) := by
    intro u
    simp only [B, eInner, eNormSq, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hV_bound : ∀ u : Fin 2 → ℝ, eNorm (Vᵀ.mulVec u) ≤ (1 : ℝ) * eNorm u := by
    intro u
    rw [one_mul]
    have hsq : eNormSq (Vᵀ.mulVec u) ≤ eNormSq u := by
      simp only [V, eNormSq, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
        Fin.sum_univ_one, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (u 1)]
    exact Real.sqrt_le_sqrt hsq
  have hW_bound : ∀ z : Fin 1 → ℝ, eNorm (W.mulVec z) ≤ (1 : ℝ) * eNorm z := by
    intro z
    rw [one_mul]
    have hsq : eNormSq (W.mulVec z) ≤ eNormSq z := by
      simp only [W, eNormSq, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (z 0)]
    exact Real.sqrt_le_sqrt hsq
  have hC_bound : ∀ z : Fin 1 → ℝ,
      (15 / 17 : ℝ) * eNorm z ≤ eNorm (((1 : Matrix (Fin 1) (Fin 1) ℝ) + Vᵀ * W).mulVec z) := by
    intro z
    have hCmat : (1 : Matrix (Fin 1) (Fin 1) ℝ) + Vᵀ * W = ![![15 / 17]] := by
      ext i j
      fin_cases i; fin_cases j
      simp [V, W, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    have hCeq : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + Vᵀ * W).mulVec z = fun _ => (15 / 17 : ℝ) * z 0 := by
      rw [hCmat]
      funext i
      fin_cases i
      simp [Matrix.mulVec, dotProduct]
    rw [hCeq]
    have hsq : ((15 / 17 : ℝ) * eNorm z) ^ 2 = eNormSq (fun _ : Fin 1 => (15 / 17 : ℝ) * z 0) := by
      rw [mul_pow, eNorm_sq]
      simp only [eNormSq, Fin.sum_univ_one]
      ring
    exact le_of_sq_le_sq (by rw [eNorm_sq, ← hsq]) (eNorm_nonneg _)
  refine ⟨hA_neg, ?_, hsplit, hBW⟩
  intro x
  have h := woodbury_accretive_repair_exact_solve ⊤ A B U V W 1 (15 / 17) 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ => by rw [hsplit])
    (fun u _ => hB_acc u)
    (fun _ => Submodule.mem_top)
    hBW hV_bound hW_bound hC_bound (x := x) Submodule.mem_top
  simpa using h

/-- **Counterexample 1 (Omitting Capacitance Lower Bound `α_C > 0` Admits Singular `A`):**
`B = I₂` (`m = 1` accretive), `U = e₀`, `V = -e₀`, `W = e₀` satisfies exact `B W = U` (`R = 0`),
yet capacitance `C = 1 + Vᵀ W = 0` (`α_C = 0`) and `A = B + U Vᵀ = diag(0, 1)` is singular. -/
theorem omitting_capacitance_allows_singular_A :
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![0]]
    let V : Matrix (Fin 2) (Fin 1) ℝ := ![![-1], ![0]]
    let W : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![0]]
    let A : Matrix (Fin 2) (Fin 2) ℝ := B + U * Vᵀ
    (∀ u : Fin 2 → ℝ, (1 : ℝ) * eNormSq u ≤ eInner u (B.mulVec u)) ∧
    B * W = U ∧
    (1 : Matrix (Fin 1) (Fin 1) ℝ) + Vᵀ * W = 0 ∧
    A.mulVec ![1, 0] = 0 := by
  intro B U V W A
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u
    simp [B, eInner_self]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [B, W, U]
  · ext i j
    fin_cases i; fin_cases j
    simp [V, W, Matrix.mul_apply, Fin.sum_univ_two]
  · funext i
    fin_cases i <;>
      simp [A, B, U, V, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]

/-- **Counterexample 2 (Inexact Residual Margin `m * α_C - ‖V‖ * ‖R‖ > 0` Is Exactly Sharp):**
On `1 × 1`, `B = 1` (`m = 1`), `U = -1`, `V = 1`, `W = 0` yields capacitance `C = 1` (`α_C = 1`),
`‖V‖ = 1`, `R = B W - U = 1` (`‖R‖ = 1`), hitting the exact boundary `m * α_C - ‖V‖ * ‖R‖ = 0`,
while `A = B + U Vᵀ = 0` is identically singular. -/
theorem inexact_residual_margin_is_sharp :
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let U : Matrix (Fin 1) (Fin 1) ℝ := ![![-1]]
    let V : Matrix (Fin 1) (Fin 1) ℝ := ![![1]]
    let W : Matrix (Fin 1) (Fin 1) ℝ := 0
    let A : Matrix (Fin 1) (Fin 1) ℝ := B + U * Vᵀ
    (∀ u : Fin 1 → ℝ, (1 : ℝ) * eNormSq u ≤ eInner u (B.mulVec u)) ∧
    (1 : Matrix (Fin 1) (Fin 1) ℝ) + Vᵀ * W = 1 ∧
    B * W - U = 1 ∧
    A = 0 := by
  intro B U V W A
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u
    simp [B, eInner_self]
  · ext i j; fin_cases i; fin_cases j; simp [V, W]
  · ext i j; fin_cases i; fin_cases j; simp [B, W, U]
  · ext i j; fin_cases i; fin_cases j
    simp [A, B, U, V, Matrix.mul_apply]

/-- **Counterexample 3 (Well-Conditioned Indefinite `2 × 2` Operator Defeats ALL Rank-1 Repairs):**
`A = [[-1, 10], [-10, -1]]` is well-conditioned (`‖A x‖² = 101 ‖x‖²`, so `σ_min(A) = √101 > 10`),
yet `⟨x, A x⟩ = -‖x‖² < 0` on all of `ℝ² \ {0}`. By `repair_rank_ge_neg_subspace_dim`, NO rank-1
repair `A - U Vᵀ` can be accretive, whereas the rank-2 repair `B = A + 2 I₂` is `1`-accretive. -/
theorem well_conditioned_2d_indefinite_defeats_all_rank1_repairs :
    let A : Matrix (Fin 2) (Fin 2) ℝ := ![![-1, 10], ![-10, -1]]
    (∀ x : Fin 2 → ℝ, eNormSq (A.mulVec x) = 101 * eNormSq x) ∧
    (∀ U V : Matrix (Fin 2) (Fin 1) ℝ,
      ∃ x : Fin 2 → ℝ, x ≠ 0 ∧ eInner x ((A - U * Vᵀ).mulVec x) < 0) ∧
    (∀ x : Fin 2 → ℝ,
      (1 : ℝ) * eNormSq x ≤ eInner x ((A + (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec x)) := by
  intro A
  have hnorm : ∀ x : Fin 2 → ℝ, eNormSq (A.mulVec x) = 101 * eNormSq x := by
    intro x
    simp only [A, eNormSq, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hneg : ∀ x ∈ (⊤ : Submodule ℝ (Fin 2 → ℝ)), x ≠ 0 → eInner x (A.mulVec x) < 0 := by
    intro x _ hx
    have hpos : 0 < eNormSq x := by
      have hne : eNormSq x ≠ 0 := mt (eNormSq_eq_zero_iff x).mp hx
      exact lt_of_le_of_ne (eNormSq_nonneg x) hne.symm
    have hval : eInner x (A.mulVec x) = -eNormSq x := by
      simp only [A, eInner, eNormSq, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    linarith
  have hrank1 : ∀ U V : Matrix (Fin 2) (Fin 1) ℝ,
      ∃ x : Fin 2 → ℝ, x ≠ 0 ∧ eInner x ((A - U * Vᵀ).mulVec x) < 0 := by
    intro U V
    have hdim : Fintype.card (Fin 1) < Module.finrank ℝ (⊤ : Submodule ℝ (Fin 2 → ℝ)) := by
      rw [finrank_top, Module.finrank_pi]
      norm_num
    obtain ⟨x, _, hx_ne, hx_neg⟩ := repair_rank_ge_neg_subspace_dim A ⊤ hdim hneg U V
    exact ⟨x, hx_ne, hx_neg⟩
  have hrank2 : ∀ x : Fin 2 → ℝ,
      (1 : ℝ) * eNormSq x ≤ eInner x ((A + (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec x) := by
    intro x
    have hB : A + (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = ![![1, 10], ![-10, 1]] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
    rw [hB]
    simp only [eInner, eNormSq, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  exact ⟨hnorm, hrank1, hrank2⟩

/-- **Counterexample 4 (Subspace Leakage `W z ∉ S` Breaks Restricted Woodbury-Schur Bound):**
On `S = {x : Fin 2 → ℝ | x 1 = 0}`:
- `B = [[1, 1], [0, 0]]` is `1`-accretive on `S` (`⟨u, B u⟩ = ‖u‖²` for all `u ∈ S`),
- `U = [-1, 0]ᵀ`, `V = [1, 0]ᵀ`, `W = [0, -1]ᵀ` satisfies EXACT `B W = U` (`R = 0`) and
  EXACT `C = I₁ + Vᵀ W = 1` (`α_C = 1`, `m * α_C - ‖V‖ * ‖R‖ = 1 > 0`),
- YET `W` leaks out of `S` (`(W e₀) 1 = -1 ≠ 0`), and `A = B + U Vᵀ` vanishes on `e₀ ∈ S \ {0}`!
Proves that verifying `W z ∈ S` (e.g., `div(W z) = 0`) is strictly necessary. -/
theorem subspace_leakage_of_W_breaks_restricted_bound :
    let S : Submodule ℝ (Fin 2 → ℝ) :=
      { carrier := {x | x 1 = 0}
        add_mem' := fun {a b} ha hb => by
          show a 1 + b 1 = 0
          rw [show a 1 = 0 from ha, show b 1 = 0 from hb, add_zero]
        zero_mem' := rfl
        smul_mem' := fun c {x} hx => by
          show c * x 1 = 0
          rw [show x 1 = 0 from hx, mul_zero] }
    let B : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 0]]
    let U : Matrix (Fin 2) (Fin 1) ℝ := ![![-1], ![0]]
    let V : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![0]]
    let W : Matrix (Fin 2) (Fin 1) ℝ := ![![0], ![-1]]
    let A : Matrix (Fin 2) (Fin 2) ℝ := B + U * Vᵀ
    (∀ u ∈ S, (1 : ℝ) * eNormSq u ≤ eInner u (B.mulVec u)) ∧
    B * W = U ∧
    (1 : Matrix (Fin 1) (Fin 1) ℝ) + Vᵀ * W = 1 ∧
    W.mulVec ![1] ∉ S ∧
    (![1, 0] : Fin 2 → ℝ) ∈ S ∧
    A.mulVec ![1, 0] = 0 := by
  intro S B U V W A
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have hu1 : u 1 = 0 := hu
    simp only [B, eInner, eNormSq, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, hu1]
    linarith
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, W, U, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i; fin_cases j
    simp [V, W, Matrix.mul_apply, Fin.sum_univ_two]
  · intro hmem
    have h1 : W.mulVec ![1] 1 = 0 := hmem
    simp [W, Matrix.mulVec, dotProduct] at h1
  · rfl
  · funext i
    fin_cases i <;>
      simp [A, B, U, V, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]

end WitnessesAndCounterexamples

end Mhd.AccretiveRepairWoodbury
