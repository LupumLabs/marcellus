import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Implication Proofs for Modular Bareiss `L D L^T`, Facial Reduction, Weighted-Norm Contraction, and `Complex`-Free Hermite Blocks

Completely `Complex`-free, spectral-free, `ZLattice`-free Lean 4 proofs of the
underlying algebraic implications associated with the Tier-1 `#![no_std]` Rust
verifiers `verify_modular_bareiss_ldl_4x4` and `verify_facial_reduction_step_4x4`
in `crates/max-arith/src/quotient_lmi.rs`.

Scope note: each theorem in this module proves its algebraic conclusion directly
from explicit mathematical premises (exact modular congruence, evaluated root
signs, permuted lower-triangular pivot structure, and Frobenius pairings). The
corresponding Charon/Aeneas capture entries in `proofs/capture.toml` are
`check_only`, so linking a Rust `CertVerdict::Accept` return value to those
mathematical premises requires a separate generated-Lean acceptance-to-model
bridge and is not proved in this module.

1. `algPSD_of_congruence_mod` and `algRank_of_congruence_mod` ( H3a `(Q1)`):
   If `m(α) = 0`, `c * B - ∑ w_t (l_t l_t^T) = m * Q` entrywise in `R[T]`,
   `c(α) > 0`, and `w_t(α) ≥ 0`, then `B(α)` is algebraically PSD over any
   linearly ordered field `K`, with ZERO irreducibility, squarefreeness, GCD, or
   division assumptions. When additionally `w_t(α) > 0` and the active columns
   satisfy the verified permuted lower-triangular pivot block
   `l_{t, perm(i)}(α) = 0` (`i < t`) and `l_{t, perm(t)}(α) ≠ 0`, then
   `algRank_of_congruence_mod` proves exact kernel characterization
   `B(α) *ᵥ v = 0 ↔ ∀ t, ∑ j, l_{t, j}(α) v_j = 0` and exact matrix rank
   `B(α).rank = r`.
2. `facial_reduction_terminal_sound` and `facial_reduction_exposure_sound`:
   Proves over any linearly ordered field `K` that a factored PSD witness
   `Y = ∑ w_t (u_t u_t^T)` (`w_t ≥ 0`) orthogonal to all linear pencil directions
   `A_k` certifies:
   - LMI infeasibility when `⟨Y, A_0⟩ < 0` (`TerminalSeparator`), and
   - exact kernel containment `u_t ∈ ker(A(x))` for every PSD feasible point
     `A(x) ⪰ 0` and every `w_t > 0` when `⟨Y, A_0⟩ = 0` (`Exposure`).
3. `weighted_norm_monic_reduce_step` and `quartic_weighted_norm_R4`:
   Proves that reducing any top monomial `c * T^k` (`k ≥ d`) modulo a monic
   degree-`d` modulus `m(T) = T^d + ∑_{i < d} a_i T^i` with `∑_{i < d} |a_i| R^i ≤ R^d`
   never increases the `R`-weighted `L^1` norm `‖p‖_R`, with the explicit `R = 4`
   bound `161 ≤ 256` for `T^4 - 10 T^2 + 1`.
4. `hermite_complex_pair_det_neg`:
   `Complex`-free Hermite signature core showing the 2x2 real companion block
   `[[2 A, -2 b B], [-2 b B, -2 b A]]` has strictly negative determinant
   `-4 b (A^2 + b B^2) < 0` whenever `b > 0` and `(A, B) ≠ (0, 0)`.
-/

namespace Max.Arithmetic.ModularBareissSoundness

open Polynomial

/-! ## Section 1: (Q1) Modular Bareiss `L D L^T` Soundness -/

/-- ** (Q1) Modular Congruence PSD Soundness (Irreducibility-Free, Division-Free):**
Over ANY commutative ring `R`, linearly ordered field `K` with `[Algebra R K]`,
and ANY root `α : K` of `m : R[T]`, if the exact polynomial congruence
`c * B_{ij} - ∑_{t < r} w_t * l_{t, i} * l_{t, j} = m * Q_{ij}` holds in `R[T]`
with `aeval α c > 0` and `∀ t, 0 ≤ aeval α (w t)`, then `B(α)` is algebraically PSD:
`∀ v : Fin n → K, 0 ≤ ∑ i, ∑ j, v i * (aeval α (B i j)) * v j`. -/
theorem algPSD_of_congruence_mod
    {R K : Type*} [CommRing R] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Algebra R K]
    {n r : ℕ} (m c : R[X]) (B Q : Fin n → Fin n → R[X])
    (w : Fin r → R[X]) (L : Fin r → Fin n → R[X])
    (α : K) (hroot : Polynomial.aeval α m = 0)
    (hc_pos : 0 < Polynomial.aeval α c)
    (hw_nn : ∀ t : Fin r, 0 ≤ Polynomial.aeval α (w t))
    (hcong : ∀ i j : Fin n,
      c * B i j - ∑ t : Fin r, w t * L t i * L t j = m * Q i j) :
    ∀ v : Fin n → K,
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, v i * Polynomial.aeval α (B i j) * v j := by
  intro v
  have hentry : ∀ i j : Fin n,
      Polynomial.aeval α c * Polynomial.aeval α (B i j) =
        ∑ t : Fin r,
          Polynomial.aeval α (w t) * Polynomial.aeval α (L t i) * Polynomial.aeval α (L t j) := by
    intro i j
    have h := congrArg (Polynomial.aeval α) (hcong i j)
    simp only [map_sub, map_mul, map_sum, hroot, zero_mul] at h
    exact sub_eq_zero.mp h
  have hscaled :
      Polynomial.aeval α c *
          (∑ i : Fin n, ∑ j : Fin n, v i * Polynomial.aeval α (B i j) * v j) =
        ∑ t : Fin r,
          Polynomial.aeval α (w t) * (∑ i : Fin n, v i * Polynomial.aeval α (L t i)) ^ 2 := by
    calc Polynomial.aeval α c *
            (∑ i : Fin n, ∑ j : Fin n, v i * Polynomial.aeval α (B i j) * v j)
        = ∑ i : Fin n, ∑ j : Fin n,
            v i * (Polynomial.aeval α c * Polynomial.aeval α (B i j)) * v j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin n, ∑ j : Fin n,
            ∑ t : Fin r,
              Polynomial.aeval α (w t) *
                ((v i * Polynomial.aeval α (L t i)) * (v j * Polynomial.aeval α (L t j))) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hentry i j, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ => by ring
      _ = ∑ i : Fin n, ∑ t : Fin r, ∑ j : Fin n,
            Polynomial.aeval α (w t) *
              ((v i * Polynomial.aeval α (L t i)) * (v j * Polynomial.aeval α (L t j))) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ t : Fin r, ∑ i : Fin n, ∑ j : Fin n,
            Polynomial.aeval α (w t) *
              ((v i * Polynomial.aeval α (L t i)) * (v j * Polynomial.aeval α (L t j))) :=
            Finset.sum_comm
      _ = ∑ t : Fin r,
            Polynomial.aeval α (w t) * (∑ i : Fin n, v i * Polynomial.aeval α (L t i)) ^ 2 := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
  have hrhs_nn :
      0 ≤ ∑ t : Fin r,
        Polynomial.aeval α (w t) * (∑ i : Fin n, v i * Polynomial.aeval α (L t i)) ^ 2 :=
    Finset.sum_nonneg fun t _ => mul_nonneg (hw_nn t) (sq_nonneg _)
  rw [← hscaled] at hrhs_nn
  exact nonneg_of_mul_nonneg_right hrhs_nn hc_pos

/-- ** (Q1) Exact Rank & Kernel Soundness for Permuted Modular Bareiss `L D L^T`:**
Under the exact modular congruence `c * B - ∑_{t < r} w_t (l_t l_t^T) = m * Q`
at any root `α : K` of `m` with `c(α) > 0`, STRICTLY POSITIVE weights `w_t(α) > 0`,
and the verified permuted lower-triangular pivot structure (`r ≤ n`, permutation
`perm : Equiv.Perm (Fin n)`, `l_{t, perm(i)}(α) = 0` for `i < t`, and
`l_{t, perm(t)}(α) ≠ 0`), the evaluated matrix `Bmat i j := aeval α (B i j)` has:
1. exact kernel `Bmat *ᵥ v = 0 ↔ ∀ t : Fin r, ∑ j : Fin n, aeval α (L t j) * v j = 0`, and
2. exact matrix rank `Bmat.rank = r`. -/
theorem algRank_of_congruence_mod
    {R K : Type*} [CommRing R] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Algebra R K]
    {n r : ℕ} (hr : r ≤ n) (perm : Equiv.Perm (Fin n))
    (m c : R[X]) (B Q : Fin n → Fin n → R[X])
    (w : Fin r → R[X]) (L : Fin r → Fin n → R[X])
    (α : K) (hroot : Polynomial.aeval α m = 0)
    (hc_pos : 0 < Polynomial.aeval α c)
    (hw_pos : ∀ t : Fin r, 0 < Polynomial.aeval α (w t))
    (hupper : ∀ t : Fin r, ∀ i : Fin r, i.val < t.val →
      Polynomial.aeval α (L t (perm (i.castLE hr))) = 0)
    (hpivot : ∀ t : Fin r, Polynomial.aeval α (L t (perm (t.castLE hr))) ≠ 0)
    (hcong : ∀ i j : Fin n,
      c * B i j - ∑ t : Fin r, w t * L t i * L t j = m * Q i j) :
    let Bmat : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => Polynomial.aeval α (B i j)
    (∀ v : Fin n → K, Matrix.mulVec Bmat v = 0 ↔
      ∀ t : Fin r, ∑ j : Fin n, Polynomial.aeval α (L t j) * v j = 0) ∧
    Bmat.rank = r := by
  intro Bmat
  let M : Matrix (Fin n) (Fin r) K := Matrix.of fun i t => Polynomial.aeval α (L t i)
  have hentry : ∀ i j : Fin n,
      Polynomial.aeval α c * Bmat i j =
        ∑ t : Fin r, Polynomial.aeval α (w t) * M i t * M j t := by
    intro i j
    have h := congrArg (Polynomial.aeval α) (hcong i j)
    simp only [map_sub, map_mul, map_sum, hroot, zero_mul] at h
    exact sub_eq_zero.mp h
  have hmulVec_eq : ∀ v : Fin n → K, ∀ i : Fin n,
      Polynomial.aeval α c * (Matrix.mulVec Bmat v) i =
        ∑ t : Fin r, Polynomial.aeval α (w t) * M i t * (Matrix.mulVec M.transpose v) t := by
    intro v i
    calc Polynomial.aeval α c * (Matrix.mulVec Bmat v) i
        = ∑ j : Fin n, (Polynomial.aeval α c * Bmat i j) * v j := by
            rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin n, (∑ t : Fin r, Polynomial.aeval α (w t) * M i t * M j t) * v j := by
            refine Finset.sum_congr rfl fun j _ => by rw [hentry i j]
      _ = ∑ j : Fin n, ∑ t : Fin r, Polynomial.aeval α (w t) * M i t * (M j t * v j) := by
            refine Finset.sum_congr rfl fun j _ => by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun t _ => by ring
      _ = ∑ t : Fin r, ∑ j : Fin n, Polynomial.aeval α (w t) * M i t * (M j t * v j) :=
            Finset.sum_comm
      _ = ∑ t : Fin r, Polynomial.aeval α (w t) * M i t * (Matrix.mulVec M.transpose v) t := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [← Finset.mul_sum]
            rfl
  have hker_iff : ∀ v : Fin n → K,
      Matrix.mulVec Bmat v = 0 ↔ Matrix.mulVec M.transpose v = 0 := by
    intro v
    constructor
    · intro hBv
      have hquad :
          ∑ t : Fin r, Polynomial.aeval α (w t) * (Matrix.mulVec M.transpose v t) ^ 2 = 0 := by
        have hdot0 : ∑ i : Fin n, v i * (Polynomial.aeval α c * (Matrix.mulVec Bmat v) i) = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hBv, Pi.zero_apply, mul_zero, mul_zero]
        have hdot_eq :
            ∑ i : Fin n, v i * (Polynomial.aeval α c * (Matrix.mulVec Bmat v) i) =
              ∑ t : Fin r, Polynomial.aeval α (w t) * (Matrix.mulVec M.transpose v t) ^ 2 := by
          calc ∑ i : Fin n, v i * (Polynomial.aeval α c * (Matrix.mulVec Bmat v) i)
              = ∑ i : Fin n, ∑ t : Fin r,
                  Polynomial.aeval α (w t) * (M i t * v i) * (Matrix.mulVec M.transpose v) t := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [hmulVec_eq v i, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun t _ => by ring
            _ = ∑ t : Fin r, ∑ i : Fin n,
                  Polynomial.aeval α (w t) * (M i t * v i) * (Matrix.mulVec M.transpose v) t :=
                  Finset.sum_comm
            _ = ∑ t : Fin r, Polynomial.aeval α (w t) * (Matrix.mulVec M.transpose v t) ^ 2 := by
                  refine Finset.sum_congr rfl fun t _ => ?_
                  have hMt : (Matrix.mulVec M.transpose v) t = ∑ i : Fin n, M i t * v i := rfl
                  rw [← Finset.sum_mul, ← Finset.mul_sum, ← hMt]
                  ring
        rw [← hdot_eq]
        exact hdot0
      have hterm_nn : ∀ t ∈ (Finset.univ : Finset (Fin r)),
          0 ≤ Polynomial.aeval α (w t) * (Matrix.mulVec M.transpose v t) ^ 2 := fun t _ =>
        mul_nonneg (le_of_lt (hw_pos t)) (sq_nonneg _)
      ext t
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hquad t (Finset.mem_univ t)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm0).resolve_left (ne_of_gt (hw_pos t)))
    · intro hMv
      ext i
      have h0 : Polynomial.aeval α c * (Matrix.mulVec Bmat v) i = 0 := by
        rw [hmulVec_eq v i]
        exact Finset.sum_eq_zero fun t _ => by rw [hMv, Pi.zero_apply, mul_zero]
      exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt hc_pos)
  have hM_inj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have hzero : ∀ k : ℕ, ∀ t : Fin r, t.val < k → u t = 0 := by
      intro k
      induction k with
      | zero => intro t ht; omega
      | succ k ih =>
        intro t ht
        by_cases htk : t.val < k
        · exact ih t htk
        · have hteq : t.val = k := by omega
          have hrow := congrArg (fun f : Fin n → K => f (perm (t.castLE hr))) hu
          change ∑ s : Fin r, M (perm (t.castLE hr)) s * u s = 0 at hrow
          have hsingle :
              ∑ s : Fin r, M (perm (t.castLE hr)) s * u s =
                M (perm (t.castLE hr)) t * u t := by
            refine Finset.sum_eq_single t ?_ (fun hnot => False.elim (hnot (Finset.mem_univ t)))
            intro s _ hne
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
            · rw [ih s (by omega), mul_zero]
            · have hz : M (perm (t.castLE hr)) s = 0 := hupper s t hgt
              rw [hz, zero_mul]
          rw [hsingle] at hrow
          exact (mul_eq_zero.mp hrow).resolve_left (hpivot t)
    ext t
    exact hzero r t t.isLt
  have hM_rank : M.rank = r := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hM_inj, Module.finrank_fin_fun]
  have hMt_rank : M.transpose.rank = r := by
    rw [Matrix.rank_transpose, hM_rank]
  have hker_eq : LinearMap.ker Bmat.mulVecLin = LinearMap.ker M.transpose.mulVecLin := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hker_iff v
  have hB_rank : Bmat.rank = r := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Bmat.mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker M.transpose.mulVecLin
    rw [hker_eq] at h1
    change Bmat.rank + Module.finrank K (LinearMap.ker M.transpose.mulVecLin) =
      Module.finrank K (Fin n → K) at h1
    change M.transpose.rank + Module.finrank K (LinearMap.ker M.transpose.mulVecLin) =
      Module.finrank K (Fin n → K) at h2
    omega
  refine ⟨fun v => ?_, hB_rank⟩
  rw [hker_iff v, funext_iff]
  rfl

/-! ## Section 2: Factored Facial-Reduction Soundness (Terminal & Exposure) -/

/-- Quadratic form `u^T M u` on `Fin n → K`. -/
def quadForm {K : Type*} [CommRing K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (u : Fin n → K) : K :=
  ∑ i : Fin n, ∑ j : Fin n, u i * M i j * u j

/-- Bilinear form `v^T M u` on `Fin n → K`. -/
def bilinForm {K : Type*} [CommRing K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (v u : Fin n → K) : K :=
  ∑ i : Fin n, ∑ j : Fin n, v i * M i j * u j

/-- Affine LMI pencil `A(x) = A_0 + ∑_k x_k A_k`. -/
def affinePencil {K : Type*} [CommRing K] {n m : ℕ}
    (A0 : Matrix (Fin n) (Fin n) K) (A : Fin m → Matrix (Fin n) (Fin n) K) (x : Fin m → K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => A0 i j + ∑ k : Fin m, x k * A k i j

lemma quadForm_affinePencil {K : Type*} [CommRing K] {n m : ℕ}
    (A0 : Matrix (Fin n) (Fin n) K) (A : Fin m → Matrix (Fin n) (Fin n) K)
    (x : Fin m → K) (u : Fin n → K) :
    quadForm (affinePencil A0 A x) u =
      quadForm A0 u + ∑ k : Fin m, x k * quadForm (A k) u := by
  unfold quadForm affinePencil
  simp only [Matrix.of_apply]
  have hsplit :
      ∑ i : Fin n, ∑ j : Fin n, u i * (A0 i j + ∑ k : Fin m, x k * A k i j) * u j =
        (∑ i : Fin n, ∑ j : Fin n, u i * A0 i j * u j) +
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin m, x k * (u i * A k i j * u j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit]
  congr 1
  calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin m, x k * (u i * A k i j * u j)
      = ∑ i : Fin n, ∑ k : Fin m, ∑ j : Fin n, x k * (u i * A k i j * u j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n, x k * (u i * A k i j * u j) := Finset.sum_comm
    _ = ∑ k : Fin m, x k * ∑ i : Fin n, ∑ j : Fin n, u i * A k i j * u j := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]

lemma weighted_pairing_affinePencil {K : Type*} [CommRing K] {n m r : ℕ}
    (A0 : Matrix (Fin n) (Fin n) K) (A : Fin m → Matrix (Fin n) (Fin n) K)
    (w : Fin r → K) (U : Fin r → Fin n → K) (x : Fin m → K) :
    ∑ t : Fin r, w t * quadForm (affinePencil A0 A x) (U t) =
      (∑ t : Fin r, w t * quadForm A0 (U t)) +
      ∑ k : Fin m, x k * (∑ t : Fin r, w t * quadForm (A k) (U t)) := by
  calc ∑ t : Fin r, w t * quadForm (affinePencil A0 A x) (U t)
      = ∑ t : Fin r, (w t * quadForm A0 (U t) +
          ∑ k : Fin m, x k * (w t * quadForm (A k) (U t))) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [quadForm_affinePencil, mul_add, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = (∑ t : Fin r, w t * quadForm A0 (U t)) +
        ∑ t : Fin r, ∑ k : Fin m, x k * (w t * quadForm (A k) (U t)) := Finset.sum_add_distrib
    _ = (∑ t : Fin r, w t * quadForm A0 (U t)) +
        ∑ k : Fin m, x k * (∑ t : Fin r, w t * quadForm (A k) (U t)) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm

/-- **Facial-Reduction Terminal Separator Soundness:**
If `w_t ≥ 0`, `∑_t w_t (u_t^T A_k u_t) = 0` for all directions `k`, and
`∑_t w_t (u_t^T A_0 u_t) < 0` over any linearly ordered field `K`, then NO
`x : Fin m → K` makes `affinePencil A0 A x` positive semidefinite. -/
theorem facial_reduction_terminal_sound
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n m r : ℕ}
    (A0 : Matrix (Fin n) (Fin n) K) (A : Fin m → Matrix (Fin n) (Fin n) K)
    (w : Fin r → K) (U : Fin r → Fin n → K)
    (hw : ∀ t : Fin r, 0 ≤ w t)
    (horth : ∀ k : Fin m, ∑ t : Fin r, w t * quadForm (A k) (U t) = 0)
    (hneg : ∑ t : Fin r, w t * quadForm A0 (U t) < 0) :
    ¬ ∃ x : Fin m → K, ∀ v : Fin n → K, 0 ≤ quadForm (affinePencil A0 A x) v := by
  rintro ⟨x, hpsd⟩
  have hsum_nn : 0 ≤ ∑ t : Fin r, w t * quadForm (affinePencil A0 A x) (U t) :=
    Finset.sum_nonneg fun t _ => mul_nonneg (hw t) (hpsd (U t))
  rw [weighted_pairing_affinePencil] at hsum_nn
  have hzero : ∑ k : Fin m, x k * (∑ t : Fin r, w t * quadForm (A k) (U t)) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [horth k, mul_zero]
  linarith

/-- If a symmetric matrix `M` is algebraically PSD over a linearly ordered field `K`
and `u^T M u = 0`, then `v^T M u = 0` for every `v : Fin n → K` (hence `M u = 0`). -/
theorem psd_symm_quadForm_eq_zero_imp_bilin_eq_zero
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (hsymm : ∀ i j : Fin n, M j i = M i j)
    (hpsd : ∀ v : Fin n → K, 0 ≤ quadForm M v)
    (u : Fin n → K) (hu0 : quadForm M u = 0) :
    ∀ v : Fin n → K, bilinForm M v u = 0 := by
  intro v
  by_contra hne
  set b : K := bilinForm M v u
  set a : K := quadForm M v
  have hquad_line : ∀ s : K, 0 ≤ a + 2 * s * b := by
    intro s
    have h := hpsd (fun i => v i + s * u i)
    have hexpand : quadForm M (fun i => v i + s * u i) = a + 2 * s * b + s ^ 2 * quadForm M u := by
      dsimp only [a, b, quadForm, bilinForm]
      have hsym_sum :
          ∑ i : Fin n, ∑ j : Fin n, u i * M i j * v j =
            ∑ i : Fin n, ∑ j : Fin n, v i * M i j * u j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [hsymm j i]; ring
      have hexp :
          ∑ i : Fin n, ∑ j : Fin n, (v i + s * u i) * M i j * (v j + s * u j) =
            (∑ i : Fin n, ∑ j : Fin n, v i * M i j * v j) +
            s * (∑ i : Fin n, ∑ j : Fin n, v i * M i j * u j) +
            s * (∑ i : Fin n, ∑ j : Fin n, u i * M i j * v j) +
            s ^ 2 * (∑ i : Fin n, ∑ j : Fin n, u i * M i j * u j) := by
        calc ∑ i : Fin n, ∑ j : Fin n, (v i + s * u i) * M i j * (v j + s * u j)
            = ∑ i : Fin n, ∑ j : Fin n,
                (v i * M i j * v j + s * (v i * M i j * u j) +
                 s * (u i * M i j * v j) + s ^ 2 * (u i * M i j * u j)) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ = (∑ i : Fin n, ∑ j : Fin n, v i * M i j * v j) +
              (∑ i : Fin n, ∑ j : Fin n, s * (v i * M i j * u j)) +
              (∑ i : Fin n, ∑ j : Fin n, s * (u i * M i j * v j)) +
              (∑ i : Fin n, ∑ j : Fin n, s ^ 2 * (u i * M i j * u j)) := by
                simp only [Finset.sum_add_distrib]
          _ = _ := by
                simp only [← Finset.mul_sum]
      rw [hexp, hsym_sum]
      ring
    rw [hexpand, hu0, mul_zero, add_zero] at h
    exact h
  have hbad := hquad_line (-(a + 1) / (2 * b))
  have hb2 : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hne
  have hsimp : a + 2 * (-(a + 1) / (2 * b)) * b = -1 := by
    field_simp [hb2]
    ring
  linarith

/-- **Facial-Reduction Nonterminal Exposure Soundness:**
If `A_0` and all `A_k` are symmetric, `w_t > 0`, `∑_t w_t (u_t^T A_k u_t) = 0`,
and `∑_t w_t (u_t^T A_0 u_t) = 0`, then for EVERY PSD feasible point `x`
(`affinePencil A0 A x ⪰ 0`), EVERY witness vector `U t` lies in the exact
kernel of `affinePencil A0 A x` (`∀ v, v^T A(x) (U t) = 0`, hence `(A(x) (U t))_i = 0`). -/
theorem facial_reduction_exposure_sound
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n m r : ℕ}
    (A0 : Matrix (Fin n) (Fin n) K) (A : Fin m → Matrix (Fin n) (Fin n) K)
    (hsym0 : ∀ i j : Fin n, A0 j i = A0 i j)
    (hsymA : ∀ k : Fin m, ∀ i j : Fin n, A k j i = A k i j)
    (w : Fin r → K) (U : Fin r → Fin n → K)
    (hw_pos : ∀ t : Fin r, 0 < w t)
    (horth : ∀ k : Fin m, ∑ t : Fin r, w t * quadForm (A k) (U t) = 0)
    (ha0 : ∑ t : Fin r, w t * quadForm A0 (U t) = 0)
    (x : Fin m → K) (hpsd : ∀ v : Fin n → K, 0 ≤ quadForm (affinePencil A0 A x) v) :
    ∀ t : Fin r, ∀ v : Fin n → K, bilinForm (affinePencil A0 A x) v (U t) = 0 := by
  have hsum0 : ∑ t : Fin r, w t * quadForm (affinePencil A0 A x) (U t) = 0 := by
    rw [weighted_pairing_affinePencil, ha0, zero_add]
    exact Finset.sum_eq_zero fun k _ => by rw [horth k, mul_zero]
  have hterm_nn : ∀ t ∈ (Finset.univ : Finset (Fin r)),
      0 ≤ w t * quadForm (affinePencil A0 A x) (U t) := fun t _ =>
    mul_nonneg (le_of_lt (hw_pos t)) (hpsd (U t))
  have hterm0 : ∀ t : Fin r, w t * quadForm (affinePencil A0 A x) (U t) = 0 := fun t =>
    (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 t (Finset.mem_univ t)
  have hsym_ax : ∀ i j : Fin n, affinePencil A0 A x j i = affinePencil A0 A x i j := by
    intro i j
    unfold affinePencil
    simp only [Matrix.of_apply, hsym0 i j]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by rw [hsymA k i j]
  intro t
  have hqt : quadForm (affinePencil A0 A x) (U t) = 0 :=
    (mul_eq_zero.mp (hterm0 t)).resolve_left (ne_of_gt (hw_pos t))
  exact psd_symm_quadForm_eq_zero_imp_bilin_eq_zero (affinePencil A0 A x) hsym_ax hpsd (U t) hqt

/-! ## Section 3: Weighted-Norm Contraction Under Monic Reduction -/

/-- `R`-weighted `L^1` norm `∑_{i < N} |c_i| R^i` of a coefficient vector of length `N`. -/
def weightedL1Norm {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {N : ℕ} (R : K) (c : Fin N → K) : K :=
  ∑ i : Fin N, |c i| * R ^ i.val

/-- **Single-Step Monic-Reduction Weighted-Norm Contraction:**
If `m(T) = T^d + ∑_{i < d} a_i T^i` satisfies the weighted-norm envelope
`∑_{i < d} |a_i| R^i ≤ R^d` for `R ≥ 0`, then replacing the top monomial
`c_top * T^(d + s)` by `-c_top * ∑_{i < d} a_i T^(i + s)` never increases the
`R`-weighted `L^1` norm:
`∑_{i < d} |c_{i + s} - c_top * a_i| R^(i + s) ≤ ∑_{i < d} |c_{i + s}| R^(i + s) + |c_top| R^(d + s)`. -/
theorem weighted_norm_monic_reduce_step
    {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {d : ℕ} (R : K) (hR : 0 ≤ R) (a : Fin d → K)
    (henv : ∑ i : Fin d, |a i| * R ^ i.val ≤ R ^ d)
    (s : ℕ) (c_top : K) (c_low : Fin d → K) :
    ∑ i : Fin d, |c_low i - c_top * a i| * R ^ (i.val + s) ≤
      (∑ i : Fin d, |c_low i| * R ^ (i.val + s)) + |c_top| * R ^ (d + s) := by
  have h1 :
      ∑ i : Fin d, |c_low i - c_top * a i| * R ^ (i.val + s) ≤
        ∑ i : Fin d, (|c_low i| + |c_top| * |a i|) * R ^ (i.val + s) := by
    refine Finset.sum_le_sum fun i _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hR _)
    calc |c_low i - c_top * a i|
        = |c_low i + -(c_top * a i)| := by rw [sub_eq_add_neg]
      _ ≤ |c_low i| + |-(c_top * a i)| := abs_add_le _ _
      _ = |c_low i| + |c_top| * |a i| := by rw [abs_neg, abs_mul]
  have h2 :
      ∑ i : Fin d, (|c_low i| + |c_top| * |a i|) * R ^ (i.val + s) =
        (∑ i : Fin d, |c_low i| * R ^ (i.val + s)) +
        |c_top| * R ^ s * (∑ i : Fin d, |a i| * R ^ i.val) := by
    calc ∑ i : Fin d, (|c_low i| + |c_top| * |a i|) * R ^ (i.val + s)
        = ∑ i : Fin d, (|c_low i| * R ^ (i.val + s) + |c_top| * R ^ s * (|a i| * R ^ i.val)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [pow_add]
            ring
      _ = (∑ i : Fin d, |c_low i| * R ^ (i.val + s)) +
          ∑ i : Fin d, |c_top| * R ^ s * (|a i| * R ^ i.val) := Finset.sum_add_distrib
      _ = _ := by rw [← Finset.mul_sum]
  have h3 : |c_top| * R ^ s * (∑ i : Fin d, |a i| * R ^ i.val) ≤ |c_top| * R ^ (d + s) := by
    have hmul := mul_le_mul_of_nonneg_left henv (mul_nonneg (abs_nonneg c_top) (pow_nonneg hR s))
    rw [show |c_top| * R ^ s * R ^ d = |c_top| * R ^ (d + s) by rw [pow_add]; ring] at hmul
    exact hmul
  linarith

/-- Concrete H3a weighted-norm check for `T^4 - 10 T^2 + 1` at `R = 4`:
`|1| * 4^0 + |0| * 4^1 + |-10| * 4^2 + |0| * 4^3 = 161 ≤ 256 = 4^4`
(reducing the coefficient-growth factor `L` from `1464` to `85`). -/
theorem quartic_weighted_norm_R4 :
    ∑ i : Fin 4, |((![1, 0, -10, 0] : Fin 4 → ℤ) i)| * (4 : ℤ) ^ i.val ≤ (4 : ℤ) ^ 4 := by
  simp [Fin.sum_univ_four]

/-! ## Section 4: `Complex`-Free Hermite Signature Core -/

/-- ** H3b `Complex`-Free Hermite Companion Block Determinant:**
For any `b > 0` and `(A, B) ≠ (0, 0)` over any linearly ordered field `K`,
the 2x2 real companion Hermite block `[[2 A, -2 b B], [-2 b B, -2 b A]]`
corresponding to a non-real irreducible quadratic factor `T^2 + b` has strictly
negative determinant `-4 b (A^2 + b B^2) < 0` (forcing signature `(1, 1)`, i.e.,
zero net contribution to the Hermite signature without ever importing `Complex`). -/
theorem hermite_complex_pair_det_neg
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {b A B : K} (hb : 0 < b) (hne : A ≠ 0 ∨ B ≠ 0) :
    let H : Matrix (Fin 2) (Fin 2) K := ![![2 * A, -2 * b * B], ![-2 * b * B, -2 * b * A]]
    H.det = -(4 * b * (A ^ 2 + b * B ^ 2)) ∧ H.det < 0 := by
  intro H
  have hdet : H.det = -(4 * b * (A ^ 2 + b * B ^ 2)) := by
    dsimp only [H]
    rw [Matrix.det_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine ⟨hdet, ?_⟩
  rw [hdet]
  have hpos : 0 < A ^ 2 + b * B ^ 2 := by
    rcases hne with hA | hB
    · have : 0 < A ^ 2 := sq_pos_of_ne_zero hA
      have : 0 ≤ b * B ^ 2 := mul_nonneg (le_of_lt hb) (sq_nonneg B)
      linarith
    · have : 0 ≤ A ^ 2 := sq_nonneg A
      have : 0 < b * B ^ 2 := mul_pos hb (sq_pos_of_ne_zero hB)
      linarith
  nlinarith

end Max.Arithmetic.ModularBareissSoundness
