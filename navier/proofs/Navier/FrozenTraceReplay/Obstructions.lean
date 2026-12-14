import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Prescribed finite controls for the lower-bound mechanisms. -/

namespace Navier.FrozenTraceReplay.Obstructions

open Matrix
open scoped BigOperators

variable {K : Type*} [Field K]

section Injectivity

variable [LinearOrder K] [IsStrictOrderedRing K]
private theorem abs_mulVec_le_of_pointwise {ι κ : Type*} [Fintype κ]
    (A : Matrix ι κ K) (v : κ → K) (i : ι)
    {bound : K} (hv : ∀ j, |v j| ≤ bound) :
    |(A *ᵥ v) i| ≤ (∑ j, |A i j|) * bound := by
  calc
    |(A *ᵥ v) i| ≤ ∑ j, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A i j| * bound := by
      simp only [abs_mul]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ = (∑ j, |A i j|) * bound := (Finset.sum_mul _ _ _).symm

variable {ι : Type*} [Fintype ι]

private theorem exists_max_abs_of_ne_zero {v : ι → K} (hv : v ≠ 0) :
    ∃ i, 0 < |v i| ∧ ∀ j, |v j| ≤ |v i| := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun k => |v k|)
    ⟨j, Finset.mem_univ j⟩
  exact ⟨i, (abs_pos.mpr hj).trans_le (hmax j (Finset.mem_univ j)),
    fun k => hmax k (Finset.mem_univ k)⟩

/-- A strictly smaller row residual from a diagonal matrix preserves full column rank. -/
theorem mulVec_injective_of_diagonal_residual [DecidableEq ι] (A : Matrix ι ι K) (d : ι → K)
    (h : ∀ i, (∑ j, |A i j - diagonal d i j|) < |d i|) :
    Function.Injective A.mulVec := by
  change Function.Injective A.mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
  intro v hv
  by_contra hne
  obtain ⟨i, hi, hmax⟩ := exists_max_abs_of_ne_zero hne
  let E := A - diagonal d
  have hE : E *ᵥ v = -(diagonal d *ᵥ v) := by
    change (A - diagonal d) *ᵥ v = _
    rw [Matrix.sub_mulVec, hv, zero_sub]
  have habs : |(E *ᵥ v) i| = |d i| * |v i| := by
    rw [hE, Pi.neg_apply, abs_neg, Matrix.mulVec_diagonal, abs_mul]
  exact (not_lt_of_ge habs.ge) <| calc
    |(E *ᵥ v) i| ≤ (∑ j, |E i j|) * |v i| := abs_mulVec_le_of_pointwise E v i hmax
    _ < |d i| * |v i| := mul_lt_mul_of_pos_right (h i) hi

/-- A left inverse with a small product of row one-norm bounds certifies injectivity of
the perturbed matrix. The bounds are on the inverse and the additive residual. -/
theorem mulVec_injective_of_inverse_row_bounds [DecidableEq ι] {C B E : Matrix ι ι K}
    (hBC : B * C = 1) {inverseBound errorBound : K}
    (hB : ∀ i, (∑ j, |B i j|) ≤ inverseBound) (hE : ∀ i, (∑ j, |E i j|) ≤ errorBound)
    (margin : inverseBound * errorBound < 1) : Function.Injective (C + E).mulVec := by
  change Function.Injective (C + E).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
  intro v hv
  by_contra hne
  obtain ⟨i, hi, hmax⟩ := exists_max_abs_of_ne_zero hne
  have hzero : v + B *ᵥ (E *ᵥ v) = 0 := by
    calc
      _ = B *ᵥ ((C + E) *ᵥ v) := by
        simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, hBC,
          Matrix.one_mulVec]
      _ = 0 := by rw [hv, Matrix.mulVec_zero]
  have habs : |(B *ᵥ (E *ᵥ v)) i| = |v i| := by
    rw [eq_neg_of_add_eq_zero_right hzero, Pi.neg_apply, abs_neg]
  have error j : |(E *ᵥ v) j| ≤ errorBound * |v i| :=
    (abs_mulVec_le_of_pointwise E v j hmax).trans (mul_le_mul_of_nonneg_right (hE j) hi.le)
  have error_nonneg : 0 ≤ errorBound * |v i| := (abs_nonneg _).trans (error i)
  exact (not_lt_of_ge habs.ge) <| calc
    |(B *ᵥ (E *ᵥ v)) i| ≤ (∑ j, |B i j|) * (errorBound * |v i|) :=
      abs_mulVec_le_of_pointwise B (E *ᵥ v) i error
    _ ≤ inverseBound * (errorBound * |v i|) := mul_le_mul_of_nonneg_right (hB i) error_nonneg
    _ < |v i| := by
      simpa only [mul_assoc, one_mul] using mul_lt_mul_of_pos_right margin hi

end Injectivity

/-- On `n + 1` nodes, mix the identity and uniform averaging with equal weights. -/
def mixer (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  (1 / 2 : K) • (1 + Matrix.of (fun _ _ => ((n + 1 : ℕ) : K)⁻¹))

/-- Row `i` is the contrast between node `i + 1` and node zero. -/
def contrastRows (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) K :=
  Matrix.of fun i => Pi.single i.succ 1 - Pi.single 0 1

def pulledBackContrasts (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) K :=
  contrastRows n * mixer n

theorem mixer_isSymm (n : ℕ) : (mixer (K := K) n).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp [mixer, Matrix.one_apply, eq_comm]

theorem contrastRows_sum_eq_zero (n : ℕ) (i : Fin n) :
    ∑ j, contrastRows (K := K) n i j = 0 := by
  simp [contrastRows, Finset.sum_sub_distrib, Pi.single_apply]

/-- The uniform component vanishes against any zero-mass row. -/
theorem vecMul_mixer_of_sum_eq_zero {n : ℕ} {z : Fin (n + 1) → K} (hz : ∑ i, z i = 0) :
    z ᵥ* mixer n = (1 / 2 : K) • z := by
  have uniform_zero : z ᵥ* Matrix.of (fun _ _ => ((n + 1 : ℕ) : K)⁻¹) =
      (0 : Fin (n + 1) → K) := by
    funext j
    simp [Matrix.vecMul, dotProduct, ← Finset.sum_mul, hz]
  rw [mixer, Matrix.vecMul_smul, Matrix.vecMul_add, Matrix.vecMul_one, uniform_zero, add_zero]

theorem pulledBackContrasts_eq_half (n : ℕ) :
    pulledBackContrasts (K := K) n = (1 / 2 : K) • contrastRows n := by
  ext i j
  exact congrFun (vecMul_mixer_of_sum_eq_zero (contrastRows_sum_eq_zero n i)) j

/-- Keeping columns `1, ..., n` gives the half-scaled identity. -/
theorem pulledBackContrasts_submatrix_succ (n : ℕ) :
    (pulledBackContrasts (K := K) n).submatrix id Fin.succ =
      diagonal (fun _ : Fin n => (1 / 2 : K)) := by
  ext i j
  simp [pulledBackContrasts_eq_half, contrastRows, Pi.single_apply, Matrix.diagonal_apply, eq_comm,
    mul_ite]

section Ordered

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem mixer_pos (n : ℕ) (i j : Fin (n + 1)) : 0 < mixer (K := K) n i j := by
  have uniform_pos : 0 < ((n + 1 : ℕ) : K)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
  have identity_nonneg : 0 ≤ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i j := by
    rw [Matrix.one_apply]
    split <;> norm_num
  exact mul_pos (by norm_num) (add_pos_of_nonneg_of_pos identity_nonneg uniform_pos)

theorem mixer_rowStochastic (n : ℕ) : mixer (K := K) n ∈ Matrix.rowStochastic K (Fin (n + 1)) := by
  refine Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun i j => (mixer_pos n i j).le, fun i => ?_⟩
  have identity_sum : (∑ j, (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i j) = 1 := by
    simp [Matrix.one_apply]
  have card_ne : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  simp only [mixer, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, smul_eq_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib, identity_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ card_ne]
  norm_num

/-- The positive mixer contracts the one-norm of every signed row. -/
theorem mixer_vecMul_oneNorm_le {n : ℕ} (z : Fin (n + 1) → K) :
    (∑ j, |(z ᵥ* mixer n) j|) ≤ ∑ i, |z i| := by
  calc
    _ ≤ ∑ j, ∑ i, |z i * mixer n i j| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, ∑ j, |z i| * mixer n i j := by
      rw [Finset.sum_comm]
      simp only [abs_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      exact congrArg (fun x => |z i| * x) (abs_of_pos (mixer_pos (K := K) n i j))
    _ = ∑ i, |z i| := by
      simp only [← Finset.mul_sum, Matrix.sum_row_of_mem_rowStochastic (mixer_rowStochastic n),
        mul_one]

/-- Strict row one-norm error below `1/2` preserves injectivity on the selected columns. -/
theorem approximateContrasts_restriction_injective {n : ℕ} (A : Matrix (Fin n) (Fin (n + 1)) K)
    (hA : ∀ i, (∑ j, |A i j - pulledBackContrasts n i j|) < (1 / 2 : K)) :
    Function.Injective (A.submatrix id Fin.succ).mulVec := by
  apply mulVec_injective_of_diagonal_residual _ (fun _ => (1 / 2 : K))
  rw [← pulledBackContrasts_submatrix_succ]
  intro i
  have full := hA i
  rw [Fin.sum_univ_succ] at full
  have restricted := (le_add_of_nonneg_left (abs_nonneg (A i 0 - pulledBackContrasts n i 0))).trans_lt
    full
  simpa [abs_of_nonneg (show (0 : K) ≤ 1 / 2 by norm_num)] using restricted

theorem approximateContrasts_restriction_rank {n : ℕ} (A : Matrix (Fin n) (Fin (n + 1)) K)
    (hA : ∀ i, (∑ j, |A i j - pulledBackContrasts n i j|) < (1 / 2 : K)) :
    (A.submatrix id Fin.succ).rank = n := by
  rw [Matrix.rank_of_isUnit _ (Matrix.mulVec_injective_iff_isUnit.mp
    (approximateContrasts_restriction_injective A hA)), Fintype.card_fin]

/-- A fixed strict tolerance below `1/2` permits no bound independent of the number of
prescribed signed coordinate probes, even for strictly positive stochastic mixing. -/
theorem approximateContrasts_rank {n : ℕ} (A : Matrix (Fin n) (Fin (n + 1)) K)
    (hA : ∀ i, (∑ j, |A i j - pulledBackContrasts n i j|) < (1 / 2 : K)) : A.rank = n := by
  refine A.rank_le_height.antisymm ?_
  exact (approximateContrasts_restriction_rank A hA).ge.trans (A.rank_submatrix_le id Fin.succ)

end Ordered

section Checkerboard

/-! This control prescribes coefficients independently of the benchmark trajectory. The two
sites of each pair are consecutive, and the positive shift wraps around at the last pair. -/

abbrev CheckerboardSites (n : ℕ) := Fin (n + 1) × Bool

private def checkerboardShift (n : ℕ) : Equiv.Perm (CheckerboardSites n) where
  toFun i := (if i.2 then finRotate (n + 1) i.1 else i.1, !i.2)
  invFun i := (if i.2 then i.1 else (finRotate (n + 1)).symm i.1, !i.2)
  left_inv := by
    rintro ⟨j, parity⟩
    cases parity <;> simp
  right_inv := by
    rintro ⟨j, parity⟩
    cases parity <;> simp

private def checkerboardSign {n : ℕ} (i : CheckerboardSites n) : K :=
  if i.2 then -1 else 1

private theorem checkerboardSign_shift {n : ℕ} (i : CheckerboardSites n) :
    checkerboardSign (K := K) (checkerboardShift n i) = -checkerboardSign i := by
  obtain ⟨j, parity⟩ := i
  cases parity <;> simp [checkerboardSign, checkerboardShift]

private theorem checkerboardSign_shift_symm {n : ℕ} (i : CheckerboardSites n) :
    checkerboardSign (K := K) ((checkerboardShift n).symm i) = -checkerboardSign i := by
  obtain ⟨j, parity⟩ := i
  cases parity <;> simp [checkerboardSign, checkerboardShift]

/-- The density with constant part one and an alternating amplitude. -/
def checkerboardDensity (n : ℕ) (amplitude : K) : CheckerboardSites n → K :=
  fun i => 1 + amplitude * checkerboardSign i

private def checkerboardCoefficient (n : ℕ) (coupling q mean : K) (i : CheckerboardSites n) : K :=
  coupling / 4 - coupling * q * mean * checkerboardSign i

/-- Prescribed evolution with equal off-diagonal weights in each row and alternating means. -/
def checkerboardEvolution (n : ℕ) (coupling q mean : K) :
    Matrix (CheckerboardSites n) (CheckerboardSites n) K :=
  let c := checkerboardCoefficient n coupling q mean
  diagonal (fun i => 1 - 2 * c i) + diagonal c * (checkerboardShift n).permMatrix K +
    diagonal c * Equiv.Perm.permMatrix K (checkerboardShift n).symm

/-- The two periodic one-third overlaps, indexed by their direction. -/
def checkerboardOverlap (n : ℕ) (forward : Bool) :
    Matrix (CheckerboardSites n) (CheckerboardSites n) K :=
  let shift := if forward then checkerboardShift n else (checkerboardShift n).symm
  (2 / 3 : K) • 1 + (1 / 3 : K) • shift.permMatrix K

/-- The alternating amplitude sampled just after each prescribed overlap. -/
def checkerboardFixedAmplitude (coupling q mean : K) : K :=
  4 * coupling * q * mean / (2 + coupling)

theorem checkerboardDensity_pair_sum (n : ℕ) (amplitude : K) (j : Fin (n + 1)) :
    checkerboardDensity n amplitude (j, false) + checkerboardDensity n amplitude (j, true) = 2 := by
  simp [checkerboardDensity, checkerboardSign]
  ring

section CharZero

variable [CharZero K]

theorem checkerboardDensity_vecMul_evolution (n : ℕ) (amplitude coupling q mean : K) :
    checkerboardDensity n amplitude ᵥ* checkerboardEvolution n coupling q mean =
      checkerboardDensity n ((1 - coupling) * amplitude + 4 * coupling * q * mean) := by
  funext i
  simp only [checkerboardEvolution, Matrix.vecMul_add, ← Matrix.vecMul_vecMul,
    Matrix.vecMul_permMatrix, Equiv.symm_symm, Pi.add_apply, Function.comp_apply,
    Matrix.vecMul_diagonal, checkerboardDensity, checkerboardCoefficient,
    checkerboardSign_shift, checkerboardSign_shift_symm]
  obtain ⟨j, parity⟩ := i
  cases parity <;> simp [checkerboardSign] <;> ring

theorem checkerboardDensity_vecMul_overlap (n : ℕ) (forward : Bool) (amplitude : K) :
    checkerboardDensity n amplitude ᵥ* checkerboardOverlap n forward =
      checkerboardDensity n (amplitude / 3) := by
  funext i
  cases forward <;>
    simp [checkerboardOverlap, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_permMatrix,
      Function.comp_apply, checkerboardDensity, checkerboardSign_shift, checkerboardSign_shift_symm] <;>
    ring

theorem checkerboardDensity_fixed (n : ℕ) (forward : Bool) {coupling q mean : K}
    (hdenom : 2 + coupling ≠ 0) :
    checkerboardDensity n (checkerboardFixedAmplitude coupling q mean) ᵥ*
        checkerboardEvolution n coupling q mean ᵥ* checkerboardOverlap n forward =
      checkerboardDensity n (checkerboardFixedAmplitude coupling q mean) := by
  rw [checkerboardDensity_vecMul_evolution, checkerboardDensity_vecMul_overlap]
  congr 1
  unfold checkerboardFixedAmplitude
  field_simp [hdenom]
  ring

end CharZero

variable [LinearOrder K]

theorem checkerboardDensity_abs_sub_one (n : ℕ) (amplitude : K) (i : CheckerboardSites n) :
    |checkerboardDensity n amplitude i - 1| = |amplitude| := by
  obtain ⟨j, parity⟩ := i
  cases parity <;> simp [checkerboardDensity, checkerboardSign, add_comm (1 : K)]

variable [IsStrictOrderedRing K]

/-- The normalized strong error from the constant density is the same at every width. -/
theorem checkerboardDensity_mean_abs_sub_one (n : ℕ) (amplitude : K) :
    (∑ i, |checkerboardDensity n amplitude i - 1|) / (Fintype.card (CheckerboardSites n) : K) =
      |amplitude| := by
  have card_ne : (Fintype.card (CheckerboardSites n) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [checkerboardDensity_abs_sub_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ card_ne

theorem checkerboardFixedAmplitude_ne_zero {coupling q mean : K}
    (hc : 0 < coupling) (hq : q ≠ 0) (hm : mean ≠ 0) :
    checkerboardFixedAmplitude coupling q mean ≠ 0 := by
  apply div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc.ne') hq) hm)
  exact (add_pos (by norm_num) hc).ne'

theorem checkerboardOverlap_rowStochastic (n : ℕ) (forward : Bool) :
    checkerboardOverlap (K := K) n forward ∈ rowStochastic K (CheckerboardSites n) := by
  exact Matrix.convex_rowStochastic (rowStochastic K (CheckerboardSites n)).one_mem
    Matrix.permMatrix_mem_rowStochastic (by norm_num) (by norm_num) (by norm_num)

/-- The diagonal and the two equal neighbor weights are nonnegative under these bounds. -/
theorem checkerboardEvolution_rowStochastic (n : ℕ) {coupling q mean : K}
    (hc : 0 ≤ coupling) (hc_upper : coupling ≤ 1) (hqm : |q * mean| ≤ 1 / 4) :
    checkerboardEvolution n coupling q mean ∈ rowStochastic K (CheckerboardSites n) := by
  let c := checkerboardCoefficient n coupling q mean
  have bounds (i : CheckerboardSites n) : 0 ≤ c i ∧ c i ≤ coupling / 2 := by
    have signed : |q * mean * checkerboardSign i| = |q * mean| := by
      obtain ⟨j, parity⟩ := i
      cases parity <;> simp [checkerboardSign, mul_neg]
    have h := abs_le.mp (signed.le.trans hqm)
    have lower := mul_le_mul_of_nonneg_left h.1 hc
    have upper := mul_le_mul_of_nonneg_left h.2 hc
    constructor
    · apply sub_nonneg.mpr
      simpa only [mul_assoc, div_eq_mul_inv, one_mul] using upper
    · calc
        c i ≤ coupling / 4 - coupling * (-(1 / 4) : K) :=
          sub_le_sub_left (by simpa only [mul_assoc] using lower) _
        _ = coupling / 2 := by ring
  have central (i : CheckerboardSites n) : 0 ≤ 1 - 2 * c i := by
    apply sub_nonneg.mpr
    calc
      2 * c i ≤ 2 * (coupling / 2) := mul_le_mul_of_nonneg_left (bounds i).2 (by norm_num)
      _ = coupling := by ring
      _ ≤ 1 := hc_upper
  refine Matrix.mem_rowStochastic.mpr ⟨fun i j => ?_, ?_⟩
  · simp only [checkerboardEvolution, Matrix.add_apply, Matrix.diagonal_mul]
    have nonneg_perm (σ : Equiv.Perm (CheckerboardSites n)) : 0 ≤ σ.permMatrix K i j :=
      Matrix.nonneg_of_mem_rowStochastic Matrix.permMatrix_mem_rowStochastic
    have nonneg_diag : 0 ≤ diagonal (fun k => 1 - 2 * c k) i j := by
      rw [Matrix.diagonal_apply]
      split
      · exact central i
      · exact le_rfl
    exact add_nonneg (add_nonneg nonneg_diag (mul_nonneg (bounds i).1
      (nonneg_perm (checkerboardShift n)))) (mul_nonneg (bounds i).1
      (nonneg_perm (checkerboardShift n).symm))
  · funext i
    simp only [checkerboardEvolution, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.permMatrix_mulVec, Function.comp_def, Pi.add_apply, Matrix.mulVec_diagonal,
      Pi.one_apply, mul_one]
    ring

end Checkerboard

end Navier.FrozenTraceReplay.Obstructions
