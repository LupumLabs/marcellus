import Max.Arithmetic.DyadicEvaluation
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!. Integral splitting by the exponent of the free variable y. -/

namespace Max.Arithmetic.DyadicBlockSplit

open Matrix Finset InterpolationJetRank DyadicEvaluation

set_option autoImplicit false

abbrev Block (n : ℕ) := Fin n × Fin 3

variable {n K : ℕ}

def block (g U : ℤ) (x z : Block n → ℕ) : Matrix (Block n) (Block n) ℤ :=
  Matrix.of fun i j => (x j : ℤ) ^ i.1.val * (g ^ x j * U ^ z j) ^ i.2.val

def full (g U : ℤ) (x y z : Row K 3 → ℕ) : Matrix (Row K 3) (Row K 3) ℤ :=
  Matrix.of fun i j => entry g U (x j) (y j) (z j) i

def factors (K : ℕ) : ℤ := ∏ j : Fin K, (j.val.factorial : ℤ) ^ ((K - j.val) * 3)

def blocks (g U : ℤ) (x z : Row K 3 → ℕ) : ℤ :=
  ∏ j : Fin K, (block (n := K - j.val) g U (fun i => x ⟨j, i⟩) (fun i => z ⟨j, i⟩)).det

private lemma triangular (M : Matrix (Row K 3) (Row K 3) ℤ)
    (ht : ∀ i j, j.1 < i.1 → M i j = 0) :
    M.det = ∏ q : Fin K, (M.submatrix (Sigma.mk q) (Sigma.mk q)).det := by
  have h : M.BlockTriangular Sigma.fst := fun i j => ht i j
  rw [h.det_fintype]
  refine prod_congr rfl fun q _ => ?_
  let e : Block (K - q.val) ≃ {i : Row K 3 // i.1 = q} := {
    toFun := fun b => ⟨⟨q, b⟩, rfl⟩
    invFun := fun i => i.2 ▸ i.1.2
    left_inv := fun _ => rfl
    right_inv := by rintro ⟨⟨j, b⟩, hj⟩; change j = q at hj; subst j; rfl }
  rw [← det_submatrix_equiv_self e]
  rfl

private def diff (j q : ℕ) : ℤ := (fwdDiff (1 : ℤ))^[q] (fun r => r ^ j) 0

private lemma high {j q : ℕ} (h : j < q) : diff j q = 0 := by
  rw [diff, fwdDiff_iter_pow_eq_zero_of_lt h]
  rfl

private lemma diag (j : ℕ) : diff j j = j.factorial := by
  rw [diff, fwdDiff_iter_eq_factorial]
  rfl

private lemma expansion (j : Fin K) (y : ℕ) :
    ∑ q : Fin K, diff j q * (y.choose q : ℤ) = (y : ℤ) ^ j.val := by
  have eq := shift_eq_sum_fwdDiff_iter (1 : ℤ) (fun r => r ^ j.val) y 0
  simp only [nsmul_eq_mul, mul_one, zero_add] at eq
  rw [eq, Fin.sum_univ_eq_sum_range (fun q => diff j q * (y.choose q : ℤ))]
  simp_rw [show ∀ q, (y.choose q : ℤ) * (fwdDiff (1 : ℤ))^[q] (fun r => r ^ j.val) 0 =
    diff j q * (y.choose q : ℤ) from fun q => mul_comm _ _]
  rcases le_total K (y + 1) with h | h
  · apply sum_subset (range_mono h)
    intro q _ hq
    rw [high (by simp at hq; omega), zero_mul]
  · symm
    apply sum_subset (range_mono h)
    intro q _ hq
    rw [Nat.choose_eq_zero_of_lt (by simp at hq; omega), Nat.cast_zero, mul_zero]

private def transform (K : ℕ) : Matrix (Row K 3) (Row K 3) ℤ :=
  Matrix.of fun i j =>
    if i.2.1.val = j.2.1.val ∧ i.2.2 = j.2.2 then diff i.1 j.1 else 0

private lemma det_transform (K : ℕ) : (transform K).det = factors K := by
  rw [← det_transpose, triangular]
  · apply prod_congr rfl
    intro q _
    have he : (transform K)ᵀ.submatrix (Sigma.mk q) (Sigma.mk q) =
        (q.val.factorial : ℤ) • (1 : Matrix (Block (K - q.val)) _ ℤ) := by
      ext i j
      simp [transform, diag, Matrix.one_apply, Prod.ext_iff, Fin.ext_iff, eq_comm]
    rw [he, det_smul, det_one, mul_one, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  · intro i j h
    simp [transform, high (show j.1.val < i.1.val from h)]

variable (g U : ℤ) (x y z : Row K 3 → ℕ)

private def coeff (i j : Row K 3) : ℤ :=
  (x j : ℤ) ^ i.2.1.val * (g ^ x j * U ^ z j) ^ i.2.2.val

private def newton : Matrix (Row K 3) (Row K 3) ℤ :=
  Matrix.of fun i j => (y j).choose i.1.val * coeff g U x z i j

private lemma factor : full g U x y z = transform K * newton g U x y z := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  have hx (q : Fin K) :
      (∑ r : Block (K - q.val),
        transform K i ⟨q, r⟩ * newton g U x y z ⟨q, r⟩ j) =
      (diff i.1 q * (y j).choose q) * coeff g U x z i j := by
    by_cases hq : i.1 < q
    · simp [transform, high (show i.1.val < q.val from hq)]
    let r : Block (K - q.val) := (⟨i.2.1.val, by omega⟩, i.2.2)
    rw [sum_eq_single r]
    · simp [transform, newton, coeff, r, mul_assoc]
    · intro b _ hb
      have hn : ¬ (i.2.1.val = b.1.val ∧ i.2.2 = b.2) :=
        fun h => hb (Prod.ext (Fin.ext h.1.symm) h.2.symm)
      simp [transform, hn]
    · simp
  simp_rw [hx]
  rw [← Finset.sum_mul, expansion]
  simp only [full, of_apply, entry, coeff]
  ring

private lemma det_full :
    (full g U x y z).det = factors K * (newton g U x y z).det := by
  rw [factor, det_mul, det_transform]

/-- The raw lift chooses y equal to the column's block index.
The binomial matrix is then upper block triangular with the prescribed blocks. -/
theorem lift :
    (full g U x (fun j => j.1.val) z).det = factors K * blocks g U x z := by
  rw [det_full, triangular]
  · congr 1
    apply prod_congr rfl
    intro q _
    congr 1
    ext i j
    simp [newton, coeff, block]
  · intro i j hij
    simp [newton, Nat.choose_eq_zero_of_lt (show j.1.val < i.1.val from hij)]

private def pureBlock (f : Row K 3 → Fin K) : Matrix (Row K 3) (Row K 3) ℤ :=
  Matrix.of fun i j => if i.1 = f j then coeff g U x z i j else 0

private lemma pure_diag :
    (pureBlock g U x z Sigma.fst).det = blocks g U x z := by
  rw [triangular]
  · apply prod_congr rfl
    intro q _
    congr 1
    ext i j
    simp [pureBlock, coeff, block]
  · intro i j hij
    simp [pureBlock, hij.ne']

private lemma pure_dvd (d : ℤ) (f : Row K 3 → Fin K)
    (h : ∀ x z : Row K 3 → ℕ, d ∣ factors K * blocks g U x z) :
    d ∣ factors K * (pureBlock g U x z f).det := by
  let M := pureBlock g U x z f
  by_cases hz : M.det = 0
  · change d ∣ factors K * M.det
    rw [hz, mul_zero]
    exact dvd_zero _
  rw [det_apply'] at hz
  obtain ⟨σ, _, hs⟩ := exists_ne_zero_of_sum_ne_zero hz
  have he (j : Row K 3) : (σ j).1 = f j := by
    by_contra hne
    have hj : M (σ j) j = 0 := by simp [M, pureBlock, hne]
    exact hs (by rw [prod_eq_zero (f := fun i => M (σ i) i) (mem_univ j) hj, mul_zero])
  have hm : pureBlock g U x z f =
      (pureBlock g U (x ∘ σ.symm) (z ∘ σ.symm) Sigma.fst).submatrix id σ := by
    ext i j
    simp [pureBlock, coeff, he]
  rw [hm, det_permute', pure_diag, mul_left_comm]
  exact dvd_mul_of_dvd_right (h _ _) _

private lemma det_sum {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (w : I → I → J → ℤ) :
    (Matrix.of fun i j => ∑ q, w i j q).det =
      ∑ f : I → J, (Matrix.of fun i j => w i j (f j)).det := by
  simp only [det_apply', of_apply, Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma newton_det :
    (newton g U x y z).det =
      ∑ f : Row K 3 → Fin K,
        (∏ j, ((y j).choose (f j).val : ℤ)) * (pureBlock g U x z f).det := by
  let w := fun (i j : Row K 3) (q : Fin K) =>
    ((y j).choose q : ℤ) * (if i.1 = q then coeff g U x z i j else 0)
  have he : newton g U x y z = Matrix.of fun i j => ∑ q, w i j q := by
    ext i j
    simp [newton, w, mul_ite]
  rw [he, det_sum]
  apply sum_congr rfl
  intro f _
  exact det_mul_row (fun j => ((y j).choose (f j).val : ℤ)) (pureBlock g U x z f)

/-- Exact equality of the determinantal ideals over the integers.
Neither the bases nor the tuples require a nondegeneracy hypothesis. -/
theorem split_iff (K : ℕ) (d : ℤ) :
    (∀ x y z : Row K 3 → ℕ, d ∣ (full g U x y z).det) ↔
      (∀ x z : Row K 3 → ℕ, d ∣ factors K * blocks g U x z) := by
  constructor
  · intro h x z
    rw [← lift]
    exact h _ _ _
  · intro h x y z
    rw [det_full, newton_det, Finset.mul_sum]
    apply Finset.dvd_sum
    intro f _
    rw [mul_left_comm]
    exact dvd_mul_of_dvd_right (pure_dvd g U x z d f h) _

/-- Compose arbitrary integer divisors of the blocks, including every
factorial from the y direction. -/
theorem compose (K : ℕ) (d : ℕ → ℤ)
    (hd : ∀ n, 0 < n → n ≤ K → ∀ x z : Block n → ℕ, d n ∣ (block g U x z).det)
    (x y z : Row K 3 → ℕ) :
    factors K * (∏ j : Fin K, d (K - j.val)) ∣ (full g U x y z).det := by
  suffices ∀ X Z : Row K 3 → ℕ,
      factors K * (∏ j : Fin K, d (K - j.val)) ∣ factors K * blocks g U X Z from
    (split_iff g U K _).mpr this x y z
  intro X Z
  apply mul_dvd_mul dvd_rfl
  apply Finset.prod_dvd_prod_of_dvd
  intro j _
  exact hd _ (by omega) (by omega) _ _

def factorialDepth (K : ℕ) : ℕ :=
  ∑ j : Fin K, (K - j.val) * 3 * padicValNat 2 j.val.factorial

def depth (K : ℕ) (δ : ℕ → ℕ) : ℕ :=
  ∑ j : Fin K, (δ (K - j.val) + (K - j.val) * 3 * padicValNat 2 j.val.factorial)

theorem factors_depth (K : ℕ) :
    emultiplicity (2 : ℤ) (factors K) = (factorialDepth K : ℕ∞) := by
  have hf (j : ℕ) : emultiplicity (2 : ℤ) (j.factorial : ℤ) =
      (padicValNat 2 j.factorial : ℕ∞) := by
    rw [← Nat.cast_ofNat (R := ℤ) (n := 2), Int.natCast_emultiplicity,
      padicValNat_eq_emultiplicity (Nat.factorial_ne_zero _)]
  rw [factors, Finset.emultiplicity_prod Int.prime_two, factorialDepth, Nat.cast_sum]
  simp only [emultiplicity_pow Int.prime_two, hf, ENat.coe_mul]

theorem compose_pow (K : ℕ) (δ : ℕ → ℕ)
    (hd : ∀ n, 0 < n → n ≤ K → ∀ x z : Block n → ℕ, (2 : ℤ) ^ δ n ∣ (block g U x z).det)
    (x y z : Row K 3 → ℕ) :
    (2 : ℤ) ^ depth K δ ∣ (full g U x y z).det := by
  have hf : (2 : ℤ) ^ factorialDepth K ∣ factors K :=
    pow_dvd_iff_le_emultiplicity.mpr (factors_depth K).ge
  apply dvd_trans _ (compose g U K (fun n => (2 : ℤ) ^ δ n) hd x y z)
  rw [depth, Finset.sum_add_distrib, pow_add, mul_comm, Finset.prod_pow_eq_pow_sum]
  exact mul_dvd_mul hf dvd_rfl

private lemma lift_depth :
    emultiplicity (2 : ℤ) (full g U x (fun j => j.1.val) z).det =
      (factorialDepth K : ℕ∞) + ∑ j : Fin K,
        emultiplicity (2 : ℤ) (block (n := K - j.val) g U (fun i => x ⟨j, i⟩) (fun i => z ⟨j, i⟩)).det := by
  rw [lift, emultiplicity_mul Int.prime_two, factors_depth, blocks,
    Finset.emultiplicity_prod Int.prime_two]

private lemma depth_sum (K : ℕ) (δ : ℕ → ℕ) :
    (depth K δ : ℕ∞) = (factorialDepth K : ℕ∞) + ∑ j : Fin K, (δ (K - j.val) : ℕ∞) := by
  rw [depth, Finset.sum_add_distrib, ENat.coe_add, add_comm, ← Nat.cast_sum]
  rfl

/-- Combine independently attained block depths in a single raw tuple. -/
theorem attain (K : ℕ) (δ : ℕ → ℕ)
    (hd : ∀ n, 0 < n → n ≤ K → ∃ x z : Block n → ℕ,
      emultiplicity (2 : ℤ) (block g U x z).det = (δ n : ℕ∞)) :
    ∃ x z : Row K 3 → ℕ,
      emultiplicity (2 : ℤ) (full g U x (fun j => j.1.val) z).det = (depth K δ : ℕ∞) := by
  choose X Z hv using fun j : Fin K => hd (K - j.val) (by omega) (by omega)
  refine ⟨fun j => X j.1 j.2, fun j => Z j.1 j.2, ?_⟩
  rw [lift_depth, depth_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun j _ => hv j)

/-- Upper bounds on common divisors compose even when the block
minima are unknown. The minimizing tuples need not be computed. -/
theorem upper (K : ℕ) (δ : ℕ → ℕ)
    (hd : ∀ n, 0 < n → n ≤ K → ∀ k : ℕ,
      (∀ x z : Block n → ℕ, (2 : ℤ) ^ k ∣ (block g U x z).det) → k ≤ δ n) (k : ℕ)
    (h : ∀ x y z : Row K 3 → ℕ, (2 : ℤ) ^ k ∣ (full g U x y z).det) : k ≤ depth K δ := by
  have hit (n) (hn : 0 < n) (hk : n ≤ K) :
      ∃ x z : Block n → ℕ, emultiplicity (2 : ℤ) (block g U x z).det ≤ (δ n : ℕ∞) := by
    have ht := mt (hd n hn hk (δ n + 1)) (Nat.not_succ_le_self _)
    simpa only [not_forall, pow_dvd_iff_le_emultiplicity, not_le, ENat.coe_add,
      ENat.coe_one, ENat.lt_coe_add_one_iff] using ht
  choose X Z hv using fun j : Fin K => hit (K - j.val) (by omega) (by omega)
  have le := pow_dvd_iff_le_emultiplicity.mp
    (h (fun j => X j.1 j.2) (fun j => j.1.val) (fun j => Z j.1 j.2))
  rw [lift_depth] at le
  rw [← ENat.coe_le_coe, depth_sum]
  exact le.trans (add_le_add_right (sum_le_sum fun j _ => hv j) _)

/-- Exact three-ordinate threshold, provided each smaller block has a finite
threshold. Natural coordinates may repeat and no height cutoff is needed. -/
theorem threshold (K : ℕ) (δ : ℕ → ℕ)
    (hd : ∀ n, 0 < n → n ≤ K → ∀ k : ℕ,
      (∀ x z : Block n → ℕ, (2 : ℤ) ^ k ∣ (block g U x z).det) ↔ k ≤ δ n) (k : ℕ) :
    (∀ x y z : Row K 3 → ℕ, (2 : ℤ) ^ k ∣ (full g U x y z).det) ↔ k ≤ depth K δ := by
  constructor
  · exact upper g U K δ (fun n hn hk t => (hd n hn hk t).mp) k
  · intro hk x y z
    exact dvd_trans (pow_dvd_pow _ hk) (compose_pow g U K δ
      (fun n hn he => (hd n hn he _).mpr le_rfl) x y z)

end Max.Arithmetic.DyadicBlockSplit
