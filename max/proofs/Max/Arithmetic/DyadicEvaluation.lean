import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Max.Arithmetic.InterpolationJetRank

/-!. Finite evaluation boxes, dyadic periods and row certificates. -/

namespace Max.Arithmetic.DyadicEvaluation

open InterpolationJetRank

set_option autoImplicit false

variable {ι : Type*} {K L : ℕ}

/-- Construct a row in the order of the exponents of `x`, `y`, and the common ordinate. -/
def row (i j ℓ : ℕ) (h : i + j < K ∧ ℓ < L := by decide) : Row K L :=
  ⟨⟨j, by omega⟩, ⟨i, Nat.lt_sub_of_add_lt h.1⟩, ⟨ℓ, h.2⟩⟩

/-- The same bases `g` and `U` are used throughout a box and in all target columns. -/
def entry (g U : ℤ) (x y z : ℕ) (r : Row K L) : ℤ :=
  (x : ℤ) ^ r.2.1.val * (y : ℤ) ^ r.1.val * (g ^ x * U ^ z) ^ r.2.2.val

abbrev Point := ℕ × ℕ × ℕ
abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

/-- Evaluate one square minor on a tuple of grid points. -/
def sample {n K L : ℕ} (g U : ℤ) (rows : Fin n → Row K L) (p : Fin n → Point) : Square n :=
  Matrix.of fun i j => entry g U (p j).1 (p j).2.1 (p j).2.2 (rows i)

-- Each list element contributes one monic factor E - a of the translation recurrence.
private def translateSub (a : ℤ) (f : ℕ → ℤ) (n : ℕ) : ℤ := f (n + 1) - a * f n

private def applyFactors : List ℤ → (ℕ → ℤ) → (ℕ → ℤ)
  | [], f => f
  | a :: as, f => applyFactors as (translateSub a f)

private lemma applyFactors_zero (as : List ℤ) : applyFactors as 0 = 0 := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have h : translateSub a 0 = 0 := by funext n; simp [translateSub]
    rw [applyFactors, h, ih]

private lemma applyFactors_append (as bs : List ℤ) (f : ℕ → ℤ) :
    applyFactors (as ++ bs) f = applyFactors bs (applyFactors as f) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih _

private lemma applyFactors_perm {as bs : List ℤ} (h : as.Perm bs) (f : ℕ → ℤ) :
    applyFactors as f = applyFactors bs f := by
  induction h generalizing f with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap a b as =>
    apply congrArg (applyFactors as)
    funext n
    simp only [translateSub]
    ring
  | trans _ _ ih₁ ih₂ => exact (ih₁ f).trans (ih₂ f)

private lemma applyFactors_repeat (a c : ℤ) (p : ℤ → ℤ) (k : ℕ) :
    applyFactors (List.replicate k a) (fun n => c * a ^ n * p n) =
      fun n => c * a ^ (n + k) * ((fwdDiff (1 : ℤ))^[k] p) n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', applyFactors_append, ih]
    funext n
    simp only [applyFactors, translateSub, Function.iterate_succ_apply', fwdDiff, Nat.cast_add,
      Nat.cast_one, pow_add, pow_one]
    ring

private lemma applyFactors_polynomial {as : List ℤ} {a : ℤ} {P : Polynomial ℤ}
    (c : ℤ) (ha : a ∈ as) (hp : P.natDegree < K) :
    applyFactors (as.flatMap (List.replicate K)) (fun n => c * a ^ n * P.eval (n : ℤ)) = 0 := by
  rw [applyFactors_perm ((List.perm_cons_erase ha).flatMap_right (List.replicate K)),
    List.flatMap_cons, applyFactors_append, applyFactors_repeat a c P.eval,
    Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hp]
  simp only [Pi.zero_apply, mul_zero]
  exact applyFactors_zero _

-- Peeling off a monic factor shortens the required prefix by one.
private lemma mem_of_recurrence (S : Submodule ℤ (ι → ℤ)) (as : List ℤ)
    (f : ℕ → ι → ℤ) (h : ∀ i, applyFactors as (fun n => f n i) = 0)
    (hinit : ∀ n < as.length, f n ∈ S) (n : ℕ) : f n ∈ S := by
  induction as generalizing f n with
  | nil =>
    have hz : f n = 0 := funext fun i => congrFun (h i) n
    rw [hz]
    exact S.zero_mem
  | cons a as ih =>
    have hstep (k : ℕ) : f (k + 1) - a • f k ∈ S :=
      ih (fun t => f (t + 1) - a • f t) h
        (fun t ht => S.sub_mem (hinit _ (Nat.succ_lt_succ ht))
          (S.smul_mem _ (hinit t (Nat.lt_succ_of_lt ht)))) k
    induction n with
    | zero => exact hinit 0 (Nat.zero_lt_succ _)
    | succ n hn => simpa only [sub_add_cancel] using S.add_mem (hstep n) (S.smul_mem a hn)

private lemma length_factors (as : List ℤ) (k : ℕ) :
    (as.flatMap (List.replicate k)).length = k * as.length := by
  induction as with
  | nil => simp
  | cons a as ih => simp [ih, Nat.mul_succ, Nat.add_comm]

private def gap (p : ℕ) (f : ℕ → ℤ) (n : ℕ) := f (n + p) - f n

private lemma gap_commute (p : ℕ) (as : List ℤ) (f : ℕ → ℤ) :
    applyFactors as (gap p f) = gap p (applyFactors as f) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih =>
    have h : translateSub a (gap p f) = gap p (translateSub a f) := by
      funext n
      simp only [gap, translateSub, add_right_comm n 1 p]
      ring
    rw [applyFactors, h, ih, applyFactors]

private lemma factors_dvd (as : List ℤ) {m : ℤ} {f : ℕ → ℤ} (h : ∀ n, m ∣ f n) :
    ∀ n, m ∣ applyFactors as f n := by
  induction as generalizing f with
  | nil => exact h
  | cons a as ih =>
    exact ih (f := translateSub a f) fun n => dvd_sub (h _) (dvd_mul_of_dvd_right (h _) a)

private lemma double_gap {m : ℤ} {f : ℕ → ℤ} {p : ℕ} (h : ∀ n, m ∣ gap p f n)
    (h₂ : ∀ n, m * 2 ∣ gap p (gap p f) n) (n : ℕ) : m * 2 ∣ gap (p * 2) f n := by
  have he : gap (p * 2) f n = gap p (gap p f) n + gap p f n * 2 := by
    simp only [gap, mul_two p, add_assoc]
    ring
  rw [he]
  exact dvd_add (h₂ _) (mul_dvd_mul (h n) dvd_rfl)

-- Modulo twice the common divisor, every odd root acts like one.
-- Splitting the factors in half squares the difference operator at each step.
private lemma first_bit {m : ℤ} {as : List ℤ} {f : ℕ → ℤ} {b : ℕ}
    (hlen : as.length ≤ 2 ^ b) (ho : ∀ a ∈ as, Odd a)
    (h : ∀ n, m ∣ f n) (ha : ∀ n, m * 2 ∣ applyFactors as f n) :
    ∀ n, m * 2 ∣ gap (2 ^ b) f n := by
  induction b generalizing as f with
  | zero =>
    cases as with
    | nil => exact fun n => dvd_sub (ha _) (ha _)
    | cons a as =>
      have he : as = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      subst as
      obtain ⟨k, rfl⟩ := ho a (by simp)
      intro n
      have he : gap (2 ^ 0) f n =
          translateSub (2 * k + 1) f n + f n * 2 * k := by
        simp only [gap, translateSub, pow_zero]
        ring
      rw [he]
      exact dvd_add (ha _) (dvd_mul_of_dvd_left (mul_dvd_mul (h _) dvd_rfl) _)
  | succ b ih =>
    rw [pow_succ] at hlen ⊢
    let l := as.take (2 ^ b)
    let r := as.drop (2 ^ b)
    have hl : l.length ≤ 2 ^ b := by simp [l]
    have hr : r.length ≤ 2 ^ b := by rw [List.length_drop]; omega
    have he : applyFactors r (applyFactors l f) = applyFactors as f := by
      rw [← applyFactors_append, List.take_append_drop]
    apply double_gap (fun _ => dvd_sub (h _) (h _))
    apply ih (f := gap (2 ^ b) f) hl (fun _ ha => ho _ (List.mem_of_mem_take ha))
      (fun _ => dvd_sub (h _) (h _))
    rw [gap_commute]
    apply ih hr (fun _ ha => ho _ (List.mem_of_mem_drop ha)) (factors_dvd l h)
    rwa [he]

private lemma higher_bits {T b : ℕ} {as : List ℤ} {f : ℕ → ℤ}
    (hlen : as.length ≤ 2 ^ b) (ho : ∀ a ∈ as, Odd a)
    (h : ∀ n, (2 : ℤ) ^ T ∣ f n) (ha : applyFactors as f = 0) (q : ℕ) :
    ∀ n, (2 : ℤ) ^ (T + q + 1) ∣ gap (2 ^ (b + q)) f n := by
  induction q with
  | zero =>
    simp only [Nat.add_zero, pow_succ]
    exact first_bit hlen ho h (by simp [ha])
  | succ q ih =>
    rw [Nat.add_succ b, pow_succ 2 (b + q), pow_succ (2 : ℤ)]
    apply double_gap ih
    exact first_bit (hlen.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right b q)))
      ho ih (by simp [gap_commute, ha, gap])

private lemma factors_linear (as : List ℤ) (v : ℕ → ι → ℤ) (φ : (ι → ℤ) →ₗ[ℤ] ℤ)
    (h : ∀ i, applyFactors as (fun n => v n i) = 0) :
    applyFactors as (fun n => φ (v n)) = 0 := by
  induction as generalizing v with
  | nil =>
    funext n
    have h₀ : v n = 0 := funext fun i => congrFun (h i) n
    simp [applyFactors, h₀]
  | cons a as ih =>
    change applyFactors as (fun n => φ (v (n + 1)) - a * φ (v n)) = 0
    simpa only [map_sub, map_smul, smul_eq_mul] using
      ih (fun n => v (n + 1) - a • v n) h

/-- Each extra coordinate bit beyond the recurrence length preserves another
bit of any integral linear observation, relative to its common divisor. -/
theorem linear_modEq {g : ℤ} {k l T b q x y : ℕ} (hg : Odd g) (hb : k * l ≤ 2 ^ b)
    (v : ℕ → ι → ℤ) (φ : (ι → ℤ) →ₗ[ℤ] ℤ)
    (hform : ∀ r, ∃ (c : ℤ) (a : ℕ) (P : Polynomial ℤ), a < l ∧ P.natDegree < k ∧
      ∀ n, v n r = c * (g ^ a) ^ n * P.eval (n : ℤ))
    (h : ∀ n, (2 : ℤ) ^ T ∣ φ (v n)) (hxy : x ≡ y [MOD 2 ^ (b + q)]) :
    φ (v x) ≡ φ (v y) [ZMOD 2 ^ (T + q + 1)] := by
  let roots := (List.range l).map fun a => g ^ a
  let as := roots.flatMap (List.replicate k)
  have hlen : as.length ≤ 2 ^ b := by
    simpa only [as, length_factors, roots, List.length_map, List.length_range] using hb
  have ho : ∀ a ∈ as, Odd a := by
    intro a ha
    obtain ⟨u, hu, hmem⟩ := List.mem_flatMap.mp ha
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hmem
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
    exact hg.pow
  have hzero : applyFactors as (fun n => φ (v n)) = 0 := by
    apply factors_linear
    intro r
    obtain ⟨c, a, P, ha, hp, hr⟩ := hform r
    rw [funext hr]
    exact applyFactors_polynomial c (List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩) hp
  let p := 2 ^ (b + q)
  have step (n) : φ (v n) ≡ φ (v (n + p)) [ZMOD 2 ^ (T + q + 1)] :=
    Int.modEq_iff_dvd.mpr (higher_bits hlen ho h hzero q n)
  have many (n t) : φ (v n) ≡ φ (v (n + p * t)) [ZMOD 2 ^ (T + q + 1)] := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ, ← add_assoc]
      exact ih.trans (step _)
  have reduce (n) : φ (v (n % p)) ≡ φ (v n) [ZMOD 2 ^ (T + q + 1)] := by
    simpa only [Nat.mod_add_div] using many (n % p) (n / p)
  exact (reduce x).symm.trans (by rw [show x % p = y % p from hxy]; exact reduce y)

private lemma mem_of_prefix (S : Submodule ℤ (ι → ℤ)) (g : ℤ) (k l : ℕ)
    (f : ℕ → ι → ℤ)
    (hform : ∀ r, ∃ (c : ℤ) (a i : ℕ), a < l ∧ i < k ∧
      ∀ n, f n r = c * (g ^ a) ^ n * (n : ℤ) ^ i)
    (hinit : ∀ n < k * l, f n ∈ S) (n : ℕ) : f n ∈ S := by
  let as := (List.range l).map fun a => g ^ a
  apply mem_of_recurrence S (as.flatMap (List.replicate k)) f _ _ n
  · intro r
    obtain ⟨c, a, i, ha, hi, hr⟩ := hform r
    rw [funext hr]
    simpa using applyFactors_polynomial (K := k) (as := as) (P := Polynomial.X ^ i) c
      (List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩) (by simpa using hi)
  · simpa only [length_factors, as, List.length_map, List.length_range] using hinit

/-- The initial box generates all columns over the integers. The submodule can be
the span of these columns, or any lattice containing them. Roots may coincide. -/
theorem mem_of_box (g U : ℤ) (rows : ι → Row K L) (S : Submodule ℤ (ι → ℤ))
    (hbox : ∀ (x : Fin (K * L)) (y : Fin K) (z : Fin L),
      (fun r => entry g U x y z (rows r)) ∈ S)
    (x y z : ℕ) : (fun r => entry g U x y z (rows r)) ∈ S := by
  apply mem_of_prefix S g K L (fun n r => entry g U n y z (rows r)) _ _ x
  · intro r
    refine ⟨(y : ℤ) ^ (rows r).1.val * (U ^ z) ^ (rows r).2.2.val, (rows r).2.2.val,
      (rows r).2.1.val, (rows r).2.2.isLt,
      lt_of_lt_of_le (rows r).2.1.isLt (Nat.sub_le _ _), ?_⟩
    intro n
    rw [entry, mul_pow, pow_right_comm g]
    ring
  intro a ha
  apply mem_of_prefix S 1 K 1 (fun n r => entry g U a n z (rows r)) _ _ y
  · intro r
    refine ⟨(a : ℤ) ^ (rows r).2.1.val * (g ^ a * U ^ z) ^ (rows r).2.2.val,
      0, (rows r).1.val, Nat.zero_lt_one, (rows r).1.isLt, ?_⟩
    intro n
    rw [entry, one_pow, one_pow]
    ring
  intro b hb
  apply mem_of_prefix S U 1 L (fun n r => entry g U a b n (rows r)) _ _ z
  · intro r
    refine ⟨(a : ℤ) ^ (rows r).2.1.val * (b : ℤ) ^ (rows r).1.val *
      (g ^ a) ^ (rows r).2.2.val, (rows r).2.2.val, 0, (rows r).2.2.isLt,
      Nat.zero_lt_one, ?_⟩
    intro n
    rw [entry, mul_pow, pow_right_comm U, pow_zero, mul_one]
    simp only [mul_assoc]
  intro c hc
  exact hbox ⟨a, ha⟩ ⟨b, by simpa using hb⟩ ⟨c, by simpa using hc⟩

variable [Fintype ι]

/-- A single integral combination of rows need only be tested on the finite box. -/
theorem dvd_of_box (g U : ℤ) (rows : ι → Row K L) (w : ι → ℤ) (d : ℤ)
    (hbox : ∀ (x : Fin (K * L)) (y : Fin K) (z : Fin L),
      d ∣ ∑ r, w r * entry g U x y z (rows r))
    (x y z : ℕ) : d ∣ ∑ r, w r * entry g U x y z (rows r) := by
  let S : Submodule ℤ (ι → ℤ) := {
    carrier := {v | d ∣ ∑ r, w r * v r}
    zero_mem' := by simp
    add_mem' := by
      intro v u hv hu
      simp only [Set.mem_setOf_eq, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      exact dvd_add hv hu
    smul_mem' := by
      intro a v hv
      simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, ← Finset.mul_sum]
      exact dvd_mul_of_dvd_right hv a }
  exact mem_of_box g U rows S hbox x y z

variable [DecidableEq ι]

/-- An odd row determinant can be cancelled after extracting all dyadic row factors. -/
theorem pow_dvd_det_of_rows (A H : Matrix ι ι ℤ) (e : ι → ℕ) (hodd : Odd H.det)
    (hrows : ∀ i j, (2 : ℤ) ^ e i ∣ (H * A) i j) :
    (2 : ℤ) ^ (∑ i, e i) ∣ A.det := by
  have hcop : IsCoprime (2 : ℤ) H.det := by
    obtain ⟨k, hk⟩ := hodd
    refine ⟨-k, 1, ?_⟩
    rw [hk]
    ring
  choose B hB using hrows
  have hprod : H * A = Matrix.of (fun i j => (2 : ℤ) ^ e i * Matrix.of B i j) :=
    Matrix.ext hB
  apply hcop.pow_left.dvd_of_dvd_mul_left
  rw [← Matrix.det_mul, hprod, Matrix.det_mul_column, Finset.prod_pow_eq_pow_sum]
  exact dvd_mul_right _ _

/-- A finite row certificate for one fixed pair of bases bounds the determinant for
every choice of natural points, including repetitions. -/
theorem pow_dvd_det_of_box (g U : ℤ) (rows : ι → Row K L) (H : Matrix ι ι ℤ)
    (e : ι → ℕ) (hodd : Odd H.det)
    (hbox : ∀ (i : ι) (x : Fin (K * L)) (y : Fin K) (z : Fin L),
      (2 : ℤ) ^ e i ∣ ∑ r, H i r * entry g U x y z (rows r))
    (x y z : ι → ℕ) :
    (2 : ℤ) ^ (∑ i, e i) ∣ (Matrix.of fun i j => entry g U (x j) (y j) (z j) (rows i)).det := by
  apply pow_dvd_det_of_rows _ H e hodd
  intro i j
  exact dvd_of_box g U rows (H i) _ (hbox i) (x j) (y j) (z j)

end Max.Arithmetic.DyadicEvaluation
