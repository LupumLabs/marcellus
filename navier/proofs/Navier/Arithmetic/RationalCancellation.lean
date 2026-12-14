import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Deterministic equality certificates for one ordered list of rational occurrences. -/

namespace Navier.Arithmetic.RationalCancellation

/-- One signed rational value. The value contract also admits unreduced presentations. -/
structure Term where
  num : ℤ
  den : ℕ
  positive : 0 < den
  deriving DecidableEq

def Term.value (a : Term) : ℚ := a.num / (a.den : ℚ)

def total (xs : List Term) : ℚ := (xs.map Term.value).sum

def denominator (xs : List Term) : ℕ := (xs.map Term.den).prod

theorem denominator_pos (xs : List Term) : 0 < denominator xs := by
  induction xs with
  | nil => decide
  | cons a xs ih => exact Nat.mul_pos a.positive ih

/-- Coordinates are (denominator product, numerator over that product).
Both updates use the old denominator product. -/
def step {R : Type*} [Ring R] (s : R × R) (a : Term) : R × R :=
  (s.1 * a.den, s.2 * a.den + a.num * s.1)

def fold (R : Type*) [Ring R] (xs : List Term) : R × R :=
  xs.foldl step (1, 0)

/-- Final cross multiplication uses the same candidate in every residue ring. -/
def discrepancy (R : Type*) [Ring R] (xs : List Term) (c : Term) : R :=
  c.den * (fold R xs).2 - c.num * (fold R xs).1

private theorem fold_spec (xs : List Term) (s : ℤ × ℤ) :
    (xs.foldl step s).1 = s.1 * (denominator xs : ℤ) ∧
      ((xs.foldl step s).2 : ℚ) =
        (denominator xs : ℚ) * ((s.2 : ℚ) + (s.1 : ℚ) * total xs) := by
  induction xs generalizing s with
  | nil => simp [denominator, total]
  | cons a xs ih =>
    obtain ⟨hq, hn⟩ := ih (step s a)
    simp only [List.foldl_cons]
    constructor
    · rw [hq]
      simp [step, denominator, mul_assoc]
    · rw [hn]
      simp only [step, denominator, total, List.map_cons, List.prod_cons, List.sum_cons,
        Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_id, Nat.cast_mul, Term.value]
      have hq' : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.positive.ne'
      field_simp
      ring

theorem discrepancy_spec (xs : List Term) (c : Term) :
    ((discrepancy ℤ xs c : ℤ) : ℚ) =
      ((c.den * denominator xs : ℕ) : ℚ) * (total xs - c.value) := by
  obtain ⟨hq, hn⟩ := fold_spec xs (1, 0)
  simp only [one_mul, Int.cast_one, Int.cast_zero, zero_add] at hq hn
  simp only [discrepancy, fold, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_id, hq, hn,
    Nat.cast_mul, Term.value]
  have hc : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.positive.ne'
  field_simp

/-- The scale and integer are tied to the same source, candidate and rational identity.
A separately checked common multiple can supply another instance. -/
structure ScaledDiscrepancy (xs : List Term) (c : Term) where
  scale : ℕ
  positive : 0 < scale
  integer : ℤ
  meaning : (integer : ℚ) = (scale : ℚ) * (total xs - c.value)

def productScale (xs : List Term) (c : Term) : ScaledDiscrepancy xs c where
  scale := c.den * denominator xs
  positive := Nat.mul_pos c.positive (denominator_pos xs)
  integer := discrepancy ℤ xs c
  meaning := discrepancy_spec xs c

theorem ScaledDiscrepancy.zero_iff {xs : List Term} {c : Term}
    (d : ScaledDiscrepancy xs c) : d.integer = 0 ↔ total xs = c.value := by
  have hp : (d.scale : ℚ) ≠ 0 := by exact_mod_cast d.positive.ne'
  have hcast : d.integer = 0 ↔ (d.integer : ℚ) = 0 := by norm_cast
  rw [hcast, d.meaning, mul_eq_zero, or_iff_right hp, sub_eq_zero]

private def reduce (m : ℕ) (s : ℤ × ℤ) : ZMod m × ZMod m := (s.1, s.2)

private theorem fold_reduce (m : ℕ) (xs : List Term) (s : ℤ × ℤ) :
    xs.foldl step (reduce m s) = reduce m (xs.foldl step s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldl_cons]
    have h : step (reduce m s) a = reduce m (step s a) := by simp [step, reduce]
    rw [h, ih]

theorem discrepancy_mod (m : ℕ) (xs : List Term) (c : Term) :
    discrepancy (ZMod m) xs c = (discrepancy ℤ xs c : ZMod m) := by
  have hf := fold_reduce m xs (1, 0)
  simp only [reduce, Int.cast_one, Int.cast_zero] at hf
  simp [discrepancy, fold, hf]

theorem residue_zero_iff (m : ℕ) (xs : List Term) (c : Term) :
    discrepancy (ZMod m) xs c = 0 ↔ (m : ℤ) ∣ discrepancy ℤ xs c := by
  rw [discrepancy_mod, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem residue_refutes (m : ℕ) (xs : List Term) (c : Term)
    (hne : discrepancy (ZMod m) xs c ≠ 0) : total xs ≠ c.value := by
  intro heq
  have hz := ((productScale xs c).zero_iff).2 heq
  change discrepancy ℤ xs c = 0 at hz
  simp [discrepancy_mod, hz] at hne

/-- Each replay must encounter the entire source. A permutation retains multiplicity. -/
theorem total_of_perm {xs ys : List Term} (covered : xs.Perm ys) : total xs = total ys :=
  (covered.map Term.value).sum_eq

/-- Divisibility is combined only across a pairwise coprime schedule. -/
theorem product_dvd {mods : List ℕ} {t : ℤ} (pairwise : mods.Pairwise Nat.Coprime)
    (passed : ∀ m ∈ mods, (m : ℤ) ∣ t) : mods.prod ∣ t.natAbs := by
  induction mods with
  | nil => simp
  | cons m ms ih =>
    obtain ⟨hm, hms⟩ := List.pairwise_cons.mp pairwise
    exact (Nat.coprime_list_prod_right_iff.mpr hm).mul_dvd_of_dvd_of_dvd
      (Int.natCast_dvd.mp (passed m List.mem_cons_self))
      (ih hms fun j hj => passed j (List.mem_cons_of_mem _ hj))

theorem zero_of_product {mods : List ℕ} {t : ℤ}
    (pairwise : mods.Pairwise Nat.Coprime) (passed : ∀ m ∈ mods, (m : ℤ) ∣ t)
    (covered : t.natAbs < mods.prod) : t = 0 := by
  by_contra hn
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (product_dvd pairwise passed)
  omega

theorem ScaledDiscrepancy.accept {xs : List Term} {c : Term} (d : ScaledDiscrepancy xs c)
    (mods : List ℕ) (U : ℕ) (pairwise : mods.Pairwise Nat.Coprime)
    (passed : ∀ m ∈ mods, (m : ℤ) ∣ d.integer) (bound : d.integer.natAbs ≤ U)
    (covered : U < mods.prod) : total xs = c.value :=
  d.zero_iff.mp (zero_of_product pairwise passed (bound.trans_lt covered))

/-- A down-rounded exponent can certify coverage without materializing the product. -/
def lowerBits (mods : List ℕ) : ℕ := (mods.map (Nat.log 2)).sum

theorem pow_lowerBits_le (mods : List ℕ) (positive : ∀ m ∈ mods, 0 < m) :
    2 ^ lowerBits mods ≤ mods.prod := by
  induction mods with
  | nil => simp [lowerBits]
  | cons m ms ih =>
    simp only [lowerBits, List.map_cons, List.sum_cons, List.prod_cons, pow_add]
    exact Nat.mul_le_mul (Nat.pow_log_le_self 2 (positive m List.mem_cons_self).ne')
      (ih fun j hj => positive j (List.mem_cons_of_mem _ hj))

theorem accept_bits (xs : List Term) (c : Term) (mods : List ℕ) (L : ℕ)
    (admitted : ∀ m ∈ mods, 2 ≤ m) (pairwise : mods.Pairwise Nat.Coprime)
    (passed : ∀ m ∈ mods, discrepancy (ZMod m) xs c = 0)
    (bound : (discrepancy ℤ xs c).natAbs < 2 ^ L) (covered : L ≤ lowerBits mods) :
    total xs = c.value := by
  apply (productScale xs c).zero_iff.mp
  apply zero_of_product pairwise (fun m hm => (residue_zero_iff m xs c).mp (passed m hm))
  exact bound.trans_le ((Nat.pow_le_pow_right (by decide : 0 < 2) covered).trans
    (pow_lowerBits_le mods fun m hm => by have := admitted m hm; omega))

/-- Transferring a signed comparison requires a representative in the same bounded range. -/
theorem signed_recovery {mods : List ℕ} {t s : ℤ} {U : ℕ}
    (pairwise : mods.Pairwise Nat.Coprime) (agree : ∀ m ∈ mods, (m : ℤ) ∣ t - s)
    (ht : t.natAbs ≤ U) (hs : s.natAbs ≤ U) (covered : 2 * U < mods.prod) : t = s := by
  apply sub_eq_zero.mp (zero_of_product pairwise agree _)
  have hab : (t - s).natAbs ≤ t.natAbs + s.natAbs := by
    simpa [sub_eq_add_neg] using Int.natAbs_add_le t (-s)
  omega


/-- Appending the negated candidate puts all contributions to the discrepancy in one list. -/
def signedTerms (xs : List Term) (c : Term) : List Term :=
  xs ++ [⟨-c.num, c.den, c.positive⟩]

theorem total_signedTerms (xs : List Term) (c : Term) :
    total (signedTerms xs c) = total xs - c.value := by
  simp [signedTerms, total, Term.value, sub_eq_add_neg, neg_div]

theorem denominator_signedTerms (xs : List Term) (c : Term) :
    denominator (signedTerms xs c) = c.den * denominator xs := by
  simp [signedTerms, denominator, mul_comm]

/-- Integer numerator of one occurrence at a supplied common scale. Its quotient must be exact. -/
def cleared (D : ℕ) (a : Term) : ℤ := a.num * (D / a.den : ℕ)

theorem cleared_cast (D : ℕ) (a : Term) (divides : a.den ∣ D) :
    ((cleared D a : ℤ) : ℚ) = (D : ℚ) * a.value := by
  have hq : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.positive.ne'
  have hd : ((D / a.den : ℕ) : ℚ) * a.den = (D : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel divides
  simp only [cleared, Term.value, Int.cast_mul, Int.cast_natCast]
  field_simp
  linear_combination (a.num : ℚ) * hd

private theorem cleared_sum_cast (D : ℕ) (xs : List Term)
    (common : ∀ a ∈ xs, a.den ∣ D) :
    (((xs.map (cleared D)).sum : ℤ) : ℚ) = (D : ℚ) * total xs := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, cleared_cast D a
      (common a List.mem_cons_self), ih (fun x hx => common x (List.mem_cons_of_mem _ hx))]
    simp [total, mul_add]

/-- A common-scale verifier supplies exact division for each source denominator and the candidate. -/
def commonScale (xs : List Term) (c : Term) (D : ℕ) (positive : 0 < D)
    (common : ∀ a ∈ signedTerms xs c, a.den ∣ D) : ScaledDiscrepancy xs c where
  scale := D
  positive := positive
  integer := ((signedTerms xs c).map (cleared D)).sum
  meaning := (cleared_sum_cast D _ common).trans (by rw [total_signedTerms])

theorem ScaledDiscrepancy.nonpositive_iff {xs : List Term} {c : Term}
    (d : ScaledDiscrepancy xs c) : d.integer ≤ 0 ↔ total xs ≤ c.value := by
  have hp : (0 : ℚ) < d.scale := by exact_mod_cast d.positive
  have hi : d.integer ≤ 0 ↔ (d.integer : ℚ) ≤ 0 := by norm_cast
  rw [hi, d.meaning]
  constructor
  · intro h
    by_contra! hpos
    exact (not_lt_of_ge h) (mul_pos hp (sub_pos.mpr hpos))
  · exact fun h => mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr h)

theorem signed_comparison (xs : List Term) (c : Term) (mods : List ℕ) (s : ℤ) (U : ℕ)
    (pairwise : mods.Pairwise Nat.Coprime)
    (passed : ∀ m ∈ mods, discrepancy (ZMod m) xs c = (s : ZMod m))
    (ht : (discrepancy ℤ xs c).natAbs ≤ U) (hs : s.natAbs ≤ U)
    (covered : 2 * U < mods.prod) : total xs ≤ c.value ↔ s ≤ 0 := by
  have agree (m : ℕ) (hm : m ∈ mods) : (m : ℤ) ∣ discrepancy ℤ xs c - s := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub, ← discrepancy_mod, passed m hm, sub_self]
  have heq := signed_recovery pairwise agree ht hs covered
  have h := (productScale xs c).nonpositive_iff.symm
  change total xs ≤ c.value ↔ discrepancy ℤ xs c ≤ 0 at h
  rwa [heq] at h

/-- Ceiling denominator log. Powers of two use their exact exponent and one costs zero. -/
def denBits (a : Term) : ℕ := Nat.clog 2 a.den

/-- The first pass sums denominator exponents without constructing a list of exponents. -/
def sumDenBits (xs : List Term) : ℕ := xs.foldl (fun s a => s + denBits a) 0

private theorem sumDenBits_eq (xs : List Term) : sumDenBits xs = (xs.map denBits).sum := by
  have go (s : ℕ) : xs.foldl (fun t a => t + denBits a) s = s + (xs.map denBits).sum := by
    induction xs generalizing s with
    | nil => simp
    | cons a xs ih => simp [ih, Nat.add_assoc]
  simpa [sumDenBits] using go 0

def nonzeroTerms (xs : List Term) : List Term := xs.filter (fun a => a.num ≠ 0)

private def exponentAt (denominatorBits : ℕ) (a : Term) : ℕ :=
  (Nat.log 2 a.num.natAbs + 1) + (denominatorBits - denBits a)

/-- Each nonzero summand has this many input-derived bits at the product scale. -/
def exponent (xs : List Term) (a : Term) : ℕ := exponentAt (sumDenBits xs) a

private structure HeightStats where
  peak : ℕ
  count : ℕ

private def record (denominatorBits : ℕ) (s : HeightStats) (a : Term) : HeightStats :=
  if a.num = 0 then s else ⟨max s.peak (exponentAt denominatorBits a), s.count + 1⟩

/-- The second pass computes the maximum and counts every nonzero occurrence. -/
private def heightStats (xs : List Term) : HeightStats :=
  let denominatorBits := sumDenBits xs
  xs.foldl (record denominatorBits) ⟨0, 0⟩

def maxExponent (xs : List Term) : ℕ := (heightStats xs).peak

def height (xs : List Term) (c : Term) : ℕ :=
  let stats := heightStats (signedTerms xs c)
  stats.peak + Nat.clog 2 stats.count

private theorem record_fold (xs : List Term) (bits : ℕ) (s : HeightStats) :
    xs.foldl (record bits) s =
      ⟨max s.peak ((nonzeroTerms xs).toFinset.sup (exponentAt bits)),
        s.count + (nonzeroTerms xs).length⟩ := by
  induction xs generalizing s with
  | nil => simp [nonzeroTerms]
  | cons a xs ih =>
    rw [List.foldl_cons, ih]
    by_cases zero : a.num = 0
    · simp [record, nonzeroTerms, zero]
    · simp [record, nonzeroTerms, zero, Nat.max_assoc, Nat.add_assoc, Nat.add_comm]

/-- A supremum characterizes the computed maximum. The checker executes the occurrence fold. -/
theorem maxExponent_spec (xs : List Term) :
    maxExponent xs = (nonzeroTerms xs).toFinset.sup (exponent xs) := by
  change (heightStats xs).peak = (nonzeroTerms xs).toFinset.sup (exponentAt (sumDenBits xs))
  simp [heightStats, record_fold]

theorem height_spec (xs : List Term) (c : Term) :
    height xs c = maxExponent (signedTerms xs c) +
      Nat.clog 2 (nonzeroTerms (signedTerms xs c)).length := by
  simp [height, maxExponent, heightStats, record_fold]

private theorem denominator_le (xs : List Term) : denominator xs ≤ 2 ^ sumDenBits xs := by
  induction xs with
  | nil => simp [denominator, sumDenBits_eq]
  | cons a xs ih =>
    have h : sumDenBits (a :: xs) = denBits a + sumDenBits xs := by simp [sumDenBits_eq]
    rw [h, pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) a.den) ih

private theorem cofactor (xs : List Term) (a : Term) (occurs : a ∈ xs) :
    ∃ k b : ℕ, denominator xs = a.den * k ∧ sumDenBits xs = denBits a + b ∧ k ≤ 2 ^ b := by
  obtain ⟨left, right, rfl⟩ := List.append_of_mem occurs
  refine ⟨denominator left * denominator right, sumDenBits left + sumDenBits right, ?_, ?_, ?_⟩
  · simp [denominator, mul_left_comm]
  · simp [sumDenBits_eq, add_left_comm]
  · rw [pow_add]
    exact Nat.mul_le_mul (denominator_le _) (denominator_le _)

private theorem cleared_lt (xs : List Term) (a : Term) (occurs : a ∈ nonzeroTerms xs) :
    (cleared (denominator xs) a).natAbs < 2 ^ maxExponent xs := by
  obtain ⟨k, b, hd, hb, hk⟩ := cofactor xs a (List.mem_filter.mp occurs).1
  have hkpos : 0 < k := by
    have hp := denominator_pos xs
    rw [hd] at hp
    exact (mul_pos_iff_of_pos_left a.positive).mp hp
  have he : exponent xs a ≤ maxExponent xs := by
    rw [maxExponent_spec]
    exact Finset.le_sup (List.mem_toFinset.mpr occurs)
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) he)
  simp only [cleared, hd, Nat.mul_div_cancel_left k a.positive, Int.natAbs_mul,
    Int.natAbs_natCast, exponent, exponentAt, hb, Nat.add_sub_cancel_left, pow_add]
  have hn := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a.num.natAbs
  exact (Nat.mul_lt_mul_of_pos_right hn hkpos).trans_le
    (Nat.mul_le_mul_left _ hk)

private theorem total_nonzeroTerms (xs : List Term) : total (nonzeroTerms xs) = total xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a.num = 0
    · simpa [nonzeroTerms, total, Term.value, h] using ih
    · simpa [nonzeroTerms, total, h] using congrArg (a.value + ·) ih

private theorem discrepancy_expansion (xs : List Term) (c : Term) :
    discrepancy ℤ xs c =
      ((nonzeroTerms (signedTerms xs c)).map (cleared (denominator (signedTerms xs c)))).sum := by
  let ys := signedTerms xs c
  have common (a : Term) (ha : a ∈ nonzeroTerms ys) : a.den ∣ denominator ys := by
    obtain ⟨k, _, hd, _, _⟩ := cofactor ys a (List.mem_filter.mp ha).1
    exact ⟨k, hd⟩
  apply (Int.cast_injective (α := ℚ))
  rw [discrepancy_spec, cleared_sum_cast _ _ common, total_nonzeroTerms, total_signedTerms,
    denominator_signedTerms]

private theorem abs_sum_le (xs : List ℤ) (B : ℕ) (bounded : ∀ x ∈ xs, x.natAbs ≤ B) :
    xs.sum.natAbs ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    calc
      (x :: xs).sum.natAbs ≤ x.natAbs + xs.sum.natAbs := Int.natAbs_add_le _ _
      _ ≤ B + xs.length * B := Nat.add_le_add (bounded x List.mem_cons_self)
        (ih fun y hy => bounded y (List.mem_cons_of_mem _ hy))
      _ = (x :: xs).length * B := by simp [Nat.succ_mul, Nat.add_comm]

/-- The strict height in the packet, computed from part sizes and the nonzero occurrence count.
The candidate is a signed final occurrence, so its term has the same proof. -/
theorem discrepancy_height (xs : List Term) (c : Term) :
    (discrepancy ℤ xs c).natAbs < 2 ^ height xs c := by
  let ys := signedTerms xs c
  let zs := (nonzeroTerms ys).map (cleared (denominator ys))
  let E := maxExponent ys
  have bounded (z : ℤ) (hz : z ∈ zs) : z.natAbs ≤ 2 ^ E - 1 := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    have h : (cleared (denominator ys) a).natAbs < 2 ^ E := cleared_lt ys a ha
    omega
  have hsum := abs_sum_le zs (2 ^ E - 1) bounded
  have hlen : zs.length = (nonzeroTerms ys).length := List.length_map _
  have heq : discrepancy ℤ xs c = zs.sum := discrepancy_expansion xs c
  rw [heq, height_spec]
  change zs.sum.natAbs < 2 ^ (E + Nat.clog 2 (nonzeroTerms ys).length)
  rw [pow_add, Nat.mul_comm, ← hlen]
  by_cases hz : zs.length = 0
  · have hempty : zs = [] := List.length_eq_zero_iff.mp hz
    simp [hempty]
  · have hpow : 0 < 2 ^ E := Nat.two_pow_pos _
    calc
      zs.sum.natAbs ≤ zs.length * (2 ^ E - 1) := hsum
      _ < zs.length * 2 ^ E := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ ≤ 2 ^ Nat.clog 2 zs.length * 2 ^ E := Nat.mul_le_mul_right _
        (Nat.le_pow_clog (by decide : 1 < 2) _)

/-- Arithmetic acceptance with the source-derived strict height and downward-rounded modulus coverage. -/
theorem accept_fold (xs : List Term) (c : Term) (mods : List ℕ)
    (admitted : ∀ m ∈ mods, 2 ≤ m) (pairwise : mods.Pairwise Nat.Coprime)
    (passed : ∀ m ∈ mods, discrepancy (ZMod m) xs c = 0)
    (covered : height xs c ≤ lowerBits mods) : total xs = c.value :=
  accept_bits xs c mods _ admitted pairwise passed (discrepancy_height xs c) covered


/-- A finite arithmetic decision for already-admitted positive-denominator values.
Parsing, input normalization, machine capacity and scheduling belong to the calling checker. -/
inductive Outcome where
  | equal
  | disproven (modulus : ℕ)
  | insufficient
  | invalidSchedule
  deriving DecidableEq

def validSchedule (mods : List ℕ) : Prop :=
  (∀ m ∈ mods, 2 ≤ m) ∧ mods.Pairwise Nat.Coprime

instance (mods : List ℕ) : Decidable (validSchedule mods) :=
  inferInstanceAs (Decidable ((∀ m ∈ mods, 2 ≤ m) ∧ mods.Pairwise Nat.Coprime))

private def disagrees (xs : List Term) (c : Term) (m : ℕ) : Bool :=
  decide (discrepancy (ZMod m) xs c ≠ 0)

def check (xs : List Term) (c : Term) (mods : List ℕ) : Outcome :=
  if validSchedule mods then
    match mods.find? (disagrees xs c) with
    | some m => .disproven m
    | none => if height xs c ≤ lowerBits mods then .equal else .insufficient
  else .invalidSchedule

/-- A short transcript carries every checked congruence and precisely the missing coverage.
A negative receipt identifies the actual failing modulus. -/
def Outcome.meaning (xs : List Term) (c : Term) (mods : List ℕ) : Outcome → Prop
  | .equal => total xs = c.value
  | .disproven m => m ∈ mods ∧ discrepancy (ZMod m) xs c ≠ 0 ∧ total xs ≠ c.value
  | .insufficient => (∀ m ∈ mods, discrepancy (ZMod m) xs c = 0) ∧ lowerBits mods < height xs c
  | .invalidSchedule => ¬validSchedule mods

theorem check_sound (xs : List Term) (c : Term) (mods : List ℕ) :
    (check xs c mods).meaning xs c mods := by
  unfold check
  split
  next admitted =>
    cases hf : mods.find? (disagrees xs c) with
    | none =>
      have passed (m : ℕ) (hm : m ∈ mods) : discrepancy (ZMod m) xs c = 0 := by
        simpa [disagrees] using List.find?_eq_none.mp hf m hm
      change (if height xs c ≤ lowerBits mods then Outcome.equal else Outcome.insufficient).meaning
        xs c mods
      by_cases covered : height xs c ≤ lowerBits mods
      · rw [if_pos covered]
        exact accept_fold xs c mods admitted.1 admitted.2 passed covered
      · rw [if_neg covered]
        exact ⟨passed, Nat.lt_of_not_ge covered⟩
    | some m =>
      have bad : disagrees xs c m = true := List.find?_some hf
      have hn : discrepancy (ZMod m) xs c ≠ 0 := of_decide_eq_true bad
      exact ⟨List.mem_of_find?_eq_some hf, hn, residue_refutes m xs c hn⟩
  next invalid => exact invalid

/-- A valid schedule covering the input-derived height accepts exactly the correct candidate. -/
theorem check_equal_iff (xs : List Term) (c : Term) (mods : List ℕ)
    (valid : validSchedule mods) (covered : height xs c ≤ lowerBits mods) :
    check xs c mods = .equal ↔ total xs = c.value := by
  constructor
  · intro accepted
    have h := check_sound xs c mods
    rwa [accepted] at h
  · intro exactValue
    have zero := (productScale xs c).zero_iff.mpr exactValue
    change discrepancy ℤ xs c = 0 at zero
    have none : mods.find? (disagrees xs c) = Option.none := by
      apply List.find?_eq_none.mpr
      intro m _
      simp [disagrees, discrepancy_mod, zero]
    simp [check, valid, none, covered]

/-- The successful replay covers the whole fiber of the exact key. Permutation is checked on
source occurrence identities before evaluating their coefficients. -/
theorem checked_group {Occurrence Key : Type*} [DecidableEq Key]
    (source replay : List Occurrence) (keyOf : Occurrence → Key) (key : Key)
    (coefficient : Occurrence → Term) (c : Term) (mods : List ℕ)
    (covered : replay.Perm (source.filter fun o => keyOf o = key))
    (accepted : check (replay.map coefficient) c mods = .equal) :
    total ((source.filter fun o => keyOf o = key).map coefficient) = c.value := by
  have meaning := check_sound (replay.map coefficient) c mods
  rw [accepted] at meaning
  exact (total_of_perm (covered.map coefficient)).symm.trans meaning

end Navier.Arithmetic.RationalCancellation

/-- info: 'Navier.Arithmetic.RationalCancellation.discrepancy_mod'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Arithmetic.RationalCancellation.discrepancy_mod

/-- info: 'Navier.Arithmetic.RationalCancellation.commonScale'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Arithmetic.RationalCancellation.commonScale

/-- info: 'Navier.Arithmetic.RationalCancellation.ScaledDiscrepancy.accept'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Arithmetic.RationalCancellation.ScaledDiscrepancy.accept

/-- info: 'Navier.Arithmetic.RationalCancellation.discrepancy_height'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Arithmetic.RationalCancellation.discrepancy_height

/-- info: 'Navier.Arithmetic.RationalCancellation.signed_comparison'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Arithmetic.RationalCancellation.signed_comparison

/-- info: 'Navier.Arithmetic.RationalCancellation.check_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Arithmetic.RationalCancellation.check_sound

/-- info: 'Navier.Arithmetic.RationalCancellation.check_equal_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Arithmetic.RationalCancellation.check_equal_iff

/-- info: 'Navier.Arithmetic.RationalCancellation.checked_group'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Arithmetic.RationalCancellation.checked_group
