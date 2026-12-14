import Max.Arithmetic.DyadicJetScenarios

/-!
# Short tests for a negative integer column

Start with m consecutive ordinary indices and r consecutive half-integer
indices. The incoming index is -(a+1). We compress the list of valuation
changes given by the scalar Vandermonde calculation. Identifying these
tests with absorption on the three original jets is a separate problem.
-/

namespace Max.Arithmetic.DyadicJetExchange

open DyadicJetEndpoint DyadicJetSpectrum DyadicJetScenarios Finset

set_option autoImplicit false

/-- Valuation of a factorial, computed without forming it. -/
def fact (n : ℕ) : ℤ := (n : ℤ) - bits n

theorem fact_eq (n : ℕ) : fact n = padicValNat 2 n.factorial := by
  unfold fact bits
  have := factorial_bits n
  omega

def carries (n k : ℕ) : ℕ := bits k + bits (n-k) - bits n

theorem carries_eq {k n : ℕ} (le : k ≤ n) :
    carries n k = padicValNat 2 (n.choose k) := by
  simpa [carries, bits] using (sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := 2) le).symm

private theorem split_cost {k n : ℕ} (le : k ≤ n) :
    (carries n k : ℤ) = fact n - fact k - fact (n-k) := by
  rw [carries_eq le, Nat.choose_eq_factorial_div_factorial le,
    padicValNat.div_of_dvd (Nat.factorial_mul_factorial_dvd_factorial le),
    padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
  have h := (padicValNat_dvd_iff_le (p := 2) (Nat.factorial_ne_zero n)).mp
    (dvd_trans pow_padicValNat_dvd (Nat.factorial_mul_factorial_dvd_factorial le))
  rw [padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at h
  simp only [fact_eq]
  omega

/-- i counts back from the largest ordinary index. -/
def ordinary (a m i : ℕ) : ℕ :=
  let x := m-1-i
  6*i + carries (a+x) x + carries (a+m) i

/-- The margin at i = 0 bounds how far a cheaper replacement can lie. -/
def window (a m : ℕ) : ℕ := min m (1 + carries (a+(m-1)) (m-1) / 6)

theorem window_bound (a m : ℕ) : window a m ≤ 1 + Nat.log 2 (a+(m-1)) / 6 := by
  rw [window, carries_eq (Nat.le_add_left ..),
    padicValNat_choose (Nat.le_add_left ..) (Nat.lt_succ_self _)]
  have le := card_filter_le (Ico 1 (Nat.log 2 (a+(m-1))+1))
    (fun i => 2^i ≤ (m-1) % 2^i + (a+(m-1)-(m-1)) % 2^i)
  rw [Nat.card_Ico] at le
  simp only [Nat.succ_eq_add_one]
  omega

private theorem edge (a m : ℕ) : ordinary a m 0 = carries (a+(m-1)) (m-1) := by
  simp [ordinary, carries, bits]

theorem short {a m : ℕ} {base : ℤ} :
    (∀ i < window a m, 0 ≤ base + ordinary a m i) ↔
    ∀ i < m, 0 ≤ base + ordinary a m i := by
  constructor
  · intro h i hi
    by_cases near : i < window a m
    · exact h i near
    have ok := h 0 (by unfold window; omega)
    rw [edge] at ok
    unfold window at near
    unfold ordinary
    dsimp
    omega
  exact fun h i hi => h i (lt_of_lt_of_le hi (min_le_left ..))

/-- Constants include the allowance and all terms independent of the
outgoing index. Only the half-integer column at index zero can be taxed. -/
def shortfall (a m r : ℕ) (B H : ℤ) (tax : Bool) : ℕ :=
  let ord := (range (window a m)).sup fun i => (-B - ordinary a m i).toNat
  let half := if r = 0 then 0 else ((if tax = true ∧ r = 1 then 1 else 0) - H).toNat
  max ord half

/-- All single replacements in the scalar model, indexed from the left. -/
def AllMargins (a m r : ℕ) (B H : ℤ) (tax : Bool) : Prop :=
  (∀ x < m, 0 ≤ B + 6 * (↑(m-1-x) : ℤ) + fact (a+x) - fact a - fact x +
    fact (a+m) - fact (a+1+x) - fact (m-1-x)) ∧
  ∀ j < r, (if tax = true ∧ j = 0 then (1 : ℤ) else 0) ≤
    H + 6 * (↑(r-1-j) : ℤ) + fact (r-1) - fact j - fact (r-1-j)

theorem shortfall_le (a m r : ℕ) (B H : ℤ) (tax : Bool) (s : ℕ) :
    shortfall a m r B H tax ≤ s ↔ AllMargins a m r (B+s) (H+s) tax := by
  have ord (i : ℕ) : -B - ordinary a m i ≤ (s : ℤ) ↔ 0 ≤ B + s + ordinary a m i := by omega
  have half : (if r = 0 then 0 else ((if tax = true ∧ r = 1 then 1 else 0) - H).toNat) ≤ s ↔
      r = 0 ∨ (if tax = true ∧ r = 1 then (1 : ℤ) else 0) ≤ H + s := by
    split_ifs <;> omega
  simp only [shortfall, Nat.max_le, Finset.sup_le_iff, mem_range, Int.toNat_le, ord, half, short, AllMargins]
  constructor
  · rintro ⟨ho, hh⟩
    constructor
    · intro x hx
      have h := ho (m-1-x) (by omega)
      simp only [ordinary, show m-1-(m-1-x) = x by omega, Nat.cast_add] at h
      rw [split_cost (Nat.le_add_left ..), split_cost (by omega),
        show a+x-x = a by omega, show a+m-(m-1-x) = a+1+x by omega] at h
      omega
    intro j hj
    have saving := split_cost (show j ≤ r-1 by omega)
    cases tax <;> simp at hh ⊢ <;> (try split_ifs at *) <;> omega
  rintro ⟨ho, hh⟩
  constructor
  · intro i hi
    have h := ho (m-1-i) (by omega)
    simp only [ordinary, Nat.cast_add]
    rw [split_cost (Nat.le_add_left ..), split_cost (by omega),
      show a+(m-1-i)-(m-1-i) = a by omega]
    rw [show m-1-(m-1-i) = i by omega, show a+1+(m-1-i) = a+m-i by omega] at h
    omega
  by_cases z : r = 0
  · exact Or.inl z
  right
  have h := hh (r-1) (by omega)
  have zero : fact 0 = 0 := by simp [fact, bits]
  rw [show r-1-(r-1) = 0 by omega, zero] at h
  cases tax <;> simp at h ⊢ <;> (try split_ifs at *) <;> omega

-- The last ordinary index alone can miss a cheaper exchange.
#guard (ordinary 127 2 0, ordinary 127 2 1) == (7, 6)

/-- Insert the column at -(a+1) with weight 2V+fee. The margins include
the deficit of the containing assignment. -/
def insertion (n : ℕ) (V shift : ℤ) (a : ℕ) (fee slack : ℤ) (tax : Bool) : ℕ :=
  let r := active n V shift
  let m := n-r
  let B := 2*V + fee + slack - 6 * (↑a + 1 + (↑(m-1) : ℤ))
  let H := V + fee + slack - 6 * (↑a + 1 + (↑(r-1) : ℤ)) + 6 * (↑(n/2) : ℤ) + 4 - shift +
    fact (a+m) - fact a - fact (r-1) + m - (↑(r-1) : ℤ)
  shortfall a m r B H tax

/-- Direct factorial changes for each outgoing ordinary or half-integer
column. The latter removes one mixed pair per old integer column. -/
def Permitted (n : ℕ) (V shift : ℤ) (a : ℕ) (fee slack : ℤ) (tax : Bool) : Prop :=
  let r := active n V shift
  let m := n-r
  (∀ x < m, -slack ≤ 2*V + fee - 6 * (↑a + 1 + (↑x : ℤ)) +
    fact (a+x) - fact a - fact x + fact (a+m) - fact (a+1+x) - fact (m-1-x)) ∧
  ∀ j < r, -slack ≤ V + fee - 6 * (↑a + 1 + (↑j : ℤ)) + 6 * (↑(n/2) : ℤ) + 4 - shift +
    fact (a+m) - fact a - fact j - fact (r-1-j) + m - (↑(r-1) : ℤ) -
      (if tax = true ∧ j = 0 then 1 else 0)

theorem insertion_le (n : ℕ) (V shift : ℤ) (a : ℕ) (fee slack : ℤ) (tax : Bool) (s : ℕ) :
    insertion n V shift a fee slack tax ≤ s ↔ Permitted n V shift a fee (slack+s) tax := by
  unfold insertion Permitted
  simp only [shortfall_le, AllMargins]
  refine and_congr (forall_congr' fun x => forall_congr' fun hx => ?_)
    (forall_congr' fun j => forall_congr' fun hj => ?_) <;> omega

/-- Scalar exchange criterion. Both assignments must stay within the
larger marked total. At odd order the extra column has two projections. -/
def required (n : ℕ) (V : ℤ) : ℕ :=
  let k := n/2
  if n % 2 = 0 then
    let u := surplus n V
    let l := if 2 ≤ u ∧ u ≤ 6 then 1 else 0
    let r := if 8 ≤ u then 1 else 0
    max (max (insertion n V 6 (k-1) 0 l false) (insertion n V 2 (k-1) 0 l false))
      (max (insertion n V 8 (k-1) 0 r false) (insertion n V 0 (k-1) 0 r true))
  else
    max (insertion n V 0 k 0 0 false)
      (max (insertion n V 2 (k-1) 0 0 false) (insertion n V 2 k 1 0 false))

theorem required_le (n : ℕ) (V : ℤ) (s : ℕ) :
    required n V ≤ s ↔
    let k := n/2
    if n % 2 = 0 then
      let l := loss n V - left n V + s
      let r := loss n V - right n V + s
      Permitted n V 6 (k-1) 0 l false ∧ Permitted n V 2 (k-1) 0 l false ∧
        Permitted n V 8 (k-1) 0 r false ∧ Permitted n V 0 (k-1) 0 r true
    else
      Permitted n V 0 k 0 s false ∧ Permitted n V 2 (k-1) 0 s false ∧
        Permitted n V 2 k 1 s false := by
  by_cases even : n % 2 = 0
  · obtain ⟨hl,hr⟩ := deficits even V
    simp only [required, if_pos even, hl, hr, Nat.max_le, insertion_le, and_assoc]
  simp only [required, if_neg even, Nat.max_le, insertion_le, zero_add]

#guard (required 3 7, required 3 8) == (1, 0)
#guard (required 4 8, required 8 19, required 16 4) == (1, 2, 66)
-- Same parity and same digit sum of n-1, different offsets from 3n.
#guard required 65536 196597 > 0 && required 65536 196598 == 0
#guard required 131070 393198 > 0 && required 131070 393199 == 0

end Max.Arithmetic.DyadicJetExchange
