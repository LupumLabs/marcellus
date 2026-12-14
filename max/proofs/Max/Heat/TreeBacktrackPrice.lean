import Max.Heat.TreeBacktrackBudget
import Max.Heat.TreeLieOverhead

/-! # Balancing extension and retreat under a changing lie allowance

Shift the square root so a retreat near the end costs a bounded amount.
An older block was chosen with at least as much credit. Its width is
therefore no larger than the current rule permits. -/

namespace Max.TreeLies.Backtrack

set_option autoImplicit false

noncomputable section

variable {a A h d : ℕ}

private theorem nonneg (a : ℕ) : 0 ≤ coefficient a := by
  cases a with
  | zero => exact le_rfl
  | succ a => exact (coefficient_pos a).le

private theorem positive (ha : 0 < a) : 0 < coefficient a := by
  cases a with
  | zero => omega
  | succ a => exact coefficient_pos a

private theorem increasing : Monotone coefficient := by
  apply monotone_nat_of_le_succ
  intro a
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by rw [balance]; norm_num) (coefficient_pos a))

def span (h a : ℕ) : ℝ := Real.sqrt (4*h + coefficient a ^ 2)

def width (h a : ℕ) : ℕ := min h ⌈span h a / coefficient a⌉₊

private def potential (h a : ℕ) : ℝ := coefficient a * span h a / 2

def price (h a : ℕ) : ℕ := h + ⌈potential h a⌉₊ + 5*a + if h = 0 then 0 else 1

private theorem span_sq (h a : ℕ) : span h a ^ 2 = 4*h + coefficient a ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem span_le (h : ℕ) (le : a ≤ A) : span h a ≤ span h A :=
  Real.sqrt_le_sqrt (by nlinarith [increasing le, nonneg a])

private theorem base (h a : ℕ) : coefficient a ≤ span h a := by
  have hx : 0 ≤ span h a := Real.sqrt_nonneg _
  nlinarith [span_sq h a]

private theorem span_pos (h : ℕ) (ap : 0 < a) : 0 < span h a :=
  (positive ap).trans_le (base h a)

theorem size (hp : 0 < h) (ap : 0 < a) : 1 ≤ width h a ∧ width h a ≤ h := by
  have pos : 0 < ⌈span h a / coefficient a⌉₊ :=
    Nat.ceil_pos.mpr (div_pos (span_pos h ap) (positive ap))
  unfold width
  omega

private theorem delta (le : d ≤ h) (a : ℕ) :
    span h a ^ 2 - span (h-d) a ^ 2 = 4*d := by
  rw [span_sq, span_sq, Nat.cast_sub le]
  ring

/-- On acceptance a full block releases the cost of one more check. -/
private theorem release (lt : width h a < h) (ap : 0 < a) :
    potential (h-width h a) a + 1 ≤ potential h a := by
  let d := width h a
  have dle : d ≤ h := lt.le
  have lo : span h a ≤ (d : ℝ) * coefficient a := by
    apply (div_le_iff₀ (positive ap)).mp
    have eq : d = ⌈span h a / coefficient a⌉₊ := by unfold d width at *; omega
    rw [eq]
    exact Nat.le_ceil _
  have mono : span (h-d) a ≤ span h a :=
    Real.sqrt_le_sqrt (by gcongr; omega)
  have sum : 0 < span h a + span (h-d) a :=
    add_pos (span_pos h ap) (span_pos _ ap)
  apply le_of_mul_le_mul_right _ sum
  change (coefficient a * span (h-d) a / 2 + 1) * _ ≤ coefficient a * span h a / 2 * _
  linarith [congrArg (fun x => coefficient a * x) (delta dle a)]

private theorem push (hp : 0 < h) (ap : 0 < a) :
    1 + width h a + price (h-width h a) a ≤ price h a := by
  obtain ⟨_, le⟩ := size hp ap
  unfold price
  by_cases lt : width h a < h
  · have enough := (release lt ap).trans (Nat.le_ceil _)
    have room : 1 ≤ ⌈potential h a⌉₊ := by
      have pos : 0 < potential h a := div_pos (mul_pos (positive ap) (span_pos _ ap)) (by norm_num)
      exact Nat.ceil_pos.mpr pos
    have small : ⌈potential (h-width h a) a⌉₊ ≤ ⌈potential h a⌉₊ - 1 := by
      apply Nat.ceil_le.mpr
      rw [Nat.cast_sub room, Nat.cast_one]
      linarith
    split_ifs <;> omega
  have mono : span (h-width h a) a ≤ span h a :=
    Real.sqrt_le_sqrt (by gcongr; omega)
  have bound : potential (h-width h a) a ≤ potential h a :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left mono (nonneg a)) (by norm_num)
  have := Nat.ceil_mono bound
  split_ifs <;> omega

/-- Earlier widths obey the same upper bound, including rounding. -/
private theorem historical (ap : 0 < a) (le : a ≤ A) (h : ℕ) :
    coefficient a * width h A ≤ span h a + coefficient a := by
  have g := positive ap
  have G := positive (ap.trans_le le)
  have ratio : span h A / coefficient A ≤ span h a / coefficient a := by
    rw [div_le_div_iff₀ G g]
    have sq : (span h A * coefficient a)^2 ≤ (span h a * coefficient A)^2 := by
      rw [mul_pow, mul_pow, span_sq, span_sq]
      have x := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ g.le (increasing le) 2) (Nat.cast_nonneg (α := ℝ) h)
      nlinarith
    nlinarith [mul_pos (span_pos h ap) G]
  have bound : (width h A : ℝ) ≤ span h a / coefficient a + 1 := by
    have sm : width h A ≤ ⌈span h a / coefficient a⌉₊ :=
      le_trans (min_le_right _ _) (Nat.ceil_mono ratio)
    exact (Nat.cast_le.mpr sm).trans
      (Nat.ceil_lt_add_one (div_pos (span_pos h ap) g).le).le
  rw [show span h a + coefficient a = coefficient a * (span h a / coefficient a + 1) by
    rw [mul_add, mul_div_cancel₀ _ g.ne', mul_one]]
  exact mul_le_mul_of_nonneg_left bound g.le

/-- At the current coefficient the potential changes by at most two
across a block, even if it is a short final block. -/
private theorem restore (hp : 0 < h) (ap : 0 < a) (le : a ≤ A) :
    potential h a ≤ potential (h-width h A) a + 2 := by
  have cost := historical ap le h
  have large := base (h-width h A) a
  have sum := add_pos (span_pos h ap) (span_pos (h-width h A) ap)
  have diff := delta (size hp (ap.trans_le le)).2 a
  apply le_of_mul_le_mul_right _ sum
  unfold potential
  linarith [congrArg (fun x => coefficient a * x) diff]

/-- Losing one unit of credit pays for the restored digits, up to
one question for rounding the original width. -/
private theorem refund (h : ℕ) (ap : 0 < a) (le : a ≤ A) :
    potential h (a-1) + width h A ≤ potential h a + 1 := by
  have mono := mul_le_mul_of_nonneg_left (span_le h (Nat.sub_le a 1)) (nonneg (a-1))
  have eq := balance (a-1)
  rw [Nat.sub_add_cancel ap] at eq
  apply le_of_mul_le_mul_left _ (positive ap)
  unfold potential
  linarith [congrArg (fun x => x * span h a) eq, historical ap le h,
    mul_le_mul_of_nonneg_left mono (nonneg a)]

private theorem pop (hp : 0 < h) (ap : 0 < a) (le : a ≤ A) :
    1 + price h (a-1) ≤ price (h-width h A) a := by
  have cost : ⌈potential h (a-1)⌉₊ + width h A ≤ ⌈potential (h-width h A) a⌉₊ + 3 := by
    have bound : potential h (a-1) + width h A ≤ (⌈potential (h-width h A) a⌉₊ : ℝ) + 3 := by
      linarith [refund h ap le, restore hp ap le, Nat.le_ceil (potential (h-width h A) a)]
    have pos : 0 ≤ potential h (a-1) :=
      div_nonneg (mul_nonneg (nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
    have room : width h A ≤ ⌈potential (h-width h A) a⌉₊ + 3 := by
      apply Nat.cast_le (α := ℝ) |>.mp
      push_cast
      linarith
    apply Nat.le_sub_iff_add_le room |>.mp
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub room, Nat.cast_add, Nat.cast_ofNat]
    linarith
  unfold price
  split_ifs <;> omega

private theorem dummy (ap : 0 < a) : 2 + price 0 (a-1) ≤ price 0 a := by
  have mono : potential 0 (a-1) ≤ potential 0 a := by
    have le := Nat.sub_le a 1
    exact div_le_div_of_nonneg_right
      (mul_le_mul (increasing le) (span_le _ le) (Real.sqrt_nonneg _) (nonneg _)) (by norm_num)
  have := Nat.ceil_mono mono
  simp only [price, ↓reduceIte]
  omega

def budget : BacktrackBudget where
  price := price
  width := width
  size := fun _ _ => size
  push := fun _ _ => push
  pop := fun _ _ _ => pop
  dummy := fun _ => dummy
  clean := by intro h; unfold price; omega

/-- The entire shift under the radical costs at most two probes per lie. -/
theorem price_bound (n t : ℕ) :
    budget.price n t + t ≤ n + ⌈coefficient t * Real.sqrt n⌉₊ + 8*t + 1 := by
  have pos := nonneg t
  have sq := (coefficient_sq t).2
  have bound : span n t ≤ 2*Real.sqrt n + coefficient t := by
    have r := Real.sqrt_nonneg (n : ℝ)
    nlinarith [span_sq n t, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n), mul_nonneg r pos]
  have extra : ⌈potential n t⌉₊ ≤ ⌈coefficient t * Real.sqrt n⌉₊ + 2*t := by
    apply Nat.ceil_le.mpr
    push_cast
    unfold potential
    linarith [mul_le_mul_of_nonneg_left bound pos, Nat.le_ceil (coefficient t * Real.sqrt n)]
  simp only [budget, price]
  split_ifs <;> omega

end
end Max.TreeLies.Backtrack
