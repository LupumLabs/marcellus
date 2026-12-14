import Mathlib.Tactic.Linarith
import Max.Heat.TreeBacktrackBudget

/-! # The rounded envelope for prefix checks

The envelope charges for the blocks left to check and for the digits
that each remaining pop could restore.
Keeping the first minimum makes the envelope drop exactly one unit on
acceptance, even though the optimal width may change at the next check. -/

namespace Max.TreeLies.Rounded

set_option autoImplicit false

variable {h a A d e c : ℕ}

/-- A scan of widths 1 through n+1, replacing only on strict improvement. -/
private def firstMin (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 =>
    let d := firstMin f n
    if f (n+2) < f d then n+2 else d

private theorem firstMin_spec (f : ℕ → ℕ) (n : ℕ) :
    0 < firstMin f n ∧ firstMin f n ≤ n+1 ∧
    ∀ j, 0 < j → j ≤ n+1 →
      f (firstMin f n) ≤ f j ∧ (f j ≤ f (firstMin f n) → firstMin f n ≤ j) := by
  induction n with
  | zero =>
    simp only [firstMin]
    refine ⟨by omega, by omega, fun j jp le => ?_⟩
    rw [show j = 1 by omega]
    simp
  | succ n ih =>
    obtain ⟨pos, le, best⟩ := ih
    simp only [firstMin]
    split
    · refine ⟨by omega, by omega, fun j jp bound => ?_⟩
      by_cases eq : j = n+2
      · subst j; simp
      have := best j jp (by omega)
      omega
    refine ⟨pos, by omega, fun j jp bound => ?_⟩
    by_cases eq : j = n+2
    · subst j; omega
    exact best j jp (by omega)

/-- Ceiling block count plus the width charge for every remaining pop. -/
def cost (h a d : ℕ) : ℕ := (h+d-1)/d + d*a

def width (h a : ℕ) : ℕ := firstMin (cost h a) (h-1)

def envelope (h a : ℕ) : ℕ := cost h a (width h a)

theorem width_pos (h a : ℕ) : 0 < width h a := (firstMin_spec (cost h a) (h-1)).1

theorem width_le (hp : 0 < h) (a : ℕ) : width h a ≤ h := by
  have le : width h a ≤ h-1+1 := (firstMin_spec (cost h a) (h-1)).2.1
  omega

/-- Widths beyond the scan cannot beat width one. -/
theorem minimum (h : ℕ) (ap : 0 < a) (dp : 0 < d) :
    envelope h a ≤ cost h a d ∧ (cost h a d ≤ envelope h a → width h a ≤ d) := by
  obtain ⟨_, le, best⟩ := firstMin_spec (cost h a) (h-1)
  by_cases small : d ≤ h-1+1
  · exact best d dp small
  refine ⟨(best 1 (by omega) (by omega)).1.trans ?_, fun _ => le.trans (by omega)⟩
  have bound := Nat.mul_le_mul_right a (show h+1 ≤ d by omega)
  rw [Nat.succ_mul] at bound
  have lower : h ≤ h*a := by simpa using Nat.mul_le_mul_left h ap
  simp only [cost, Nat.add_sub_cancel, Nat.div_one, Nat.one_mul]
  exact (Nat.add_le_add_right lower a).trans (bound.trans (Nat.le_add_left _ _))

/-- The ceiling comparison expressed without division or truncated differences. -/
private theorem covers (dp : 0 < d) :
    cost h a d ≤ c ↔ h + d*a*d ≤ c*d := by
  unfold cost
  constructor
  · intro bound
    have upper := (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self ((h+d-1)/d))
    rw [Nat.succ_mul] at upper
    have mul := Nat.mul_le_mul_right d bound
    rw [Nat.add_mul] at mul
    omega
  intro bound
  by_contra! lt
  have lower := Nat.div_mul_le_self (h+d-1) d
  have mul := Nat.mul_le_mul_right d (Nat.succ_le_of_lt lt)
  rw [Nat.succ_mul, Nat.add_mul] at mul
  omega

/-- Write the selected width as m+1. At cost c it reaches h, but m
falls short. The resulting slope bound rules out any saving of two
units by using a smaller width e at the child. -/
private theorem no_skip {m : ℕ} (le : m+1 ≤ h)
    (reach : h + (m+1)*a*(m+1) ≤ c*(m+1)) (miss : c*m < h + m*a*m)
    (ep : 0 < e) (small : e ≤ m)
    (skip : h-(m+1) + e*a*e + 2*e ≤ c*e) : False := by
  have slope : (m+e)*a + 1 ≤ c := by
    linarith [Nat.mul_le_mul_right a small]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le small
  linarith [Nat.mul_le_mul_right k slope, Nat.sub_add_cancel le]

/-- At the selected width the child saves exactly one unit of envelope cost. -/
theorem decrement (hp : 0 < h) (ap : 0 < a) :
    envelope (h-width h a) a + 1 = envelope h a := by
  have dp := width_pos h a
  have le := width_le hp a
  have eq : cost h a (width h a) = envelope h a := rfl
  generalize hd : width h a = d at dp le eq ⊢
  apply le_antisymm
  · apply (Nat.add_le_add_right (minimum (h-d) ap dp).1 1).trans
    rw [← eq]
    unfold cost
    rw [show h+d-1 = h-d+d-1+d by omega, Nat.add_div_right _ dp]
    omega
  let e := width (h-d) a
  have ep : 0 < e := width_pos _ _
  have after : h-d + e*a*e ≤ envelope (h-d) a * e := (covers ep).mp le_rfl
  -- A child width at least d can cover the parent with one extra block.
  by_cases wide : d ≤ e
  · apply (minimum h ap ep).1.trans
    rw [covers ep, Nat.succ_mul]
    omega
  by_contra! bad
  obtain _ | m := d
  · omega
  have miss : envelope h a * m < h + m*a*m := by
    by_contra! ok
    have mp : 0 < m := by omega
    have smaller := (minimum h ap mp).2 ((covers mp).mpr ok)
    omega
  exact no_skip le ((covers dp).mp eq.le) miss ep (by omega)
    (by linarith only [after, Nat.mul_le_mul_right e (Nat.succ_le_of_lt bad)])

/-- An older block chosen with more credit cannot be wider. -/
theorem historical (h : ℕ) (ap : 0 < a) (le : a ≤ A) : width h A ≤ width h a := by
  obtain rfl | lt := le.eq_or_lt
  · exact le_rfl
  by_contra! wider
  have now := (minimum h ap (width_pos h A)).1
  have older := (minimum h (ap.trans lt) (width_pos h a)).1
  unfold envelope cost at now older
  obtain ⟨k, eq⟩ := Nat.exists_eq_add_of_le wider.le
  rw [eq] at now older
  linarith [Nat.mul_lt_mul_of_pos_right lt (show 0 < k by omega)]

theorem mono {k : ℕ} (ap : 0 < a) (le : h ≤ k) : envelope h a ≤ envelope k a := by
  apply (minimum h ap (width_pos k a)).1.trans
  exact Nat.add_le_add_right (Nat.div_le_div_right
    (Nat.sub_le_sub_right (Nat.add_le_add_right le _) _)) _

def price (h a : ℕ) : ℕ := if a = 0 then h else h + 2*a + envelope h a - 1

theorem push_eq (hp : 0 < h) (ap : 0 < a) :
    1 + width h a + price (h-width h a) a = price h a := by
  have drop := decrement hp ap
  have le := width_le hp a
  unfold price
  rw [if_neg ap.ne', if_neg ap.ne']
  omega

/-- At the last pop the clean suffix no longer needs block checks. -/
private theorem refund (hp : 0 < h) (ap : 0 < a) :
    price h (a-1) + 2 + width h a ≤ price h a := by
  unfold price
  rw [if_neg ap.ne']
  split
  · have dp := width_pos h a
    have bound : 1 ≤ (h+width h a-1) / width h a := by
      apply (Nat.le_div_iff_mul_le dp).mpr
      rw [Nat.one_mul]
      omega
    have one : a = 1 := by omega
    subst a
    unfold envelope cost
    rw [Nat.mul_one]
    omega
  have bound := (minimum h (show 0 < a-1 by omega) (width_pos h a)).1
  have drop : envelope h (a-1) + width h a ≤ envelope h a := by
    apply (Nat.add_le_add_right bound _).trans
    unfold cost
    rw [Nat.add_assoc, ← Nat.mul_succ, show (a-1).succ = a by omega]
    exact le_rfl
  omega

private theorem pop (hp : 0 < h) (ap : 0 < a) (le : a ≤ A) :
    1 + price h (a-1) ≤ price (h-width h A) a := by
  have narrow := historical h ap le
  have higher := Nat.sub_le_sub_left narrow h
  have cmp : price (h-width h a) a ≤ price (h-width h A) a := by
    have := mono ap higher
    unfold price
    rw [if_neg ap.ne', if_neg ap.ne']
    omega
  have credit := refund hp ap
  have push := push_eq hp ap
  omega

theorem leaf (a : ℕ) : price 0 a = 3*a - 1 := by
  have eq : envelope 0 a = a := by simp [envelope, width, firstMin, cost]
  unfold price
  rw [eq]
  split <;> omega

def budget : BacktrackBudget where
  price := price
  width := width
  size := fun h a hp _ => ⟨width_pos h a, width_le hp a⟩
  push := fun _ _ hp ap => (push_eq hp ap).le
  pop := fun _ _ _ => pop
  dummy := by
    intro a ap
    rw [leaf, leaf]
    omega
  clean := by intro h; simp [price]

/-- The same global policy saves one question against every fixed budget. -/
theorem price_le {h a d : ℕ} (ap : 0 < a) (dp : 0 < d) :
    budget.price h a ≤ h + (h+d-1)/d + (d+2)*a - 1 := by
  have bound := (minimum h ap dp).1
  unfold cost at bound
  simp only [budget, price, if_neg ap.ne', Nat.add_mul]
  omega

/-- Both widths minimize at (4,2), but popping width two would require
ten questions to fit a budget of nine. -/
theorem tie_failure :
    budget.width 4 2 = 1 ∧ cost 4 2 1 = envelope 4 2 ∧ cost 4 2 2 = envelope 4 2 ∧
    1 + budget.price 4 (2-1) = 10 ∧ budget.price (4-2) 2 = 9 ∧
    ¬ (1 + budget.price 4 (2-1) ≤ budget.price (4-2) 2) := by
  decide

end Max.TreeLies.Rounded
