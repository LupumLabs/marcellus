import Max.Heat.PrefixDesignOptima

/-!
# All optimal designs at distance d+2k

Adding k tests of every singleton preserves optimality. For unrestricted
pools add k tests of the empty prefix as well. The counts prove that the
construction is exhaustive, and injectivity gives unique recovery.
-/

namespace Max.PrefixDesign

open Design

set_option autoImplicit false

variable {n d k : ℕ}

namespace Design

/-- Add k occurrences to every leaf and an extra weight at the root only. -/
def pad (k : ℕ) : ℕ → {n : ℕ} → Design n → Design n
  | extra, _, leaf w => leaf (w + k + extra)
  | extra, _, fork w l r => fork (w + extra) (l.pad k 0) (r.pad k 0)

theorem pad_injective (k extra : ℕ) : Function.Injective (pad k extra (n := n)) := by
  intro a b
  induction a generalizing extra with
  | leaf w => cases b; simp [pad]
  | fork w l r hl hr =>
    cases b
    simp only [pad, fork.injEq, Nat.add_right_cancel_iff]
    exact fun h => ⟨h.1, hl _ h.2.1, hr _ h.2.2⟩

theorem cost_pad (t : Design n) (k extra : ℕ) :
    (t.pad k extra).cost = t.cost + 2^n * k + extra := by
  induction t generalizing extra with
  | leaf => simp [pad, cost]
  | @fork n w l r hl hr =>
    rw [pad, cost, cost, hl, hr, pow_succ', Nat.mul_assoc]
    omega

theorem near_pad (t : Design n) (k extra : ℕ) :
    (t.pad k extra).near = t.near + k + extra := by
  induction t generalizing extra with
  | leaf => rfl
  | fork w l r hl hr =>
    rw [pad, near, near, hl, hr]
    omega

theorem separated_pad (t : Design n) (d k extra : ℕ) :
    (t.pad k extra).Separated (d+2*k) ↔ t.Separated d := by
  induction t generalizing extra with
  | leaf => simp [pad, Separated]
  | fork w l r hl hr =>
    rw [pad, Separated, Separated, hl, hr, near_pad, near_pad]
    exact and_congr_right fun _ => and_congr_right fun _ => by omega

end Design

private theorem base_add (n d k : ℕ) :
    (2^n - 1) * halfUp (d+2*k) + k = (2^n - 1) * halfUp d + 2^n * k := by
  have pos : 0 < 2^n := Nat.pow_pos (by decide)
  rw [show halfUp (d+2*k) = halfUp d + k by unfold halfUp; omega, Nat.mul_add,
    Nat.add_assoc, ← Nat.succ_mul, show Nat.succ (2^n - 1) = 2^n by omega]

/-- The one-digit known-parity case allows arbitrary redistribution
between its two singletons and therefore needs the height restriction. -/
theorem known_padding (hn : 2 ≤ n) (d k : ℕ) :
    optima n (d+2*k) 0 = pad k 0 '' optima n d 0 := by
  symm
  apply (Set.finite_of_encard_eq_coe (optima_count ..)).eq_of_subset_of_encard_le'
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨⟨sep, _⟩, cost⟩ := mem_optima.mp ht
    refine mem_optima.mpr ⟨⟨(t.separated_pad ..).mpr sep, Nat.zero_le _⟩, ?_⟩
    rw [cost_pad, cost, budget, budget, if_neg (by omega), if_neg (by omega)]
    have := base_add n d k
    omega
  rw [(pad_injective ..).encard_image, optima_count, optima_count]
  simp [show n ≠ 1 by omega, show (d+2*k) % 2 = d % 2 by omega]

theorem unrestricted_padding (n d k : ℕ) :
    optima n (d+2*k) (d+2*k) = pad k k '' optima n d d := by
  symm
  apply (Set.finite_of_encard_eq_coe (optima_count ..)).eq_of_subset_of_encard_le'
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨⟨sep, bound⟩, cost⟩ := mem_optima.mp ht
    refine mem_optima.mpr ⟨⟨(t.separated_pad ..).mpr sep, by rw [near_pad]; omega⟩, ?_⟩
    rw [cost_pad, cost, budget, budget]
    have := base_add n d k
    split
    · subst n; simp; omega
    omega
  rw [(pad_injective ..).encard_image, optima_count, optima_count]
  have par : (d+2*k) % 2 = d % 2 := by omega
  rw [par]
  by_cases even : d % 2 = 0
  · rw [if_pos even, if_pos even]
    split_ifs <;> simp [show d - 2*d = 0 by omega, show d+2*k - 2*(d+2*k) = 0 by omega]
  simp [even, show ¬d ≤ d/2 by omega, show ¬d+2*k ≤ (d+2*k)/2 by omega]

end Max.PrefixDesign
