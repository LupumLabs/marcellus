import Max.Hypotheses.PolyMax.Index
import Max.Hypotheses.PolyMax.Index.Reduction.Counts

/-! # Reducing polynomial Maxwell to one orientation class

Count only the smaller determinant-sign class on globally regular
configurations with nonzero dipole. The original isolated count is
bounded by twice that bound plus the number of sites minus one, even
for configurations with nonisolated zeros or vanishing dipole.
-/

namespace Max.Hypotheses.PolyMax.Index

open Electrostatics OneSite Filter

set_option autoImplicit false
noncomputable section

variable {B : ℕ → ℕ}

/-- It suffices to count complete regular fibers with nonzero dipole.
The site count and the strength vector survive the reduction unchanged. -/
theorem isolated_of_full_dipole (count : ∀ n : ℕ, 0 < n →
    ∀ (p : Fin n → Space) (q : Fin n → ℝ), Function.Injective p → (∀ i, q i ≠ 0) →
      (∑ i, q i • p i) ≠ 0 → ∀ s : Finset Space, (∀ x, x ∈ s ↔ Equilibrium p q x) →
        (∀ x ∈ s, Nondegenerate p q x) → s.card ≤ B n) :
    IsolatedBound B := by
  intro n hn p q hp hq T sub
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨h, _, _, inj, dipole, s, zeros, reg, _, y, yi, roots⟩ :=
    regularize 0 hp hq zero_lt_one (U := Set.univ) (fun _ _ => univ_mem)
  let a : T → isolatedLocus p q := fun x => ⟨x.val, sub x.property⟩
  have ai : Function.Injective a := fun _ _ e =>
    Subtype.ext (congrArg (fun z : isolatedLocus p q => z.val) e)
  let f : T → s := fun x => ⟨y (a x), (roots (a x)).2⟩
  have fi : Function.Injective f := fun _ _ e =>
    ai (yi (congrArg (fun z : s => z.val) e))
  exact (Finset.card_le_card_of_injective fi).trans (count n hn _ q inj hq dipole s zeros reg)

/-- The site correction is independent of the smaller sign class. -/
theorem MinorityBound.isolated (count : MinorityBound B) :
    IsolatedBound (fun n => 2 * B n + (n - 1)) := by
  apply isolated_of_full_dipole
  intro n hn p q hp hq dipole s zeros reg
  have bound := count n hn p q hp hq dipole s zeros reg
  exact (card_le_two_mul_minority hn hp hq (.inr dipole) s zeros reg).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 bound) _)

/-- In the reverse direction each minority root has a matching root of
the opposite sign. -/
theorem minority_of_isolated (count : IsolatedBound B) :
    MinorityBound (fun n => B n / 2) := by
  intro n hn p q hp hq _ s _ reg
  have bound := count n hn p q hp hq s (by
    intro x hx
    exact ⟨(reg x hx).1, (reg x hx).isolated.mono fun _ h e => h e.2⟩)
  have pair : 2 * (minorityCount p q s : ℝ) ≤ s.card := by
    rw [card_eq_minority_add_imbalance s reg]
    exact le_add_of_nonneg_right (abs_nonneg _)
  have le : 2 * minorityCount p q s ≤ s.card := by exact_mod_cast pair
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    (by rw [Nat.mul_comm]; exact le.trans bound)

private theorem to_minority (count : IsolatedBound B) : MinorityBound B :=
  fun n hn p q hp hq far s z r =>
    (minority_of_isolated count n hn p q hp hq far s z r).trans (Nat.div_le_self _ _)

private theorem lift_power {C d e : ℕ} (le : d ≤ e) (pos : 0 < e)
    (count : MinorityBound (fun n => C * n ^ d)) :
    IsolatedBound (fun n => (2 * C + 1) * n ^ e) := by
  intro n hn p q hp hq s sub
  refine (count.isolated n hn p q hp hq s sub).trans ?_
  change 2 * (C * n ^ d) + (n - 1) ≤ (2 * C + 1) * n ^ e
  rw [Nat.add_mul, one_mul, Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn le)))
    ((Nat.sub_le _ _).trans (Nat.le_self_pow pos.ne' _))

/-- Every positive polynomial exponent is preserved. -/
theorem isolated_power_iff_minority {d : ℕ} (hd : 0 < d) :
    (∃ C : ℕ, IsolatedBound (fun n => C * n ^ d)) ↔
      ∃ C : ℕ, MinorityBound (fun n => C * n ^ d) := by
  constructor
  · rintro ⟨C, count⟩
    exact ⟨C, to_minority count⟩
  · rintro ⟨C, count⟩
    exact ⟨_, lift_power le_rfl hd count⟩

theorem polynomial_iff_minority :
    PolynomialMaxwell ↔ ∃ C d : ℕ, MinorityBound (fun n => C * n ^ d) := by
  constructor
  · rintro ⟨C, d, count⟩
    exact ⟨C, d, to_minority count⟩
  · rintro ⟨C, d, count⟩
    exact ⟨2 * C + 1, max d 1, lift_power (le_max_left _ _) (by omega) count⟩

end
end Max.Hypotheses.PolyMax.Index
