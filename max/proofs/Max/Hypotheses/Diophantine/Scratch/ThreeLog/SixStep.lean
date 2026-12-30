import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixFour
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixThree
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixTwo
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixPeel

/-! # Every primitive branch of the four-base argument

The first base of the four- and three-term forms and the second base of
the two-term form determine the multiplicative interpolation line. If
this base is one, drop it directly. The small exponent alternative and
the determinant alternative both give the same strict valuation bound.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixStep

open Max.Arithmetic.CubeProjectionAndThreeLogSchedule
open SixSchedule SixMatrix SixPrimitive SixPeel

set_option autoImplicit false
noncomputable section

variable {p s n H B d : ℕ} [Fact p.Prime]

def Low (p : ℕ) (s n H : ℕ) (γ : Roots d) (c : Keys d) : Prop :=
  padicValRat p (form γ c - 1) < ((s * V n H : ℕ) : ℤ)

def Step (d p : ℕ) [Fact p.Prime] (s n H B : ℕ) : Prop :=
  ∀ (γ : Roots (d + 1)) (c : Keys (d + 1)), Data p s n H γ c → Primitive c →
    ¬(p : ℤ) ∣ c (Fin.last (d + 1)) → Low p s n H γ c ∨ Lower p s n B γ c

theorem selected {γ : Roots d} {c : Keys d} (hs : 0 < s) (dim : d ≤ 3)
    (hn : 16 ≤ n) (hh : 0 < H) (size : H ≤ 2 ^ n) (h : Data p s n H γ c)
    (pivot : ¬(p : ℤ) ∣ c (Fin.last d)) (m : Selected (K n H) (L n) (R n H) γ c) :
    Low p s n H γ c :=
  valuation hs dim hn hh size h.key h.height h.units h.nontrivial pivot m

theorem four (hs : 0 < s) (hn : 16 ≤ n) (hh : 0 < H) (size : H ≤ 2 ^ n)
    (inc : H ≤ B) (le : 2 * H * q n H ^ 3 ≤ B) : Step 2 p s n H B := by
  intro γ c h _ pivot
  by_cases eq : γ 0 = 1
  · exact Or.inr (drop h inc eq)
  have nz : c (Fin.last 3) ≠ 0 := fun bad => pivot (bad.symm ▸ dvd_zero _)
  rcases SixFour.alternative hn hh nz h.pos eq with m | r
  · exact Or.inl (selected hs le_rfl hn hh size h pivot m)
  exact Or.inr (lower hs h le r)

theorem three (hs : 0 < s) (hn : 16 ≤ n) (hh : 0 < H) (size : H ≤ 2 ^ n)
    (inc : H ≤ B) (le : 2 * H * (H * L n ^ 2) ≤ B) : Step 1 p s n H B := by
  intro γ c h prim pivot
  by_cases eq : γ 0 = 1
  · exact Or.inr (drop h inc eq)
  by_cases large : q n H ≤ vecInfNorm c
  · have nz : c 2 ≠ 0 := fun bad => pivot (bad.symm ▸ dvd_zero _)
    have h₀ := (Relabel.primitive_iff c).mpr prim
    rcases SixThree.alternative hn hh h₀ nz large h.pos eq with m | r
    · exact Or.inl (selected hs (by decide) hn hh size h pivot m)
    exact Or.inr (lower hs h le r)
  exact Or.inl (SixRational.small hs (by decide) hn hh h.pos h.nontrivial h.height
    (Schedule.size (le_of_not_ge large)))

theorem two (hs : 0 < s) (hn : 16 ≤ n) (hh : 0 < H) (size : H ≤ 2 ^ n) :
    Step 0 p s n H H := by
  intro γ c h prim pivot
  by_cases eq : γ 1 = 1
  · exact Or.inr (drop h le_rfl eq)
  by_cases large : q n H ≤ OneGrid.norm (c 0, c 1)
  · have m := SixTwo.pair hn hh h.pos eq (SixPrimitive.pair prim) large
    exact Or.inl (selected hs (by decide) hn hh size h pivot m)
  have key (i) : (c i).natAbs ≤ q n H := by
    have b := le_of_not_ge large
    fin_cases i
    · exact (le_max_left _ _).trans b
    exact (le_max_right _ _).trans b
  exact Or.inl (SixRational.small hs (by decide) hn hh h.pos h.nontrivial h.height key)

theorem one (hs : 0 < s) (hn : 16 ≤ n) (hh : 0 < H) (size : H ≤ 2 ^ n)
    {γ : Roots 0} {c : Keys 0} (h : Data p s n H γ c) (pivot : ¬(p : ℤ) ∣ c (Fin.last 0)) :
    Low p s n H γ c := by
  have ne : γ 0 ≠ 1 := by
    intro bad
    exact h.nontrivial (by rw [form, Fin.prod_univ_one, bad, one_zpow])
  exact selected hs (by decide) hn hh size h pivot (SixTwo.scalar c hn hh (h.pos 0) ne)

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixStep
