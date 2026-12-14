import Navier.CyclicTail.FiveCheck000
import Navier.CyclicTail.FiveCheck001
import Navier.CyclicTail.FiveCheck011
import Navier.CyclicTail.FiveCheck111
import Navier.CyclicTail.FiveSector

/-! Labels and exact rational enclosures shared by the cube-five Gram tests. -/

namespace Navier.CyclicTail.Lattice.Five

set_option autoImplicit false

/-- Only the four cyclic representatives have a stored layout. -/
structure Layout (σ : Sector) where
  size : ℕ
  codes : ℕ
  checked : indexing σ codes size = true

def layout (σ : Sector) (h : representative σ) : Layout σ where
  size := if σ 0 then 459 else if σ 1 then 454 else if σ 2 then 450 else 447
  codes := if σ 0 then S111.codes else if σ 1 then S011.codes else
    if σ 2 then S001.codes else S000.codes
  checked := by
    rcases h with rfl | rfl | rfl | rfl
    · exact S000.index_ok
    · exact S001.index_ok
    · exact S011.index_ok
    · exact S111.index_ok

noncomputable def Layout.order {σ : Sector} (l : Layout σ) : Fin l.size ≃ ↥(keys σ) :=
  (validOrder l.checked).trans (Equiv.subtypeEquivRight fun u => (mem_keys σ u).symm)

theorem Layout.order_key {σ : Sector} (l : Layout σ) (i : Fin l.size) :
    (l.order i).val = keyAt l.codes i.val := rfl

/-- Test a half-unit enclosure by cross multiplication. Both ties fit. -/
def Entry.Fraction.fits (x : Entry.Fraction) (word : ℤ) : Bool :=
  decide (0 < x.den ∧ (2 ^ 49 * x.num - 2 * word * x.den).natAbs ≤ x.den)

theorem Entry.Fraction.enclosure {x : Entry.Fraction} {r : ℝ} {word : ℤ}
    (rep : x.rep r) (fit : x.fits word = true) :
    |2 ^ 80 * r - 2 ^ 32 * (word : ℝ)| ≤ 2 ^ 31 := by
  rw [fits, decide_eq_true_eq] at fit
  have hd : (0 : ℝ) < x.den := by exact_mod_cast rep.1
  have hz : |2 ^ 49 * x.num - 2 * word * x.den| ≤ (x.den : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast fit.2
  have bound : |(2 : ℝ) ^ 49 * x.num - 2 * word * x.den| ≤ (x.den : ℝ) := by
    exact_mod_cast hz
  rw [rep.2, abs_le]
  rcases abs_le.mp bound with ⟨lo, hi⟩
  constructor <;> field_simp <;> linarith only [lo, hi]

example : Entry.Fraction.fits ⟨-1, 2 ^ 49⟩ 0 = true := by decide +kernel
example : Entry.Fraction.fits ⟨-1, 2 ^ 49⟩ (-1) = true := by decide +kernel
example : Entry.Fraction.fits ⟨-1, 2 ^ 49 - 1⟩ 0 = false := by decide +kernel
example : Entry.Fraction.fits ⟨0, 0⟩ 0 = false := by decide +kernel

end Navier.CyclicTail.Lattice.Five

/-- info: 'Navier.CyclicTail.Lattice.Five.Entry.Fraction.enclosure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Five.Entry.Fraction.enclosure
