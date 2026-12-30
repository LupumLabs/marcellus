import Max.Hypotheses.PolyMax.Sheet.Mean
import Max.Hypotheses.PolyMax.Sheet.Parity.Class

/-! # A shared bound for a whole parity class of signings -/

namespace Max.Hypotheses.PolyMax.Sheet.Parity

open Electrostatics

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

/-- Every sheet of the selected parity pays for a pole at every site
and a root at infinity. The physical counts include all isolated roots. -/
theorem class_bound (j : Fin n) (c : ℝ) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    (∑ s : Class j c, (isolatedLocus p (charges q s.val)).ncard) +
      Fintype.card (Class j c) * (n+1) ≤ budget n :=
  lifted_slots (mask := fun s : Class j c => s.val) Subtype.val_injective
    (lifted (c := c) fun i => i.property) hp hq

/-- The all-positive mask keeps the original charges, which may have either sign. -/
theorem single (hn : 0 < n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    (isolatedLocus p q).ncard + 2^(n-2) * (n+1) ≤ budget n := by
  let j : Fin n := ⟨0,hn⟩
  have id : charges q (original j).val = q := by ext; simp [original,charges,polarity]
  have le := Finset.single_le_sum (f := fun s : Class j 1 =>
    (isolatedLocus p (charges q s.val)).ncard) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (original j))
  rw [id] at le
  rw [← original_card j]
  exact (Nat.add_le_add_right le _).trans (class_bound j 1 hp hq)

end
end Max.Hypotheses.PolyMax.Sheet.Parity
