import Max.Hypotheses.PolyMax.Challenge.Record.Exact.Assembly
import Max.Hypotheses.PolyMax.Challenge.Parity
import Max.Hypotheses.PolyMax.Index.NeutralExample

/-! # Why the split theorem needs a hypothesis at infinity

If the net charge and dipole both vanish, separating the pair creates a
nonzero dipole. Parity at infinity can then rule out a single extra root.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Record

open Electrostatics Index Finset
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {i : Fin n} {e : Space} {δ t s : ℝ}

/-- A neutral regular array with nonzero dipole has the parity of its site count. -/
theorem neutral_parity (hp : Function.Injective p) (hq : ∀ j, q j ≠ 0)
    (mass : ∑ j, q j = 0) (dip : (∑ j, q j • p j) ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    {x | Equilibrium p q x}.ncard % 2 = n % 2 := by
  obtain ⟨S,all,h⟩ := parity_of_far hp hq (.inr dip) reg
  rw [if_pos mass,Nat.add_zero] at h
  rw [show {x | Equilibrium p q x} = equilibria q p from Set.ext fun _ => mem_iff.symm,
    ← all,Set.ncard_coe_finset]
  exact h

theorem shift_moment (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n)
    (e : Space) (t s : ℝ) :
    ∑ j, split q i t j • shift p i e s j = (∑ j, q j • p j) + t • s • e := by
  rw [← split_moment p q i t]
  simp only [Fin.sum_univ_succ, shift_zero, shift_succ, split_zero, duplicate,
    Fin.cons_zero, Fin.cons_succ, smul_add]
  abel

/-- A necessary parity condition for adding exactly one regular equilibrium
to an array whose first two moments vanish. -/
theorem ExactSplit.parity (h : ExactSplit p q i e δ t s)
    (mass : ∑ j, q j = 0) (dip : ∑ j, q j • p j = 0) :
    {x | Equilibrium p q x}.ncard % 2 = n % 2 := by
  have moved : s • e ≠ 0 := by
    intro zero
    apply h.sites.ne (Ne.symm i.succ_ne_zero)
    rw [shift_zero,shift_succ,zero,add_zero]
  have live : t ≠ 0 := by simpa using h.active 0
  have far : (∑ j, split q i t j • shift p i e s j) ≠ 0 := by
    rw [shift_moment,dip,zero_add]
    exact smul_ne_zero live moved
  have par := neutral_parity h.sites h.active ((split_sum q i t).trans mass) far h.regular
  rw [h.count] at par
  omega

/-- Three active distinct sites with no equilibria. No split in any
direction or at any scale can satisfy the exact split conclusion. -/
theorem moment_obstruction :
    ∃ (p : Fin 3 → Space) (q : Fin 3 → ℝ), Function.Injective p ∧ (∀ j, q j ≠ 0) ∧
      (∑ j, q j) = 0 ∧ (∑ j, q j • p j) = 0 ∧ (∀ x, ¬ Equilibrium p q x) ∧
      ∀ i e δ t s, ¬ ExactSplit p q i e δ t s := by
  obtain ⟨p,q,hp,hq,mass,dip,none,_⟩ := neutral_example
  refine ⟨p,q,hp,hq,mass,dip,none,?_⟩
  intro i e δ t s h
  have par := h.parity mass dip
  rw [show {x | Equilibrium p q x} = ∅ from Set.eq_empty_of_forall_notMem none,
    Set.ncard_empty] at par
  norm_num at par

end
end Max.Hypotheses.PolyMax.Challenge.Record
