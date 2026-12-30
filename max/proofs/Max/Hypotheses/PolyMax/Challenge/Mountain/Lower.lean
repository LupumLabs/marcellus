import Max.Hypotheses.PolyMax.Challenge.Mountain.Side
import Max.Hypotheses.PolyMax.Realization.Lattice
import Max.Hypotheses.PolyMax.Index

/-! # The lower bound from both signs of the potential -/

namespace Max.Hypotheses.PolyMax.Challenge.Mountain

open Electrostatics Set Realization

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

theorem neg_potential (p : Fin n → Space) (q : Fin n → ℝ) :
    potential (-q) p = -(potential q p) := by
  ext x
  simp [potential,Kelvin.potential,neg_div]

theorem neg_equilibria (p : Fin n → Space) (q : Fin n → ℝ) :
    {x | Equilibrium p (-q) x} = {x | Equilibrium p q x} := by
  simpa using dilate_equilibria (p := p) (q := q) zero_lt_one
    (neg_ne_zero.mpr one_ne_zero)

theorem neg_regular (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    ∀ x, Equilibrium p (-q) x → Nondegenerate p (-q) x := by
  simpa using dilate_regular zero_lt_one (neg_ne_zero.mpr one_ne_zero) reg

private theorem ends (hq : ∀ i, q i ≠ 0) :
    (positiveEnds q).card + (positiveEnds (-q)).card =
      n + if ∑ i, q i = 0 then 0 else 1 := by
  have flip (i) : charge (-q) i = -charge q i := by cases i <;> simp [charge]
  have mem (i) : i ∈ positiveEnds (-q) ↔ charge q i < 0 := by simp [positiveEnds,flip]
  have both (i) : i ∈ positiveEnds q ∪ positiveEnds (-q) ↔ charge q i ≠ 0 := by
    rw [Finset.mem_union,mem]
    simp [positiveEnds,eq_comm]
  have dis : Disjoint (positiveEnds q) (positiveEnds (-q)) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact (mem i |>.mp hj).not_ge (Finset.mem_filter.mp hi).2.le
  rw [← Finset.card_union_of_disjoint dis]
  split_ifs with mass
  · have eq : positiveEnds q ∪ positiveEnds (-q) = Finset.univ.erase none := by
      ext i
      rw [both]
      cases i <;> simp [charge,hq,mass]
    simp [eq,Finset.card_erase_of_mem]
  · have eq : positiveEnds q ∪ positiveEnds (-q) = Finset.univ := by
      ext i
      rw [both]
      simp [charge_ne hq mass]
    simp [eq]

/-- A critical point can join upper components for at most one of the
two signs. Each peak after the first needs a separate critical point. -/
theorem two_sides (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x)
    (flat : ∑ i, q i = 0 → EndUp p q ∧ EndUp p (-q))
    (S : Finset Space) (all : ∀ x, x ∈ S ↔ Equilibrium p q x) :
    n + (if ∑ i, q i = 0 then 0 else 1) ≤ S.card + 2 := by
  classical
  have first := side_bound hp hq reg (fun h => (flat h).1)
    (S.filter fun x => ¬SimpleUp p q x) fun x root => by
      by_cases one : SimpleUp p q x
      · exact Or.inl one
      exact Or.inr (Finset.mem_filter.mpr ⟨(all x).mpr root,one⟩)
  have other := side_bound hp (q := -q) (fun i => neg_ne_zero.mpr (hq i)) (neg_regular reg)
    (fun h => (flat (by simpa using h)).2) (S.filter (SimpleUp p q)) fun x root => by
      have h : Equilibrium p q x := (neg_equilibria p q).le root
      rcases (pieces_regular (reg x h)).2 with one|one
      · exact Or.inr (Finset.mem_filter.mpr ⟨(all x).mpr h,one⟩)
      exact Or.inl (by rw [SimpleUp,neg_potential]; exact one)
  rw [← ends hq]
  have := Finset.card_filter_add_card_filter_not (s := S) (SimpleUp p q)
  omega

/-- Arbitrary signs are allowed. Nonzero total charge supplies the
extra extremum at infinity. -/
theorem nonneutral (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (net : ∑ i, q i ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    n - 1 ≤ {x | Equilibrium p q x}.ncard := by
  obtain ⟨S,all,_⟩ := Index.count_from_positive hp hq (.inl net) reg
  have le := two_sides hp hq reg (fun h => (net h).elim) S all
  rw [if_neg net] at le
  rw [show {x | Equilibrium p q x} = (S : Set Space) from Set.ext fun x => (all x).symm,
    ncard_coe_finset]
  omega

end
end Max.Hypotheses.PolyMax.Challenge.Mountain
