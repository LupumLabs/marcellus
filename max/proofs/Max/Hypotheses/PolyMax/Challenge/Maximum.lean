import Max.Hypotheses.PolyMax.Challenge
import Max.Hypotheses.PolyMax.Challenge.Insertion

/-! # The extremal count at a fixed number of sites

Use natural cardinality only on the finite isolated locus. A maximizing
array can always be chosen integral, globally regular and in general
position. The envelope increases strictly from one site onwards.
-/

namespace Max.Hypotheses.PolyMax.Challenge

open Electrostatics Set Filter

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

private def totals (n : ℕ) : Set ℕ :=
  {k | ∃ (a : Fin n → Space) (r : Fin n → ℝ), Function.Injective a ∧
    (∀ j, r j ≠ 0) ∧ (isolatedLocus a r).ncard = k}

private theorem bounded (n : ℕ) : BddAbove (totals n) := by
  refine ⟨8^(3+n),?_⟩
  rintro _ ⟨a,r,_,_,rfl⟩
  simpa only [Fintype.card_fin] using (isolated_equilibria_finite a r).2

private theorem exists_total (n : ℕ) : (totals n).Nonempty := by
  let a (i : Fin n) : Space := EuclideanSpace.single 0 (i.val : ℝ)
  have inj : Function.Injective a := by
    intro i j h
    apply Fin.ext
    simpa [a] using congrArg (fun v : Space => v 0) h
  exact ⟨_,a,fun _ => 1,inj,fun _ => one_ne_zero,rfl⟩

def maxCount (n : ℕ) : ℕ := sSup (totals n)

theorem isolated_le_maxCount (hp : Function.Injective p) (hq : ∀ j, q j ≠ 0) :
    (isolatedLocus p q).encard ≤ maxCount n := by
  have fin := (isolated_equilibria_finite p q).1
  rw [← fin.cast_ncard_eq,ENat.coe_le_coe]
  exact le_csSup (bounded n) ⟨p,q,hp,hq,rfl⟩

theorem le_maxCount (hp : Function.Injective p) (hq : ∀ j, q j ≠ 0)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x) :
    (equilibria q p).encard ≤ maxCount n :=
  (encard_mono (le_isolated _ (fun x hx => ⟨hx,reg x hx⟩))).trans (isolated_le_maxCount hp hq)

/-- Even an arbitrary bounded-relation test can be imposed at the maximum. -/
theorem maxCount_certified (h : ℕ) (hn : 0 < n) :
    ∃ C : Certificate n (maxCount n), C.Valid ∧ RegularPosition (sites C) (charges C) ∧
      DistinctSums h (charges C) ∧ (∑ j, charges C j) ≠ 0 ∧
      (equilibria (charges C) (sites C)).encard = maxCount n := by
  have mem : maxCount n ∈ totals n := Nat.sSup_mem (exists_total n) (bounded n)
  obtain ⟨a,r,ha,hr,size⟩ := mem
  rw [← size]
  obtain ⟨C,valid,pos,sums,mass,_,le⟩ := test h hn ha hr
  have nz : (∑ j, charges C j) ≠ 0 := by
    unfold charges
    exact_mod_cast mass
  refine ⟨C,valid,pos,sums,nz,le_antisymm ?_ ?_⟩
  · exact (le_maxCount pos.injective pos.active pos.regular).trans_eq (congrArg Nat.cast size.symm)
  · rwa [(isolated_equilibria_finite a r).1.cast_ncard_eq]

theorem bound_iff_maxCount (B : ℕ → ℕ) : Bound B ↔ ∀ n : ℕ, 0 < n → maxCount n ≤ B n := by
  constructor
  · intro h n hn
    obtain ⟨C,_,pos,_,_,size⟩ := maxCount_certified 0 hn
    exact ENat.coe_le_coe.mp (size.ge.trans
      (h n hn _ _ pos.injective pos.active pos.regular))
  · intro h n hn q p hp hq reg
    exact (le_maxCount hp hq reg).trans (ENat.coe_le_coe.mpr (h n hn))

theorem maxCount_lt_succ (hn : 0 < n) : maxCount n < maxCount (n+1) := by
  obtain ⟨C,_,pos,_,_,size⟩ := maxCount_certified 0 hn
  have active : ∃ i, charges C i ≠ 0 := ⟨⟨0,hn⟩,pos.active _⟩
  obtain ⟨c,⟨b,_,inj,reg,more⟩,hc⟩ := ((insertion pos.injective active isOpen_univ
    univ_nonempty).and self_mem_nhdsWithin).exists
  have nz (i : Fin (n+1)) : (Fin.cons c (charges C) : Fin (n+1) → ℝ) i ≠ 0 := by
    refine Fin.cases (by simpa using (show c ≠ 0 from hc)) (fun j => ?_) i
    simpa using pos.active j
  have le := more.trans (le_maxCount inj nz reg)
  have sub : equilibria (charges C) (sites C) ⊆ nondegenerateEquilibria (charges C) (sites C) :=
    fun x hx => ⟨hx,pos.regular x hx⟩
  have h := (add_le_add_left (encard_mono sub) 1).trans le
  rw [size,← Nat.cast_one (R := ℕ∞),← Nat.cast_add,ENat.coe_le_coe] at h
  exact h

theorem maxCount_mono (hm : 0 < m) (h : m ≤ n) : maxCount m ≤ maxCount n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih => exact ih.trans (maxCount_lt_succ (hm.trans_le h)).le

end
end Max.Hypotheses.PolyMax.Challenge
