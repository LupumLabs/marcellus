import Max.Hypotheses.PolyMax.Challenge.Mountain.Dipole
import Max.Hypotheses.PolyMax.Challenge.Path

/-! # The complete spectrum for nonzero total charge

For distinct active sites and regular equilibria, every count from n−1
to the record in steps of two is attained. A single integer trajectory
visits precisely these counts. In the neutral case a nonzero dipole
still gives the lower bound n−2.
-/

namespace Max.Hypotheses.PolyMax.Challenge

open Electrostatics Set Filter Gluing Mountain Path

set_option autoImplicit false

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

/-- Infinity contributes neither a maximum nor a minimum in this case. -/
theorem neutral_lower (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (net : ∑ i, q i = 0) (dip : ∑ i, q i • p i ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    n - 2 ≤ {x | Equilibrium p q x}.ncard := by
  obtain ⟨S,all,_⟩ := Index.count_from_positive hp hq (.inr dip) reg
  have other : ∑ i, (-q) i • p i ≠ 0 := by simp [dip]
  have le := two_sides hp hq reg (fun _ =>
    ⟨dipole_end net dip,dipole_end (by simp [net]) other⟩) S all
  rw [show {x | Equilibrium p q x} = (S : Set Space) from Set.ext fun x => (all x).symm,
    ncard_coe_finset]
  omega

theorem Gluing.Sample.lower (A : Sample n m) : n-1 ≤ m :=
  (nonneutral A.inj A.active A.net A.reg).trans_eq A.count

theorem Gluing.Sample.constraints (A : Sample n m) :
    n-1 ≤ m ∧ m ≤ maxCount n ∧ (m+1)%2 = n%2 := by
  obtain ⟨S,all,parity⟩ := regular_parity A.inj A.active A.net A.reg
  have count := A.count
  have eq : {x | Equilibrium A.p A.q x} = equilibria A.q A.p := Set.ext fun _ => mem_iff.symm
  rw [eq,← all,ncard_coe_finset] at count
  have size := le_maxCount A.inj A.active (fun x hx =>
    (mem_nondegenerate_iff.mpr (A.reg x (mem_iff.mp hx))).2)
  rw [← all,encard_coe_eq_coe_finsetCard,ENat.coe_le_coe,count] at size
  exact ⟨A.lower,size,count ▸ parity⟩

theorem nonneutral_spectrum (hn : 0 < n) :
    Nonempty (Sample n m) ↔ n-1 ≤ m ∧ m ≤ maxCount n ∧ (m+1)%2 = n%2 := by
  constructor
  · rintro ⟨A⟩
    exact A.constraints
  rintro ⟨lo,hi,par⟩
  obtain ⟨C,ok⟩ := Path.certified 0 hn lo hi par
  obtain ⟨A,_⟩ := Sample.of_exact ok
  exact ⟨A⟩

/-- The same spectrum is obtained with the full integer test, for
any prescribed bounded-coefficient nonresonance condition. -/
theorem certified_spectrum (h : ℕ) (hn : 0 < n) :
    (∃ C : Certificate n m, Exact h C) ↔
      n-1 ≤ m ∧ m ≤ maxCount n ∧ (m+1)%2 = n%2 := by
  constructor
  · rintro ⟨C,ok⟩
    obtain ⟨A,_⟩ := Sample.of_exact ok
    exact A.constraints
  exact fun ⟨lo,hi,par⟩ => Path.certified h hn lo hi par

/-- One trajectory starts at the record, ends at the minimum, and
visits exactly the counts possible for real nonneutral arrays. -/
theorem complete_trajectory (h : ℕ) (hn : 0 < n) :
    ∃ (S : Trajectory n) (K : ℕ → ℕ), S.Certified h K ∧ Walk n (maxCount n) (n-1) K ∧
      ∀ m, (∃ j, K j = m) ↔ Nonempty (Sample n m) := by
  obtain ⟨S,K,ok,⟨l,le,walk⟩,visits⟩ := record_trajectory h hn
  have atTime (j) : Nonempty (Sample n (K j)) := by
    obtain ⟨C,pass,_⟩ := ok j
    obtain ⟨A,_⟩ := Sample.of_exact pass
    exact ⟨A⟩
  obtain ⟨j,hj⟩ := walk.finish.exists
  have eq := le.antisymm (((nonneutral_spectrum hn).mp (atTime j)).1.trans_eq hj)
  refine ⟨S,K,ok,eq ▸ walk,fun m => ?_⟩
  constructor
  · rintro ⟨i,rfl⟩
    exact atTime i
  rintro ⟨A⟩
  exact visits m A.lower A.constraints.2.1 A.constraints.2.2

end Max.Hypotheses.PolyMax.Challenge
