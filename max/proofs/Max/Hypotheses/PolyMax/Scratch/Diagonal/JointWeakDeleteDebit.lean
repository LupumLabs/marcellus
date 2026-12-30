import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePartition

/-! # Passing from signed degrees to unsigned inventories

The boundary conditions control a disjoint spatial family. Subtract
its signed balances from the total index identity. Whatever happens
outside the family, its signed correction is then at most the net
orientation debit. In particular, there is no charge proportional to
the number of regions or to the number of zeros in an exceptional
region.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteDebit

open Electrostatics Index Challenge Finset Filter Topology
open JointWeakDeleteRegion JointWeakDeleteIndex JointWeakDeleteFamily JointWeakDeleteMerge
open JointWeakDeletePartition

set_option autoImplicit false
noncomputable section

variable {n m t : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {P : Fin m → Space} {Q : Fin m → ℝ} {ι : Type*} [Fintype ι] {V : ι → Set Space}

theorem limit (hp : Function.Injective p) (active : ∀ i, q i ≠ 0) :
    (JointWeakDeleteIndex.all p q).card ≤ maxCount n := by
  have h := isolated_le_maxCount hp active
  rwa [(isolated_equilibria_finite p q).1.encard_eq_coe_toFinset_card,ENat.coe_le_coe] at h

theorem transfer (a : Regular p q) (b : Regular P Q)
    (sep : Pairwise fun i j => Disjoint (V i) (V j))
    (same : ∀ i, signed p q (part p q (V i)) = signed P Q (part P Q (V i)))
    (change : |signed p q (JointWeakDeleteIndex.all p q) -
      signed P Q (JointWeakDeleteIndex.all P Q)| ≤ t) :
    (JointWeakDeleteIndex.all p q).card + 2 * cost P Q V ≤
      (JointWeakDeleteIndex.all P Q).card + 2 * cost p q V + t := by
  rw [JointWeakDeletePartition.split p q sep,JointWeakDeletePartition.split P Q sep,
    sum_congr rfl (fun i _ => same i),add_sub_add_right_eq_sub] at change
  have gap := (abs_sub_abs_le_abs_sub _ _).trans change
  have old := inventory a sep
  have new := inventory b sep
  simp_rw [same] at old
  exact_mod_cast (show ((JointWeakDeleteIndex.all p q).card : ℝ) + 2 * cost P Q V ≤
    (JointWeakDeleteIndex.all P Q).card + 2 * (cost p q V : ℝ) + t by linarith)

theorem short {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ} {i j : Fin (m+1)}
    (hm : 0 < m) (hp : Function.Injective p) (active : ∀ a, q a ≠ 0)
    (nz : (∑ a, q a) ≠ 0) (r : Regular p q) (ne : i ≠ j)
    (sep : Pairwise fun a b => Disjoint (V a) (V b))
    (reg : ∀ a, Region p q p (merge q i j) (V a)) :
    ∃ᶠ B in 𝓝 (drop p (merge q i j) i),
      Chamber.AllGood (Height.parameters B.1 B.2) ∧
      (∀ a, signed p q (part p q (V a)) = signed B.1 B.2 (part B.1 B.2 (V a))) ∧
      (JointWeakDeleteIndex.all p q).card + 2 * cost B.1 B.2 V ≤
        (JointWeakDeleteIndex.all B.1 B.2).card + 2 * cost p q V + 1 := by
  refine ((simultaneous hm (zero q ne) r reg).and_eventually
    (JointWeakDeleteOrientation.balance p active ne nz)).mono ?_
  rintro B ⟨⟨good,keep⟩,ori,delta⟩
  have same := fun a => (keep a).2
  refine ⟨good,same,transfer r good.good.regular sep same ?_⟩
  have h := JointWeakDeletePartition.balance hp active r nz
  have k := JointWeakDeletePartition.balance (p := B.1) (q := B.2)
    good.good.injective good.good.active good.good.regular good.good.mass
  rw [ori] at k
  rw [eq_sub_of_add_eq h,eq_sub_of_add_eq k,sub_sub_sub_cancel_left,abs_sub_comm,Nat.cast_one]
  exact delta

theorem unsigned {i j : Fin n} (hn : 2 ≤ n) (hp : Function.Injective p)
    (active : ∀ a, q a ≠ 0) (nz : (∑ a, q a) ≠ 0) (r : Regular p q) (ne : i ≠ j)
    (sep : Pairwise fun a b => Disjoint (V a) (V b))
    (reg : ∀ a, Region p q p (merge q i j) (V a)) :
    (JointWeakDeleteIndex.all p q).card ≤ maxCount (n-1) + 2 * cost p q V + 1 := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨B,good,_,low⟩ := (short (by omega : 0 < m) hp active nz r ne sep reg).exists
    have high := limit (p := B.1) (q := B.2) good.good.injective good.good.active
    rw [Nat.succ_sub_one]
    omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteDebit
