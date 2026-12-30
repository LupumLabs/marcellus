import Max.Hypotheses.PolyMax.Scratch.SignSpread.Rich
import Max.Hypotheses.PolyMax.Scratch.SignSpread.Incidence
import Max.Hypotheses.PolyMax.Scratch.SignSpread.Alignment
import Max.Hypotheses.PolyMax.Resolution.BranchCuspPopulation

/-! # An equivalent exclusion using only simple interior folds

At any fixed exponential excess, a single cluster of regular starts
fails on a common linear number of individual charge lines. Every
such start has a unique terminal simple fold on each selected line.
A column needs at least half as many distinct events as there are
starts. Every start passes the flat or corrected quartic test at the
same precision. The spectral statement is only at the starts.

The new exclusion is open. It is equivalent over all positive rates
to subexponential growth of the maximum isolated equilibrium count.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldReduction

open Filter Electrostatics Challenge Cube Rates FoldCap Incidence Alignment

set_option autoImplicit false
noncomputable section

open Resolution.BranchPhysical Resolution.BranchCuspPopulation

variable {n d j K : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {T : Finset Space}

theorem fits (hj : K+6 ≤ j) : 6*accuracy j + 4*accuracy j + K ≤ 2^j := by
  have le := Nat.lt_two_pow_self (n := j-4)
  conv => rhs; rw [← Nat.sub_add_cancel (by omega : 4 ≤ j),pow_add]
  unfold accuracy
  omega

def Joint (n d : ℕ) : Prop :=
  ∃ hn : 0 < n, letI : NeZero n := ⟨hn.ne'⟩
    ∃ (p : Fin n → Space) (q : Fin n → ℝ) (L : Vertex n) (T : Finset Space),
      Prepared.Data p q ∧ L.card = labels n d ∧ 2^depth n d < T.card ∧
      Local.Together p q T (depth n d) ∧
      (∀ x ∈ T, Nondegenerate p q x ∧
        Exceptional p q x (accuracy (depth n d)) (accuracy (depth n d)) ∧
        ∀ i ∈ L, ∃! t, Hits p q i t x) ∧
      ∀ i ∈ L, ∃ S : Finset unitInterval, T.card ≤ S.card * 2 ∧
        (∀ t ∈ S, InteriorFold p q i t) ∧ ∀ t, t ∈ S ↔ ∃ x ∈ T, Hits p q i t x

theorem necessary (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, 2^(n/d) < maxCount n → Joint n d := by
  obtain ⟨K,crowd⟩ := crowded
  filter_upwards [Rich.necessary hd,eventually_ge_atTop ((K+6)*(64*d))] with n get large
  intro high
  obtain ⟨hn,p,q,L,T,data,len,pop,one,block,hits⟩ := get high
  letI : NeZero n := ⟨hn.ne'⟩
  have deep : K+6 ≤ depth n d := (Nat.le_div_iff_mul_le (by omega : 0 < 64*d)).mpr large
  refine ⟨hn,p,q,L,T,data,len,pop,one,?_,fun i hi =>
    column data (fun x hx => hits x hx i hi)⟩
  intro x hx
  refine ⟨(block x hx).1,?_,?_⟩
  · have sub : (T : Set Space) ⊆ cluster p q x (depth n d) :=
      fun y hy => ⟨one x hx y hy,(block y hy).1.1⟩
    have big : 3 < T.card := by
      have lo := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ depth n d by omega)
      omega
    apply crowd ⟨0,data.active 0⟩ (block x hx).1.1 (fits deep)
    refine lt_of_lt_of_le ?_ (Set.encard_mono sub)
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast big
  intro i hi
  obtain ⟨t,ht⟩ := hits x hx i hi
  exact ⟨t,ht,fun _ other => Terminal.unique other ht⟩

theorem sufficient (h : Joint n d) : 2^depth n d < maxCount n := by
  obtain ⟨_,p,q,L,T,data,_,pop,_,rows,_⟩ := h
  have sub : (T : Set Space) ⊆ isolatedLocus p q :=
    le_isolated _ fun x hx => mem_nondegenerate_iff.mpr (rows x hx).1
  have bound := (Set.encard_mono sub).trans (isolated_le_maxCount data.inj data.active)
  rw [Set.encard_coe_eq_coe_finsetCard,ENat.coe_le_coe] at bound
  exact pop.trans_le bound

def Exclusion : Prop := ∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, ¬Joint n d

theorem criterion : Exclusion ↔ Rate.Subexp := by
  constructor
  · intro h d hd
    filter_upwards [h d hd,necessary hd] with n out get
    exact le_of_not_gt fun high => out (get high)
  intro h d hd
  filter_upwards [h (64*d) (by omega)] with n le
  exact fun bad => le.not_gt (sufficient bad)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldReduction
