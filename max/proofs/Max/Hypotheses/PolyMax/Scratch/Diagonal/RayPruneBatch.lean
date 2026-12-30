import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneChoice

/-! # One block of columns avoids all refusals on half the rows

Each row may refuse a different set of columns. If the fraction
refused is at most 1/(2r), there is one r-element set of columns
accepted simultaneously on at least half the rows. No probability
or independence assumption enters the selection.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneBatch

open Finset RayPruneChoice
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {ι κ : Type*} {r : ℕ} {D : Finset ι} {S : Finset κ}

def refused (D : Finset ι) (bad : ι → κ → Prop) (x : κ) :=
  D.filter fun i => bad i x

def hit (bad : ι → κ → Prop) (i : ι) (x : κ) : ℝ := if bad i x then 1 else 0

theorem nn (bad : ι → κ → Prop) (i : ι) (x : κ) : 0 ≤ hit bad i x := by
  unfold hit
  split <;> norm_num

theorem total (D : Finset ι) (bad : ι → κ → Prop) (x : κ) :
    (∑ i ∈ D, hit bad i x) = (refused D bad x).card := by
  rw [refused,← sum_boole]
  rfl

theorem accepts {bad : ι → κ → Prop} {x : κ} {i : ι}
    (live : x ∈ kept S D (hit bad)) (chosen : i ∈ D) : ¬bad i x := by
  intro no
  have h := (single_le_sum (f := fun j => hit bad j x)
    (fun j _ => nn bad j x) chosen).trans_lt (mem_filter.mp live).2
  simp [hit,no] at h

theorem batch (rp : 0 < r) (many : r ≤ D.card) (bad : ι → κ → Prop)
    (sparse : ∀ x ∈ S, 2*r*(refused D bad x).card ≤ D.card) :
    ∃ U ⊆ D, U.card = r ∧ ∃ T ⊆ S, S.card ≤ 2*T.card ∧
      ∀ i ∈ U, ∀ x ∈ T, ¬bad i x := by
  obtain ⟨U,sub,len,bound⟩ := common many S _ (nn bad)
  let T := kept S U (hit bad)
  refine ⟨U,sub,len,T,filter_subset ..,?_,fun _ hi _ hx => accepts hx hi⟩
  rw [sum_comm] at bound
  simp_rw [total] at bound
  have max : (2:ℝ)*r*∑ x ∈ S, ((refused D bad x).card:ℝ) ≤ (S.card:ℝ)*D.card := by
    rw [mul_sum]
    simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (s := S) (f := fun x => (2:ℝ)*r*(refused D bad x).card)
        (g := fun _ => (D.card:ℝ)) fun x hx => by exact_mod_cast sparse x hx
  have dp : (0:ℝ) < D.card := Nat.cast_pos.mpr (rp.trans_le many)
  have le : (S.card:ℝ) ≤ 2*T.card := by
    apply le_of_mul_le_mul_left _ dp
    linarith only [bound,max]
  exact_mod_cast le

theorem iterate {k : ℕ} (rp : 0 < r) (many : 2*(r*k) ≤ D.card)
    (bad : ι → κ → Prop) (sparse : ∀ x ∈ S, 4*r*(refused D bad x).card ≤ D.card) :
    ∃ U ⊆ D, U.card = r*k ∧ ∃ T ⊆ S, S.card ≤ 2^k*T.card ∧
      ∀ i ∈ U, ∀ x ∈ T, ¬bad i x := by
  induction k with
  | zero => exact ⟨∅,empty_subset _,by simp,S,Subset.rfl,by simp,by simp⟩
  | succ k ih =>
    rw [Nat.mul_succ] at many
    obtain ⟨A,sub,len,B,old,count,all⟩ := ih (by omega)
    have size : (D \ A).card = D.card - r*k := by rw [card_sdiff_of_subset sub,len]
    have low (x) (hx : x ∈ B) : 2*r*(refused (D \ A) bad x).card ≤ (D \ A).card := by
      have le := Nat.mul_le_mul_left (2*r) (card_le_card
        (show refused (D \ A) bad x ⊆ refused D bad x from filter_subset_filter _ sdiff_subset))
      have high := sparse x (old hx)
      rw [show 4*r = 2*(2*r) by omega,mul_assoc] at high
      omega
    obtain ⟨U,ok,num,T,bs,half,paid⟩ := batch rp (by omega : r ≤ (D \ A).card) bad low
    have dis : Disjoint A U := disjoint_left.mpr fun _ a u => (mem_sdiff.mp (ok u)).2 a
    refine ⟨A ∪ U,union_subset sub (ok.trans sdiff_subset),?_,T,bs.trans old,?_,?_⟩
    · rw [card_union_of_disjoint dis,len,num,Nat.mul_succ]
    · rw [pow_succ,mul_assoc]
      exact count.trans (Nat.mul_le_mul_left _ half)
    intro i hi x hx
    exact (mem_union.mp hi).elim (fun ha => all i ha x (bs hx)) fun hu => paid i hu x hx

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneBatch
