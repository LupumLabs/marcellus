import Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyUpgrade

/-! # Large records with simultaneous collapse and no exact sightline conflicts

A witness has no reference to a parent array, a jump or the process
which created it. The indices T are just row names. Only the tested
positions u and v are physical. For each precision the same real
array serves all rows, columns, times and derivative tests. Different
precision requests may be served by different arrays.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyWitness

open Challenge Filter Topology StableTip JourneyDirections JourneyRows JourneyTransfer JourneyRecord

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)
open Rates Resolution Resolution.Component BranchFlatNormal DeleteWitness

variable {n d : ℕ}

def label {n : ℕ} (L : Finset (Fin n)) (f : L) := f.val.succ

def Instance (j : Fin n) (T : Finset Space) (L : Finset (Fin n)) (δ : ℝ)
    (a b w K B D : ℕ) : Prop :=
  ∃ (C : P (n+1)) (u : T → Space) (v : T × L → Tip),
    Winner δ (tau a) j C ∧ Copy (tau a) B K D C u (column (label L)) v link ∧
    Distinct C.1 u v ∧ ∀ r, BranchFlatPopulation.Failed C.1 C.2 (u r) b w

def Witness (n d : ℕ) : Prop :=
  ∃ (j : Fin n) (T : Finset Space) (L : Finset (Fin n)), j ∉ L ∧ L.card = labels n d ∧
    2^(depth n d/2) < T.card ∧
    ∀ δ : ℝ, 0 < δ → ∀ b : ℕ, b^3 < T.card → ∀ w ≥ b, ∀ a : ℕ, 2*level w+24 ≤ 2^a →
      ∀ᶠ K in atTop, ∀ᶠ B in atTop, ∀ D ≥ level w, Instance j T L δ a b w K B D

theorem produce [NeZero n] {A : Table n} {T : Finset Space} (hn : 4 ≤ n)
    (h : Hard A d) (sub : T ⊆ A.T) (sep : ArcJoint.Separate A T)
    (big : 2^(depth n d/2) < T.card) : Witness n d := by
  obtain ⟨j,spare⟩ := JourneyExtract.spare (by omega) h.2.2.1
  obtain ⟨y,table,dist⟩ := JourneyExtract.records h sub sep
  obtain ⟨C,u,v,t,ok,data,full,total⟩ := JourneyMaximum.prepare table dist hn h.1 h.2.1
  have used : ∀ e : T × A.L, ∃ r, link r e := fun e => ⟨e.1,rfl⟩
  have unused : j ∉ A.L := fun mem => spare ⟨j,mem⟩ rfl
  refine ⟨j,T,A.L,unused,h.2.2.1,big,?_⟩
  intro δ ang b many w bw a fine
  have low : 0 < tau a := by unfold tau; positivity
  have offer := JourneyUpgrade.upgrade t used data full total (by omega)
    (fun e => spare e.2) ang low
  filter_upwards [offer] with K kb
  filter_upwards [kb] with B get
  intro D le
  obtain ⟨s,take⟩ := (get D).exists
  let S := CancelSplit.add C j s
  have near : Distinct S.1 u v := {ok with apart := duplicate_site ok.apart j}
  obtain ⟨Z,p,q,win,copy,test⟩ := (take (fun Z p q => Distinct Z.1 p q)
    (JourneyRows.stable (A := S) near)).exists
  have room : b^3 < Fintype.card T := by simpa using many
  exact ⟨Z,p,q,win,copy,test,JourneyFlat.failed copy test.starts room bw fine le⟩

theorem necessary (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, DeleteRate.Jump n d → Witness n d := by
  filter_upwards [DeleteWitness.necessary hd,ArcRate.pay hd,eventually_ge_atTop 4]
    with n get pay hn jump
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨A,h⟩ := get jump
  have many := h.2.2.2.1
  obtain ⟨x,hx⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt many)
  obtain ⟨T,sub,_,len,sep⟩ := ArcJoint.thin h (Finset.Subset.refl A.T) hx
  exact produce hn h sub sep
    (lt_of_mul_lt_mul_right ((pay.trans_lt many).trans_le len) (Nat.zero_le _))

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyWitness
