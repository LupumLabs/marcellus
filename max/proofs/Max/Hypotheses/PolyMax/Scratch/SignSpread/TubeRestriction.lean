import Max.Hypotheses.PolyMax.Scratch.SignSpread.TubeJoint

/-! # A necessary joint obstruction to subexponential growth

An exponential excess gives exponentially many regular starts in
one small-field component. All selected starts end at distinct
interior folds under every chosen reversal. The small-defect
components of these folds contain the endpoints of many common
companions simultaneously on any affordable set of labels.

Excluding these arrangements is open. The components need not be
small in diameter. No derivative estimate is carried along a branch.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TubeRestriction

open Filter Electrostatics Challenge Cube Rates EndMap TubeJoint

set_option autoImplicit false
noncomputable section

open Resolution.BranchPhysical Resolution.BranchFlatPopulation

variable {n d e : ℕ}

theorem population {k s m l : ℕ} (hn : 0 < n) (len : l ≤ n)
    (high : 51*n^5*(2^e)^4 < k) (thin : k ≤ s*(1+2*l))
    (cost : s ≤ m + 16*n^4*(2^e)^4) : 2^e < m := by
  by_contra! bad
  have le : 2^e ≤ n^4*(2^e)^4 := (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (by positivity))
  have low : s ≤ 17*n^4*(2^e)^4 := calc
    _ ≤ (2^e) + 16*n^4*(2^e)^4 := cost.trans (Nat.add_le_add_right bad _)
    _ ≤ n^4*(2^e)^4 + 16*n^4*(2^e)^4 := Nat.add_le_add_right le _
    _ = _ := by ring
  exact high.not_ge (thin.trans ((Nat.mul_le_mul low
    (show 1+2*l ≤ 3*n by omega)).trans_eq (by ring)))

def Witness (n d : ℕ) : Prop :=
  ∃ hn : 0 < n, letI : NeZero n := ⟨hn.ne'⟩
    let e := depth n d
    ∃ (p : Fin n → Space) (q : Fin n → ℝ) (L : Vertex n) (T : Finset Space)
        (g : Space → Fin n → unitInterval) (f : Space → Fin n → Space),
      Prepared.Data p q ∧ L.card = labels n d ∧ 2^e < T.card ∧ Local.Together p q T e ∧
      Arrivals p q L T g f e ∧ ∀ x ∈ T, Nondegenerate p q x ∧
        Exceptional p q x (EventRestriction.cap e) (EventRestriction.scale e) ∧
        ∀ i ∈ L, Incidence.InteriorFold p q i (g x i) ∧
          EventRestriction.Narrow p q i (2^(2*e)) (f x i)

theorem necessary (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, 2^(n/d) < maxCount n → Witness n d := by
  obtain ⟨K,crowd⟩ := crowded
  obtain ⟨N,keep⟩ := TubeJoint.retain
  filter_upwards [TubeBudget.reserve hd 51 3,eventually_ge_atTop ((K+8)*(64*d)),
    eventually_ge_atTop N] with n get big room
  intro high
  obtain ⟨hn,p,q,L,T,data,len,many,one,block,rows⟩ := get high
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨U,sub,thin,sep⟩ := TubeInject.thin data (L := L) (T := T)
    (fun x hx i hi => (rows x hx i hi).1)
  obtain ⟨V,inc,cost,g,f,arrive⟩ := keep room hn data
    (fun x hx i hi => (rows x (sub hx) i hi).1) sep (depth n d)
  have pop := population hn ((Finset.card_le_univ L).trans_eq (Fintype.card_fin _))
    many thin cost
  have within := inc.trans sub
  refine ⟨hn,p,q,L,V,g,f,data,len,pop,fun _ hx _ hy => one _ (within hx) _ (within hy),
    arrive,?_⟩
  intro x hx
  refine ⟨(block x (within hx)).1,?_,?_⟩
  · have deep : K+8 ≤ depth n d := (Nat.le_div_iff_mul_le (by omega : 0 < 64*d)).mpr big
    obtain ⟨small,fit,budget⟩ := EventRestriction.sizes deep
    have subV : (V : Set Space) ⊆ cluster p q x (depth n d) :=
      fun y hy => ⟨one x (within hx) y (within hy),(block y (within hy)).1.1⟩
    refine crowd ⟨0,data.active 0⟩ (block x (within hx)).1.1 small fit ?_
    refine lt_of_lt_of_le ?_ (Set.encard_mono subV)
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast budget.trans_lt pop
  intro i hi
  have a := arrive.ends x hx i hi
  exact ⟨Incidence.event data (hit a),EventRestriction.narrow data a
    (rows x (within hx) i hi).2⟩

theorem sufficient (h : Witness n d) : 2^depth n d < maxCount n := by
  obtain ⟨_,p,q,_,T,_,_,data,_,pop,_,_,rows⟩ := h
  have sub : (T : Set Space) ⊆ isolatedLocus p q :=
    le_isolated _ fun x hx => mem_nondegenerate_iff.mpr (rows x hx).1
  have bound := (Set.encard_mono sub).trans (isolated_le_maxCount data.inj data.active)
  rw [Set.encard_coe_eq_coe_finsetCard,ENat.coe_le_coe] at bound
  exact pop.trans_le bound

def Exclusion : Prop := ∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, ¬Witness n d

theorem criterion : Exclusion ↔ Rate.Subexp := by
  constructor
  · intro h d hd
    filter_upwards [h d hd,necessary hd] with n out get
    exact le_of_not_gt fun high => out (get high)
  intro h d hd
  filter_upwards [h (64*d) (by omega)] with n le
  exact fun bad => le.not_gt (sufficient bad)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TubeRestriction
