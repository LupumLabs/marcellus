import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventBudget
import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventCompact
import Max.Hypotheses.PolyMax.Resolution.BranchFlatPopulation

/-! # Independent restrictions at the two ends of each continuation

An exponential excess forces a common component at the starts, where
every point fails the short quadratic tests or has a weak axis with
small cubic and corrected quartic. Every selected reversal leads to a
unique actual simple fold. Each of its isolating spheres has a point
where both the force residual and determinant remain extremely small.

The criterion leaves open how to bound the reachable folds in this
regime. No spectral condition is propagated along a continuation.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.EventRestriction

open Filter Electrostatics Challenge Cube Rates EndMap EventCount EventBarrier EventModel

set_option autoImplicit false
noncomputable section

open Resolution.BranchPhysical Resolution.BranchFlatPopulation

variable {n d e K : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {x z : Space} {t : unitInterval}

def cap (e : ℕ) := 2^(e/4)

def scale (e : ℕ) := 2^(e-5)

theorem sizes (big : K+8 ≤ e) :
    cap e ≤ scale e ∧ 16*scale e+K ≤ 2^e ∧ 3+cap e^3 ≤ 2^e := by
  have a := Nat.lt_two_pow_self (n := e-5)
  have eq : 2^e = (2:ℕ)^(e-5)*32 := by
    conv => lhs; rw [← Nat.sub_add_cancel (show 5 ≤ e by omega),pow_add]
    norm_num
  unfold cap scale
  refine ⟨Nat.pow_le_pow_right (by decide) (by omega),by omega,?_⟩
  rw [← pow_mul]
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show e/4*3 ≤ e-1 by omega)
  have lo := Nat.lt_two_pow_self (n := e-1)
  have eq' : 2^e = (2:ℕ)^(e-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  omega

def Narrow (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (B : ℕ) (z : Space) :=
  (∃ r, Ball p q i z r) ∧ ∀ r, Ball p q i z r →
    ∃ y, dist z y = r ∧ EventSize.Small p q i y (exactInput p y) (tol B)

theorem narrow (data : Prepared.Data p q) (h : Ends p q i x t z)
    (hard : ¬ EventTrim.Easy p q i e x) : Narrow p q i e z := by
  refine ⟨EventCompact.radius data (EventZeros.event.mp h.1).1,?_⟩
  intro r b
  by_contra! bad
  exact hard ⟨t,z,h,r,b,bad⟩

def Witness (n d : ℕ) : Prop :=
  ∃ hn : 0 < n, letI : NeZero n := ⟨hn.ne'⟩
    let e := depth n d
    ∃ (p : Fin n → Space) (q : Fin n → ℝ) (L : Vertex n) (T P : Finset Space),
      Prepared.Data p q ∧ L.card = labels n d ∧ 2^e < T.card ∧ Local.Together p q T e ∧
      (∀ x ∈ T, Nondegenerate p q x ∧ Exceptional p q x (cap e) (scale e) ∧
        ∀ i ∈ L, ∃! a : unitInterval × Space, Ends p q i x a.1 a.2 ∧
          Incidence.InteriorFold p q i a.1 ∧ Narrow p q i (2^(2*e)) a.2) ∧
      T.card * L.card ≤ P.card * 2 ∧ Disjoint P T ∧
      ∀ z, z ∈ P ↔ ∃ x ∈ T, ∃ i ∈ L, ∃ t, Ends p q i x t z

theorem necessary (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, 2^(n/d) < maxCount n → Witness n d := by
  obtain ⟨K,crowd⟩ := crowded
  filter_upwards [EventBudget.necessary hd,eventually_ge_atTop ((K+8)*(64*d))] with n get big
  intro high
  obtain ⟨hn,p,q,L,T,data,len,pop,one,block,rows⟩ := get high
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨P,large,sep,all⟩ := Spatial.count data (L := L) (T := T)
    (fun x hx => (block x hx).1.1) (fun x hx i hi => (rows x hx i hi).1)
  refine ⟨hn,p,q,L,T,P,data,len,pop,one,?_,large,sep,all⟩
  intro x hx
  refine ⟨(block x hx).1,?_,?_⟩
  · have deep : K+8 ≤ depth n d := (Nat.le_div_iff_mul_le (by omega : 0 < 64*d)).mpr big
    obtain ⟨small,fit,room⟩ := sizes deep
    have sub : (T : Set Space) ⊆ cluster p q x (depth n d) :=
      fun y hy => ⟨one x hx y hy,(block y hy).1.1⟩
    refine crowd ⟨0,data.active 0⟩ (block x hx).1.1 small fit ?_
    refine lt_of_lt_of_le ?_ (Set.encard_mono sub)
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast room.trans_lt pop
  intro i hi
  obtain ⟨⟨t,h⟩,hard⟩ := rows x hx i hi
  obtain ⟨z,a⟩ := lift h
  refine ⟨(t,z),⟨a,Incidence.event data h,narrow data a hard⟩,?_⟩
  intro b hb
  exact Prod.ext (from_start data hb.1 a).1 (from_start data hb.1 a).2

theorem sufficient (h : Witness n d) : 2^depth n d < maxCount n := by
  obtain ⟨_,p,q,_,T,_,data,_,pop,_,rows,_⟩ := h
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
end Max.Hypotheses.PolyMax.Scratch.SignSpread.EventRestriction
