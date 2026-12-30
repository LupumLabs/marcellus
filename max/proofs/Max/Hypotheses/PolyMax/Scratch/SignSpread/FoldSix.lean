import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldColumns

/-! # A six-case reduction for the signed Maxwell count

The alternatives are a small radial angle, a weak physical derivative
or a small axial cubic, each before or after charge disappearance.
Every row of the same block lands in the specified alternative, using
the unsigned scale of the other sites. The simultaneous tests on the
starting roots and the full set of joint companions are preserved.
The six eventual exclusions below remain open.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldSix

open Electrostatics Challenge Filter Rates Cube TubeJoint FoldPrice FoldColumns

set_option autoImplicit false
noncomputable section

open Resolution.BranchFlatPopulation

variable {n d : ℕ} {k : Fin 3} {b : Bool}

def Witness (n d : ℕ) (k : Fin 3) (b : Bool) : Prop :=
  ∃ hn : 0 < n, letI : NeZero n := ⟨hn.ne'⟩
    let e := depth n d
    ∃ (p : Fin n → Space) (q : Fin n → ℝ) (L : Vertex n) (T : Finset Space)
        (g : Space → Fin n → unitInterval) (f : Space → Fin n → Space),
      Prepared.Data p q ∧ L.card = labels n d ∧ 2^e < T.card ∧ Local.Together p q T e ∧
      Arrivals p q L T g f e ∧ Same p q L T g f (2^(2*e)) ∧
      Block p q L T g f (2^(2*e)) k b ∧ ∀ x ∈ T, Nondegenerate p q x ∧
        Exceptional p q x (EventRestriction.cap e) (EventRestriction.scale e) ∧
        ∀ i ∈ L, Incidence.InteriorFold p q i (g x i) ∧
          EventRestriction.Narrow p q i (2^(2*e)) (f x i) ∧
          FoldObstruction.bits e < cost p q i (f x i) ∧
          Weak p q i (f x i) (FoldObstruction.bits e)

theorem necessary (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, 2^(n/d) < maxCount n → ∃ k b, Witness n d k b := by
  obtain ⟨P,spec⟩ := EndpointTest.background
  filter_upwards [EndpointJoint.necessary P hd,eventually_ge_atTop 1] with n obtainRows hn
  intro high
  letI : NeZero n := ⟨by omega⟩
  let K := 2^(2*depth n d)
  obtain ⟨h,p,q,L,T,g,f,c,data,len,many,one,arrive,rows⟩ :=
    obtainRows high (FoldModes.tag K)
  have pop := Finset.card_pos.mp ((Nat.zero_le _).trans_lt many)
  have same := fixed (K := K) (c := c) (T := T) (L := L) (g := g) (f := f)
    data pop (by
      intro x hx i hi
      obtain ⟨_,_,_,_,avoid,word⟩ := (rows x hx).2.2 i hi
      exact ⟨arrive.ends x hx i hi,mt (spec p q i K _).mpr avoid,word⟩)
  obtain ⟨k,b,block⟩ := common same
  refine ⟨k,b,h,p,q,L,T,g,f,data,len,many,one,arrive,same,block,?_⟩
  intro x hx
  obtain ⟨reg,hard,all⟩ := rows x hx
  refine ⟨reg,hard,?_⟩
  intro i hi
  obtain ⟨fold,narrow,price,weak,_⟩ := all i hi
  exact ⟨fold,narrow,price,weak⟩

theorem forget (h : Witness n d k b) : FoldObstruction.Witness n d := by
  obtain ⟨hn,p,q,L,T,g,f,data,len,many,one,arrive,_,_,rows⟩ := h
  exact ⟨hn,p,q,L,T,g,f,data,len,many,one,arrive,rows⟩

/-- Eventual impossibility of the family with fixed mode and half. -/
def Exclude (k : Fin 3) (b : Bool) :=
  ∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, ¬Witness n d k b

theorem criterion : (∀ k b, Exclude k b) ↔ Rate.Subexp := by
  constructor
  · intro h d hd
    have all : ∀ᶠ n : ℕ in atTop, ∀ k b, ¬Witness n d k b :=
      eventually_all.mpr fun k => eventually_all.mpr fun b => h k b d hd
    filter_upwards [all,necessary hd] with n no get
    by_contra! high
    obtain ⟨k,b,hit⟩ := get high
    exact no _ _ hit
  intro h k b d hd
  filter_upwards [FoldObstruction.criterion.mpr h d hd] with n no
  exact fun bad => no (forget bad)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldSix
