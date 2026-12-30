import Max.Hypotheses.PolyMax.Scratch.SignSpread.DeleteStart

/-! # The same maximizing array, with all arrivals before site disappearance

Every label in the common block now loses every one of its chosen
roots before the charge vanishes. These restrictions concern the very
rows used for simultaneous companion counting. The initial field
realizes the maximum without changing to a less populated signing.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.DeleteWitness

open Filter Challenge Electrostatics TubeJoint FoldPrice Cube FoldColumns

set_option autoImplicit false
noncomputable section

open DeleteRate DeleteLift DeleteStart Resolution.BranchFlatPopulation

variable {n d : ℕ}

structure Table (n : ℕ) where
  p : Fin n → Space
  q : Fin n → ℝ
  L : Vertex n
  T : Finset Space
  g : Space → Fin n → unitInterval
  f : Space → Fin n → Space

def Hard (A : Table n) [NeZero n] (d : ℕ) : Prop :=
  let e := Rates.depth n d
  let p := A.p
  let q := A.q
  let f := A.f
  let g := A.g
  Prepared.Data p q ∧ Full p q ∧ A.L.card = Rates.labels n d ∧ 2^e < A.T.card ∧
    Local.Together p q A.T e ∧ Arrivals p q A.L A.T g f e ∧
    Same p q A.L A.T g f (2^(2*e)) ∧ ∀ x ∈ A.T, Nondegenerate p q x ∧
      Exceptional p q x (EventRestriction.cap e) (EventRestriction.scale e) ∧
      ∀ i ∈ A.L, (g x i : ℝ) < 1/2 ∧ Incidence.InteriorFold p q i (g x i) ∧
        EventRestriction.Narrow p q i (2^(2*e)) (f x i) ∧
        FoldObstruction.bits e < cost p q i (f x i) ∧
        Weak p q i (f x i) (FoldObstruction.bits e)

theorem necessary (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], Jump n d → ∃ A : Table n, Hard A d := by
  obtain ⟨P,spec⟩ := EndpointTest.background
  filter_upwards [DeleteStart.select hd,EndpointJoint.extract P hd] with n get restrict
  intro inst jump
  let K := 2^(2*Rates.depth n d)
  obtain ⟨p,q,L,S,c,data,full,len,big,block,mono,dead⟩ := get jump (FoldModes.tag K)
  obtain ⟨T,sub,g,f,many,one,arrive,rows⟩ := restrict data big block mono
  have pop := Finset.card_pos.mp ((Nat.zero_le _).trans_lt many)
  have same := fixed (K := K) (c := c) (T := T) (L := L) (g := g) (f := f)
    data pop (by
      intro x hx i hi
      obtain ⟨_,_,_,_,avoid,word⟩ := (rows x hx).2.2 i hi
      exact ⟨arrive.ends x hx i hi,mt (spec p q i K _).mpr avoid,word⟩)
  refine ⟨⟨p,q,L,T,g,f⟩,data,full,len,many,one,arrive,same,?_⟩
  intro x hx
  obtain ⟨reg,hard,all⟩ := rows x hx
  refine ⟨reg,hard,?_⟩
  intro i hi
  obtain ⟨fold,narrow,price,weak,_⟩ := all i hi
  exact ⟨early data (dead x (sub hx) i hi) (arrive.ends x hx i hi),fold,narrow,price,weak⟩

variable [NeZero n] {A : Table n}

theorem forget (h : Hard A d) : FoldObstruction.Witness n d := by
  obtain ⟨data,_,len,many,one,arrive,_,rows⟩ := h
  refine ⟨NeZero.pos n,A.p,A.q,A.L,A.T,A.g,A.f,data,len,many,one,arrive,?_⟩
  exact fun x hx => ⟨(rows x hx).1,(rows x hx).2.1,fun i hi => ((rows x hx).2.2 i hi).2⟩

/-- Every row of every selected column meets the same strict sign condition. -/
theorem preserves (h : Hard A d) (x) (hx : x ∈ A.T) (i) (hi : i ∈ A.L) :
    0 < A.q i * EventPhysical.adjusted A.p A.q i (A.f x i) i := by
  obtain ⟨data,_,_,_,_,arrive,_,rows⟩ := h
  exact (FoldModes.before data (arrive.ends x hx i hi)).mpr (((rows x hx).2.2 i hi).1)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.DeleteWitness
