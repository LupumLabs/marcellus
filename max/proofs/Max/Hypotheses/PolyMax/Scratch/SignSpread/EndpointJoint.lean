import Max.Hypotheses.PolyMax.Scratch.SignSpread.EndpointReserve

/-! # One common label word among all the surviving companion rows

First fix a test whose reached positions have a uniform counting theorem.
Choose any four bits at a physical endpoint for each label and array.
Failure at a positive rate forces the previous joint obstruction, with a
single word across all original rows and failure of this extra test at
every terminal position. The word is chosen separately for each array.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.EndpointJoint

open Filter Electrostatics Challenge Cube Rates EndMap TubeJoint FoldPrice

set_option autoImplicit false
noncomputable section

open Resolution.BranchPhysical Resolution.BranchFlatPopulation EndpointTest EndpointPalette
open FoldObstruction

variable {n d : ℕ} (P : Test)

def Witness (n d : ℕ) (tag : Symbol n) : Prop :=
  ∃ hn : 0 < n, letI : NeZero n := ⟨hn.ne'⟩
    let e := depth n d
    ∃ (p : Fin n → Space) (q : Fin n → ℝ) (L : Vertex n) (T : Finset Space)
        (g : Space → Fin n → unitInterval) (f : Space → Fin n → Space)
        (c : Fin n → Fin 16),
      Prepared.Data p q ∧ L.card = labels n d ∧ 2^e < T.card ∧ Local.Together p q T e ∧
      Arrivals p q L T g f e ∧ ∀ x ∈ T, Nondegenerate p q x ∧
        Exceptional p q x (EventRestriction.cap e) (EventRestriction.scale e) ∧
        ∀ i ∈ L, Incidence.InteriorFold p q i (g x i) ∧
          EventRestriction.Narrow p q i (2^(2*e)) (f x i) ∧
          FoldObstruction.bits e < cost p q i (f x i) ∧
          Weak p q i (f x i) (FoldObstruction.bits e) ∧
          ¬P.accepts p q i (2^(2*e)) (f x i) ∧ tag p q i (f x i) = c i

/-- Retain one subpopulation of a specified initial block, exposing the
actual inclusion so any further restriction of the rows survives. -/
theorem extract (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {L : Vertex n} {S : Finset Space} {tag : Symbol n} {c : Fin n → Fin 16},
      Prepared.Data p q → 2^(8*depth n d) < S.card → Many.Block p q L S →
      (∀ x ∈ S, ∀ i ∈ L, read tag p q i x = c i) →
      let e := depth n d
      ∃ V ⊆ S, ∃ g f, 2^e < V.card ∧ Local.Together p q V e ∧
      Arrivals p q L V g f e ∧ ∀ x ∈ V, Nondegenerate p q x ∧
        Exceptional p q x (EventRestriction.cap e) (EventRestriction.scale e) ∧
        ∀ i ∈ L, Incidence.InteriorFold p q i (g x i) ∧
          EventRestriction.Narrow p q i (2^(2*e)) (f x i) ∧
          FoldObstruction.bits e < cost p q i (f x i) ∧
          Weak p q i (f x i) (FoldObstruction.bits e) ∧
          ¬P.accepts p q i (2^(2*e)) (f x i) ∧ tag p q i (f x i) = c i := by
  obtain ⟨K,crowd⟩ := crowded
  obtain ⟨N,keep⟩ := TubeJoint.retain
  obtain ⟨B,fail⟩ := FoldObstruction.weak
  filter_upwards [EndpointReserve.extract P hd,eventually_ge_atTop ((K+B+8)*(64*d)),
    eventually_ge_atTop N] with n get big room
  intro inst p q L S tag c data high roots colors
  have hn := NeZero.pos n
  obtain ⟨T,incT,many,one,rows⟩ := get data high roots
  have block : Many.Block p q L T := fun x hx => roots x (incT hx)
  obtain ⟨U,sub,thin,sep⟩ := TubeInject.thin data (L := L) (T := T)
    (fun x hx i hi => (rows x hx i hi).1)
  obtain ⟨V,inc,loss,g,f,arrive⟩ := keep room hn data
    (fun x hx i hi => (rows x (sub hx) i hi).1) sep (depth n d)
  have pop := TubeRestriction.population hn
    ((Finset.card_le_univ L).trans_eq (Fintype.card_fin _)) many thin loss
  have within := inc.trans sub
  have deep : K+B+8 ≤ depth n d := (Nat.le_div_iff_mul_le (by omega : 0 < 64*d)).mpr big
  refine ⟨V,within.trans incT,g,f,pop,fun _ hx _ hy => one _ (within hx) _ (within hy),
    arrive,?_⟩
  intro x hx
  refine ⟨(block x (within hx)).1,?_,?_⟩
  · obtain ⟨small,fit,budget⟩ := EventRestriction.sizes (show K+8 ≤ depth n d by omega)
    have subV : (V : Set Space) ⊆ cluster p q x (depth n d) :=
      fun y hy => ⟨one x (within hx) y (within hy),(block y (within hy)).1.1⟩
    refine crowd ⟨0,data.active 0⟩ (block x (within hx)).1.1 small fit ?_
    refine lt_of_lt_of_le ?_ (Set.encard_mono subV)
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast budget.trans_lt pop
  intro i hi
  obtain ⟨_,old,new⟩ := rows x (within hx) i hi
  have a := arrive.ends x hx i hi
  have narrow := EventRestriction.narrow data a old
  obtain ⟨price,weak⟩ := fail data (EventZeros.event.mp a.1).1 narrow (by omega)
  exact ⟨Incidence.event data (hit a),narrow,price,weak,fun h => new ⟨_,_,a,h⟩,
    (terminal tag data a).symm.trans (colors x (incT (within hx)) i hi)⟩

theorem necessary (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, 2^(n/d) < maxCount n → ∀ tag, Witness P n d tag := by
  filter_upwards [EndpointPalette.population hd,extract P hd,eventually_ge_atTop 1]
    with n get select hn
  intro high tag
  obtain ⟨p,q,L,T,c,data,len,big,block,mono⟩ := get high tag
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨V,_,g,f,rest⟩ := select data big block mono
  exact ⟨hn,p,q,L,V,g,f,c,data,len,rest⟩

theorem forget {tag : Symbol n} (h : Witness P n d tag) : FoldObstruction.Witness n d := by
  obtain ⟨hn,p,q,L,T,g,f,c,data,len,many,one,arrive,rows⟩ := h
  refine ⟨hn,p,q,L,T,g,f,data,len,many,one,arrive,?_⟩
  intro x hx
  obtain ⟨reg,hard,all⟩ := rows x hx
  refine ⟨reg,hard,?_⟩
  intro i hi
  obtain ⟨fold,narrow,price,weak,_⟩ := all i hi
  exact ⟨fold,narrow,price,weak⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.EndpointJoint
