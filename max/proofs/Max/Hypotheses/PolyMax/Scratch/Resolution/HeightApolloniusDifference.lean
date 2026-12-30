import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusIndependent

/-! # Two distinct nonempty square supports force a small sample

The two rational identities may use overlapping sets of labels,
different rational denominators and different supporting surfaces.
Above the chart price the surfaces reduce to a common restriction.
Taking the symmetric difference removes any one lost label common
to both supports. Its extra denominator is live at a physical point.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusDifference

open HeightApolloniusForm HeightApolloniusTransfer HeightApolloniusRestriction
open HeightApolloniusSurface HeightApolloniusSquare HeightApolloniusIndependent
open Challenge Finset
open scoped Classical symmDiff

set_option autoImplicit false
noncomputable section

variable {n K : ℕ} {S : Set Space} {x : Space} {A B : Form}
  {p : Fin n → Space} {s t u : Finset (Fin n)}

def Relation (S : Set Space) (p : Fin n → Space) (s : Finset (Fin n)) :=
  ∃ A : Form, Holds S A ∧ Square A p s

theorem difference (hx : value A x = 0) (off : ∀ i, x ≠ p i)
    (left : Positive A p s) (right : Positive A p t) : Square A p (s ∆ t) := by
  obtain ⟨P,hP⟩ := left
  obtain ⟨Q,hQ⟩ := right
  let W := ∏ i ∈ s ∩ t, radial (p i)
  have eval (y : Space) : read y W = product p (s ∩ t) y := by
    simp only [W,map_prod,radial_eval,product]
  have nz : read x W ≠ 0 := by
    rw [eval,product]
    exact prod_ne_zero_iff.mpr fun i _ => pow_ne_zero 2 (dist_ne_zero.mpr (off i))
  have sym : s ∆ t = (s ∪ t) \ (s ∩ t) := by
    ext i
    rw [mem_symmDiff,mem_sdiff,mem_union,mem_inter]
    tauto
  have sub : s ∩ t ⊆ s ∪ t := inter_subset_left.trans subset_union_left
  refine ⟨x,hx,P*Q,W,nz,fun y hy => ?_⟩
  rw [map_mul,hP y hy,hQ y hy,mul_pow,← prod_pow,← prod_pow,
    ← prod_union_inter,eval,product,product,sym,← prod_sdiff sub]
  ring

theorem common (price : Limited S K) (many : K < S.encard) (two : S.Nontrivial)
    (a : Relation S p s) (b : Relation S p t) :
    ∃ A, Holds S A ∧ Positive A p s ∧ Positive A p t := by
  obtain ⟨A,ha,h⟩ := a
  obtain ⟨B,hb,k⟩ := b
  obtain ⟨P,hP⟩ := resolve (two.mono (show S ⊆ surface A from fun _ hy => ha _ hy)) h
  obtain ⟨Q,hQ⟩ := resolve (two.mono (show S ⊆ surface B from fun _ hy => hb _ hy)) k
  by_cases na : A = 0
  · exact ⟨B,hb,⟨P,fun y _ => hP y ((zero_iff _).mpr na y)⟩,Q,hQ⟩
  by_cases nb : B = 0
  · exact ⟨A,ha,⟨P,hP⟩,Q,fun y _ => hQ y ((zero_iff _).mpr nb y)⟩
  have same := unique price many na nb ha hb
  exact ⟨A,ha,⟨P,hP⟩,Q,fun y hy => hQ y ((same_zeros same y).mp hy)⟩

theorem forced (hx : value A x = 0) (basis : Independent A p u)
    (one : n ≤ u.card+1) (off : ∀ i, x ≠ p i)
    (hs : s.Nonempty) (ht : t.Nonempty)
    (left : Positive A p s) (right : Positive A p t) : s = t := by
  have small : uᶜ.card ≤ 1 := by rw [card_compl,Fintype.card_fin]; omega
  have miss (w : Finset (Fin n)) (hw : w.Nonempty) (ok : Positive A p w) :
      ∃ i ∈ w, i ∉ u := by
    by_contra! bad
    exact basis w (fun _ h => bad _ h) hw ⟨x,hx,squareAt ok x⟩
  obtain ⟨i,hi,ni⟩ := miss s hs left
  obtain ⟨j,hj,nj⟩ := miss t ht right
  have ij := (card_le_one.mp small) i (mem_compl.mpr ni) j (mem_compl.mpr nj)
  subst j
  by_contra ne
  refine basis (s ∆ t) ?_ (symmDiff_nonempty.mpr ne) (difference hx off left right)
  intro k h
  by_contra bad
  have ki := (card_le_one.mp small) k (mem_compl.mpr bad) i (mem_compl.mpr ni)
  subst k
  exact (mem_symmDiff.mp h).elim (fun a => a.2 hj) (fun a => a.2 hi)

theorem count (price : Limited S K) (kp : 1 ≤ K) (hn : 4 ≤ n) (gp : GeneralPosition p)
    (inj : Function.Injective p) (off : ∀ y ∈ S, ∀ i, y ≠ p i)
    (hs : s.Nonempty) (ht : t.Nonempty) (ne : s ≠ t)
    (left : Relation S p s) (right : Relation S p t) : S.encard ≤ K := by
  by_contra! many
  have two := Set.one_lt_encard_iff_nontrivial.mp
    ((show (1:ℕ∞) ≤ K by exact_mod_cast kp).trans_lt many)
  obtain ⟨u,one,all⟩ := HeightApolloniusIndependent.all price many hn gp inj off
  obtain ⟨A,holds,a,b⟩ := common price many two left right
  obtain ⟨x,hx⟩ := two.nonempty
  exact ne (forced (holds x hx) (all A holds) one (off x hx) hs ht a b)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusDifference
