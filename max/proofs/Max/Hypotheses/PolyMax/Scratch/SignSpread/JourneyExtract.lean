import Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyRows

/-! # Keep a common block of rows and split one unused source

Start from an actual maximal jump witness. The exact conflict bound
discards only a polynomial factor from a single table. No further rows
are lost to the generic perturbation or to any test at any order.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyExtract

open Electrostatics Challenge Filter Topology StableTip JourneyDirections JourneyRows DeleteWitness

set_option autoImplicit false
noncomputable section

open ArcColumn ArcConflict Rates

variable {n d : ℕ} {A : Table n} {T : Finset Space}

theorem spare (hn : 0 < n) (len : A.L.card = labels n d) :
    ∃ j : Fin n, ∀ l : A.L, l.val ≠ j := by
  have le : 4*A.L.card ≤ n := len.symm ▸
    ((Rates.small n d).trans (Nat.div_le_self n (4*d)))
  by_contra! bad
  have sub : Finset.univ ⊆ A.L := by
    intro j _
    obtain ⟨l,hl⟩ := bad j
    exact hl ▸ l.property
  have large := Finset.card_le_card sub
  rw [Finset.card_univ,Fintype.card_fin] at large
  omega

def index (A : Table n) (a : Option A.L) : Option (Fin n) :=
  a.map Subtype.val

theorem mem (A : Table n) (a : Option A.L) (k : Fin n) :
    (index A a,k) ∈ views A := by
  refine Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩
  cases a with
  | none => simp [index,cols]
  | some l => exact selected.mpr l.property

variable [NeZero n]

theorem records (h : Hard A d) (sub : T ⊆ A.T) (sep : ArcJoint.Separate A T) :
    ∃ y : T × A.L → Tip,
      StableTable.Table (A.p,A.q) (fun r : T => r.val)
        (column (fun a : A.L => a.val)) y link ∧
      Distinct A.p (fun r : T => r.val) y := by
  obtain ⟨data,_,_,_,_,arrive,_,roots⟩ := h
  have hit (e : T × A.L) := arrive.ends _ (sub e.1.property) _ e.2.property
  choose v crit using fun e => FoldWindow.critical (hit e).1
  let y : T × A.L → Tip := fun e =>
    (A.g e.1.val e.2.val,A.f e.1.val e.2.val,v e)
  have early (e : T × A.L) : ((y e).1 : ℝ) < 1/2 :=
    ((roots _ (sub e.1.property)).2.2 _ e.2.property).1
  have flag (e : T × A.L) : (e.1.val,e.2.val) ∈ A.T ×ˢ A.L :=
    Finset.mem_product.mpr ⟨sub e.1.property,e.2.property⟩
  have see (r : T) (a : Option A.L) :
      view (fun u : T => u.val) y r a = ArcColumn.read A (index A a) r.val := by
    cases a <;> rfl
  have off (r : T) (a : Option A.L) (k : Fin n) : sight A (index A a,k) r.val ≠ 0 := by
    apply sub_ne_zero.mpr
    cases a with
    | none => exact (roots _ (sub r.property)).1.1.1 k
    | some l => exact (hit (r,l)).1.1.1 k
  refine ⟨y,⟨fun r => (roots _ (sub r.property)).1,?_,?_⟩,
    ⟨Subtype.val_injective,?_,?_,early,?_⟩⟩
  · intro e
    have lt : (y e).1 < 1 := by
      change ((y e).1 : ℝ) < (1:unitInterval)
      exact lt_trans (early e) (by norm_num)
    exact ⟨data.active _,lt,crit e,(data.simple e.2.val _).fold _ _ (crit e)⟩
  · intro r e hr
    change r = e.1 at hr
    subst r
    exact hit e
  · intro e f he
    have eq := arrive.positions (flag e) (flag f) he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (Subtype.ext (congrArg Prod.snd eq))
  · intro l r s eq
    exact Subtype.ext (arrive.times _ l.property (sub r.property) (sub s.property) eq)
  intro r s ne a b j k
  rw [see,see]
  apply apart (off r a j) (off s b k)
  intro t nz eq
  exact ne (Subtype.ext (sep _ r.property _ s.property ⟨_,mem A a j,_,mem A b k,t,nz,eq⟩))

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyExtract
