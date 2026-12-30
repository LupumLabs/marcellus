import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSquare
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCenter

/-! # Losing at most one independent distance class

On an occupied set exceeding the quadratic-chart cap, in general
position with at least four labels we may delete at most one label.
The remaining squared distances have independent square classes on
every generalized sphere containing those observations. The subset
is chosen before a supporting surface, a product or a rational test.
This does not assert independence in the ring of functions on a
finite sample, where even a single distance can be interpolated.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusIndependent

open HeightApolloniusForm HeightApolloniusProfiles HeightApolloniusTransfer
open HeightApolloniusRestriction HeightApolloniusSurface HeightApolloniusSquare
open Challenge Finset
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {S : Set Space} {x : Space} {A : Form} {p : ι → Space}
  {t : Finset ι} {n K : ℕ}

def Independent (A : Form) (p : ι → Space) (t : Finset ι) :=
  ∀ s ⊆ t, s.Nonempty → ¬Square A p s

theorem independent (hx : x ∈ S) (off : ∀ y ∈ S, ∀ i, y ≠ p i)
    (live : ∀ i ∈ t, profile S x (p i) ≠ 1)
    (sep : Set.InjOn (fun i => profile S x (p i)) t)
    (shell : Holds S A) : Independent A p t := by
  rintro s sub ⟨i,hi⟩ sq
  have incl (y) (hy : y ∈ S) : y ∈ visible A p s :=
    ⟨shell y hy,fun j _ => off y hy j⟩
  obtain ⟨y,hy⟩ := Function.ne_iff.mp (live i (sub hi))
  have ne : y.val ≠ x := by
    intro h
    apply hy
    rw [profile,h,div_self (dist_ne_zero.mpr (off x hx i)),Pi.one_apply]
  have two : (surface A).Nontrivial := ⟨y,shell _ y.property,x,shell x hx,ne⟩
  let F (j) := profile (visible A p s) x (p j)
  have fi : F i ≠ 1 := fun h => hy (congrFun h ⟨_,incl _ y.property⟩)
  have total := (criterion two (incl x hx)).mp sq (F i) fi
  have only : s.filter (fun k => F k = F i) = {i} := by
    ext j
    rw [mem_filter,mem_singleton]
    refine ⟨fun h => sep (sub h.1) (sub hi) ?_,by rintro rfl; exact ⟨hi,rfl⟩⟩
    funext z
    exact congrFun h.2 ⟨_,incl _ z.property⟩
  change Even (s.filter (fun k => F k = F i)).card at total
  simp [only] at total

theorem retain {p : Fin n → Space} (price : Limited S K) (many : K < S.encard)
    (hn : 4 ≤ n) (gp : GeneralPosition p) (inj : Function.Injective p)
    (hx : x ∈ S) (off : ∀ i, x ≠ p i) :
    ∃ t : Finset (Fin n), n ≤ t.card + 1 ∧
      (∀ i ∈ t, profile S x (p i) ≠ 1) ∧ Set.InjOn (fun i => profile S x (p i)) t := by
  let F (i) := profile S x (p i)
  have size (k : Fin n) : n ≤ (univ.erase k).card + 1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  by_cases constant : ∃ k, F k = 1
  · obtain ⟨k,hk⟩ := constant
    have f := HeightApolloniusCenter.injective price many hn gp inj hx off hk
    exact ⟨univ.erase k,size k,fun i hi eq => (mem_erase.mp hi).1
      (f (eq.trans hk.symm)),f.injOn⟩
  have live (i) : F i ≠ 1 := fun h => constant ⟨i,h⟩
  by_cases injective : Function.Injective F
  · exact ⟨univ,by simp,fun i _ => live i,injective.injOn⟩
  unfold Function.Injective at injective
  push Not at injective
  obtain ⟨i,j,h,ne⟩ := injective
  have f := HeightApolloniusGeneric.remove price many gp inj hx off ne h
  exact ⟨univ.erase i,size i,fun k _ => live k,fun _ ha _ hb =>
    f (mem_erase.mp ha).1 (mem_erase.mp hb).1⟩

theorem all {p : Fin n → Space} (price : Limited S K) (many : K < S.encard)
    (hn : 4 ≤ n) (gp : GeneralPosition p) (inj : Function.Injective p)
    (off : ∀ y ∈ S, ∀ i, y ≠ p i) :
    ∃ t : Finset (Fin n), n ≤ t.card + 1 ∧ ∀ A, Holds S A → Independent A p t := by
  obtain ⟨x,hx⟩ := Set.encard_pos.mp (lt_of_le_of_lt bot_le many)
  obtain ⟨t,size,live,sep⟩ := retain price many hn gp inj hx (off x hx)
  exact ⟨t,size,fun _ h => independent hx off live sep h⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusIndependent
