import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSeal

/-! # A finite disjoint family with a single remaining component

On the old inventory even the unprotected remainder is contained
in one comparison component. Containment in the exact enlarged
comparison set is with unchanged positions and charges.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteRefine

open Electrostatics Finset
open JointWeakDeleteMerge JointWeakDeleteEnds JointWeakDeleteAdjust JointWeakDeleteTips
open JointWeakDeleteFit JointWeakDeleteRegion JointWeakDeleteSeal
open JointWeakDeleteIndex JointWeakDeletePartition
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {x y : Space} {a t : ℝ}

def cells (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (a : ℝ) :=
  ((JointWeakDeleteIndex.all p q).image (chamber p q i j a)).filter (Away p)

abbrev family (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (a : ℝ) :
    cells p q i j a → Set Space := Subtype.val

theorem recover {U : cells p q i j a} (hx : x ∈ U.val) : chamber p q i j a x = U.val := by
  obtain ⟨z,_,e⟩ := mem_image.mp (mem_filter.mp U.property).1
  rw [← e] at hx ⊢
  exact (connectedComponentIn_eq hx).symm

theorem separate (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (a : ℝ) :
    Pairwise fun k l => Disjoint (family p q i j a k) (family p q i j a l) :=
  fun _ _ ne => Set.disjoint_left.mpr fun _ hu hv =>
    ne (Subtype.ext ((recover hu).symm.trans (recover hv)))

theorem eligible (fit : Fit p q i j t a) (nz : (∑ i, q i) ≠ 0) (U : cells p q i j a) :
    Region p q p (adjust q i j a) (family p q i j a U) := by
  obtain ⟨z,_,e⟩ := mem_image.mp (mem_filter.mp U.property).1
  have clear := (mem_filter.mp U.property).2
  rw [family,← e]
  exact valid fit nz (e.symm ▸ clear)

theorem outside (fit : Fit p q i j t a) (r : Regular p q)
    (hx : x ∈ part p q (complete (family p q i j a) none)) :
    ¬ Away p (chamber p q i j a x) := by
  intro ok
  obtain ⟨all,out⟩ := mem_filter.mp hx
  let C : cells p q i j a := ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ all,ok⟩⟩
  exact out (Set.mem_iUnion.mpr ⟨C,keeps fit ((member r).mp all)⟩)

theorem same_cell (hp : Function.Injective p) (active : ∀ k, q k ≠ 0) (dir : Directed q i j)
    (fit : Fit p q i j t a) (r : Regular p q) (k : Option (cells p q i j a))
    (hx : x ∈ part p q (complete (family p q i j a) k))
    (hy : y ∈ part p q (complete (family p q i j a) k)) :
    y ∈ connectedComponentIn (zone p q (merge q i j) t) x := by
  apply sub fit
  cases k with
  | none =>
    rw [same hp active dir fit (outside fit r hx) (outside fit r hy)]
    exact keeps fit ((mem r).mp hy).2
  | some U =>
    have loc : x ∈ U.val := ((mem r).mp hx).1
    rw [recover loc]
    exact ((mem r).mp hy).1

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteRefine
