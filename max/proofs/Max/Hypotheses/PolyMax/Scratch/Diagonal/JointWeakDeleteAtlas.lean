import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteDebit

/-! # The occupied protected regions and their complement

Take every component of the comparison set meeting an old isolated
equilibrium whose closure avoids all poles. Each such component is
billed exactly once. Among original equilibria, the one extra part
consists of the pole-touching components.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteAtlas

open Electrostatics Challenge Finset
open JointWeakDeleteRegion JointWeakDeleteIndex JointWeakDeletePartition
open JointWeakDeleteDefect JointWeakDeleteTips JointWeakDeleteMerge
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n} {x y : Space}

def regions (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) :=
  ((JointWeakDeleteIndex.all p q).image (patch p q i j)).filter (Away p)

abbrev atlas (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) :
    regions p q i j → Set Space := Subtype.val

theorem locate (U : regions p q i j) : ∃ x, patch p q i j x = U.val := by
  obtain ⟨z,_,eq⟩ := mem_image.mp (mem_filter.mp U.property).1
  exact ⟨z,eq⟩

theorem recover {U : regions p q i j} (hx : x ∈ U.val) : patch p q i j x = U.val := by
  obtain ⟨z,e⟩ := locate U
  rw [← e] at hx ⊢
  exact (connectedComponentIn_eq hx).symm

theorem disjoint (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) :
    Pairwise fun a b => Disjoint (atlas p q i j a) (atlas p q i j b) :=
  fun _ _ ne => Set.disjoint_left.mpr fun _ hu hv =>
    ne (Subtype.ext ((recover hu).symm.trans (recover hv)))

theorem valid (hp : Function.Injective p) (ne : i ≠ j) (hi : q i ≠ 0)
    (nz : (∑ i, q i) ≠ 0) (U : regions p q i j) :
    Region p q p (merge q i j) (atlas p q i j U) := by
  obtain ⟨z,hz⟩ := locate U
  have clear := (mem_filter.mp U.property).2
  rw [atlas,← hz]
  exact eligible hp ne hi nz (hz.symm ▸ clear)

theorem residue (hp : Function.Injective p) (ne : i ≠ j) (hi : q i ≠ 0)
    (r : Regular p q) (hx : x ∈ part p q (complete (atlas p q i j) none)) :
    ¬ Away p (patch p q i j x) := by
  intro ok
  obtain ⟨all,out⟩ := mem_filter.mp hx
  let C : regions p q i j := ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ all,ok⟩⟩
  exact out (Set.mem_iUnion.mpr ⟨C,self hp ne hi ((member r).mp all)⟩)

theorem link (hp : Function.Injective p) (active : ∀ a, q a ≠ 0)
    (r : Regular p q) (dir : Directed q i j) (a : Option (regions p q i j))
    (hx : x ∈ part p q (complete (atlas p q i j) a))
    (hy : y ∈ part p q (complete (atlas p q i j) a)) :
    joined p q i j x y := by
  cases a with
  | none =>
    exact exceptional hp active dir ((mem r).mp hy).2
      (residue hp dir.ne (active i) r hx) (residue hp dir.ne (active i) r hy)
  | some U =>
    left
    have loc : x ∈ U.val := ((mem r).mp hx).1
    rw [recover loc]
    exact ((mem r).mp hy).1

theorem charge (hn : 2 ≤ n) (hp : Function.Injective p) (active : ∀ a, q a ≠ 0)
    (nz : (∑ a, q a) ≠ 0) (r : Regular p q) (ne : i ≠ j) :
    (JointWeakDeleteIndex.all p q).card ≤ maxCount (n-1) + 2 * cost p q (atlas p q i j) + 1 :=
  JointWeakDeleteDebit.unsigned hn hp active nz r ne (disjoint p q i j)
    (valid hp ne (active i) nz)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteAtlas
