import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentBound
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSpectrum

/-! # Assigning regular roots to nonflat representatives

A strong derivative in one direction suffices, because the physical
field derivative is symmetric and trace-free. Representatives of
occupied cells may be chosen among their assigned roots. For one ball
the centre can instead be any nonflat equilibrium, possibly singular.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentCover

open Electrostatics LiftInteger BranchChartPlane BranchSpectrum HeightMomentSum
open HeightMomentBox Finset

set_option autoImplicit false
noncomputable section

variable {n L g j b r h : ℕ} {a : Fin n → Fin 3 → ℤ} {q : Fin n → ℤ}
  {T : Finset Space} {c : Space}

def positive (n : ℕ) : Sheet.Signs n := fun _ => true

theorem same (q : Fin n → ℤ) :
    Sheet.charges (charges q) (positive n) = charges q := by
  ext
  simp [positive,Sheet.charges,Sheet.polarity]

theorem plane (live : ∃ i, q i ≠ 0) (root : Equilibrium (sites a) (charges q) c)
    (strong : ¬ Flat (sites a) (charges q) c L) :
    ∃ e B, Inverse (sites a) (charges q) c e L B := by
  obtain ⟨e,axis,gain⟩ := (alternative root.1 (charges q) L).resolve_left strong
  exact ⟨e,exists_inverse (HeightFloor.active live) root.1 axis gain⟩

variable [NeZero n]

def cell {e : Space} {B : Space →L[ℝ] Space}
    (root : Equilibrium (sites a) (charges q) c)
    (inv : Inverse (sites a) (charges q) c e L B)
    (reg : ∀ x ∈ T, Nondegenerate (sites a) (charges q) x)
    (close : ∀ x ∈ T, near (sites a) c L g x) : Chart a q where
  s := positive n
  c := c
  e := e
  B := B
  L := L
  g := g
  T := T
  root := by rw [same]; exact root
  inv := by rw [same]; exact inv
  reg := by rw [same]; exact reg
  close := close

theorem ball (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0)
    (root : Equilibrium (sites a) (charges q) c)
    (strong : ¬ Flat (sites a) (charges q) c L)
    (reg : ∀ x ∈ T, Nondegenerate (sites a) (charges q) x)
    (close : ∀ x ∈ T, near (sites a) c L g x)
    (fine : 2^j ≤ g) (price : n + Nat.clog 2 h ≤ 2*r+j) :
    T.card ≤ 18*n+87 + 2^(r+2*Nat.clog 2 n+17) := by
  obtain ⟨e,B,inv⟩ := plane live root strong
  let A (_ : Unit) := cell root inv reg close
  have bd := HeightMomentBound.count H live (A := A) (I := {()}) (b := 0)
    (by simp) (fun _ _ => fine) (by simp) price
  simpa only [sum_singleton,card_singleton,mul_one,A,cell] using bd

theorem indexed {ι : Type} [DecidableEq ι] (H : HeightData.Data a q h)
    (live : ∃ i, q i ≠ 0) (reg : ∀ x ∈ T, Nondegenerate (sites a) (charges q) x)
    (level : Space → ℕ) (strong : ∀ x ∈ T, ¬ Flat (sites a) (charges q) x (level x))
    (code : Space → ι)
    (close : ∀ x ∈ T, ∀ y ∈ T, code x = code y → near (sites a) x (level x) g y)
    (many : (T.image code).card ≤ 2^b) (fine : 2^j ≤ g)
    (price : n + Nat.clog 2 h + b ≤ 2*r+j) :
    T.card ≤ (18*n+87)*(T.image code).card + 2^(r+2*Nat.clog 2 n+17) := by
  classical
  let J := T.image code
  let U (i : ι) := T.filter fun x => code x = i
  choose z member key using fun i : J => mem_image.mp i.property
  have root (i : J) := (reg (z i) (member i)).1
  choose e B inv using fun i : J => plane live (root i) (strong _ (member i))
  have good (i : J) : ∀ y ∈ U i, Nondegenerate (sites a) (charges q) y :=
    fun y hy => reg y (mem_filter.mp hy).1
  have near' (i : J) : ∀ y ∈ U i, near (sites a) (z i) (level (z i)) g y :=
    fun y hy => close _ (member i) y (mem_filter.mp hy).1
      ((key i).trans (mem_filter.mp hy).2.symm)
  let A (i : J) := cell (root i) (inv i) (good i) (near' i)
  have disj : ((univ : Finset J) : Set J).PairwiseDisjoint (labels ∘ A) := by
    intro u _ v _ ne
    apply disjoint_left.mpr
    intro z hu hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,eq⟩ := mem_image.mp hv
    have equal : y = x := congrArg Prod.snd eq
    subst y
    exact ne (Subtype.ext ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2))
  have all := HeightMomentBound.count H live (I := univ) (A := A) disj
    (fun _ _ => fine) (b := b) (by simpa [J] using many) price
  have total : T.card = ∑ i : J, (A i).T.card := by
    change T.card = ∑ i : J, (U i).card
    rw [sum_coe_sort J (fun i => (U i).card)]
    exact card_eq_sum_card_fiberwise (f := code) fun x hx => mem_image_of_mem _ hx
  rw [card_univ,Fintype.card_coe,← total] at all
  exact all

theorem cover {ι : Type} [DecidableEq ι] (H : HeightData.Data a q h)
    (live : ∃ i, q i ≠ 0) (reg : ∀ x ∈ T, Nondegenerate (sites a) (charges q) x)
    (strong : ∀ x ∈ T, ¬ Flat (sites a) (charges q) x L)
    (code : Space → ι) (close : ∀ x ∈ T, ∀ y ∈ T, code x = code y → near (sites a) x L g y)
    (many : (T.image code).card ≤ 2^b) (fine : 2^j ≤ g)
    (price : n + Nat.clog 2 h + b ≤ 2*r+j) :
    T.card ≤ (18*n+87)*(T.image code).card + 2^(r+2*Nat.clog 2 n+17) :=
  indexed H live reg (fun _ => L) strong code close many fine price

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentCover
