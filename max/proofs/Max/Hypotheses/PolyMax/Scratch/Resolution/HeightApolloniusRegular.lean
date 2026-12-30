import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCleared
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusProfiles

/-! # A regular root count by distinct distance profiles

With m profiles the bound is 2^m(12m+1)³ on the sample itself.
The power of two counts squarefree products of representative radii.
There is no hypothesis of algebraic independence. Further relations
could lower the dimension. No uniform separation of roots, strengths
or radii is needed. This is a bound for nondegenerate equilibria only.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRegular

open Electrostatics Diagonal.Secant HeightApolloniusCleared HeightApolloniusProfiles Finset
open scoped Classical

set_option autoImplicit false
noncomputable section

def price (m : ℕ) := 2^m * (12*m+1)^3

variable {I J T : Type*} {r : I → Space} {x : J → Space} {p : T → Space}
  {q : T → ℝ} {S : Set Space} {y : Space}

theorem sample [Fintype I] [Fintype J] [Fintype T] (h : Covers r x p)
    (inj : Function.Injective x) (root : ∀ z, Nondegenerate p q (x z)) :
    Fintype.card J ≤ price (Fintype.card I) := by
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let K (z w : J) := LinearMap.toMatrix e e (B p q (x z) (x w)).toLinearMap
  have eq (z w) : (K z w).det = (B p q (x z) (x w)).det := LinearMap.det_toMatrix ..
  have live (z) : (K z z).det ≠ 0 := (eq z z).trans_ne (regular (root z))
  have van (z w) (ne : z ≠ w) : (K z w).det = 0 :=
    (eq z w).trans (singular (root z).1 (root w).1 (inj.ne ne))
  rw [price,show 12*Fintype.card I = 3*(Fintype.card I*4) by ring]
  apply HeightApolloniusMatrix.count (p := r) (x := x) K live van (denom r x)
    (fun z => (safe h z z).ne')
  intro w i j
  have entry (z) : K z w i j = B p q (x z) (x w) (EuclideanSpace.single j 1) i := by
    simp [K,e,LinearMap.toMatrix_apply]
  simp only [entry]
  exact column h q w _ i

variable [Fintype T]

def profiles (p : T → Space) (S : Set Space) (y : Space) :=
  univ.image fun i => profile S y (p i)

theorem representatives (hy : y ∈ S) (off : ∀ z ∈ S, ∀ i, z ≠ p i) :
    ∃ r : profiles p S y → Space, Covers r (fun z : S => z.val) p := by
  have rep (g : profiles p S y) : ∃ i, profile S y (p i) = g.val := by
    obtain ⟨i,_,h⟩ := mem_image.mp g.property
    exact ⟨i,h⟩
  choose f hf using rep
  refine ⟨fun g => p (f g),fun g z => dist_pos.mpr (off _ z.property _),fun i => ?_⟩
  let g : profiles p S y := ⟨profile S y (p i),mem_image_of_mem _ (mem_univ i)⟩
  obtain ⟨c,pos,eq⟩ := (normalized hy (off _ hy i) (off _ hy (f g))).mp (hf g).symm
  exact ⟨g,c,pos,fun z => eq z z.property⟩

theorem compressed [Fintype S] (hy : y ∈ S) (roots : ∀ z ∈ S, Nondegenerate p q z) :
    Fintype.card S ≤ price (profiles p S y).card := by
  obtain ⟨r,h⟩ := representatives hy (fun z hz => (roots z hz).1.1)
  have b := sample h Subtype.val_injective (fun z => roots z z.property)
  simpa only [Fintype.card_coe] using b

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRegular
