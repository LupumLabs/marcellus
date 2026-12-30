import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCageSlice
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCageBalance

/-! # Account for the full regular starting inventory of the compact track

Only regularity inside the initial compact set is needed. In particular,
the labels are all the initial equilibria there, including any that are
absent from an external sample.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCageInitial

open Electrostatics Set Index JointMixedCageTrack JointMixedCageBalance JointMixedCageSlice
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {b : ℝ} {K : Set Space}

def roots (p : Fin n → Space) (q : Fin n → ℝ) (K : Set Space) :=
  K ∩ {x | Equilibrium p q x}

def regular (p : Fin n → Space) (q : Fin n → ℝ) (K : Set Space) :=
  ∀ x ∈ K, Equilibrium p q x → Nondegenerate p q x

def det (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  (fderiv ℝ (field p q) x).det

def start (Q : Fin n → ℝ) (bp : 0 < b) (i : roots p q K) : track p q Q K b :=
  ⟨(0,i.val),⟨le_rfl,bp.le⟩,i.property.1,(initial p q Q _).trans i.property.2.2⟩

theorem finite (cp : IsCompact K) (bp : 0 < b) (h : Guard p q Q K b)
    (reg : regular p q K) : (roots p q K).Finite := by
  have off : ∀ x ∈ K, ∀ i, x ≠ p i := fun x hx => (h 0 ⟨le_rfl,bp.le⟩ x hx).1
  have smooth (x) (hx : x ∈ K) : ContDiffAt ℝ 1 (field p q) x :=
    (analyticAt_field (off x hx) q).contDiffAt
  exact (LocalDegree.finite_zeros cp smooth
    (fun y hy eq => (reg y hy ⟨off y hy,eq⟩).2)).subset fun _ hx => ⟨hx.1,hx.2.2⟩

theorem balance [Fintype (roots p q K)] (cp : IsCompact K) (bp : 0 < b)
    (h : Guard p q Q K b) (reg : regular p q K) :
    Balanced (start (p := p) (q := q) (K := K) Q bp) (fun i => det p q i.val) := by
  intro U part
  let A := Finset.univ.filter fun i : roots p q K => start Q bp i ∈ U
  let T := A.image (fun i => i.val)
  have mem (x) : x ∈ T ↔ x ∈ zone U ∧ field p q x = 0 := by
    rw [show T = A.image (fun i => i.val) from rfl,Finset.mem_image]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨(accept h U (start Q bp i)).mpr (Finset.mem_filter.mp hi).2,
        i.property.2.2⟩
    rintro ⟨inside,zero⟩
    have hk : x ∈ K := interior_subset inside.1
    let i : roots p q K := ⟨x,hk,(h 0 ⟨le_rfl,bp.le⟩ x hk).1,zero⟩
    exact ⟨i,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(accept h U (start Q bp i)).mp inside⟩,rfl⟩
  have all (x) (hx : x ∈ T) : Nondegenerate p q x := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact reg _ i.property.1 i.property.2
  have sum := JointMixedCageSlice.degree cp bp h part mem all
  rw [show T = A.image (fun i => i.val) from rfl,
    Finset.sum_image Subtype.val_injective.injOn] at sum
  exact sum

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCageInitial
