import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSigned
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteTally

/-! # Subtract the through trajectories before using the index

The comparison is valid at any fixed regular time, including the
shortened endpoint when the zero label has been removed. Only the
initial and final inventories are enumerated.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteFlux

open Electrostatics Index Finset
open JointWeakDeleteRoute JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeleteSafe
open JointWeakDeleteGeneric JointWeakDeletePairs JointWeakDeleteUnbroken
open JointWeakDeleteInventory JointWeakDeleteIndex JointWeakDeleteRegion
open JointWeakDeleteSigned
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {P : Fin m → Space}
  {Q : Fin m → ℝ} {i j : Fin n} {t : unitInterval}

def created (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (t : unitInterval)
    (P : Fin m → Space) (Q : Fin m → ℝ) :=
  (JointWeakDeleteIndex.all P Q).filter fun z => ¬ ∃ x, At p q i j t x z

def removed (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (t : unitInterval) :=
  JointWeakDeleteIndex.all p q \ list p q i j t

theorem residual (r : Ready p q) (reg : Regular P Q)
    (same : field P Q = field p (w q (merge q i j) t))
    (live : ∀ x, Equilibrium p (w q (merge q i j) t) x → Equilibrium P Q x) :
    let A := created p q i j t P Q
    (JointWeakDeleteIndex.all P Q).card = A.card + (list p q i j t).card ∧
    signed P Q (JointWeakDeleteIndex.all P Q) =
      signed P Q A + signed p q (list p q i j t) := by
  obtain ⟨g,inj,on,eq,_⟩ := JointWeakDeleteTally.labels r i j t
  let G := univ.image g
  have seen (z) : z ∈ G ↔ ∃ x, At p q i j t x z := by
    rw [show G = univ.image g from rfl,mem_image]
    simpa only [mem_univ,true_and,Set.mem_range,Set.mem_setOf_eq] using Set.ext_iff.mp eq z
  have sub : G ⊆ JointWeakDeleteIndex.all P Q := by
    intro z hz
    obtain ⟨_,_,h⟩ := (seen z).mp hz
    exact (JointWeakDeletePartition.member reg).mpr (live z (JointWeakDeleteRoute.regular h).1)
  have exact : created p q i j t P Q = JointWeakDeleteIndex.all P Q \ G := by
    ext z
    rw [created,mem_filter,mem_sdiff,seen]
  have size : G.card = (list p q i j t).card := by
    rw [show G = univ.image g from rfl,card_image_of_injective _ inj,card_univ,Fintype.card_coe]
  have transfer : signed P Q G = signed p q (list p q i j t) := by
    rw [signed,show G = univ.image g from rfl,sum_image inj.injOn,signed,same]
    exact (sum_congr rfl fun u _ => (on u).2.symm).trans
      (sum_attach (list p q i j t) (fun x => orientation (jac p q x)))
  dsimp only
  rw [exact,← size,← transfer]
  exact ⟨(card_sdiff_add_card_eq_card sub).symm,(sum_sdiff sub).symm⟩

theorem account (r : Ready p q) (reg : Regular P Q)
    (same : field P Q = field p (w q (merge q i j) t))
    (live : ∀ x, Equilibrium p (w q (merge q i j) t) x → Equilibrium P Q x) (σ : Bool) :
    let A := JointWeakDeleteIndex.all p q
    let B := JointWeakDeleteIndex.all P Q
    (A.card : ℝ) + 2 * (side P Q (created p q i j t P Q) σ).card =
      B.card + 2 * (side p q (removed p q i j t) σ).card +
        sign σ * (signed P Q B - signed p q A) := by
  obtain ⟨new,snew⟩ := residual r reg same live
  have sub : list p q i j t ⊆ JointWeakDeleteIndex.all p q := filter_subset _ _
  have old := (card_sdiff_add_card_eq_card sub).symm
  have sold : signed p q (JointWeakDeleteIndex.all p q) =
      signed p q (removed p q i j t) + signed p q (list p q i j t) := (sum_sdiff sub).symm
  have regA : ∀ x ∈ removed p q i j t, Nondegenerate p q x :=
    fun x hx => r.prepared.initial _ (mem_all.mp (mem_sdiff.mp hx).1).1
  have regB : ∀ x ∈ created p q i j t P Q, Nondegenerate P Q x :=
    fun x hx => reg _ (mem_all.mp (mem_filter.mp hx).1).1
  dsimp only
  rw [JointWeakDeleteSigned.split _ regA,JointWeakDeleteSigned.split _ regB,new,snew,old,sold]
  unfold removed
  push_cast
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteFlux
