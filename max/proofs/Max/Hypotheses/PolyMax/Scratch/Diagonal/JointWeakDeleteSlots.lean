import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteHeavy

/-! # Two counts for the unresolved opposing senders

Any tested fast plane certifies all the hits in its sender-dependent
strips. Conversely, all labels that have any local certificate must
fit one common strip on a low-gain root. The latter count uses the
finite cofactor menu, with two labels allowed in the small cases.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSlots

open Electrostatics Resolution.SplitScale JointWeakDeleteCharge JointWeakDeleteFast
open JointWeakDeletePlane JointWeakDeleteStrip JointWeakDeleteCertificate
open JointMixedStar JointMixedReplacement
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n K G L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x e : Space} {c : ℝ}

def opposing (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (j : Fin n) :=
  (senders j).filter fun i => against p q i x

def paid (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (j : Fin n) :=
  (opposing p q x j).filter fun i => Checked p q i j x

def missed (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (j : Fin n)
    (G L : ℕ) (e : Space) :=
  (opposing p q x j).card -
    (hits p q x j (JointWeakDeleteSlab.width p q x j G L) (opposing p q x j) e).card

def slots (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (j : Fin n) (K : ℕ) :=
  let b := fun _ : Fin n => JointWeakDeleteHeavy.width p q x K
  max 2 ((menu p q x j b).sup fun d => (hits p q x j b (opposing p q x j) d).card)

def lack (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (j : Fin n) (K : ℕ) :=
  (opposing p q x j).card - slots p q x j K

theorem split (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (j : Fin n) :
    (paid p q x j).card + (unresolved p q j x).card = (opposing p q x j).card := by
  have eq : unresolved p q j x =
      (opposing p q x j).filter fun i => ¬ Checked p q i j x := by
    ext i
    simp only [unresolved,opposing,JointWeakDeleteCensus.unpaid,Finset.mem_filter]
    tauto
  rw [eq,paid,Finset.card_filter_add_card_filter_not]

theorem upper (active : ∃ i, q i ≠ 0) (root : Nondegenerate p q x) (gain : Gain p q x G)
    (unit : ‖e‖ = 1) (fast : Plane p q x L e) (j : Fin n) :
    (unresolved p q j x).card ≤ missed p q x j G L e := by
  let b := JointWeakDeleteSlab.width p q x j G L
  have sub : hits p q x j b (opposing p q x j) e ⊆ paid p q x j :=
    fun _ hi => by
      obtain ⟨mem,h⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨mem,JointWeakDeleteSlab.checked active root gain unit fast h⟩
  have h := Finset.card_le_card sub
  change _ ≤ (opposing p q x j).card - (hits p q x j b (opposing p q x j) e).card
  have := split p q x j
  omega

theorem lower (hc : 0 ≤ c) (th : Thick p q c) (root : Nondegenerate p q x)
    (low : ¬ Gain p q x K) (j : Fin n) :
    lack p q x j K ≤ (unresolved p q j x).card := by
  obtain ⟨d,unit,all⟩ := JointWeakDeleteHeavy.strip root low
  let b := fun _ : Fin n => JointWeakDeleteHeavy.width p q x K
  have hit : paid p q x j ⊆ hits p q x j b (opposing p q x j) d :=
    fun i hi => by
      obtain ⟨mem,h⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨mem,(all j i).1 h⟩
  have bound : (hits p q x j b (opposing p q x j) d).card ≤ slots p q x j K := by
    refine (JointWeakDeleteStrip.test hc th root.1 (Finset.filter_subset ..)
      (show 2 ≤ slots p q x j K from le_max_left ..)).mpr ?_ d unit
    intro d mem
    apply le_trans _ (le_max_right _ _)
    exact Finset.le_sup (f := fun a => (hits p q x j b (opposing p q x j) a).card) mem
  have := (Finset.card_le_card hit).trans bound
  rw [lack,← split]
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSlots
