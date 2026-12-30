import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalKept
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCageInitial

/-! # All signed ends of one directed transfer

Use the full original and shortened inventories. Reverse the spatial
sign on the shortened inventory. The additional point at the lost
pole has the sign of the donor.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleEnds

open Electrostatics Challenge Index SignSpread JointWeakDeleteGeneric JointWeakDeleteTips
open JointWeakDeleteMerge JointWeakDeleteSpine JointWeakDeleteFamily JointWeakDeleteIndex
open JointWeakDeleteRegion JointGlobalPartition JointMixedLocus
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {m : ℕ} {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ} {i j : Fin (m+1)}
  {x : Space}

abbrev reduced (p : Fin (m+1) → Space) (q : Fin (m+1) → ℝ) (i j : Fin (m+1)) :=
  drop p (merge q i j) i

abbrev track (p : Fin (m+1) → Space) (q : Fin (m+1) → ℝ) (i j : Fin (m+1)) :=
  ↥(surface p q (merge q i j))

abbrev old (p : Fin (m+1) → Space) (q : Fin (m+1) → ℝ) :=
  ↥(JointWeakDeleteIndex.all p q)

abbrev finalRoots (p : Fin (m+1) → Space) (q : Fin (m+1) → ℝ) (i j : Fin (m+1)) :=
  ↥(JointWeakDeleteIndex.all (reduced p q i j).1 (reduced p q i j).2)

abbrev Ends (p : Fin (m+1) → Space) (q : Fin (m+1) → ℝ) (i j : Fin (m+1)) :=
  old p q ⊕ finalRoots p q i j ⊕ Unit

theorem before (r : Ready p q) : Inventory p q (JointWeakDeleteIndex.all p q) :=
  ⟨r.prepared.inj,r.prepared.active,Or.inl r.net,
    fun _ => JointWeakDeletePartition.member r.prepared.initial,fun x hx =>
      r.prepared.initial x ((JointWeakDeletePartition.member r.prepared.initial).mp hx)⟩

theorem after (r : Ready p q) (d : Directed q i j) :
    let B := reduced p q i j
    Inventory B.1 B.2 (JointWeakDeleteIndex.all B.1 B.2) := by
  have g := JointWeakDeleteActual.legal r.prepared.inj r.prepared.active r.net d.ne
    (r.active i j) (r.endpoint i j)
  exact ⟨g.injective,g.active,Or.inl ((JointWeakDeleteOrientation.mass p q d.ne).trans_ne r.net),
    fun _ => JointWeakDeletePartition.member g.regular,fun x hx =>
      g.regular x ((JointWeakDeletePartition.member g.regular).mp hx)⟩

theorem field_eq (d : Directed q i j) :
    field (reduced p q i j).1 (reduced p q i j).2 = field p (merge q i j) := by
  funext y
  rw [field,field,Fin.sum_univ_succAbove (n := m) _ i]
  simp only [weight,zero q d.ne,zero_div,zero_smul,zero_add,reduced,drop,Function.comp_apply]

theorem finish (r : Ready p q) (d : Directed q i j) :
    Equilibrium (reduced p q i j).1 (reduced p q i j).2 x ↔ Equilibrium p (merge q i j) x := by
  constructor
  · intro h
    have eq : field p (merge q i j) x = 0 := (congrFun (field_eq d) x).symm.trans h.2
    refine ⟨fun k => ?_,eq⟩
    by_cases ki : k = i
    · subst k
      rintro rfl
      exact (r.endpoint i j).2 i (zero q d.ne) eq
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq ki
    exact h.1 l
  intro h
  exact ⟨fun k => h.1 (i.succAbove k),(congrFun (field_eq d) x).trans h.2⟩

theorem lost (r : Ready p q) (d : Directed q i j) {k} (h : merge q i j k = 0) : k = i := by
  by_contra ki
  by_cases kj : k = j
  · subst k
    rw [at_target q d.ne] at h
    exact r.active _ _ h
  exact r.prepared.active k ((unchanged q ki kj).symm.trans h)

def point (r : Ready p q) (d : Directed q i j) : Ends p q i j → track p q i j
  | .inl a => ⟨(0,a.val),JointMixedLocus.initial (((before r).zeros _).mp a.property) _⟩
  | .inr (.inl a) => ⟨(1,a.val),⟨zero_le_one,le_rfl⟩,Or.inl (by
      change Equilibrium p (load q (merge q i j) 1) a.val
      rw [load,one_smul,add_sub_cancel]
      exact (finish r d).mp (((after r d).zeros _).mp a.property))⟩
  | .inr (.inr _) =>
      ⟨(1,p i),⟨zero_le_one,le_rfl⟩,Or.inr ⟨rfl,i,rfl,zero q d.ne⟩⟩

def sign : Ends p q i j → ℝ
  | .inl a => (fderiv ℝ (field p q) a.val).det
  | .inr (.inl a) => -(fderiv ℝ (field (reduced p q i j).1 (reduced p q i j).2) a.val).det
  | .inr (.inr _) => q i

theorem nonzero (r : Ready p q) (d : Directed q i j) (e : Ends p q i j) : sign e ≠ 0 := by
  rcases e with a|a|a
  · exact (det_ne_iff_bijective _).mpr ((before r).regular _ a.property).2
  · exact neg_ne_zero.mpr ((det_ne_iff_bijective _).mpr ((after r d).regular _ a.property).2)
  exact r.prepared.active _

theorem reversed (x : ℝ) : orientation (-x) = -orientation x := by
  simp only [orientation,neg_pos,neg_neg_iff_pos,neg_sub]

theorem total (r : Ready p q) (d : Directed q i j) :
    ∑ e : Ends p q i j, orientation (sign e) = 0 := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [sign,reversed,Finset.sum_neg_distrib,Fintype.sum_unique]
  have eq := JointWeakDeleteCorrection.endpoint r d
  dsimp only [JointWeakDeleteRegion.signed] at eq
  rw [← Finset.sum_coe_sort (JointWeakDeleteIndex.all p q),← Finset.sum_coe_sort] at eq
  unfold reduced
  linarith only [eq]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleEnds
