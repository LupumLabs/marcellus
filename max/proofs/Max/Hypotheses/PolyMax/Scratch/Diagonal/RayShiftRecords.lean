import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftModel

/-! # Reading all shifted probes on the same neighborhood

The grid choice, denominator index and sign stay fixed. The
rational functions themselves vary with the spatial observation.
In particular the normalized rows retain the derivative of their
common denominator, including when it is an anchor component.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftRecords

open RayShiftPivot RayRationalFrame RayShiftModel RayRationalJet RayShiftNodes
open JointProbe Filter Topology Finset
open RayRationalCost (half)
open RaySeriesRecords (On near smooth)
set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a : Key n}
  {x : Space} {A : JointApprox.Model (Slot n)}

structure Records (p : Fin n → Space) (q : Fin n → ℝ) (a : Key n)
    (d : ℕ) (A : JointApprox.Model (Slot n)) : Prop where
  low : JointApprox.Low A (degree n d)
  source : ∀ i, On (half p a.1) (A.P i) (lead p q a d i)
  scale : On (half p a.1) A.G (pivot p q a)
  tests : ∀ i, On (patch p q a) (A.test i) (RayShiftModel.probe p q a i)

theorem build [NeZero n] (p : Fin n → Space) (q : Fin n → ℝ) (d : ℕ)
    (a : Key n) : ∃ A, Records p q a d A := by
  choose P plow pok using fun i => source (p := p) (q := q) (a := a) d i
  choose T tlow tok using fun i => test (p := p) (q := q) (a := a) d i
  obtain ⟨G,glow,gok⟩ := (pivot_cost (p := p) (q := q) (a := a)).raise
    ((Nat.le_add_right ..).trans (enough n d).2)
  exact ⟨⟨P,G,T⟩,⟨plow,glow,tlow⟩,pok,gok,tok⟩

theorem half_open (h : Ready p q a x) : half p a.1 ∈ 𝓝 x := by
  have c : Continuous (height p a.1) := by unfold height; fun_prop
  exact c.continuousAt.eventually (lt_mem_nhds h.cone.pos)

theorem patch_open (h : Ready p q a x) (ok : Records p q a d A) :
    patch p q a ∈ 𝓝 x :=
  inter_mem (half_open h) ((smooth ok.scale (half_open h)).continuousAt.eventually
    (lt_mem_nhds h.pos))

def bill (A : JointApprox.Model (Slot n)) (x v : Space) :=
  ∑ j, |fderiv ℝ (ratio (A.test j)) x v|

variable [NeZero n]

theorem readings (h : Ready p q a x) (ok : Records p q a d A) (i : Slot n) :
    read (A.test i).den x ≠ 0 ∧ |ratio (A.test i) x| ≤ 1 := by
  obtain ⟨live,eq⟩ := ok.tests i x ⟨h.cone.pos,h.pos⟩
  rw [eq]
  refine ⟨live,?_⟩
  rcases i with l|r
  · have b := RayShiftDecay.absolute h.cone (RayShiftGrid.small a.2.1) l
    exact b.trans (by norm_num)
  rw [RayShiftModel.probe,abs_div,abs_of_pos h.pos]
  exact (div_le_one h.pos).mpr (ceiling h r)

theorem controls (h : Ready p q a x) (ok : Records p q a d A) (v : Space) (i : Slot n) :
    Bound x v (bill A x v) (RayShiftModel.probe p q a i) 1 := by
  obtain ⟨live,le⟩ := readings h ok i
  refine Bound.congr (f := ratio (A.test i)) ⟨(good live).differentiableAt one_ne_zero,le,?_⟩
    (near (ok.tests i) (patch_open h ok))
  rw [one_mul,bill]
  exact single_le_sum (f := fun i => |fderiv ℝ (ratio (A.test i)) x v|)
    (fun _ _ => abs_nonneg _) (mem_univ i)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftRecords
