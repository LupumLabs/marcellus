import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesModel

/-! # Recovery from the rational test rows

Every measured row is differentiated in a neighborhood on which
the choice of indices and signs is fixed. Normalizing by the chosen
moment before taking the derivative retains even its full variation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesRecords

open RaySeriesFrame RayRationalFrame RaySeriesModel RayRationalJet
open JointProbe RayRationalCost Filter Topology Finset
set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a : Key n}
  {x : Space} {A : JointApprox.Model (Slot n)} {U : Set Space} {g : Space → ℝ}
  {Q : JointProbe.Quotient}

def On (U : Set Space) (Q : JointProbe.Quotient) (g : Space → ℝ) :=
  ∀ y ∈ U, read Q.den y ≠ 0 ∧ ratio Q y = g y

structure Records (p : Fin n → Space) (q : Fin n → ℝ) (a : Key n)
    (d : ℕ) (A : JointApprox.Model (Slot n)) : Prop where
  low : JointApprox.Low A (RaySeriesModel.degree n d)
  source : ∀ i, On (half p a.1) (A.P i) (lead p q a.1 d i)
  scale : On (half p a.1) A.G (pivot p q a)
  tests : ∀ i, On (patch p q a) (A.test i) (RaySeriesModel.probe p q a i)

theorem build [NeZero n] (p : Fin n → Space) (q : Fin n → ℝ) (d : ℕ)
    (a : Key n) : ∃ A, Records p q a d A := by
  choose P plow pok using fun i => RaySeriesModel.source (p := p) (q := q) (f := a.1) d i
  choose T tlow tok using fun i => test (p := p) (q := q) (a := a) d i
  obtain ⟨G,glow,gok⟩ := (pivot_cost (p := p) (q := q) (a := a)).raise
    ((Nat.le_add_right ..).trans (enough n d))
  exact ⟨⟨P,G,T⟩,⟨plow,glow,tlow⟩,pok,gok,tok⟩

theorem near (ok : On U Q g) (h : U ∈ 𝓝 x) : g =ᶠ[𝓝 x] ratio Q := by
  filter_upwards [h] with y hy
  exact (ok y hy).2.symm

theorem smooth (ok : On U Q g) (h : U ∈ 𝓝 x) : DifferentiableAt ℝ g x :=
  ((good (ok x (mem_of_mem_nhds h)).1).differentiableAt one_ne_zero).congr_of_eventuallyEq
    (near ok h)

theorem half_open (h : Ready p q a x) : half p a.1 ∈ 𝓝 x := by
  have c : Continuous (height p a.1) := by unfold height; fun_prop
  exact c.continuousAt.eventually (lt_mem_nhds h.cone.pos)

theorem patch_open (h : Ready p q a x) (ok : Records p q a d A) :
    patch p q a ∈ 𝓝 x :=
  inter_mem (half_open h) ((smooth ok.scale (half_open h)).continuousAt.eventually
    (lt_mem_nhds h.pos))

theorem readings (h : Ready p q a x) (ok : Records p q a d A) (i : Slot n) :
    read (A.test i).den x ≠ 0 ∧ |ratio (A.test i) x| ≤ 1 := by
  obtain ⟨live,eq⟩ := ok.tests i x ⟨h.cone.pos,h.pos⟩
  rw [eq]
  refine ⟨live,?_⟩
  rcases i with j|r
  · have b := inside h.cone j
    rw [RaySeriesModel.probe,abs_of_pos b.1]
    exact b.2.trans (by norm_num)
  rw [RaySeriesModel.probe,abs_div,abs_of_pos h.pos]
  exact (div_le_one h.pos).mpr (h.high r)

def bill (A : JointApprox.Model (Slot n)) (x v : Space) :=
  ∑ j, |fderiv ℝ (ratio (A.test j)) x v|

theorem controls (h : Ready p q a x) (ok : Records p q a d A) (v : Space) (i : Slot n) :
    Bound x v (bill A x v) (RaySeriesModel.probe p q a i) 1 := by
  obtain ⟨live,le⟩ := readings h ok i
  refine Bound.congr (f := ratio (A.test i)) ⟨(good live).differentiableAt one_ne_zero,le,?_⟩
    (near (ok.tests i) (patch_open h ok))
  rw [one_mul,bill]
  exact single_le_sum (f := fun i => |fderiv ℝ (ratio (A.test i)) x v|)
    (fun _ _ => abs_nonneg _) (mem_univ i)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesRecords
