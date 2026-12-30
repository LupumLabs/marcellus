import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeak
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointReadWall

/-! # One physical system for failure and changes of cone

The denominator is squared separately in every comparison. Cone
selection tests are part of the same conjunction, even when some
of the resulting polynomials vanish identically. The degree is
independent of both the tolerance and the cancellation depth.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakWall

open Electrostatics RayRationalFrame RayShiftPivot RayShiftGrid RayShiftModel JointWeak
open RayRationalField JointWall JointConeFace JointReadWall RayRationalBuild
open Set MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

abbrev Row (n : ℕ) := Fin (width n) × Label n × Bool
abbrev Index (n : ℕ) := Face n ⊕ Row n

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {f : Chart n} {τ : ℝ}

def excess (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) (f : Chart n) (r : Row n)
    (x : Space) :=
  pivot p q (f,r) x - τ * normalizer p q f x

variable [NeZero n]

theorem build (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) (f : Chart n) (r : Row n) :
    Build (RayRationalCost.half p f) (excess p q τ f r) (fee n + (0+n*4)) :=
  (RayShiftModel.pivot_cost (p := p) (q := q) (a := (f,r))).sub
    ((fixed τ).mul RayRationalCost.sum_cost)

def wall (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) (d : ℕ) (f : Chart n) :
    Index n → Wall
  | .inl i => face p f i
  | .inr r => JointReadWall.compare (build p q τ f r) (2^d)

def size (n : ℕ) := 2 + (fee n + (0+n*4)) + (fee n + (0+n*4))

theorem small (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) (d : ℕ) (f : Chart n)
    (i : Index n) : Low (wall p q τ d f i) (size n) := by
  have raise {w : Wall} {D : ℕ} (h : Low w D) (hi : D ≤ size n) : Low w (size n) :=
    ⟨h.1.trans hi,h.2.trans hi⟩
  rcases i with j|r
  · exact raise (JointConeFace.degree p f j) (by unfold size; omega)
  exact raise (JointReadWall.low (build p q τ f r) (2^d)) (by unfold size; omega)

omit [NeZero n] in
theorem high (hn : 0 < n) (d : ℕ) :
    size n ≤ RayShiftModel.degree n d + RayShiftModel.degree n d := by
  obtain ⟨h,g⟩ := RayShiftModel.enough n d
  unfold size
  omega

theorem row (h : Fits p f x) (r : Row n) :
    value p q (wall p q τ d f (.inr r)) x ≤ 0 ↔
      RayDial.sign r.2.2 * entry p q f (point r.1) r.2.1 x ≤ threshold p q τ d f x := by
  rw [wall,JointReadWall.valid (build ..) h.pos,excess,sub_le_iff_le_add',threshold]
  rfl

theorem all (off : ∀ i, x ≠ p i) (f : Chart n) :
    (∀ i, value p q (wall p q τ d f i) x ≤ 0) ↔ Dim p q τ d f x := by
  constructor
  · intro h
    have cone := (fitted off q f).mp fun i => h (.inl i)
    exact ⟨cone,fun j r => (both _ _).mp fun b => (row cone (j,r,b)).mp (h _)⟩
  rintro ⟨cone,big⟩ (i|r)
  · exact (fitted off q f).mpr cone i
  exact (row cone r).mpr ((both _ _).mpr (big r.1 r.2.1) _)

theorem measurable (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) (d : ℕ) :
    MeasurableSet (weak p q τ d) := by
  have eq : weak p q τ d = (range p)ᶜ ∩
      ⋃ f, ⋂ i, {x | value p q (wall p q τ d f i) x ≤ 0} := by
    ext y
    simp only [mem_inter_iff,mem_iUnion,mem_iInter,mem_setOf_eq]
    constructor
    · rintro ⟨f,h⟩
      have off (i) := dist_pos.mp (RayShiftNodes.rpos h.1 i)
      exact ⟨fun ⟨j,e⟩ => off j e.symm,f,(all off f).mpr h⟩
    rintro ⟨off,f,h⟩
    exact ⟨f,(all (fun i e => off ⟨i,e.symm⟩) f).mp h⟩
  rw [eq]
  refine (finite_range p).isClosed.measurableSet.compl.inter (MeasurableSet.iUnion fun f =>
    MeasurableSet.iInter fun i => measurableSet_le ?_ measurable_const)
  have m : Measurable (fun y => field p q y 0) :=
    (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).continuous.measurable.comp
      (RayReached.field_measurable p q)
  exact (JointProbe.continuous _).measurable.add ((JointProbe.continuous _).measurable.mul m)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakWall
