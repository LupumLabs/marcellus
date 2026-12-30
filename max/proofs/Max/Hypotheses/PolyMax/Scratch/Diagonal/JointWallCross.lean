import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWallArea
import Max.Hypotheses.PolyMax.Scratch.Diagonal.FlowCrossing

/-! # Crossing a finite list of weak inequalities along a regular lift

Only the tests that are nonzero somewhere off the sites enter the
maximum. At a zero of that maximum some live test vanishes
with all inequalities still satisfied. This also handles ties and
identically vanishing tests. The argument needs no transversality.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWallCross

open Electrostatics Level RayTube RayTrace RayChart JointWall JointWallArea
open Set Filter Topology
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x z c : Space} {u : unitInterval}

theorem positive (cp : 0 < c 0) (h : (u,z) ∈ route p q x c) (ne : z ≠ x) :
    0 < field p q z 0 := by
  have hp : 0 < (u:ℝ) := by
    apply lt_of_le_of_ne u.property.1
    intro eq
    have zero : u = 0 := Subtype.ext eq.symm
    subst u
    have self : ((0:unitInterval),z) ∈ route p q z c :=
      mem_connectedComponentIn (show ((0:unitInterval),z) ∈ locus p q (path c) from
        FlowCrossing.regular h)
    exact ne (FlowLift.same cp self h)
  rw [FlowLift.signed h,PiLp.smul_apply,smul_eq_mul]
  exact mul_pos hp cp

theorem hit {ι : Type} [Fintype ι] (w : ι → Wall)
    (cp : 0 < c 0) (h : (u,z) ∈ route p q x c)
    (start : ¬ ∀ i, value p q (w i) x ≤ 0) (stop : ∀ i, value p q (w i) z ≤ 0) :
    ∃ v y i, (v,y) ∈ route p q x c ∧ y ∈ JointLimited.Above p q ∧ Live p q (w i) ∧
      value p q (w i) y = 0 ∧ ∀ j, value p q (w j) y ≤ 0 := by
  have first : ((0:unitInterval),x) ∈ route p q x c :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨_,h⟩)
  have away {v y} (r : (v,y) ∈ route p q x c) : y ∈ (range p)ᶜ :=
    fun ⟨i,e⟩ => (FlowCrossing.regular r).off i e.symm
  let s := Finset.univ.filter fun i => Live p q (w i)
  obtain ⟨i,hi⟩ := not_forall.mp start
  have top : i ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,x,away first,(lt_of_not_ge hi).ne'⟩
  have ne : s.Nonempty := ⟨i,top⟩
  let f (j : ι) (t : Point) := value p q (w j) t.2
  let m (t : Point) := s.sup' ne (f · t)
  have ct : ContinuousOn m (route p q x c) := by
    apply ContinuousOn.finset_sup'_apply (f := f) ne
    rintro j _ ⟨v,y⟩ hy
    exact (((JointWall.analytic p q (w j) _ (away hy)).continuousAt).comp
      (x := (v,y)) (f := Prod.snd) continuousAt_snd).continuousWithinAt
  have big : 0 < m (0,x) :=
    lt_of_lt_of_le (lt_of_not_ge hi) (Finset.le_sup' (f · (0,x)) top)
  have low : m (u,z) ≤ 0 := Finset.sup'_le ne _ fun j _ => stop j
  obtain ⟨⟨v,y⟩,hy,eq⟩ := isPreconnected_connectedComponentIn.intermediate_value h first ct
    (show (0:ℝ) ∈ Icc (m (u,z)) (m (0,x)) from ⟨low,big.le⟩)
  obtain ⟨j,hj,high⟩ := Finset.exists_mem_eq_sup' ne (f · (v,y))
  have all (k) : value p q (w k) y ≤ 0 := by
    by_contra! bad
    have mem : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,away hy,bad.ne'⟩
    exact bad.not_ge ((Finset.le_sup' (f · (v,y)) mem).trans_eq eq)
  have ny : y ≠ x := by rintro rfl; exact start all
  exact ⟨v,y,j,hy,⟨(FlowCrossing.regular hy).off,positive cp hy ny⟩,
    (Finset.mem_filter.mp hj).2,high.symm.trans eq,all⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWallCross
