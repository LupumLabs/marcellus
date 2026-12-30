import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseLong
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBridgeEnd

/-! # The same through component in both time directions

Remove the disappearing pole using the two actual tips. The
reversed connection starts at a genuine shortened root and
solves the reverse affine transfer all the way to time one.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseThrough

open Electrostatics Set JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeleteMerge
open JointWeakDeleteSpine JointMixedContinuum JointMixedMate JointMixedLocus
open JointMixedSliceMap JointMixedRegularTest JointOrderCoord JointBridgeEnd JointDoseLong
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ}
  {i j : Fin n} {x y z : Space} {w : Point} {C : Set Point}

def turn (w : Point) : Point := (1-w.1,w.2)

theorem opposite (q Q : Fin n → ℝ) (t : ℝ) : load Q q (1-t) = load q Q t := by
  ext l
  simp only [load,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

theorem traverses (cp : IsCompact C) (pc : IsPreconnected C)
    (phys : C ⊆ graph p q Q) (a : ((0:ℝ),x) ∈ C) (b : ((1:ℝ),z) ∈ C)
    (one : ∀ u, ((0:ℝ),u) ∈ C → u = x) : Long p q Q x := by
  obtain ⟨K,sub,join⟩ := extract cp pc a b
  refine ⟨K,_,join,sub.trans phys,fun _ h => Or.inl (one _ (sub h)),_,join.last,?_⟩
  change tol 50 ≤ |(1:ℝ)|
  norm_num [tol]

theorem both (r : Ready p q) (d : Directed q i j) (h : Through p q i j x z) :
    Long p q (merge q i j) x ∧ Long p (merge q i j) q z := by
  let C := component p q i j x
  have a : ((0:ℝ),x) ∈ C := seated h.first _ _
  have b : ((1:ℝ),z) ∈ C := h.path
  have ini (v) (hv : ((0:ℝ),v) ∈ C) : v = x := by
    have tip := JointMixedCoordinates.initial r (merge q i j) (JointMixedComponent.zero hv)
    exact congrArg Prod.snd ((h.only r d hv tip).resolve_right fun e =>
      zero_ne_one (congrArg Prod.fst e))
  have fin (v) (hv : ((1:ℝ),v) ∈ C) : v = z := by
    have tip := JointMixedCoordinates.terminal r d (x := v) (connectedComponentIn_subset _ _ hv)
    exact congrArg Prod.snd ((h.only r d hv tip).resolve_left fun e =>
      one_ne_zero (congrArg Prod.fst e))
  have sub : C ⊆ graph p q (merge q i j) := by
    rintro ⟨t,v⟩ hv
    rcases (connectedComponentIn_subset _ _ hv).2 with eq|gone
    · exact eq
    have e : t = 1 := gone.1
    subst t
    rw [fin v hv]
    change Equilibrium p (load q (merge q i j) 1) z
    simpa only [load,one_smul,add_sub_cancel] using h.last
  obtain ⟨cp,_,pc⟩ := complete r d h.first
  refine ⟨traverses cp pc sub a b ini,?_⟩
  have ct : Continuous turn := (continuous_const.sub continuous_fst).prodMk continuous_snd
  apply traverses (x := z) (z := x) (cp.image ct) (pc.image turn ct.continuousOn)
  · rintro _ ⟨v,hv,rfl⟩
    change Equilibrium p (load (merge q i j) q (1-v.1)) v.2
    rw [opposite]
    exact sub hv
  · exact ⟨_,b,by simp [turn]⟩
  · exact ⟨_,a,by simp [turn]⟩
  rintro v ⟨⟨t,u⟩,hu,e⟩
  simp [turn] at e
  obtain ⟨e,rfl⟩ := e
  exact fin u (by rwa [show (1:ℝ) = t by linarith])

theorem pair (r : Ready p q) (d : Directed q i j) (h : Paired p q i j x y)
    (hw : w ∈ component p q i j x) (far : tol 50 ≤ |w.1|) :
    Long p q (merge q i j) x := by
  obtain ⟨rx,hy⟩ := ends r d h
  obtain ⟨only,sub⟩ := JointMixedComponent.exhausted r d rx (other h) hy
  exact ⟨_,_,JointOrderPhysical.minimal r d h,fun v hv => (sub v hv).2,
    fun u hu => (only u hu).imp_right fun e => Prod.ext rfl e,w,hw,far⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseThrough
