import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependGeneric
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependExact

/-! # Joint reduction to rational distances and full corner rank

Full rank is open, so the rational grid approximation can retain rank eight.
At such a configuration the positive source test need only be checked on
rational sites whose distances to both observations are also rational.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependStable

open Jet Rank Dipole DependGrid DependOpen DependGeneric Exclusion Filter Topology

set_option autoImplicit false
noncomputable section

variable {a b x y : V} {T : Type*} [TopologicalSpace T] {o : T} {A X Y : T → V}

theorem cont_tangent {d : V} (h : d ≠ 0) (w : V) :
    ContinuousAt (fun z => tangent z w) d := by
  have r : ContinuousAt radius d := by unfold radius; fun_prop
  have hn := (radius_pos h).ne'
  unfold tangent dot cross outer
  fun_prop (disch := positivity)

theorem cont_source (ca : ContinuousAt A o) (cx : ContinuousAt X o) (cy : ContinuousAt Y o)
    (ax : A o ≠ X o) (ay : A o ≠ Y o) :
    ContinuousAt (fun t => source (X t) (Y t) (A t)) o :=
  ((Limits.continuous_atom (sub_ne_zero.mpr ax)).comp
    (f := fun t => A t - X t) (ca.sub cx)).prodMk
    ((Limits.continuous_atom (sub_ne_zero.mpr ay)).comp
      (f := fun t => A t - Y t) (ca.sub cy))

theorem cont_dipole (ca : ContinuousAt A o) (cx : ContinuousAt X o) (cy : ContinuousAt Y o)
    (ax : A o ≠ X o) (ay : A o ≠ Y o) (w : V) :
    ContinuousAt (fun t => dipole (X t) (Y t) (A t) w) o :=
  ((cont_tangent (sub_ne_zero.mpr ax) w).comp
    (f := fun t => A t - X t) (ca.sub cx)).prodMk
    ((cont_tangent (sub_ne_zero.mpr ay) w).comp
      (f := fun t => A t - Y t) (ca.sub cy))

theorem stable (opp : Opposite a b x y) (h : Full a b x y) :
    ∀ᶠ z : Quad in 𝓝 ((a,b),(x,y)), Full z.1.1 z.1.2 z.2.1 z.2.2 := by
  obtain ⟨_,ax,ay,bx,by'⟩ := distinct opp
  let o : Quad := ((a,b),(x,y))
  have ca : ContinuousAt (fun z : Quad => z.1.1) o := by fun_prop
  have cb : ContinuousAt (fun z : Quad => z.1.2) o := by fun_prop
  have cx : ContinuousAt (fun z : Quad => z.2.1) o := by fun_prop
  have cy : ContinuousAt (fun z : Quad => z.2.2) o := by fun_prop
  have c : ContinuousAt (fun z : Quad => rows z.2.1 z.2.2 z.1.1 z.1.2) o := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · exact cont_source ca cx cy ax ay
    · exact cont_source cb cx cy bx by'
    · exact continuousAt_const (y := Far.uniform (1,0))
    · exact continuousAt_const (y := Far.uniform (0,1))
    · exact cont_dipole ca cx cy ax ay (1,0)
    · exact cont_dipole ca cx cy ax ay (0,1)
    · exact cont_dipole cb cx cy bx by' (1,0)
    exact cont_dipole cb cx cy bx by' (0,1)
  exact c.eventually (isOpen_setOf_linearIndependent.mem_nhds h)

/-- If separation fails, there is such a failure on the full-rank rational locus. -/
theorem rational_full (h : ¬Separates) : ∃ a b x y, Failure a b x y ∧ Grid x ∧ Grid y ∧
    Good x y a ∧ Good x y b ∧ Full a b x y := by
  obtain ⟨a,b,x,y,f,hf⟩ := generic_failure h
  exact f.approx (P := Full) (stable f.opp hf)

/-- Even the charges, all positive sites and both distances from each of
them to the observations can be taken rational at full corner rank. -/
theorem rational_witness (h : ¬Separates) :
    ∃ a b x y, a ≠ b ∧ Opposite a b x y ∧ Full a b x y ∧ DependExact.Realized a b x y := by
  obtain ⟨a,b,x,y,f,hx,hy,ha,hb,hf⟩ := rational_full h
  exact ⟨a,b,x,y,f.ne,f.opp,hf,DependExact.realize f hx hy ha hb⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependStable
