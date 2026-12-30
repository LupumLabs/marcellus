import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustProjection

/-! # Two marked bipolar rays suffice for the univariate test

The four positions can be replaced by two valid, strictly straddling rays.
Both the real and rational versions retain only the generic interpolation
locus. The free slope and pointwise matrix multipliers are real in both.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustBipolar

open Jet Exclusion ModeCanonical ModeNormalize ModeRay ModeParams DependGrid DependOpen
open TrustProjection TrustPath TrustSolve Filter Topology
open WindowChart (coordRay)

set_option autoImplicit false
noncomputable section

/-- Compact interpolation variables of two marked rays. -/
def pair (a b : Ray) := (compact a,compact b)

/-- Open positivity problem on a specified set of marked rays. -/
def Criterion (allowed : Ray → Prop) : Prop :=
  ∀ a b : Ray, a.Valid → b.Valid → allowed a → allowed b → Straddles a b →
    witness (pair a b) ≠ 0 → Feasible (pair a b)

theorem necessary (h : Separates) (allowed : Ray → Prop) : Criterion allowed := by
  intro a b ha hb _ _ str nz
  obtain ⟨ne,opp⟩ := (side ha hb).mp str
  have eq : WindowChart.params 0 e a.point b.point = pair a b := by
    rw [WindowChart.params,coord ha,coord hb,pair]
  rw [← eq] at nz ⊢
  exact (TrustGeneric.fixed opp nz).mp (h _ _ _ _ ne opp)

theorem standard (h : ¬Separates) :
    ∃ a b, Failure a b 0 e ∧ witness (WindowChart.params 0 e a b) ≠ 0 := by
  obtain ⟨a,b,x,y,f,nz⟩ := TrustMove.failure h
  have xy := (distinct f.opp).1
  obtain ⟨u,v⟩ := observed xy
  have hd := Inversion.invert_ne (sub_ne_zero.mpr xy.symm)
  have bad := transport x hd f
  rw [u,v] at bad
  refine ⟨_,_,bad,?_⟩
  rw [← u,← v,WindowChart.params,invariant x hd,invariant x hd]
  exact nz

private theorem continuous : Continuous witness := by
  have c := WindowSolve.continuous_coeff.matrix_det
  unfold witness
  fun_prop

/-- Good rational marks are chosen after fixing the observations, preserving
the nonzero determinant and the three strict radial differences. -/
theorem rational_failure (h : ¬Separates) :
    ∃ a b, Failure a b 0 e ∧ Good 0 e a ∧ Good 0 e b ∧
      witness (WindowChart.params 0 e a b) ≠ 0 := by
  obtain ⟨a,b,f,nz⟩ := standard h
  obtain ⟨xy,ax,ay,bx,by'⟩ := distinct f.opp
  have freq := good_dense zero_grid unit_grid xy
  have near := f.near (o := (a,b)) (A := Prod.fst) (B := Prod.snd)
    (X := fun _ => 0) (Y := fun _ => e)
    continuousAt_fst continuousAt_snd continuousAt_const continuousAt_const
  have c : ContinuousAt (fun z : V × V => WindowChart.params 0 e z.1 z.2) (a,b) :=
    (WindowChart.cont_ray continuousAt_const continuousAt_const continuousAt_fst xy ax ay).prodMk
    (WindowChart.cont_ray continuousAt_const continuousAt_const continuousAt_snd xy bx by')
  have op := (continuous.continuousAt.comp c).eventually_ne nz
  obtain ⟨w,⟨ha,hb⟩,bad,test⟩ :=
    ((mem_closure_iff_frequently.mp ((freq.prod freq) (a,b))).and_eventually (near.and op)).exists
  exact ⟨w.1,w.2,bad,ha,hb,test⟩

theorem sufficient (h : Criterion Ray.Rat) : Separates := by
  by_contra no
  obtain ⟨a,b,f,ha,hb,nz⟩ := rational_failure no
  obtain ⟨_,ax,ay,bx,by'⟩ := distinct f.opp
  obtain ⟨va,ea⟩ := recover ax ay
  obtain ⟨vb,eb⟩ := recover bx by'
  have str : Straddles (params a) (params b) :=
    (side va vb).mpr (by rw [ea,eb]; exact ⟨f.ne,f.opp⟩)
  have eq : pair (params a) (params b) = WindowChart.params 0 e a b := by
    rw [pair,← coord va,← coord vb,ea,eb,WindowChart.params]
  apply f.fail
  apply (TrustGeneric.fixed f.opp nz).mpr
  rw [← eq] at nz ⊢
  exact h _ _ va vb (rational ha) (rational hb) str nz

theorem rational_iff : Separates ↔ Criterion Ray.Rat :=
  ⟨fun h => necessary h _,sufficient⟩

theorem real_iff : Separates ↔ Criterion (fun _ => True) := by
  refine ⟨fun h => necessary h _,?_⟩
  intro h
  exact sufficient fun a b ha hb _ _ str nz => h a b ha hb trivial trivial str nz

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustBipolar
