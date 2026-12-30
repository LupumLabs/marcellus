import Max.Hypotheses.PolyMax.Scratch.SignSpread.Escape

/-! # Exact alternatives for loss under a single reversal

For distinct sites with nonzero starting strengths, an initial
regular solution fails to continue precisely when its own regular
component has at least one of the following limits. It meets a singular
equilibrium, approaches the reversed site at zero strength, or goes to
infinity at zero total charge. The last two alternatives include actual
approach along that component. Merely crossing a charge hyperplane is
insufficient.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Obstacle

open Set Topology Filter Electrostatics Challenge Graph Transport Component Escape

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {i : Fin n}
  {z : unitInterval × Space}

theorem closed (h : Nondegenerate p q x) (limit : z ∈ closure (arc h i))
    (reg : Nondegenerate p (move q i z.1) z.2) : z ∈ arc h i := by
  let y : solutions p (move q i) := ⟨z,reg⟩
  refine ⟨y,?_,rfl⟩
  exact (IsInducing.subtypeVal.isClosed_iff'.mp isClosed_connectedComponent) y limit

theorem away (h : Nondegenerate p q x) (limit : z ∈ closure (arc h i))
    (off : ∀ j, z.2 ≠ p j) : Equilibrium p (move q i z.1) z.2 := by
  refine ⟨off,?_⟩
  have c : Continuous (fun y : unitInterval × Space => (move q i y.1,y.2)) :=
    ((continuous q i).comp continuous_fst).prodMk continuous_snd
  have eq : ContinuousAt (fun y : unitInterval × Space => field p (move q i y.1) y.2) z :=
    (smooth (move q i z.1) off).continuousAt.comp
      (f := fun y : unitInterval × Space => (move q i y.1,y.2)) (c.continuousAt (x := z))
  by_contra bad
  have nz := (eq.ne_iff_eventually_ne continuousAt_const).mp bad
  obtain ⟨y,hy,ne⟩ := ((mem_closure_iff_frequently.mp limit).and_eventually nz).exists
  exact ne (Component.member h i hy).1.2

theorem pole (h : Nondegenerate p q x) (inj : Function.Injective p)
    (active : ∀ j, q j ≠ 0) (limit : z ∈ closure (arc h i))
    {j : Fin n} (hit : z.2 = p j) : j = i ∧ (z.1 : ℝ) = 1/2 := by
  have zero : move q i z.1 j = 0 := by
    by_contra nz
    have c : Continuous (fun y : unitInterval × Space => ((p,move q i y.1),y.2)) :=
      (continuous_const.prodMk ((continuous q i).comp continuous_fst)).prodMk continuous_snd
    have no := joint_pole inj j nz
    rw [← hit] at no
    obtain ⟨y,hy,excl⟩ := ((mem_closure_iff_frequently.mp limit).and_eventually
      ((c.continuousAt (x := z)).eventually no)).exists
    exact excl (Component.member h i hy).1
  by_cases eq : j = i
  · subst j
    rw [move,Function.update_self] at zero
    exact ⟨rfl,by linarith [(mul_eq_zero.mp zero).resolve_right (active i)]⟩
  rw [move,Function.update_of_ne eq] at zero
  exact (active _ zero).elim

def Singular (h : Nondegenerate p q x) (i : Fin n) : Prop :=
  ∃ z ∈ closure (arc h i), Equilibrium p (move q i z.1) z.2 ∧
    ¬ Function.Bijective (fderiv ℝ (field p (move q i z.1)) z.2)

def Collision (h : Nondegenerate p q x) (i : Fin n) : Prop :=
  ∃ t : unitInterval, (t : ℝ) = 1/2 ∧ (t,p i) ∈ closure (arc h i)

def Infinity (h : Nondegenerate p q x) (i : Fin n) : Prop :=
  ∃ t, (∑ j, move q i t j) = 0 ∧ Far (arc h i) t

theorem classify (h : Nondegenerate p q x) (inj : Function.Injective p)
    (active : ∀ j, q j ≠ 0) (i : Fin n) :
    ¬ Carries p q i x ↔ Singular h i ∨ Collision h i ∨ Infinity h i := by
  rw [obstruction h i]
  constructor
  · intro bad
    rcases Escape.boundary bad with ⟨z,cl,out⟩ | ⟨t,far⟩
    · by_cases off : ∀ j, z.2 ≠ p j
      · have root := away h cl off
        exact .inl ⟨z,cl,root,fun bij => out (closed h cl ⟨root,bij⟩)⟩
      push Not at off
      obtain ⟨j,hit⟩ := off
      obtain ⟨rfl,eq⟩ := pole h inj active cl hit
      exact .inr (.inl ⟨z.1,eq,by rwa [← hit,Prod.mk.eta]⟩)
    exact .inr (.inr ⟨t,neutral h far,far⟩)
  rintro (⟨z,cl,_,sing⟩ | ⟨t,_,hit⟩ | ⟨t,_,far⟩) cp
  · exact sing (Component.member h i ((closure_minimal Subset.rfl cp.isClosed) cl)).2
  · have root := Component.member h i ((closure_minimal Subset.rfl cp.isClosed) hit)
    exact root.1.1 i rfl
  exact far_noncompact far cp

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Obstacle
