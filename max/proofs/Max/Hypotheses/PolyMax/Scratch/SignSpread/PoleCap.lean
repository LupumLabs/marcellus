import Max.Hypotheses.PolyMax.Scratch.SignSpread.Pole

/-! # At most one incoming root at a disappearing site

No bound on the speed of a trajectory is needed. A nonzero background
field gives a unique graph near the collision. The comparison is
between initial regular components and does not require the whole
family of equilibria to be regular.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.PoleCap

open Set Topology Filter Electrostatics Transport Component Graph Pole Obstacle

set_option autoImplicit false
noncomputable section


variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n} {x y : Space}
  {t : unitInterval}

def origin (z : solutions p (move q i)) := z.val.2 - p i

theorem single (inj : Function.Injective p) (nz : bg p q i 0 ≠ 0) (half : (t : ℝ) = 1/2) :
    Window.Single time (origin (p := p) (q := q) (i := i)) t := by
  have vanish : move q i t i = 0 := by rw [move,Function.update_self,half]; ring
  have c : Continuous (fun u => move q i u i) := (continuous_apply i).comp (continuous q i)
  have ca : ContinuousAt (fun u => sigma (move q i u i)) t :=
    (show ContinuousAt sigma (move q i t i) by rw [vanish]; exact sigma_cont).comp
      (f := fun u => move q i u i) c.continuousAt
  apply Window.implicit (F := equation p q i) ca
  · rw [vanish,sigma_zero]
    exact Pole.smooth inj nz
  · simp [vanish,sigma_zero,equation]
  · have eq : equation p q i 0 = id := by funext v; simp [equation]
    rw [vanish,sigma_zero,eq,fderiv_id]
    exact Function.bijective_id
  filter_upwards [((regular inj q i).continuousAt.ne_iff_eventually_ne
    continuousAt_const).mp nz] with v hv
  rintro u rfl
  exact solves (show Nondegenerate p (move q i (time u)) u.val.2 from u.property).1 hv

theorem touch (h : Nondegenerate p q x) (cl : (t,p i) ∈ closure (arc h i)) :
    Window.Touch time origin (base h i) t := by
  let f (z : unitInterval × Space) := (z.1,z.2 - p i)
  have c : Continuous f := continuous_fst.prodMk (continuous_snd.sub continuous_const)
  have hit : f (t,p i) ∈ closure (f '' arc h i) :=
    image_closure_subset_closure_image c ⟨_,cl,rfl⟩
  rw [show f (t,p i) = (t,0) by simp [f],arc,image_image] at hit
  exact hit

theorem one (inj : Function.Injective p) (nz : bg p q i 0 ≠ 0)
    {hx : Nondegenerate p q x} {hy : Nondegenerate p q y}
    (a : Collision hx i) (b : Collision hy i) : x = y := by
  obtain ⟨t,half,cl⟩ := a
  obtain ⟨s,half',cl'⟩ := b
  have eq : t = s := Subtype.ext (half.trans half'.symm)
  subst s
  have c : Continuous (origin (p := p) (q := q) (i := i)) :=
    continuous_subtype_val.snd.sub continuous_const
  have unique : ∀ u v : solutions p (move q i), time u = time v →
      origin u = origin v → u = v := by
    intro u v first second
    exact Subtype.ext (Prod.ext first (sub_left_inj.mp second))
  have same := Window.one (chart (p := p) (continuous q i)) c unique (single inj nz half)
    rfl rfl (touch hx cl) (touch hy cl')
  exact congrArg (fun z => z.val.2) same

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.PoleCap
