import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRoute

/-! # A full field estimate along one lift and at its limiting positions

The norm estimate is strict on every regular part, even at time zero.
It extends weakly to every off-site point in the closure. The same
depth works for arbitrary heights in the specified direction.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRouteNorm

open Electrostatics RayTrace RayAngle RaySurface RayTube RayIntegral FlowMark
open JointThresholdDomain Resolution.SplitScale Set MeasureTheory
open scoped ENNReal Classical
open Filter Topology JointRoute

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {a : Plane}
  {x y c : Space} {u : unitInterval}

omit [NeZero n] in
theorem size (inside : a ∈ RayBudget.square) (cp : 0 < c 0) (ea : angle c = a)
    (h : (u,y) ∈ route p q x c) : ‖field p q y‖ ≤ 2 * field p q y 0 := by
  have eq : field p q y = ((u:ℝ) * c 0) • dir a := by
    rw [FlowLift.signed h,mul_smul,← ea,← RayAngle.recover cp.ne']
  have pos := mul_nonneg u.property.1 cp.le
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg pos]
  have e : (((u:ℝ) * c 0) • dir a) 0 = (u:ℝ) * c 0 := by simp [dir]
  rw [e,mul_comm 2]
  exact mul_le_mul_of_nonneg_left (RayRows.narrow inside) pos

theorem strict (inside : a ∈ RayBudget.square) (s : stays p q d a x)
    (cp : 0 < c 0) (ea : angle c = a) (h : (u,y) ∈ route p q x c) :
    2^d * ‖field p q y‖ < gap p y * Conditioned.slope p q y := by
  have t := mul_lt_mul_of_pos_left (s c cp ea _ _ h) (by norm_num : (0:ℝ) < 2)
  have w := mul_lt_mul_of_pos_left ((size inside cp ea h).trans_lt t)
    (by positivity : (0:ℝ) < 2^d)
  refine w.trans_eq ?_
  rw [pow_succ]
  field_simp

theorem limit (inside : a ∈ RayBudget.square) (s : stays p q d a x)
    (cp : 0 < c 0) (ea : angle c = a) (h : (u,y) ∈ closure (route p q x c))
    (off : ∀ i, y ≠ p i) :
    2^d * ‖field p q y‖ ≤ gap p y * Conditioned.slope p q y := by
  have cs : ContinuousAt (Conditioned.slope p q) y := by
    unfold Conditioned.slope
    fun_prop (disch := exact pow_ne_zero _ (dist_ne_zero.mpr (off _)))
  have ct : ContinuousAt (fun z => 2^d * ‖field p q z‖ - gap p z * Conditioned.slope p q z) y :=
    (continuousAt_const.mul (analyticAt_field off q).continuousAt.norm).sub
      ((RayLayers.gap_cont p).continuousAt.mul cs)
  have cont := ct.comp (x := ((u,y) : RayTube.Point)) (f := Prod.snd) continuousAt_snd
  by_contra! big
  obtain ⟨⟨v,z⟩,hz,err⟩ := ((mem_closure_iff_frequently.mp h).and_eventually
    (cont.eventually (lt_mem_nhds (sub_pos.mpr big)))).exists
  exact (strict inside s cp ea hz).not_ge (sub_pos.mp err).le

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRouteNorm
