import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeBall

/-! # One radius while all sites and strengths vary

At any off-site centre whose two derivatives equal the model, one
closed ball works on a whole neighborhood of the physical array.
The centre may lose criticality and is kept fixed throughout.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeExtend

open Electrostatics Resolution.BranchCuspImplicit RayExposeFrame RayExposeLocal
open Metric Filter Topology

set_option autoImplicit false
noncomputable section

abbrev Input (n : ℕ) := (Fin n → Space) × (Fin n → ℝ)

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {M : Model}

theorem step {Y E : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Y → Space → E} {a : Y} {k : WithTop ℕ∞}
    (h : ContDiffAt ℝ (k+1) (Function.uncurry f) (a,x)) :
    ContDiffAt ℝ k (Function.uncurry (fun u => fderiv ℝ (f u))) (a,x) := by
  refine ContDiffAt.fderiv_succ (f := fun z : Y × Space => f z.1) (g := Prod.snd)
    ?_ contDiffAt_snd
  exact h.comp ((a,x),x)
    (f := fun z : (Y × Space) × Space => (z.1.1,z.2))
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)

theorem smooth (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) :
    ContDiffAt ℝ 3 (Function.uncurry (fun t : Input n => field t.1 t.2)) ((p,q),x) := by
  change ContDiffAt ℝ 3 (fun a : Input n × Space => field a.1.1 a.1.2 a.2) ((p,q),x)
  apply ContDiffAt.sum
  intro i _
  have c : ContDiffAt ℝ 3 (fun t : Input n × Space => t.1.1 i) ((p,q),x) :=
    (contDiff_apply ℝ Space i).contDiffAt.comp _ contDiffAt_fst.fst
  have b : ContDiffAt ℝ 3 (fun t : Input n × Space => t.1.2 i) ((p,q),x) :=
    (contDiff_apply ℝ ℝ i).contDiffAt.comp _ contDiffAt_fst.snd
  exact (b.div ((contDiffAt_snd.dist ℝ c (off i)).pow 3)
    (pow_ne_zero _ (dist_ne_zero.mpr (off i)))).smul (contDiffAt_snd.sub c)

theorem neighborhood (off : ∀ i, x ≠ p i) (first : J p q x = M.A)
    (second : H p q x = M.K) :
    ∀ᶠ a : Input n × Space in 𝓝 ((p,q),x),
      (∀ i, a.2 ≠ a.1.1 i) ∧ Close M a.1.1 a.1.2 a.2 := by
  have d := step (k := 2) (smooth off q)
  have e := step (k := 1) d
  have cj : ContinuousAt (fun a : Input n × Space => J a.1.1 a.1.2 a.2) ((p,q),x) :=
    d.continuousAt
  have ch : ContinuousAt (fun a : Input n × Space => H a.1.1 a.1.2 a.2) ((p,q),x) :=
    e.continuousAt
  have away : ∀ᶠ a : Input n × Space in 𝓝 ((p,q),x), ∀ i, a.2 ≠ a.1.1 i :=
    eventually_all.mpr fun i => (continuousAt_snd.ne_iff_eventually_ne
      ((continuous_apply i).comp continuous_fst.fst).continuousAt).mp (off i)
  have lo := (continuousAt_const.mul (cj.sub continuousAt_const).norm).eventually
    (gt_mem_nhds (show 2 * ‖J p q x - M.A‖ < M.α * ‖M.A‖ by
      simpa [first] using mul_pos M.aperture M.live))
  have hi := ch.eventually (Metric.ball_mem_nhds (H p q x) (half_pos M.pos))
  filter_upwards [away,lo,hi] with a ha lb ub
  have norm : ‖H a.1.1 a.1.2 a.2 - M.K‖ < M.b / 2 := by
    rw [← second]
    rw [dist_eq_norm (H a.1.1 a.1.2 a.2) (H p q x)] at ub
    exact ub
  exact ⟨ha,lb.le,by linarith only [norm]⟩

theorem uniform (off : ∀ i, x ≠ p i) (first : J p q x = M.A)
    (second : H p q x = M.K) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ t : Input n in 𝓝 (p,q), Region t.1 t.2 (closedBall x r) M := by
  obtain ⟨r,pos,h⟩ := Metric.eventually_nhds_iff.mp (neighborhood off first second)
  refine ⟨r/2,half_pos pos,?_⟩
  filter_upwards [Metric.ball_mem_nhds (p,q) pos] with t ht
  have both (y) (hy : y ∈ closedBall x (r/2)) :
      (∀ i, y ≠ t.1 i) ∧ Close M t.1 t.2 y := by
    apply h (y := (t,y))
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨ht,(mem_closedBall.mp hy).trans_lt (half_lt_self pos)⟩
  exact ⟨convex_closedBall ..,fun y hy => (both y hy).1,fun y hy => (both y hy).2⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeExtend
