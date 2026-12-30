import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterZone
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeExtend

/-! # Openness at every exact model jet

Fixing one level suffices for simultaneous perturbations of all
positions, strengths and the spatial argument. In particular, all
critical positions near the reference point enter the paid region,
even if the perturbed reference point is regular.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterTest

open Electrostatics Conditioned Resolution Resolution.SplitScale Resolution.BranchCuspImplicit
open RayExposeFrame RayExposeBall RayExposeExtend RayClusterZone
open Metric Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {M : Model}

theorem gap_cont (n : ℕ) [NeZero n] :
    Continuous (fun a : Input n × Space => gap a.1.1 a.2) := by
  have h := Continuous.finset_inf'
    (f := fun i (a : Input n × Space) => dist a.2 (a.1.1 i)) Finset.univ_nonempty
    (fun i _ => continuous_snd.dist ((continuous_apply i).comp continuous_fst.fst))
  convert h using 1
  funext a
  rw [Finset.inf'_apply]
  rfl

omit [NeZero n] in
theorem slope_cont (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) :
    ContinuousAt (fun a : Input n × Space => slope a.1.1 a.1.2 a.2) ((p,q),x) := by
  refine tendsto_finsetSum
    (f := fun (i : Fin n) (a : Input n × Space) => |a.1.2 i| / dist a.2 (a.1.1 i)^3)
    (x := 𝓝 ((p,q),x)) (a := fun i => |q i| / dist x (p i)^3) Finset.univ ?_
  intro i _
  have d : Continuous (fun a : Input n × Space => dist a.2 (a.1.1 i)) :=
    continuous_snd.dist ((continuous_apply i).comp continuous_fst.fst)
  have k : Continuous (fun a : Input n × Space => |a.1.2 i|) :=
    ((continuous_apply i).comp continuous_fst.snd).abs
  exact (k.continuousAt.div (d.pow 3).continuousAt
    (pow_ne_zero _ (dist_ne_zero.mpr (off i)))).tendsto

theorem level (C : ℝ) (M : Model) (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) :
    ∃ L : ℕ, slope p q x < 2^L * (M.α * ‖M.A‖) ∧
      4*C*slope p q x < 2^L * (gap p x * M.b) := by
  have div := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  exact ((div.atTop_mul_const (mul_pos M.aperture M.live) |>.eventually
      (eventually_gt_atTop (slope p q x))).and
    ((div.atTop_mul_const (mul_pos (gap_pos off) M.pos)).eventually
      (eventually_gt_atTop (4*C*slope p q x)))).exists

theorem stable (C : ℝ) (off : ∀ i, x ≠ p i)
    (first : J p q x = M.A) (second : H p q x = M.K) :
    ∃ L : ℕ, ∀ᶠ a : Input n × Space in 𝓝 ((p,q),x),
      Fits a.1.1 a.1.2 a.2 L C M := by
  obtain ⟨L,low,high⟩ := level C M off q
  refine ⟨L,?_⟩
  have d := step (k := 2) (smooth off q)
  have e := step (k := 1) d
  have cj : ContinuousAt (fun a : Input n × Space => J a.1.1 a.1.2 a.2) ((p,q),x) :=
    d.continuousAt
  have ch : ContinuousAt (fun a : Input n × Space => H a.1.1 a.1.2 a.2) ((p,q),x) :=
    e.continuousAt
  have lo := (continuousAt_const.mul (cj.sub continuousAt_const).norm).eventually
    (gt_mem_nhds (show 4 * ‖J p q x - M.A‖ < M.α * ‖M.A‖ by
      simpa [first] using mul_pos M.aperture M.live))
  have hi := ch.eventually (ball_mem_nhds (H p q x)
    (div_pos M.pos (show (0:ℝ) < 4 by norm_num)))
  have cs := slope_cont off q
  have wide := cs.eventually (gt_mem_nhds low)
  have hg := (continuousAt_const.mul cs).eventually_lt
    (continuousAt_const.mul ((gap_cont n).continuousAt.mul continuousAt_const)) high
  filter_upwards [lo,hi,wide,hg] with a j h b v
  have norm : ‖H a.1.1 a.1.2 a.2 - M.K‖ < M.b / 4 := by
    rw [← second]
    rw [dist_eq_norm (H a.1.1 a.1.2 a.2) (H p q x)] at h
    exact h
  exact ⟨j.le,by linarith only [norm],b.le,v.le⟩

theorem uniform (C : ℝ) (off : ∀ i, x ≠ p i)
    (first : J p q x = M.A) (second : H p q x = M.K) :
    ∃ (L : ℕ) (r : ℝ), 0 < r ∧ ∀ᶠ t : Input n in 𝓝 (p,q),
      ∀ y ∈ closedBall x r, Discriminant.critical t.1 t.2 y → y ∈ zone t.1 t.2 L C := by
  obtain ⟨L,h⟩ := stable C off first second
  obtain ⟨r,pos,ok⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨L,r/2,half_pos pos,?_⟩
  filter_upwards [ball_mem_nhds (p,q) pos] with t ht
  intro y hy bad
  refine includes ⟨bad,M,ok (y := (t,y)) ?_⟩
  rw [Prod.dist_eq,max_lt_iff]
  exact ⟨ht,(mem_closedBall.mp hy).trans_lt (half_lt_self pos)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterTest
