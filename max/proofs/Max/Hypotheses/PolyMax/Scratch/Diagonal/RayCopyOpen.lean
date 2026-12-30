import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyRegion
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeExtend

/-! # Stability of the confined ray test

The terminal count is only a compact count. Distinctness of sites is
unnecessary at this stage, so the base array can have coinciding sources
outside the compact set. The selected starts can move freely.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyOpen

open Electrostatics Level Set Metric Filter Topology RayCopyTrap RayCopyCount RayCopyRegion
open RayExposeExtend
set_option autoImplicit false
noncomputable section

abbrev Frame (n m : ℕ) := Input n × (Fin m → Space)

variable {n m k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {c : Space} {K : Set Space}

theorem away (cp : IsCompact K) (off : Away p K) :
    ∀ᶠ a in 𝓝 p, Away a K := by
  refine cp.eventually_forall_of_forall_eventually
    (P := fun a : Fin n → Space => fun x => ∀ i, x ≠ a i) ?_
  intro x hx
  refine eventually_all.mpr fun i => ?_
  exact (continuousAt_snd.ne_iff_eventually_ne
    ((continuous_apply i).comp continuous_fst).continuousAt).mp (off _ hx i)

def target (w : Input n × Space) (x : Space) := field w.1.1 w.1.2 x - w.2

theorem finish (cp : IsCompact K) (off : Away p K) (h : Finish p q c K k) :
    ∀ᶠ w in 𝓝 ((p,q),c), Finish w.1.1 w.1.2 w.2 K k := by
  have eq (w : Input n × Space) : ExteriorStability.zeros K (target w) =
      fiber w.1.1 w.1.2 w.2 K := by
    ext x
    simp [ExteriorStability.zeros,fiber,target,sub_eq_zero]
  have deriv (w : Input n × Space) (x : Space) :
      fderiv ℝ (target w) x = fderiv ℝ (field w.1.1 w.1.2) x := fderiv_sub_const _
  have sm (x) (hx : x ∈ K) :
      ContDiffAt ℝ 1 (Function.uncurry (target (n := n))) (((p,q),c),x) := by
    refine ContDiffAt.sub (f := fun w : (Input n × Space) × Space =>
      field w.1.1.1 w.1.1.2 w.2) ?_ contDiffAt_fst.snd
    exact ((smooth (off _ hx) q).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).comp
      (((p,q),c),x)
      (f := fun y : (Input n × Space) × Space => (y.1.1,y.2))
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have top (x) (hx : x ∈ ExteriorStability.zeros K (target ((p,q),c))) :=
    h.good x (by rw [eq] at hx; exact hx)
  have cut := (ExteriorStability.exact_count cp (F := target) (p := ((p,q),c))
    (fun x hx => (sm _ hx).continuousAt) (fun x hx => (top _ hx).1)
    (fun x hx => sm x hx.1) (fun x hx => by rw [deriv]; exact (top x hx).2.bij)).2
  have safe : ∀ᶠ w in 𝓝 ((p,q),c), Away w.1.1 K :=
    continuousAt_fst.fst.eventually (away cp off)
  filter_upwards [cut,safe] with w hw hw'
  simp only [eq,deriv] at hw
  refine ⟨hw.1,hw.2.1.trans_le h.bound,?_⟩
  intro x hx
  exact ⟨(hw.2.2 x hx).1,hw' _ hx.1,hx.2,(hw.2.2 x hx).2⟩

theorem shelter (cp : IsCompact K) (off : Away p K) (h : Shelter p q z c K) :
    ∀ᶠ w in 𝓝 (((p,q),z),c), Shelter w.1.1.1 w.1.1.2 w.1.2 w.2 K := by
  refine eventually_all.mpr fun j => ?_
  obtain ⟨x,r,e,init,sub,early,late⟩ := h j
  let W := (Frame n m × Space) × Space
  have ct (y) (hy : y ∈ K) : ContinuousAt
      (fun w : W => ‖field w.1.1.1.1 w.1.1.1.2 w.2‖) ((((p,q),z),c),y) :=
    ((smooth (off _ hy) q).continuousAt.comp (x := ((((p,q),z),c),y))
      (f := fun w : W => (w.1.1.1,w.2))
      (continuousAt_fst.fst.fst.prodMk_nhds continuousAt_snd)).norm
  have near : ∀ᶠ w in 𝓝 (((p,q),z),c), w.1.2 j ∈ ball x r :=
    ((continuous_apply j).comp continuous_fst.snd).continuousAt.eventually
      (isOpen_ball.mem_nhds init)
  have lo : ∀ᶠ w in 𝓝 (((p,q),z),c),
      ∀ y ∈ sphere x r, e < ‖field w.1.1.1 w.1.1.2 y‖ := by
    refine (isCompact_sphere x r).eventually_forall_of_forall_eventually ?_
    intro y hy
    exact (ct y (interior_subset (sub (sphere_subset_closedBall hy)))).eventually
      (lt_mem_nhds (early y hy))
  have hi : ∀ᶠ w in 𝓝 (((p,q),z),c), ∀ y ∈ K \ interior K,
      ‖field w.1.1.1 w.1.1.2 y‖ < e ∨ ‖w.2‖ < ‖field w.1.1.1 w.1.1.2 y‖ := by
    refine (cp.diff isOpen_interior).eventually_forall_of_forall_eventually ?_
    intro y hy
    rcases late y hy with low|big
    · exact ((ct _ hy.1).eventually (gt_mem_nhds low)).mono fun _ h => Or.inl h
    exact (continuousAt_fst.snd.norm.eventually_lt (ct _ hy.1) big).mono fun _ h => Or.inr h
  filter_upwards [near,lo,hi] with w a b d using ⟨x,r,e,a,sub,b,d⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyOpen
