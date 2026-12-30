import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairShield

/-! # Actual regular starts after separating the sites

First move the symmetric axial charges by t. With t positive and
fixed, separate the split pair by 2u. Both perturbations can be made
arbitrarily small. No regularity of the limiting fold is assumed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairSample

open Electrostatics Level RayExposeExtend RayPairSplit Resolution.BranchCuspImplicit
open Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {A t u : ℝ}

theorem jac (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) :
    ContinuousAt (fun a : Input n × Space => J a.1.1 a.1.2 a.2) ((p,q),x) :=
  (step (k := 2) (RayExposeExtend.smooth off q)).continuousAt

theorem along (A t : ℝ) : Continuous (data A t) :=
  (RayPairSplit.continuous A).comp (continuous_const.prodMk continuous_id)

theorem regular (A : ℝ) (tp : 0 < t) (short : t < 1/16) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), Sample (P u) (Q A t u) 0 (fun _ : Fin 1 => 0) := by
  have cj : ContinuousAt (fun u => J (P u) (Q A t u) 0) 0 :=
    (jac (off le_rfl) (Q A t 0)).comp (f := fun u => (data A t u, (0:Space)))
      ((along A t).continuousAt.prodMk continuousAt_const)
  have nz : (J (P 0) (Q A t 0) 0).det ≠ 0 := by
    rw [J,identical]
    exact (det_ne_iff_bijective _).mpr ((RayBiasSites.sample tp short).reg 0).bij
  have dc := ContinuousLinearMap.continuous_det.continuousAt.comp cj
  filter_upwards [self_mem_nhdsWithin,
    (dc.eventually_ne nz).filter_mono nhdsWithin_le_nhds] with u up det
  have h : 0 ≤ u := (show 0 < u from up).le
  exact ⟨fun _ _ _ => Subsingleton.elim ..,fun _ =>
    ⟨off h,RayPairSplit.zero A t h,(det_ne_iff_bijective _).mp det⟩⟩

theorem transfer {V : Input 6 → Prop} (h : ∀ᶠ v in 𝓝 (data A 0 0), V v) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), V (data A t u) := by
  have z : ∀ᶠ w : ℝ × ℝ in 𝓝 (0,0), V (data A w.1 w.2) :=
    (RayPairSplit.continuous A).continuousAt.eventually h
  have a : Continuous (fun t : ℝ => (t,(0:ℝ))) := continuous_id.prodMk continuous_const
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [a.continuousAt.eventually z.eventually_nhds] with t near
  have c : Continuous (fun u : ℝ => (t,u)) := continuous_const.prodMk continuous_id
  exact (c.continuousAt.eventually near).filter_mono nhdsWithin_le_nhds

structure Valid (A t u : ℝ) : Prop where
  high : 0 < A
  pos : 0 < t
  short : t < 1/16
  sep : 0 < u
  near : u < 1/8
  inj : Function.Injective (P u)
  active : ∀ i, Q A t u i ≠ 0
  net : 1 < ∑ i, Q A t u i
  sample : Sample (P u) (Q A t u) 0 (fun _ : Fin 1 => 0)

theorem actual (ap : 0 < A) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), Valid A t u := by
  have cn : Continuous (fun w : Input 6 => ∑ i, w.2 i) := by fun_prop
  have net : ∀ᶠ w in 𝓝 (data A 0 0), 1 < ∑ i, w.2 i := by
    apply cn.continuousAt.eventually (lt_mem_nhds _)
    change 1 < ∑ i, Q A 0 0 i
    rw [RayPairSplit.net]
    norm_num
  filter_upwards [self_mem_nhdsWithin,transfer net,
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16)).filter_mono nhdsWithin_le_nhds]
    with t tp mass short
  filter_upwards [self_mem_nhdsWithin,mass,regular A tp short,
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8)).filter_mono nhdsWithin_le_nhds]
    with u up hn hs near
  exact ⟨ap,tp,short,up,near,injective up,active ap short (show 0 < u from up).le,hn,hs⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairSample
