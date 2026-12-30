import Max.Hypotheses.PolyMax.Challenge.Record.Birth.Basic
import Max.Hypotheses.PolyMax.Conditioned.WeakSite.Kernel

/-! # The normalized two-pole field

With c² = t / (t − qᵢ) the poles (1 − c)e and 0 balance at e.
The two terms are evaluations of the same invertible radial source.
This also identifies every bounded limiting zero, even when the
sequence has no prescribed lower bound on the distance to the poles.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Record.Birth

open Electrostatics Filter Topology
open Conditioned.WeakSite

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {e : Space}
    {i : Fin n} {t c : ℝ}

def model (t c : ℝ) (e z : Space) :=
  source t (z - (1-c) • e) - source t (c • z)

theorem diff (c : ℝ) (e : Space) : e - (1-c) • e = c • e := by
  rw [sub_smul, one_smul, sub_sub_cancel]

theorem source_smooth (t : ℝ) {z : Space} (nz : z ≠ 0) :
    ContDiffAt ℝ 1 (source t) z := by
  exact (contDiffAt_const.div ((contDiffAt_id.norm ℝ nz).pow 3)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr nz))).smul contDiffAt_id

theorem model_smooth (t : ℝ) (hc : c ≠ 0) (he : e ≠ 0) :
    ContDiffAt ℝ 1 (model t c e) e := by
  have a := smul_ne_zero hc he
  exact ((source_smooth t (show e - (1-c) • e ≠ 0 by rw [diff]; exact a)).comp e
    (contDiffAt_id.sub contDiffAt_const)).sub
    ((source_smooth t a).comp e (by fun_prop))

theorem model_bijective (ht : t ≠ 0) (hc : c ≠ 0) (hne : 1 - c ≠ 0)
    (he : e ≠ 0) :
    Function.Bijective (fderiv ℝ (model t c e) e) := by
  have a := smul_ne_zero hc he
  let D := derivative t (c • e)
  have inj : Function.Injective D := by
    change Function.Injective D.toLinearMap
    rw [← LinearMap.ker_eq_bot (f := D.toLinearMap), LinearMap.ker_eq_bot']
    intro v h
    by_contra hv
    have hpos := mul_pos (div_pos (abs_pos.mpr ht) (pow_pos (norm_pos_iff.mpr a) 3))
      (norm_pos_iff.mpr hv)
    exact (not_lt_of_ge (derivative_lower t a v))
      (by simpa only [show derivative t (c • e) v = 0 from h, norm_zero] using hpos)
  have bij : Function.Bijective D :=
    ⟨inj, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp inj⟩
  have L := (hasFDerivAt_source t (show e - (1-c) • e ≠ 0 by rw [diff]; exact a)).comp e
    ((hasFDerivAt_id (𝕜 := ℝ) e).sub_const ((1-c) • e))
  have R := (hasFDerivAt_source t a).comp e ((hasFDerivAt_id (𝕜 := ℝ) e).const_smul c)
  have eq : ⇑(fderiv ℝ (model t c e) e) = (fun z : Space => (1-c) • z) ∘ D := by
    funext v
    rw [show fderiv ℝ (model t c e) e = _ from (L.sub R).fderiv]
    simp [D, sub_smul]
  rw [eq]
  exact (MulAction.bijective₀ hne).comp bij

private theorem same_limit {α : Type*} {f : Filter α} [f.NeBot] {u v : α → Space}
    {a b : Space} (ht : t ≠ 0) (ha : a ≠ 0)
    (hu : Tendsto u f (𝓝 a)) (hv : Tendsto v f (𝓝 b))
    (small : Tendsto (fun k => source t (u k) - source t (v k)) f (𝓝 0)) :
    a = b := by
  have lim : Tendsto (fun k => source t (v k)) f (𝓝 (source t a)) := by
    simpa only [Function.comp_def, sub_sub_cancel, sub_zero] using
      (((source_smooth t ha).continuousAt.tendsto.comp hu).sub small)
  have hn : source t a ≠ 0 :=
    smul_ne_zero (div_ne_zero ht (pow_ne_zero _ (norm_ne_zero_iff.mpr ha))) ha
  have cont : ContinuousAt (inverse t) (source t a) := by
    unfold inverse
    fun_prop (disch := first | exact ht | exact norm_ne_zero_iff.mpr hn)
  have back := cont.tendsto.comp lim
  rw [inverse_source ht ha] at back
  apply tendsto_nhds_unique (f := v) _ hv
  apply back.congr'
  filter_upwards [lim.eventually_ne hn] with k hk
  exact inverse_source ht (by intro h; simp [h, source] at hk)

theorem model_limit {α : Type*} {f : Filter α} [f.NeBot] {z : α → Space}
    {u : Space} (ht : t ≠ 0) (hc : c ≠ 0) (hne : 1-c ≠ 0) (he : e ≠ 0)
    (hz : Tendsto z f (𝓝 u))
    (small : Tendsto (fun k => model t c e (z k)) f (𝓝 0)) :
    u = e := by
  have L := hz.sub (tendsto_const_nhds (x := (1-c) • e))
  have R := (tendsto_const_nhds (x := c)).smul hz
  have same : u - (1-c) • e = c • u := by
    by_cases h : u - (1-c) • e = 0
    · have hu : u ≠ 0 := by rw [sub_eq_zero.mp h]; exact smul_ne_zero hne he
      apply (same_limit ht (smul_ne_zero hc hu) R L _).symm
      simpa only [model, neg_sub, neg_zero] using small.neg
    · exact same_limit ht h L R small
  apply smul_right_injective Space hne
  change (1-c) • u = (1-c) • e
  rw [sub_smul, one_smul, ← same, sub_sub_cancel]

end
end Max.Hypotheses.PolyMax.Challenge.Record.Birth
