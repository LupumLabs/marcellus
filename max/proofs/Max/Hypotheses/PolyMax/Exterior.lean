import Max.Hypotheses.PolyMax.Field
import Mathlib.Analysis.Normed.Module.Connected

/-! # A uniform test at infinity

Rescale the observation point to unit norm. In these coordinates
all sites converge to zero, and the compact sphere removes the direction
from the choice of the cutoff radius.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics Filter Topology Set Metric
set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι] {p : ι → Space} {q : ι → ℝ}

private theorem rescale (p : ι → Space) (q : ι → ℝ) {t : ℝ} (ht : 0 < t) (x : Space) :
    field (t • p) q (t • x) = (t^2)⁻¹ • field p q x ∧
    scale (t • p) q (t • x) = (t^2)⁻¹ * scale p q x := by
  have hd (i) : dist (t • x) ((t • p) i) = t * dist x (p i) := by
    rw [Pi.smul_apply, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.le,
      dist_eq_norm]
  have hw (i) : weight (t • p) q (t • x) i = (t^3)⁻¹ * weight p q x i := by
    rw [weight, weight, hd, mul_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  constructor
  · rw [field, field, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw, Pi.smul_apply, ← smul_sub, smul_smul, smul_smul]
    congr 1
    field_simp
  · have near : (Finset.univ.inf' Finset.univ_nonempty fun i => dist (t • x) ((t • p) i)) =
        t * (Finset.univ.inf' Finset.univ_nonempty fun i => dist x (p i)) := by
      simp only [hd]
      symm
      exact Finset.apply_inf'_eq_inf'_comp _ (fun a : ℝ => t*a)
        (fun a b => mul_min_of_nonneg _ _ ht.le)
    simp only [scale, near, hw, abs_mul, abs_of_pos (show 0 < (t^3)⁻¹ by positivity),
      ← Finset.mul_sum]
    field_simp

private theorem unit_test (p : ι → Space) (q : ι → ℝ) (τ : ℝ) {u : Space}
    (hu : ‖u‖ = 1) {V : Set ℝ} (hV : V ∈ 𝓝 (|∑ i, q i| - τ * ∑ i, |q i|)) :
    ∀ᶠ z : (((ι → Space) × (ι → ℝ)) × ℝ) × Space in 𝓝 (((p,q),0),u),
      let a := z.1.2 • z.1.1.1
      (∀ i, z.2 ≠ a i) ∧ ‖field a z.1.1.2 z.2‖ - τ * scale a z.1.1.2 z.2 ∈ V := by
  let Z := (((ι → Space) × (ι → ℝ)) × ℝ) × Space
  let b : Z := (((p,q),0),u)
  let a (z : Z) := z.1.2 • z.1.1.1
  let w (z : Z) := z.1.1.2
  have ha (i) : Continuous fun z : Z => a z i := by simp only [a, Pi.smul_apply]; fun_prop
  have hd (i) : Continuous fun z : Z => dist z.2 (a z i) := continuous_snd.dist (ha i)
  have hd0 (i) : dist b.2 (a b i) = 1 := by simp [b, a, hu]
  have hw (i) : ContinuousAt (fun z => weight (a z) (w z) z.2 i) b := by
    exact (show Continuous (fun z : Z => w z i) by unfold w; fun_prop).continuousAt.div
      ((hd i).continuousAt.pow 3) (by simp [hd0])
  have hf : ContinuousAt (fun z : Z => field (a z) (w z) z.2) b := by
    exact tendsto_finsetSum (f := fun i z => weight (a z) (w z) z.2 i • (z.2 - a z i))
      Finset.univ fun i _ => ((hw i).smul (continuousAt_snd.sub (ha i).continuousAt)).tendsto
  have hs : ContinuousAt (fun z : Z => scale (a z) (w z) z.2) b := by
    have hsum : ContinuousAt (fun z => ∑ i, |weight (a z) (w z) z.2 i|) b :=
      tendsto_finsetSum (f := fun i z => |weight (a z) (w z) z.2 i|)
        Finset.univ fun i _ => (hw i).abs.tendsto
    exact (ContinuousAt.finset_inf'_apply (x := b) (f := fun i (z : Z) => dist z.2 (a z i))
      Finset.univ_nonempty fun i _ => (hd i).continuousAt).mul hsum
  have h : ‖field (a b) (w b) b.2‖ - τ * scale (a b) (w b) b.2 =
      |∑ i, q i| - τ * ∑ i, |q i| := by
    simp [field, scale, weight, a, b, w, hu, ← Finset.sum_smul, norm_smul]
  have near := (hf.norm.sub (continuousAt_const.mul hs)).eventually
    (show ∀ᶠ v in 𝓝 (‖field (a b) (w b) b.2‖ - τ * scale (a b) (w b) b.2), v ∈ V by
      rw [h]; exact hV)
  have away : ∀ᶠ z in 𝓝 b, ∀ i, z.2 ≠ a z i :=
    eventually_all.mpr fun i => (continuousAt_snd.ne_iff_eventually_ne (ha i).continuousAt).mp
      (dist_ne_zero.mp (by rw [hd0]; exact one_ne_zero))
  exact away.and near

/-- The rescaled difference from the field threshold converges uniformly
in direction, even as the sites and strengths vary near the given data. -/
theorem exterior_test (p : ι → Space) (q : ι → ℝ) (τ : ℝ) {V : Set ℝ}
    (hV : V ∈ 𝓝 (|∑ i, q i| - τ * ∑ i, |q i|)) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ z in 𝓝 (p,q), ∀ x : Space, R < ‖x‖ →
      (∀ i, x ≠ z.1 i) ∧ ‖x‖^2 * (‖field z.1 z.2 x‖ - τ * scale z.1 z.2 x) ∈ V := by
  let G := {z : (((ι → Space) × (ι → ℝ)) × ℝ) × Space |
    let a := z.1.2 • z.1.1.1
    (∀ i, z.2 ≠ a i) ∧ ‖field a z.1.1.2 z.2‖ - τ * scale a z.1.1.2 z.2 ∈ V}
  have sub : ({((p,q),(0 : ℝ))} : Set _) ×ˢ sphere (0 : Space) 1 ⊆ interior G := by
    rintro ⟨a,u⟩ ⟨ha,hu⟩
    change a = ((p,q),0) at ha
    subst a
    rw [mem_sphere, dist_zero_right] at hu
    exact mem_interior_iff_mem_nhds.mpr (unit_test p q τ hu hV)
  obtain ⟨U,W,hU,_,base,dirs,ok⟩ := generalized_tube_lemma
    isCompact_singleton (isCompact_sphere ..) isOpen_interior sub
  obtain ⟨A,hA,T,hT,rect⟩ := mem_nhds_prod_iff.mp (hU.mem_nhds (base (mem_singleton _)))
  obtain ⟨r,hr,small⟩ := Metric.mem_nhds_iff.mp hT
  refine ⟨r⁻¹,by positivity,?_⟩
  filter_upwards [hA] with z hz
  intro x hx
  have hp : 0 < ‖x‖ := (inv_pos.mpr hr).trans hx
  let t := ‖x‖⁻¹
  have ht : 0 < t := inv_pos.mpr hp
  have ht' : t ∈ T := small (by
    rw [mem_ball, dist_zero_right, Real.norm_of_nonneg ht.le]
    exact inv_lt_of_inv_lt₀ hr hx)
  have hd : t • x ∈ sphere (0 : Space) 1 := by
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
    exact inv_mul_cancel₀ hp.ne'
  have good : ((z,t),t • x) ∈ G := interior_subset (ok ⟨rect ⟨hz,ht'⟩,dirs hd⟩)
  obtain ⟨away,h⟩ := good
  refine ⟨fun i e => away i (congrArg (t • ·) e), ?_⟩
  change ‖field (t • z.1) z.2 (t • x)‖ - τ * scale (t • z.1) z.2 (t • x) ∈ V at h
  obtain ⟨hf,hs⟩ := rescale z.1 z.2 ht x
  rw [hf, hs, norm_smul, Real.norm_of_nonneg (by positivity),
    show (t^2)⁻¹ = ‖x‖^2 by simp [t], mul_left_comm τ, ← mul_sub] at h
  exact h

/-- A nonzero total charge rules out escape, locally uniformly. -/
theorem exterior_exclusion (p : ι → Space) (total : ∑ i, q i ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ z in 𝓝 (p,q), ∀ x, Equilibrium z.1 z.2 x → ‖x‖ ≤ R := by
  obtain ⟨R,hR,near⟩ := exterior_test p q 0 (V := Ioi 0)
    (lt_mem_nhds (by simpa using abs_pos.mpr total))
  refine ⟨R,hR,near.mono fun z hz x root => le_of_not_gt fun hx => ?_⟩
  simpa [root.2] using (hz x hx).2

private theorem exterior_connected {R : ℝ} (hr : 0 < R) :
    IsPreconnected {x : Space | R < ‖x‖} := by
  let f := fun z : ℝ × Space => z.1 • z.2
  have con := isPreconnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank (by simp [Space])) (0 : Space) 1
  have eq : {x : Space | R < ‖x‖} = f '' (Ioi R ×ˢ sphere (0 : Space) 1) := by
    ext x
    constructor
    · intro hx
      have hp := hr.trans (show R < ‖x‖ from hx)
      exact ⟨(‖x‖,‖x‖⁻¹ • x),⟨hx,by
        simp [norm_smul, inv_mul_cancel₀ hp.ne']⟩,
        smul_inv_smul₀ hp.ne' x⟩
    · rintro ⟨⟨r,u⟩,⟨hr',hu⟩,rfl⟩
      rw [mem_sphere, dist_zero_right] at hu
      change R < ‖r • u‖
      rwa [norm_smul, Real.norm_of_nonneg (hr.trans hr').le, hu, mul_one]
  rw [eq]
  exact (isPreconnected_Ioi.prod con).image f (continuous_fst.smul continuous_snd).continuousOn

/-- When the total is below threshold, every sufficiently distant point
belongs to one low-field component, uniformly under small perturbations. -/
theorem exterior_component (p : ι → Space) {τ : ℝ}
    (low : |∑ i, q i| < τ * ∑ i, |q i|) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ z in 𝓝 (p,q), ∀ x : Space, R < ‖x‖ →
      {y : Space | R < ‖y‖} ⊆ connectedComponentIn (smallField z.1 z.2 τ) x := by
  obtain ⟨R,hR,near⟩ := exterior_test p q τ (gt_mem_nhds (sub_neg.mpr low))
  refine ⟨R,hR,near.mono fun z hz x hx => ?_⟩
  refine (exterior_connected hR).subset_connectedComponentIn hx ?_
  intro y hy
  obtain ⟨away,neg⟩ := hz y hy
  exact ⟨away,sub_neg.mp (neg_of_mul_neg_right neg (sq_nonneg _))⟩

end
end Max.Hypotheses.PolyMax
