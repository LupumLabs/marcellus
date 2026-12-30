import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionRegular
import Max.Hypotheses.PolyMax.Discrete.Dilation

/-! # A common outer radius for unbounded opposite strengths

Dilating the positions also dilates the transported moment. At
infinite distance the regularized equation on the unit sphere sees
only the nonzero net charge. No bound on total absolute charge occurs.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionExterior

open Electrostatics Challenge.Record FusionData FusionOuter Filter Topology Set Metric
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {i : Fin n}

def shrink (a : Data n) (t : ℝ) : Data n := (t • a.1,a.2.1,a.2.2.1,t • a.2.2.2)

theorem dilate {a : Data n} (h : Hit a i x) {t : ℝ} (ht : 0 < t) :
    Hit (shrink a t) i (t • x) := by
  have eq : sites (shrink a t) i = t • sites a i := by
    funext j
    cases j using Fin.cases with
    | zero => simp [sites,shrink,smul_add,smul_comm t a.2.2.1]
    | succ j => simp [sites,shrink]
  have same : load (shrink a t) i = load a i := rfl
  refine ⟨h.1,?_⟩
  rw [eq,same]
  refine ⟨fun j => (smul_right_injective Space ht.ne').ne (h.2.1 j),?_⟩
  simpa [h.2.2] using field_dilate (sites a i) (load a i) x ht 1

theorem sphere_free (mass : (∑ j, q j) ≠ 0) (i : Fin n) :
    ∀ᶠ a in 𝓝 (base 0 q), ∀ u ∈ sphere (0:Space) 1, ¬Hit a i u := by
  apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
  intro u hu
  rw [mem_sphere,dist_zero_right] at hu
  have ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have nz : total i (base 0 q) u ≠ 0 := by
    rw [initial,field]
    simpa [weight,hu,← Finset.sum_smul] using smul_ne_zero mass ne
  have sm := FusionOuter.smooth (p := 0) (x := u) (fun _ => ne) q i
  exact (sm.continuousAt.eventually_ne nz).mono fun _ h hit => h (FusionOuter.zero hit)

theorem compact (p : Fin n → Space) (mass : (∑ j, q j) ≠ 0) (i : Fin n) :
    ∃ K : Set Space, IsCompact K ∧ ∀ᶠ a in 𝓝 (base p q), ∀ x, Hit a i x → x ∈ K := by
  have c : ContinuousAt (fun z : Data n × ℝ => shrink z.1 z.2) (base p q,0) := by
    unfold shrink
    fun_prop
  have h : ∀ᶠ z in 𝓝 (base p q,(0:ℝ)), ∀ u ∈ sphere (0:Space) 1,
      ¬Hit (shrink z.1 z.2) i u :=
    c.eventually (by simpa only [base,shrink,zero_smul] using sphere_free mass i)
  obtain ⟨A,ha,V,hv,sub⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨r,rp,inside⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨closedBall 0 r⁻¹,isCompact_closedBall _ _,?_⟩
  filter_upwards [ha] with a mem x hit
  rw [mem_closedBall,dist_zero_right]
  by_contra! lt
  have xp := (inv_pos.mpr rp).trans lt
  have sm : ‖x‖⁻¹ ∈ V := by
    apply inside
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos (inv_pos.mpr xp)]
    exact (inv_lt_comm₀ xp rp).mpr lt
  have hu : ‖x‖⁻¹ • x ∈ sphere (0:Space) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr xp).le,
      inv_mul_cancel₀ xp.ne']
  exact sub (show (a,‖x‖⁻¹) ∈ A ×ˢ V from ⟨mem,sm⟩) _ hu (dilate hit (inv_pos.mpr xp))

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionExterior
