import Max.Hypotheses.PolyMax.Parabola.Count

/-! # A shared upper root forces a kernel of the spatial Hessian -/

namespace Max.Hypotheses.PolyMax.Parabola

open Electrostatics Polynomial Set
open scoped Classical

set_option autoImplicit false
noncomputable section

open Projective.Moments Challenge Finset

variable {n : ℕ} {t c : Fin (n+1) → ℝ} {x : Space} {u : ℂ}

private theorem factors (h : (quartic x,u) ∈ Marked.contacts t c (3/2) 2) :
    ∃ w : ℂ, ∀ a : ℝ, dist x (site a)^2 = ‖(a : ℂ) - u‖^2 * ‖(a : ℂ) - w‖^2 := by
  obtain ⟨y,up,eq,_⟩ := coordinates (t 0) h.1 h.2.1 h.2.2.1
  obtain ⟨i,hit⟩ := Marked.mark_exists h up eq
  change root (t 0) (y i) = u at hit
  have fac (a : ℝ) := eval_eq_prod eq a
  simp only [eval_quartic,Fin.prod_univ_two] at fac
  fin_cases i
  · refine ⟨root (t 0) (y 1),fun a => ?_⟩
    rw [← hit]
    exact fac a
  refine ⟨root (t 0) (y 0),fun a => ?_⟩
  rw [← hit,mul_comm]
  exact fac a

/-- Off the plane every monic quadratic can be written as a directional
variation of squared distance. Here take the complementary factor. -/
private theorem direction (off : x 2 ≠ 0) (w : ℂ) :
    ∃ v : Space, v ≠ 0 ∧ ∀ a : ℝ, inner ℝ (x-site a) v = ‖(a : ℂ)-w‖^2 := by
  let v : Space := !₂[2*w.re,-1,(Complex.normSq w - x 0*(2*w.re)+x 1)/x 2]
  refine ⟨v,fun h => ?_,fun a => ?_⟩
  · have bad := congrArg (fun z : Space => z 1) h
    norm_num [v] at bad
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_ofReal]
  simp [v,site,PiLp.inner_apply,Fin.sum_univ_three,Matrix.cons_val_two]
  field_simp
  ring

private theorem kernel (h : x ∈ outside t c)
    (hit : (quartic x,u) ∈ Marked.contacts t c (3/2) 2) :
    ∃ v ≠ 0, jacobian (site ∘ t) c x v = 0 := by
  obtain ⟨w,fac⟩ := factors hit
  obtain ⟨v,ne,pair⟩ := direction h.2 w
  have root := mem_iff.mp h.1
  obtain ⟨monic,deg,pos,rows⟩ := Marked.solution hit
  have aux : Equilibrium (site ∘ t) (Marked.adjusted t c u) x :=
    mem_iff.mp ((equilibrium_iff h.2).mpr
      ⟨monic,deg,pos,fun k hk => rows k (by omega)⟩)
  let C₀ := ‖(t 0 : ℂ)-u‖^2
  have hu : 0 < u.im := hit.2.2.2.1
  have nz (a : ℝ) := norm_ne_zero_iff.mpr (Marked.off_real hu a)
  have eq (i) : 3 * c i / dist x (site (t i)) ^ 5 * inner ℝ (x-site (t i)) v =
      (3/C₀) * weight (site ∘ t) (Marked.adjusted t c u) x i := by
    have d := (dist_pos.mpr (away h.2 (t i))).ne'
    rw [pair,weight,Function.comp_apply,Marked.adjusted]
    unfold C₀
    have h₀ := nz (t 0)
    have hi := nz (t i)
    field_simp
    rw [fac]
    ring
  refine ⟨v,ne,?_⟩
  rw [jacobian_apply,sum_sub_distrib,← sum_smul]
  have z := mass_zero h.2 root
  unfold weight at z
  rw [z,zero_smul]
  simp_rw [Function.comp_apply,eq,← smul_smul]
  rw [← Finset.smul_sum]
  change 0 - (3 / C₀) • field (site ∘ t) (Marked.adjusted t c u) x = 0
  rw [aux.2,smul_zero,sub_zero]

theorem degenerate (h : x ∈ outside t c) (same : Shared t c (quartic x)) :
    ¬ HasNondegenerateHessianAt (potential c (site ∘ t)) x := by
  obtain ⟨u,hit⟩ := contact (mem_outside_iff.mp h).2 same
  obtain ⟨v,ne,zero⟩ := kernel h hit
  have away := (mem_iff.mp h.1).1
  rw [hessian_iff away,fderiv_field away]
  exact fun reg => ne (reg.1 (zero.trans (map_zero _).symm))

end
end Max.Hypotheses.PolyMax.Parabola
