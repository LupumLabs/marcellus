import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Five.Report

/-! # A generic translated path avoids the enlarged system -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Five

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open ContinuousLinearMap MeasureTheory

variable {n : ℕ} {a : Sites n} {q : Fin n → ℝ} {z : Block} {G : Profile}
  {path : ℝ → Sites n} {t : ℝ}

theorem Valid.free_row (sm : ContDiff ℝ 1 path) (hit : Valid (a+path t) q G z)
    (i : Fin n) : Function.Surjective (fun u => (D path q G (a,t,z) u).2.2 i) := by
  intro r
  obtain ⟨g,hg,dg,eq⟩ := hit.free i r
  let L : Reading n →L[ℝ] Space := (proj i).comp
    ((snd ℝ Signal (Sites n)).comp (snd ℝ ℝ (Signal × Sites n)))
  have dl := L.hasFDerivAt.comp_hasDerivAt (0:ℝ) (hit.vary sm hg dg)
  have dr : HasDerivAt (fun s : ℝ => s • r) r 0 := by
    simpa only [one_smul] using! (hasDerivAt_id' (0:ℝ)).smul_const r
  exact ⟨(0,0,deriv g 0),dl.unique (dr.congr_of_eventuallyEq (Eventually.of_forall eq))⟩

theorem Valid.norm_row (sm : ContDiff ℝ 1 path) (hit : Valid (a+path t) q G z) :
    ∃ u, (D path q G (a,t,z) u).1 ≠ 0 ∧ (D path q G (a,t,z) u).2 = 0 := by
  obtain ⟨g,hg,dg,scale⟩ := hit.radial
  have eq : (fun s => report path q G (a,t,g s)) =ᶠ[𝓝 (0:ℝ)]
      (fun s => (‖z.2.1+s • z.2.1‖^2-1,(0 : Signal × Sites n))) := by
    filter_upwards [scale] with s hs
    change (‖(g s).2.1‖^2-1,physical (a+path t) q (g s).1 (g s).2.1,
      fun i => G (g s) ((a+path t) i)) = _
    rw [hs.1,hs.2.1,funext hs.2.2,physical,hit.root.2,map_smul,hit.kernel,
      smul_zero,add_smul,one_smul]
    rfl
  have d := HasDerivAt.prodMk ((fixed_line z.2.1 z.2.1).norm_sq.sub_const 1)
    (hasDerivAt_const (0:ℝ) (0 : Signal × Sites n))
  have h := (hit.vary sm hg dg).unique (d.congr_of_eventuallyEq eq)
  refine ⟨(0,0,deriv g 0),?_⟩
  rw [h]
  simp [hit.norm]

theorem Valid.full_rank (hn : 3 ≤ n) (hq : ∀ i, q i ≠ 0)
    (sm : ContDiff ℝ 1 path) (hit : Valid (a+path t) q G z) :
    ∃ code, Function.Surjective (fderiv ℝ (lens code ∘ report path q G) (a,t,z)) := by
  have nv : z.2.1 ≠ 0 := fun e => (zero_ne_one : (0:ℝ) ≠ 1) (by simpa [e] using hit.norm)
  obtain ⟨code,onto⟩ := Five.rank hn hit.span hit.root.1 hq nv (hit.last sm)
    (hit.pair sm) hit.rank (hit.free_row sm) (hit.norm_row sm)
  refine ⟨code,?_⟩
  rw [fderiv_comp _ (lens code).differentiableAt
    ((hit.smooth_report sm).differentiableAt one_ne_zero),(lens code).fderiv]
  exact onto

theorem ae_no_valid (hn : 5 ≤ n) (hq : ∀ i, q i ≠ 0) (sm : ContDiff ℝ 1 path)
    (G : Profile) :
    ∀ᵐ a : Sites n ∂volume, ∀ t z, ¬ Valid (a+path t) q G z := by
  let F (c : Code n) := lens c ∘ report path q G
  let U (c : Code n) := {u : Input n | Valid (u.1+path u.2.1) q G u.2.2 ∧
    Function.Surjective (fderiv ℝ (F c) u)}
  have dim : Module.finrank ℝ (ℝ × Block) < Module.finrank ℝ (Selected n) := by
    norm_num [Block,Selected,Aug,Base,Space,Module.finrank_prod,Module.finrank_pi_fintype]
    omega
  have avoid (c : Code n) : ∀ᵐ a : Sites n ∂volume,
      ∀ y, (a,y) ∈ U c → F c (a,y) ≠ 0 :=
    Parametric.ae_avoid volume dim (fun u hu =>
      (lens c).contDiff.contDiffAt.comp u (hu.1.smooth_report sm)) (fun _ hu _ => hu.2)
  filter_upwards [ae_all_iff.mpr avoid] with a ha
  intro t z hit
  obtain ⟨c,rank⟩ := hit.full_rank (by omega) hq sm
  exact ha c (t,z) ⟨hit,rank⟩ ((congrArg (lens c) hit.zero_report).trans (map_zero _))

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Five
