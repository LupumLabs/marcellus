import Max.Hypotheses.PolyMax.Splitting.Planar.Translated.Sites
import Max.Hypotheses.PolyMax.Splitting.Planar.Shear.Field
import Max.Hypotheses.PolyMax.Splitting.Planar.Rectangle
import Max.Hypotheses.Electrostatics.PositiveLocalization

/-! # Strict crossings in physical coordinates

Keep the entire rectangle away from the moving sites. For fixed
positions the chart and its tangent are independent of the strengths,
so strict face signs persist under arbitrary small strength changes.
-/

namespace Max.Hypotheses.PolyMax.Shear

open Electrostatics AffineSubspace Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {n K : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v : Space}

open Rectangle Germ

namespace Chart

variable {E : Submodule ℝ Space} {x : Space} (C : Chart E x v)

def safe (p : Fin n → Space) (z : ℝ × ℝ) : Prop :=
  AnalyticAt ℝ C.h z.2 ∧ ∀ j, C.point z ≠ p j

variable {k : ℕ}

theorem safe_near (off : ∀ i, x ≠ p i) (P : Profile k K) {U : Set Space} (near : U ∈ 𝓝 x)
    (b : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc (-b) b ×ˢ Icc (-1:ℝ) 1,
      C.point (zoom P t z) ∈ U ∧ C.safe (sites p K t v) (zoom P t z) := by
  refine on_compact (isCompact_Icc.prod isCompact_Icc) fun z _ => ?_
  have lim := zoom_limit P z
  have pt := C.point_tendsto.comp lim
  have an := ((continuous_snd.tendsto (0 : ℝ × ℝ)).comp lim).eventually C.analytic.eventually_analyticAt
  refine Filter.Eventually.and (pt near) (an.and ?_)
  refine eventually_all.mpr fun i => ?_
  have site := (site_limit p K v i).comp (tendsto_fst (g := 𝓝 z))
  exact (pt.sub site).eventually_ne (sub_ne_zero.mpr (off _)) |>.mono fun _ h =>
    fun eq => h (sub_eq_zero.mpr eq)

private theorem continuous_test {u : ℝ × ℝ → ℝ × ℝ} (cont : Continuous u)
    (r : Fin n → ℝ) {z : ℝ × ℝ} (good : C.safe p (u z)) :
    ContinuousAt (Function.uncurry (fun r a => C.value (field p r) (u a))) (r,z) := by
  have cu : ContinuousAt (fun a : (Fin n → ℝ) × ℝ × ℝ => u a.2) (r,z) :=
    cont.continuousAt.comp continuousAt_snd
  have pt := (C.point_analytic (z := u z) good.1).continuousAt.comp
    (x := (r,z)) (f := fun a => u a.2) cu
  have tan := (C.tangent_analytic good.1).continuousAt.comp (x := (r,z))
    (f := fun a => (u a.2).2) (continuousAt_snd.comp cu)
  have f := (contDiffAt_uncurry_field (q := r) good.2).continuousAt.comp
    (x := (r,z)) (f := fun a => (a.1,C.point (u a.2))) (continuousAt_fst.prodMk pt)
  exact (continuousAt_const.inner f).prodMk (tan.inner f)

theorem hit {A : AffineSubspace ℝ Space} (mem : x ∈ A) (dir : E = A.direction)
    (sites : ∀ j, p j ∈ A) {u : ℝ × ℝ → ℝ × ℝ} (cont : Continuous u)
    {a b : ℝ} (lt : a < b) (safe : ∀ z ∈ Icc a b ×ˢ Icc (0:ℝ) 1, C.safe p (u z))
    (opp : Opposite a b (fun z => C.value (field p q) (u z))) :
    ∀ᶠ r in 𝓝 q, ∃ z ∈ Ioo a b ×ˢ Ioo (0:ℝ) 1,
      Equilibrium p r (C.point (u z)) ∧ C.point (u z) ∈ A := by
  let F (r : Fin n → ℝ) (z : ℝ × ℝ) := C.value (field p r) (u z)
  have joint (r) : ∀ z ∈ Icc a b ×ˢ Icc (0:ℝ) 1, ContinuousAt (Function.uncurry F) (r,z) :=
    fun z hz => C.continuous_test cont r (safe z hz)
  have maps : ∀ᶠ r in 𝓝 q, ContinuousOn (F r) (Icc a b ×ˢ Icc (0:ℝ) 1) :=
    Eventually.of_forall fun r z hz =>
      ((joint r z hz).comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  filter_upwards [opp.robust (F := F) lt (joint q) maps] with r hr
  obtain ⟨z,hz,zero⟩ := hr
  exact ⟨z,hz,⟨(safe z ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩).2,
    (C.value_field_zero_iff mem dir sites r (u z)).mp zero⟩,C.point_mem mem dir _⟩

end Chart
end
end Max.Hypotheses.PolyMax.Shear
