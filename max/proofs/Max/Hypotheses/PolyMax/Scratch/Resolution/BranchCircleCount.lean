import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleWindow
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchChartDiff
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Compactness.CountablyCompact

/-! # Comparing with a moving input whose reduced curve is unsplit

Any infinite family of baseline zeros in a compact subinterval
forces the equation to vanish on the whole open interval. A
perturbation into the selected cone then costs at most k distinct
zeros, even if the new zeros or the old ones are multiple.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleCount

open BranchCircleMixed BranchCircleWindow Filter Topology Set Metric
open scoped ContDiff

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E × ℝ → ℝ}
  {a b d u : E} {r t s α ρ : ℝ} {k : ℕ}

def zeros (f : E × ℝ → ℝ) (b : E) (ρ : ℝ) := {t ∈ Icc (-ρ) ρ | f (b,t) = 0}

theorem quiet (W : Window f k a d α r) (near : b ∈ ball a r) (short : ρ < r)
    (many : (zeros f b ρ).Infinite) (ht : t ∈ Ioo (-r) r) :
    vertical f k (b,t) = 0 := by
  have an : AnalyticOnNhd ℝ (fun t => f (b,t)) (Ioo (-r) r) := by
    intro y hy
    have c : ContDiffAt ℝ ω (fun t : ℝ => (b,t)) y :=
      contDiffAt_const.prodMk contDiffAt_id
    exact ((W.smooth b near y hy).comp y c).analyticAt
  obtain ⟨z,hz,acc⟩ := isCompact_Icc.isCountablyCompact.exists_accPt_of_infinite
    (show zeros f b ρ ⊆ Icc (-ρ) ρ from fun _ h => h.1) many
  have eq := an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Ioo
    (show z ∈ Ioo (-r) r from ⟨(neg_lt_neg short).trans_le hz.1,hz.2.trans_lt short⟩)
    ((accPt_iff_frequently_nhdsNE.mp acc).mono fun _ hit => hit.2)
  have localEq : (fun y => f (b,y)) =ᶠ[𝓝 t] (0 : ℝ → ℝ) :=
    (isOpen_Ioo.eventually_mem ht).mono fun _ hy => eq hy
  rw [value (W.smooth _ near _ ht),localEq.iteratedDeriv_eq]
  simp

theorem rate (W : Window f k a d α r) (near : b ∈ ball a r)
    (shift : b+s • u ∈ ball a r) (dir : u ∈ ball d r) (short : ρ < r)
    (many : (zeros f b ρ).Infinite) (ht : t ∈ Ioo (-r) r) :
    |s| * α ≤ |iteratedDeriv k (fun y => f (b+s • u,y)) t| := by
  have le := lower W near shift dir ht
  rwa [quiet W near short many ht,sub_zero,value (W.smooth _ shift _ ht)] at le

theorem count (W : Window f k a d α r) (near : b ∈ ball a r)
    (shift : b+s • u ∈ ball a r) (dir : u ∈ ball d r) (short : ρ < r)
    (many : (zeros f b ρ).Infinite) (nz : s ≠ 0) :
    (zeros f (b+s • u) ρ).encard ≤ k := by
  let g := fun j y => vertical f j (b+s • u,y)
  have sub : Icc (-ρ) ρ ⊆ Ioo (-r) r := fun _ hy =>
    ⟨(neg_lt_neg short).trans_le hy.1,hy.2.trans_lt short⟩
  have chain : BranchChartDiff.Chain g (Icc (-ρ) ρ) k :=
    fun j _ _ hy => line (regular (W.smooth _ shift _ (sub hy)) j)
  apply BranchChartDiff.count ordConnected_Icc chain
  intro y hy
  have le := lower W near shift dir (sub hy)
  rw [quiet W near short many (sub hy),sub_zero] at le
  exact abs_pos.mp ((mul_pos (abs_pos.mpr nz) W.rate).trans_le le)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleCount
