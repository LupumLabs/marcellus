import Max.Hypotheses.PolyMax.Annulus.WeakCore.Retention

/-! # Completing a retained limit on selected distance sheets -/

namespace Max.Hypotheses.PolyMax.Annulus.WeakCore

open Filter Topology ComplexRoots

set_option autoImplicit false
noncomputable section

open Lift ComplexDegree
open scoped Classical

variable {n D : ℕ} {p : Fin n → Space} {K S : Finset (Fin n)}
  {o : Fin n} {M : ℝ} {t : Fin n → ℝ} {b : Fin n → ℂ}
  {I : Type} {u : Ultrafilter I} {a : I → Fin n → ℂ} {z : I → Point n}

def Selected (S : Finset (Fin n)) (o : Fin n) (t : Fin n → ℝ) (w : Point n) : Prop :=
  ∀ i, i ∉ S → t i < (ratio o i w).re

theorem Selected.away {w : Point n} (h : Selected S o t w) :
    ∀ i, i ∉ S → t i ≤ ‖ratio o i w‖ :=
  fun i hi => (h i hi).le.trans (Complex.re_le_norm _)

private theorem bounded_limit {g : I → ℂ} {B : ℝ} (le : ∀ᶠ r in u, ‖g r‖ ≤ B) :
    ∃ y, Tendsto g u (𝓝 y) := by
  have sub : ((u.map g : Ultrafilter ℂ) : Filter ℂ) ≤ 𝓟 (Metric.closedBall 0 B) := by
    apply le_principal_iff.mpr
    change ∀ᶠ r in u, g r ∈ Metric.closedBall 0 B
    simpa [Metric.mem_closedBall] using le
  obtain ⟨y,_,lim⟩ := (isCompact_closedBall (0 : ℂ) B).ultrafilter_le_nhds (u.map g) sub
  exact ⟨y,lim⟩

private theorem complete_limit (ho : o ∈ S) (pt : ∀ i, 0 < t i)
    (sel : ∀ᶠ r in u, Selected S o t (z r))
    {w : Point S.card} (lim : Tendsto (fun r => project S (z r)) u (𝓝 w)) :
    ∃ y, Tendsto z u (𝓝 y) ∧ project S y = w := by
  have retained (i) (hi : i ∈ S) : ∃ x, Tendsto (fun r => z r (.inr i)) u (𝓝 x) := by
    obtain ⟨j,rfl⟩ := labels_hit hi
    exact ⟨_,tendsto_pi_nhds.mp lim (.inr j)⟩
  obtain ⟨x,hx⟩ := retained o ho
  have coord (j : Coord n) : ∃ v, Tendsto (fun r => z r j) u (𝓝 v) := by
    cases j with
    | inl k => exact ⟨_,tendsto_pi_nhds.mp lim (.inl k)⟩
    | inr i =>
      by_cases hi : i ∈ S
      · exact retained i hi
      apply bounded_limit (B := (‖x‖+1) / t i)
      filter_upwards [sel,hx.norm.eventually (gt_mem_nhds (lt_add_one ‖x‖))] with r hr small
      have le := hr.away i hi
      unfold ratio at le
      rw [norm_div] at le
      by_cases zero : z r (.inr i) = 0
      · rw [zero,norm_zero]; exact div_nonneg (by positivity) (pt i).le
      rw [le_div_iff₀' (pt i)]
      exact ((le_div_iff₀ (norm_pos_iff.mpr zero)).mp le).trans
        (le_of_lt (show ‖z r (.inr o)‖ < ‖x‖+1 from small))
  choose y hy using coord
  refine ⟨y,tendsto_pi_nhds.mpr hy,tendsto_nhds_unique ?_ lim⟩
  apply tendsto_pi_nhds.mpr
  rintro (k|j)
  · exact hy (.inl k)
  · exact hy (.inr (labels S j))

/-- With strictly positive thresholds, a branch that survives deletion
has a simple limit even in the full system. -/
theorem deletion_limit (span : Spans p K) (sub : K ⊆ S) (ho : o ∈ S)
    {h : Bounded (system (p ∘ labels S)) D} (full : b ∘ labels S ∈ h.good)
    (off : ∀ j, j ∉ S → b j = 0) (near : Tendsto a u (𝓝 b))
    (pt : ∀ i, 0 < t i) (sol : ∀ᶠ r in u, Simple (system p (a r)) (z r))
    (cap : ∀ᶠ r in u, ∀ i, ‖ratio o i (z r)‖ ≤ M)
    (sel : ∀ᶠ r in u, Selected S o t (z r)) :
    ∃ y, Tendsto z u (𝓝 y) ∧ Simple (system p b) y ∧
      Simple (system (p ∘ labels S) (b ∘ labels S)) (project S y) ∧
      Selected S o 0 y := by
  obtain ⟨w,reg,lim⟩ := retained_limit span sub full off near pt sol cap (sel.mono fun _ h => h.away)
  obtain ⟨y,hy,rfl⟩ := complete_limit ho pt sel lim
  have root : system p b y = 0 := tendsto_nhds_unique
    ((joint_analytic p (b,y)).continuousAt.tendsto.comp (near.prodMk_nhds hy))
    (tendsto_const_nhds.congr' (sol.mono fun _ hr => hr.root.symm))
  refine ⟨y,hy,Linearization.transfer reg (Linearization.root_iff.mp root).1
    (jet_project S off).symm,reg,?_⟩
  intro i hi
  have cont := Complex.continuous_re.continuousAt.comp (analytic_ratio root o i).continuousAt
  exact (pt i).trans_le (ge_of_tendsto (cont.tendsto.comp hy) (sel.mono fun _ hr => (hr i hi).le))

/-- On the positive side of every deleted cut, the retained coordinates
determine the entire lift. -/
theorem project_injective (ho : o ∈ S) {x y : Point n} (hx : system p b x = 0)
    (hy : system p b y = 0) (sx : Selected S o 0 x) (sy : Selected S o 0 y)
    (eq : project S x = project S y) : x = y := by
  have left : x ∘ Sum.inl = y ∘ Sum.inl := congrArg (pos (n := S.card)) eq
  have right (i) (hi : i ∈ S) : radii x i = radii y i := by
    obtain ⟨j,rfl⟩ := labels_hit hi
    exact congrArg (fun w => radii w j) eq
  funext j
  cases j with
  | inl j => exact congrFun left j
  | inr i =>
    apply inv_injective
    change radii x i = radii y i
    by_cases hi : i ∈ S
    · exact right i hi
    have sq : radii x i ^ 2 = radii y i ^ 2 := by rw [squares hx,squares hy,left]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e
    · exact e
    have px := sx i hi
    have py := sy i hi
    rw [ratio_eq,e,right o ho,neg_div,Complex.neg_re,Pi.zero_apply] at px
    rw [ratio_eq,Pi.zero_apply] at py
    linarith

end
end Max.Hypotheses.PolyMax.Annulus.WeakCore
