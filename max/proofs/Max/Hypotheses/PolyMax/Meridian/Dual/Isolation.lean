import Max.Hypotheses.PolyMax.Splitting.Coulomb
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Nonflat field projections on lines with positive charges

A line through a site has a pole in every component not orthogonal
to the line. Coincident positive charges reinforce that pole. Away
from all sites, unique continuation and the sign at infinity suffice.
-/

namespace Max.Hypotheses.PolyMax.Meridian

open Electrostatics Filter Topology Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a e v : Space}

/-- At a pole the left and right signs are opposite. The distance
factor keeps the finite limit strictly positive. -/
theorem pole_sign (pos : ∀ i, 0 < q i) (unit : ‖e‖ = 1) (he : 0 < ⟪e, v⟫)
    {b : ℝ} (hit : ∃ i, a + b • e = p i) :
    ∀ᶠ t in 𝓝[≠] b, 0 < (t-b) * |t-b| * ⟪field p q (a + t • e), v⟫ := by
  let term (i : Fin n) (t : ℝ) := weight p q (a + t • e) i * ⟪(a + t • e) - p i, v⟫
  let c (i : Fin n) := if a + b • e = p i then q i * ⟪e, v⟫ else 0
  have each (i : Fin n) :
      Tendsto (fun t => (t-b) * |t-b| * term i t) (𝓝[≠] b) (𝓝 (c i)) := by
    by_cases h : a + b • e = p i
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      have nz := sub_ne_zero.mpr (show t ≠ b from ht)
      have split : a + t • e - p i = (t-b) • e := by rw [← h, sub_smul]; abel
      rw [show c i = q i * ⟪e, v⟫ from if_pos h]
      unfold term weight
      rw [dist_eq_norm, split, norm_smul, unit, mul_one, Real.norm_eq_abs, real_inner_smul_left]
      have := abs_ne_zero.mpr nz
      field_simp
      ring_nf
      simp [sq_abs]
      ring
    have cont : ContinuousAt (term i) b := by
      unfold term weight
      have nz := dist_ne_zero.mpr h
      fun_prop (disch := positivity)
    have z : ContinuousAt (fun t : ℝ => (t-b) * |t-b| * term i t) b :=
      (continuousAt_id.sub continuousAt_const |>.mul
        (continuousAt_id.sub continuousAt_const).abs).mul cont
    simpa [c, h] using z.tendsto.mono_left (nhdsWithin_le_nhds (s := {b}ᶜ))
  have mass : 0 < ∑ i, c i := by
    obtain ⟨j, hj⟩ := hit
    refine sum_pos' (fun i _ => ?_) ⟨j, mem_univ j, ?_⟩
    · unfold c
      split_ifs
      · exact mul_nonneg (pos i).le he.le
      exact le_rfl
    simpa [c, hj] using mul_pos (pos j) he
  have lim := tendsto_finsetSum univ (fun i _ => each i)
  filter_upwards [lim.eventually (lt_mem_nhds mass)] with t ht
  simp only [← mul_sum] at ht
  simp only [field, sum_inner, real_inner_smul_left]
  exact ht

private theorem somewhere [NeZero n] (p : Fin n → Space) (pos : ∀ i, 0 < q i)
    (a : Space) (he : 0 < ⟪e, v⟫) :
    ∃ t : ℝ, 0 < ⟪field p q (a + t • e), v⟫ := by
  have ev : ∀ᶠ t : ℝ in atTop, ∀ i, 0 < ⟪a + t • e - p i, v⟫ := by
    apply eventually_all.mpr
    intro i
    filter_upwards [eventually_gt_atTop ((⟪p i, v⟫ - ⟪a, v⟫) / ⟪e, v⟫)] with t ht
    rw [inner_sub_left, inner_add_left, real_inner_smul_left]
    linarith only [(div_lt_iff₀ he).mp ht]
  obtain ⟨t, ht⟩ := ev.exists
  refine ⟨t, ?_⟩
  rw [field, sum_inner]
  refine sum_pos (fun i _ => ?_) univ_nonempty
  rw [real_inner_smul_left]
  have ne : a + t • e ≠ p i := by
    intro h
    have := ht i
    simp [h] at this
  exact mul_pos (div_pos (pos i) (pow_pos (dist_pos.mpr ne) _)) (ht i)

private theorem isolated_of_nonflat {u : ℝ → ℝ}
    (dichotomy : ∀ t, t ∈ interior {y | u y = 0} ∨ ∀ᶠ y in 𝓝[≠] t, u y ≠ 0)
    (exists_pos : ∃ t, 0 < u t) (b : ℝ) : ∀ᶠ y in 𝓝[≠] b, u y ≠ 0 := by
  let E := {t | u t = 0}
  have cl : IsClopen (interior E) := by
    refine ⟨isOpen_compl_iff.mp ?_, isOpen_interior⟩
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have away := eventually_nhdsWithin_iff.mp ((dichotomy t).resolve_left ht)
    filter_upwards [away] with s hs
    by_cases eq : s = t
    · exact eq.symm ▸ ht
    change s ∉ interior E
    intro bad
    exact hs eq (show u s = 0 from interior_subset (s := E) bad)
  apply (dichotomy b).resolve_left
  intro hb
  obtain ⟨t, ht⟩ := exists_pos
  have mem : t ∈ interior E := (cl.eq_univ ⟨b, hb⟩).symm ▸ Set.mem_univ _
  exact ht.ne' (interior_subset (s := E) mem)

theorem line_isolated [NeZero n] (p : Fin n → Space) (pos : ∀ i, 0 < q i)
    (a : Space) (unit : ‖e‖ = 1) (he : 0 < ⟪e, v⟫) (b : ℝ) :
    ∀ᶠ t in 𝓝[≠] b, ⟪field p q (a + t • e), v⟫ ≠ 0 := by
  let u (t : ℝ) := ⟪field p q (a + t • e), v⟫
  let E := {t | u t = 0}
  have dichotomy (t : ℝ) : t ∈ interior E ∨ ∀ᶠ y in 𝓝[≠] t, u y ≠ 0 := by
    by_cases hit : ∃ i, a + t • e = p i
    · exact Or.inr ((pole_sign pos unit he hit).mono fun _ h => right_ne_zero_of_mul h.ne')
    have line : AnalyticAt ℝ (fun s : ℝ => a + s • e) t :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have an : AnalyticAt ℝ u t := by
      have h := ((innerSL ℝ v).analyticAt _).comp ((analyticAt_field (not_exists.mp hit) q).comp
        (f := fun s : ℝ => a + s • e) line)
      simpa only [u, Function.comp_def, innerSL_apply_apply, real_inner_comm v] using h
    exact an.eventually_eq_zero_or_eventually_ne_zero.imp_left fun h => mem_interior_iff_mem_nhds.mpr h
  exact isolated_of_nonflat dichotomy (somewhere p pos a he) b

end
end Max.Hypotheses.PolyMax.Meridian
