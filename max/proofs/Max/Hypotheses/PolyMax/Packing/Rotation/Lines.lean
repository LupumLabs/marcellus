import Max.Hypotheses.PolyMax.Packing.Lines

/-! # Sharp signed line counts in a separating frame

A coordinate line meets at most one site. At a nonzero charge a squared
identity would continue across that site if zeros accumulated anywhere
on the line. On the other lines all active profiles have positive height
and distinct centers, so the interpolation bound applies directly.
-/

namespace Max.Hypotheses.PolyMax.Packing.Rotation

open Electrostatics Filter Topology Finset Meridian
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a e v : Space}

private theorem isolated_on_line_through_pole (unit : ‖e‖ = 1) (he : ⟪e,v⟫ ≠ 0)
    {i : Fin n} (active : q i ≠ 0) {b : ℝ} (hit : a + b • e = p i)
    (only : ∀ j, j ≠ i → ∀ s : ℝ, a + s • e ≠ p j)
    {t : ℝ} (off : a + t • e ≠ p i) :
    ∀ᶠ s in 𝓝[≠] t, ⟪field p q (a + s • e),v⟫ ≠ 0 := by
  let G (y : Space) := ∑ j ∈ univ.erase i, weight p q y j • (y - p j)
  let H (s : ℝ) := ((s-b)^2 * ⟪G (a + s • e),v⟫)^2
  have smooth : AnalyticOnNhd ℝ H Set.univ := by
    intro s _
    have an : AnalyticAt ℝ G (a + s • e) := by
      apply ContDiffAt.analyticAt
      apply ContDiffAt.sum
      intro j hj
      have ne := only j (mem_erase.mp hj).1 s
      exact (contDiffAt_const.div ((contDiffAt_id.dist ℝ contDiffAt_const ne).pow 3)
        (pow_ne_zero 3 (dist_ne_zero.mpr ne))).smul (contDiffAt_id.sub contDiffAt_const)
    have line : AnalyticAt ℝ (fun r : ℝ => a + r • e) s :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have g := ((innerSL ℝ v).analyticAt _).comp (an.comp (f := fun r : ℝ => a + r • e) line)
    simp only [Function.comp_def, innerSL_apply_apply, ← real_inner_comm v] at g
    exact (((analyticAt_id.sub (analyticAt_const (v := b))).pow 2).mul g).pow 2
  have ne : t ≠ b := fun eq => off (eq.symm ▸ hit)
  by_contra! acc
  have eq : H = (fun _ => (q i * ⟪e,v⟫)^2) := by
    refine smooth.eq_of_frequently_eq (z₀ := t) analyticOnNhd_const ?_
    have near : ∀ᶠ s in 𝓝[≠] t, s ≠ b := mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds ne)
    refine (acc.and_eventually near).mono ?_
    rintro s ⟨zero, hs⟩
    rw [field, ← add_sum_erase _ _ (mem_univ i), inner_add_left,
      real_inner_smul_left, weight] at zero
    have dif : a + s • e - p i = (s-b) • e := by rw [← hit, sub_smul]; abel
    rw [dist_eq_norm, dif, norm_smul, unit, mul_one, Real.norm_eq_abs,
      real_inner_smul_left] at zero
    have val := eq_neg_of_add_eq_zero_right zero
    unfold H G
    rw [val, mul_pow, neg_sq, mul_pow, div_pow, pow_right_comm |s-b|, sq_abs]
    have nz := sub_ne_zero.mpr hs
    field_simp
  have atPole := congrFun eq b
  simp [H] at atPole
  exact pow_ne_zero 2 (mul_ne_zero active he) atPole.symm

private theorem count_off (unit : ‖e‖ = 1) (he : ⟪e,v⟫ ≠ 0)
    (act : ∃ i, q i ≠ 0) (inj : Function.Injective fun i => ⟪p i - a,e⟫)
    (away : ∀ i, q i ≠ 0 → ∀ s : ℝ, a + s • e ≠ p i)
    (T : Finset ℝ) (zeros : ∀ t ∈ T, ⟪field p q (a + t • e),v⟫ = 0) :
    T.card ≤ 2*n - 1 := by
  let c (i : Fin n) := ⟪p i - a,e⟫
  let b (i : Fin n) := if q i = 0 then 1 else ‖(p i - a) - c i • e‖
  let A (i : Fin n) := q i * ⟪a - p i,v⟫
  let B (i : Fin n) := q i * ⟪e,v⟫
  have pos (i) : 0 < b i := by
    unfold b
    split_ifs with h
    · exact one_pos
    rw [norm_pos_iff, sub_ne_zero]
    intro bad
    exact away i h (c i) (by rw [← bad]; abel)
  obtain ⟨j, hj⟩ := act
  have nz : ∃ i, A i ≠ 0 ∨ B i ≠ 0 := ⟨j, Or.inr (mul_ne_zero hj he)⟩
  suffices T.card < 2*n by omega
  apply Dual.count_positive c b A B pos (fun _ _ h => inj (congrArg Prod.fst h)) nz
  intro t ht
  refine Eq.trans ?_ (zeros t ht)
  rw [Dual.profile, field, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : q i = 0
  · simp [A, B, weight, hi]
  have square : (c i - t)^2 + b i ^ 2 = dist (a + t • e) (p i) ^ 2 := by
    rw [dist_comm, dist_eq_norm, ← sub_sub]
    simp only [b, if_neg hi, c, norm_sub_sq_real, real_inner_smul_right, norm_smul, unit,
      mul_one, Real.norm_eq_abs, sq_abs]
    ring
  rw [Dual.kernel, square, Real.sqrt_sq dist_nonneg, real_inner_smul_left, weight,
    add_sub_right_comm, inner_add_left, real_inner_smul_left]
  unfold A B
  simp only [div_eq_mul_inv]
  ring

/-- The sharp meridian bound transfers to signed components in a frame
separating all site projections. Zero strengths are permitted. -/
theorem signed_lines [NeZero n] (act : ∃ i, q i ≠ 0)
    (inj : ∀ k, Function.Injective fun i => p i k) (hv : ∀ k, v k ≠ 0) :
    Incidence.Lines p (fun x => ⟪field p q x,v⟫) (2*n - 1) := by
  apply Incidence.of_parametric
  intro k a T e roots
  have he : ⟪e,v⟫ ≠ 0 := by simpa [e, EuclideanSpace.inner_single_left] using hv k
  have unit : ‖e‖ = 1 := by simp [e]
  by_cases hit : ∃ i, q i ≠ 0 ∧ ∃ b : ℝ, a + b • e = p i
  · obtain ⟨i, active, b, hb⟩ := hit
    have only (j) (ne : j ≠ i) (s : ℝ) : a + s • e ≠ p j := by
      intro h
      obtain ⟨l, hl⟩ := exists_ne k
      exact ne (inj l (by simp [← hb, ← h, e, hl]))
    apply count_component_isolated a unit _ roots
    exact fun s hs => isolated_on_line_through_pole unit he active hb only ((roots s hs).1 i)
  push Not at hit
  have centers : Function.Injective (fun i => ⟪p i - a,e⟫) := by
    intro i j h
    apply inj k
    simpa [e, EuclideanSpace.inner_single_right] using h
  exact count_off unit he act centers hit _ (fun s hs => (roots s hs).2)

end
end Max.Hypotheses.PolyMax.Packing.Rotation
