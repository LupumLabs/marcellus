import Max.Hypotheses.PolyMax.Challenge.Record.Birth.Transport

/-! # The pair inequalities at the new branch

At fixed t the rescaled pair has separation |1 − c|. Sending t
to infinity collapses it, while dividing by t gives opposite
unit charges. The strict inequalities therefore hold first in
the model and then on any branch approaching its normalized zero.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Record.Birth

open Electrostatics Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {e : Space}
    {i : Fin n} {t c δ : ℝ}

def ratio (b t : ℝ) := (Real.sqrt (1 - b / t))⁻¹

theorem ratio_limit (b : ℝ) : Tendsto (ratio b) atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => 1 - b / t) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := b)).div_atTop tendsto_id)
  simpa [ratio] using! h.sqrt.inv₀ (by simp)

theorem ratio_spec {b : ℝ} (hb : b ≠ 0) :
    ∀ᶠ t : ℝ in atTop, 0 < ratio b t ∧ 1 - ratio b t ≠ 0 ∧ t / ratio b t ^ 2 = t - b := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop b] with t ht ht'
  have h := sub_pos.mpr ((div_lt_one ht).mpr ht')
  have eq : t / ratio b t ^ 2 = t - b := by
    rw [ratio, inv_pow, Real.sq_sqrt h.le, div_inv_eq_mul]
    field_simp
  refine ⟨inv_pos.mpr (Real.sqrt_pos.mpr h), ?_, eq⟩
  intro hz
  rw [← sub_eq_zero.mp hz, one_pow, div_one] at eq
  exact hb (by linarith)

private def sites (p : Fin n → Space) (i : Fin n) (e : Space)
    (c r : ℝ) (z : Space) : Fin (n+1) → Space :=
  Fin.cons ((1-c) • e) fun j => if j = i then 0 else z - (p i + r • z - p j)

private def weights (q : Fin n → ℝ) (i : Fin n) (t r : ℝ) : Fin (n+1) → ℝ :=
  Fin.cons t fun j => if j = i then q i - t else |r|^3 * q j

private theorem sites_limit {D : Type*} {l : Filter D} {u r : D → ℝ} {z : D → Space}
    (p : Fin n → Space) (i : Fin n) (e : Space)
    (hu : Tendsto u l (𝓝 c)) (hr : Tendsto r l (𝓝 0)) (hz : Tendsto z l (𝓝 e)) :
    Tendsto (fun d => sites p i e (u d) (r d) (z d)) l (𝓝 (sites p i e c 0 e)) := by
  refine tendsto_pi_nhds.mpr (Fin.cases ?_ fun j => ?_)
  · simp only [sites, Fin.cons_zero]
    exact (tendsto_const_nhds.sub hu).smul tendsto_const_nhds
  · by_cases h : j = i
    · simp only [sites, Fin.cons_succ, if_pos h]
      exact tendsto_const_nhds
    · simp only [sites, Fin.cons_succ, if_neg h]
      exact hz.sub ((tendsto_const_nhds.add (hr.smul hz)).sub tendsto_const_nhds)

private theorem weights_limit (q : Fin n → ℝ) (i : Fin n) :
    Tendsto (fun t => t⁻¹ • weights q i t 0) atTop (𝓝 (balanced i)) := by
  refine tendsto_pi_nhds.mpr (Fin.cases ?_ fun j => ?_)
  · simp only [weights, Fin.cons_zero, Pi.smul_apply, smul_eq_mul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp [balanced, Ne.symm i.succ_ne_zero, ht.ne']
  · by_cases h : j = i
    · subst j
      simp only [weights, Fin.cons_succ, if_true, Pi.smul_apply, smul_eq_mul]
      have a : Tendsto (fun t : ℝ => t⁻¹ * q i - 1) atTop (𝓝 (balanced i i.succ)) := by
        simpa [balanced] using (tendsto_inv_atTop_zero.mul
          (tendsto_const_nhds (x := q i))).sub (tendsto_const_nhds (x := 1))
      refine a.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [mul_sub, inv_mul_cancel₀ ht.ne']
    · simp [weights, balanced, h]

private theorem base (hp : Function.Injective p) (i : Fin n) (he : e ≠ 0) (hδ : 0 < δ)
    (q : Fin n → ℝ) :
    ∀ᶠ t in atTop, Pair δ (sites p i e (ratio (q i) t) 0 e) (weights q i t 0) e 0 i.succ := by
  let a : Fin n → Space := fun j => if j = i then 0 else e - (p i - p j)
  have off : ∀ j, e ≠ a j := by
    intro j
    by_cases h : j = i
    · simpa [a,h] using he
    · rw [← sub_ne_zero]
      simpa [a,h] using sub_ne_zero.mpr (hp.ne (Ne.symm h))
  have hs := sites_limit p i e (ratio_limit (q i)) tendsto_const_nhds tendsto_const_nhds
  have eq : sites p i e 1 0 e = duplicate a i := by
    funext k
    cases k using Fin.cases <;> simp [sites, duplicate, a]
  rw [eq] at hs
  have b := (limit_pair off hδ i).stable (duplicate_off off i) hs (weights_limit q i)
    tendsto_const_nhds
  filter_upwards [b, eventually_gt_atTop (0 : ℝ)] with t h ht
  simpa only [one_smul, smul_inv_smul₀ ht.ne'] using h.smul one_pos ht

private theorem rescaled (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n)
    (e : Space) (t c r : ℝ) (z : Space) :
    ∀ j, Rescaled (shift p i e (r * (1-c))) (split q i t) (p i + r • z)
      (sites p i e c r z) (weights q i t r) z r j := by
  refine Fin.cases (Or.inl ?_) fun j => ?_
  · simp [sites, weights, mul_smul, smul_sub]
  · by_cases h : j = i
    · left
      simp [sites, weights, h]
    · right
      simp [sites, weights, h, split_succ_of_ne q t h]

private theorem model_off (hp : Function.Injective p) (i : Fin n)
    (hc : c ≠ 0) (he : e ≠ 0) :
    ∀ j, e ≠ sites p i e c 0 e j := by
  refine Fin.cases ?_ fun j => ?_
  · rw [← sub_ne_zero]
    simp only [sites, Fin.cons_zero, sub_smul, one_smul, sub_sub_cancel]
    exact smul_ne_zero hc he
  · by_cases h : j = i
    · simpa [sites,h] using he
    · rw [← sub_ne_zero]
      simpa [sites,h] using sub_ne_zero.mpr (hp.ne (Ne.symm h))

theorem balanced_branch (hp : Function.Injective p) (i : Fin n) (hi : q i ≠ 0)
    (he : e ≠ 0) (hδ : 0 < δ) :
    ∀ᶠ t in atTop, ∀ z : ℝ → Space, Tendsto z (𝓝[≠] 0) (𝓝 e) →
      ∀ᶠ r in 𝓝[≠] 0,
        (∀ j, p i + r • z r ≠ shift p i e (r * (1-ratio (q i) t)) j) ∧
        Pair δ (shift p i e (r * (1-ratio (q i) t))) (split q i t) (p i + r • z r) 0 i.succ := by
  filter_upwards [base hp i he hδ q, ratio_spec hi] with t a hc
  intro z hz
  set c := ratio (q i) t
  have off := model_off hp i hc.1.ne' he
  have hs := sites_limit p i e (tendsto_const_nhds (x := c))
    (show Tendsto (fun r : ℝ => r) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds) hz
  have hw : Tendsto (weights q i t) (𝓝[≠] 0) (𝓝 (weights q i t 0)) := by
    apply Continuous.continuousWithinAt
    apply continuous_pi
    refine Fin.cases ?_ fun j => ?_
    · simp only [weights, Fin.cons_zero]
      exact continuous_const
    · simp only [weights, Fin.cons_succ]
      split <;> fun_prop
  have avoid : ∀ᶠ r in 𝓝[≠] 0, ∀ j, z r ≠ sites p i e c r (z r) j :=
    eventually_all.mpr fun j =>
      ((hz.sub (tendsto_pi_nhds.mp hs j)).eventually_ne
        (sub_ne_zero.mpr (off j))).mono fun _ h => sub_ne_zero.mp h
  filter_upwards [a.stable off hs hw hz, avoid, self_mem_nhdsWithin] with r pair away hr
  have nz : r ≠ 0 := hr
  have h := rescaled p q i e t c r (z r)
  constructor
  · intro j
    apply sub_ne_zero.mp
    rcases h j with ⟨d,_⟩ | ⟨d,_⟩
    · rw [d]; exact smul_ne_zero nz (sub_ne_zero.mpr (away j))
    · rw [d]; exact sub_ne_zero.mpr (away j)
  · apply transfer nz h _ _ _ _ pair <;> simp [sites, weights, mul_smul, smul_sub]

end
end Max.Hypotheses.PolyMax.Challenge.Record.Birth
