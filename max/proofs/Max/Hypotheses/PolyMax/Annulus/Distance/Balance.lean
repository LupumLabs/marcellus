import Max.Hypotheses.PolyMax.Annulus.Distance.Sparse

/-! # A balanced combination cannot concentrate at the contacts

Apply the difference of the two polar forms. This kills the column
at infinity, while detecting the coefficient of the graph lift. -/

namespace Max.Hypotheses.PolyMax.Annulus.Distance

open Filter Topology Finset
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {M : ℝ}

variable {x : Fin 3 → ℂ} {s : Finset (Fin n)} {c : Fin n → ℂ}

theorem balanced (force : ∑ i, c i • (x - coords (p i)) = 0) :
    ∃ a b : ℂ, combine p univ c = a • lift x + b • column p none := by
  let a := ∑ i, c i
  refine ⟨a, (combine p univ c).2.2 - a * (lift x).2.2, ?_⟩
  simp_rw [smul_sub] at force
  rw [sum_sub_distrib, ← sum_smul, sub_eq_zero] at force
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [a, combine, Prod.fst_sum, lift, column]
  · simpa only [combine, Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst,
      Prod.snd_add, Prod.fst_add, column, lift, smul_zero, add_zero] using force.symm
  simp [column]

private theorem near_product (hM : 2 ≤ M) {R V d z : ℝ}
    (hz : 0 ≤ z) (hd : 0 ≤ d) (hv : 0 ≤ V) (hr : z ≤ R) (bound : d ≤ M^10 * V)
    (h : M^90 * d ≤ V ∨ M^100 * z ≤ R) :
    M^90 * (z * d) ≤ R * V := by
  have mp : 0 < M := by linarith
  rcases h with h | h
  · rw [mul_left_comm]
    exact mul_le_mul hr h (by positivity) (hz.trans hr)
  calc
    _ ≤ M^90 * (z * (M^10 * V)) := by gcongr
    _ = M^100 * z * V := by ring
    _ ≤ _ := by gcongr

private theorem outside_sum (hM : 2 ≤ M) (hn : (n:ℝ) ≤ M) (hp : ∀ i, ‖p i‖ ≤ M)
    {R : ℝ} (hr : 0 ≤ R) (ho : ∀ i ∈ s, M^100 * ‖c i‖ ≤ R) :
    4 * M * ‖combine p s c‖ ≤ R := by
  have mp : 0 < M := by linarith
  have pow : 4 * M ≤ M^89 := by
    have low : 4 ≤ M^2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right low mp.le).trans
      ((pow_succ M 2).symm.le.trans (pow_le_pow_right₀ (by linarith) (by decide)))
  refine (mul_le_mul_of_nonneg_right pow (norm_nonneg _)).trans ?_
  apply sum_estimate hM hn hr
  intro i hi
  rw [norm_smul]
  calc
    _ ≤ M^90 * (‖c i‖ * M^2) := by
      have le : ‖lift (coords (p i))‖ ≤ M^2 := column_le hM hp i
      gcongr
    _ = M^92 * ‖c i‖ := by ring
    _ ≤ M^100 * ‖c i‖ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith) (by decide)) (norm_nonneg _)
    _ ≤ _ := ho i hi

private theorem inner_sum {R : ℝ} {a b : ℂ} (ctx : Contact M x) (hM : 2 ≤ M)
    (eq : combine p univ c = a • lift x + b • column p none)
    (left : M^89 * ‖gap x (combine p univ c)‖ ≤ R * scale x)
    (right : M^89 * ‖gap (mirror x) (combine p univ c)‖ ≤ R * scale x) :
    4 * M * ‖a • lift x‖ ≤ R := by
  have mp : 0 < M := by linarith
  rw [norm_smul]
  apply ctx.coefficient hM
  have id : gap (mirror x) (combine p univ c) - gap x (combine p univ c) =
      a * gap x (lift (mirror x)) := by
    rw [eq, map_add, map_add, map_smul, map_smul, map_smul, map_smul, gap_self, gap_symm,
      gap_infinity, gap_infinity, smul_zero, zero_add, add_sub_cancel_right, smul_eq_mul]
  rw [← norm_mul, ← id]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ M^89)).trans ?_
  linarith

/-- An equilibrium supported mostly on very small squares contradicts
the quantitative rank bound. -/
theorem Contact.dispersed (ctx : Contact M x) (hM : 2 ≤ M) (hn : (n:ℝ) ≤ M)
    (hp : ∀ i, ‖p i‖ ≤ M) (j : Fin n) (m : Marked p M j) (hj : j ∈ s) (nz : c j ≠ 0)
    (bound : ∀ i, ‖square x (p i)‖ ≤ M^10 * scale x)
    (force : ∑ i, c i • (x - coords (p i)) = 0)
    (small : ∀ i ∈ s, M^90 * ‖square x (p i)‖ ≤ scale x) :
    ∃ i ∉ s, ‖c j‖ < M^100 * ‖c i‖ := by
  obtain ⟨a, b, eq⟩ := balanced force
  have mp : 0 < M := by linarith
  obtain ⟨k, _, top⟩ := univ.exists_max_image (fun i => ‖c i‖) ⟨j, mem_univ _⟩
  have le := top j (mem_univ j)
  have pos := (norm_pos_iff.mpr nz).trans_le le
  by_contra! h
  have inside : k ∈ s := by
    by_contra nk
    have hi : 1 < M^100 := one_lt_pow₀ (by linarith) (by decide)
    exact (not_lt.mpr ((h k nk).trans le)) (lt_mul_of_one_lt_left pos hi)
  have tiny : ∀ i ∈ univ, M^90 * (‖c i‖ * ‖square x (p i)‖) ≤ ‖c k‖ * scale x := by
    intro i hi
    apply near_product hM (norm_nonneg _) (norm_nonneg _) (scale_pos x).le (top i hi) (bound i)
    exact (em (i ∈ s)).imp (small i) (fun ni => (h i ni).trans le)
  obtain ⟨left, right⟩ := gaps_small hM hn pos.le tiny
  have A := inner_sum ctx hM eq left right
  have B := outside_sum (s := sᶜ) (c := c) hM hn hp pos.le
    (fun i hi => (h i (mem_compl.mp hi)).trans le)
  have id : -b • column p none + combine p s c =
      a • lift x - combine p sᶜ c := by
    have e : combine p s c + combine p sᶜ c = combine p univ c := sum_add_sum_compl _ _
    rw [eq] at e
    rw [neg_smul, eq_sub_iff_add_eq, add_assoc, e]
    abel
  have r := m.three s hj (ctx.sparse hM hn m hj small) c k inside (-b)
  change ‖c k‖ ≤ M * ‖-b • column p none + combine p s c‖ at r
  rw [id] at r
  have le' := r.trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) mp.le)
  linarith

end
end Max.Hypotheses.PolyMax.Annulus.Distance
