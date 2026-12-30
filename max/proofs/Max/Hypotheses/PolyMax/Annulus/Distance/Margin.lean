import Max.Hypotheses.PolyMax.Basic

/-! # A quantitative general position margin for lifted sites

The extra column at infinity tests the affine independence of every
triple. We use the maximum norm in the ambient five-dimensional space. -/

namespace Max.Hypotheses.PolyMax.Annulus.Distance

open Filter Topology Finset
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {M : ℝ}

abbrev Ambient := ℂ × (Fin 3 → ℂ) × ℂ

/-- Real sites in the complex coordinate model, with the maximum norm. -/
def coords (a : Space) (k : Fin 3) : ℂ := (a k : ℂ)

/-- The graph lift of a complex point to the null quadric. -/
def lift (x : Fin 3 → ℂ) : Ambient := (1, x, ∑ k, x k ^ 2)

/-- Lifted site columns, including the point at infinity. -/
def column (p : Fin n → Space) : Option (Fin n) → Ambient
  | none => (0, 0, 1)
  | some i => lift (coords (p i))

theorem coords_norm_sq (a : Space) :
    ∑ k, coords a k ^ 2 = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
  simp [coords, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

theorem column_some (p : Fin n → Space) (i : Fin n) :
    column p (some i) = (1, coords (p i), ((‖p i‖ ^ 2 : ℝ) : ℂ)) := by
  rw [column, lift, coords_norm_sq]

/-- Reciprocal bound on the smallest gain of any selection of up to
four lifted columns, in maximum norms. -/
def Margin (p : Fin n → Space) (M : ℝ) : Prop :=
  ∀ s : Finset (Option (Fin n)), s.card ≤ 4 →
    ∀ c : Option (Fin n) → ℂ, ∀ i ∈ s,
      ‖c i‖ ≤ M * ‖∑ j ∈ s, c j • column p j‖

theorem Margin.mono {N : ℝ} (m : Margin p M) (h : M ≤ N) : Margin p N := by
  intro s hs c i hi
  exact (m s hs c i hi).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- Only require the inequalities on column lists containing the marked label. -/
def Marked (p : Fin n → Space) (M : ℝ) (k : Fin n) : Prop :=
  ∀ s : Finset (Option (Fin n)), s.card ≤ 4 → some k ∈ s →
    ∀ c : Option (Fin n) → ℂ, ∀ i ∈ s, ‖c i‖ ≤ M * ‖∑ j ∈ s, c j • column p j‖

theorem Margin.marked (m : Margin p M) (k : Fin n) : Marked p M k :=
  fun s h _ => m s h

theorem Marked.mono {N : ℝ} {k : Fin n} (m : Marked p M k) (h : M ≤ N) : Marked p N k := by
  intro s hs hk c i hi
  exact (m s hs hk c i hi).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

private theorem stable (p : Fin n → Space) (hM : 2 ≤ M) :
    ∀ᶠ q in 𝓝 p, ∀ s : Finset (Option (Fin n)), s.card ≤ 4 →
      (∀ c : Option (Fin n) → ℂ, ∀ i ∈ s, ‖c i‖ ≤ M * ‖∑ j ∈ s, c j • column p j‖) →
      ∀ c : Option (Fin n) → ℂ, ∀ i ∈ s, ‖c i‖ ≤ 2 * M * ‖∑ j ∈ s, c j • column q j‖ := by
  have mp : 0 < M := by linarith
  have near : ∀ᶠ p' in 𝓝 p, ∀ j, ‖column p j - column p' j‖ < 1 / (8 * M) := by
    apply eventually_all.mpr
    intro j
    have cont : Continuous (fun p' : Fin n → Space => column p' j) := by
      cases j with
      | none => exact continuous_const
      | some i =>
        simp_rw [column_some]
        unfold coords
        fun_prop
    exact Metric.tendsto_nhds.mp (cont.tendsto p) _ (by positivity : 0 < 1 / (8 * M))
      |>.mono fun q h => by simpa [dist_eq_norm, norm_sub_rev] using h
  filter_upwards [near] with q close
  intro s hs m c i hi
  let u (r : Fin n → Space) := ∑ j ∈ s, c j • column r j
  have step (j) (hj : j ∈ s) :
      ‖c j • column p j - c j • column q j‖ ≤ ‖u p‖ / 8 := by
    rw [← smul_sub, norm_smul]
    calc
      _ ≤ (M * ‖u p‖) * (1 / (8*M)) :=
        mul_le_mul (m c j hj) (close j).le (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  have dif : ‖u p - u q‖ ≤ ‖u p‖ / 2 := by
    unfold u
    rw [← sum_sub_distrib]
    refine (norm_sum_le_of_le s (n := fun _ => ‖u p‖ / 8) step).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hc : (s.card : ℝ) ≤ 4 := by exact_mod_cast hs
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)
  have le : ‖u p‖ ≤ 2 * ‖u q‖ := by linarith [norm_sub_norm_le (u p) (u q)]
  exact (m c i hi).trans ((mul_le_mul_of_nonneg_left le mp.le).trans_eq (by ring))

theorem Margin.eventually (m : Margin p M) (hM : 2 ≤ M) :
    ∀ᶠ p' in 𝓝 p, Margin p' (2 * M) :=
  (stable p hM).mono fun _ h s hs => h s hs (m s hs)

theorem Marked.eventually {k : Fin n} (m : Marked p M k) (hM : 2 ≤ M) :
    ∀ᶠ p' in 𝓝 p, Marked p' (2 * M) k :=
  (stable p hM).mono fun _ h s hs hk => h s hs (m s hs hk)

theorem coord_le (a : Space) (k : Fin 3) : ‖coords a k‖ ≤ ‖a‖ := by
  rw [coords, Complex.norm_real]
  exact PiLp.norm_apply_le a k

theorem coords_le (a : Space) : ‖coords a‖ ≤ ‖a‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (coord_le a)

theorem column_le (hM : 2 ≤ M) (hp : ∀ i, ‖p i‖ ≤ M) (i : Fin n) :
    ‖column p (some i)‖ ≤ M^2 := by
  rw [column_some, Prod.norm_def, Prod.norm_def, norm_one, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]
  exact max_le (by nlinarith) (max_le ((coords_le _).trans ((hp i).trans
    (by nlinarith))) (pow_le_pow_left₀ (norm_nonneg _) (hp i) 2))

/-- A bound tested on ordinary columns only. -/
theorem Marked.four {k : Fin n} (m : Marked p M k) (s : Finset (Fin n)) (hk : k ∈ s) (hs : s.card ≤ 4)
    (c : Fin n → ℂ) (i) (hi : i ∈ s) :
    ‖c i‖ ≤ M * ‖∑ j ∈ s, c j • lift (coords (p j))‖ := by
  have r := m (s.image some) (card_image_le.trans hs) (mem_image_of_mem _ hk)
    (fun j => j.elim 0 c) (some i) (mem_image_of_mem _ hi)
  rw [sum_image (Option.some_injective (Fin n) |>.injOn)] at r
  exact r

/-- A bound modulo the column at infinity. -/
theorem Marked.three {k : Fin n} (m : Marked p M k) (s : Finset (Fin n)) (hk : k ∈ s) (hs : s.card ≤ 3)
    (c : Fin n → ℂ) (i) (hi : i ∈ s) (b : ℂ) :
    ‖c i‖ ≤ M * ‖b • column p none + ∑ j ∈ s, c j • lift (coords (p j))‖ := by
  have card : (insert none (s.image some)).card ≤ 4 :=
    (card_insert_le ..).trans (Nat.succ_le_succ (card_image_le.trans hs))
  have r := m _ card (mem_insert_of_mem (mem_image_of_mem _ hk)) (fun j => j.elim b c) (some i)
    (mem_insert_of_mem (mem_image_of_mem _ hi))
  rw [sum_insert (by simp), sum_image (Option.some_injective (Fin n) |>.injOn)] at r
  exact r

theorem Marked.separation {i j : Fin n} (m : Marked p M i) (ne : i ≠ j) :
    1 ≤ M * ‖coords (p i) - coords (p j)‖ := by
  let c (k : Fin n) : ℂ := if k = i then 1 else -1
  let b := (lift (coords (p j))).2.2 - (lift (coords (p i))).2.2
  have r := m.three {i,j} (by simp) (by simp [ne]) c i (by simp) b
  rw [sum_pair ne] at r
  have e : b • column p none + (c i • lift (coords (p i)) + c j • lift (coords (p j))) =
      (0, coords (p i) - coords (p j), 0) := by
    simp [c, ne.symm, column, b, lift, ← sub_eq_add_neg]
  rw [e, Prod.norm_def, Prod.norm_def] at r
  simpa [c] using r

theorem Margin.separation (m : Margin p M) {i j : Fin n} (ne : i ≠ j) :
    1 ≤ M * ‖coords (p i) - coords (p j)‖ :=
  (m.marked i).separation ne

end
end Max.Hypotheses.PolyMax.Annulus.Distance
