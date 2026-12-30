import Max.Hypotheses.PolyMax.LocalSlice.Multiplicity.Cuts

/-! # Conditioning the triangular grids

To isolate a weight in the cluster of order `m+1`, use exactly `2m` affine
factors from its own triangle. All remaining factors separate distinct
centers and stay nonzero as the grid shrinks. The loss is thus at most a
constant times the mesh to the power `-2m`.
-/

namespace Max.Hypotheses.PolyMax.LocalSlice.Multiple

open Finset Filter Topology

set_option autoImplicit false
noncomputable section

variable {d : ℕ}

private abbrev Lines (t : Tri (d + 1)) := Σ i : Fin 3, Fin (level t i)

private def height (z : ℝ × ℝ) {t : Tri (d + 1)} (a : Lines t) (h : ℝ) : ℝ :=
  axis a.1 z + h * (↑a.2.val - base d a.1)

private theorem local_kill (z : ℝ × ℝ) {t s : Tri (d + 1)} (ne : s ≠ t) (h : ℝ) :
    ∃ a : Lines t, axis a.1 (z + h • step s) = height z a h := by
  obtain ⟨i, hi⟩ := level_drop ne
  exact ⟨⟨i, ⟨level s i, hi⟩⟩, axis_step i z h s⟩

private theorem local_gap (z : ℝ × ℝ) (t : Tri (d + 1)) {h : ℝ} (hh : 0 < h) :
    h ^ d ≤ ∏ a : Lines t, |axis a.1 (z + h • step t) - height z a h| := by
  have size : Fintype.card (Lines t) = d := by
    simp only [Lines, Fintype.card_sigma, Fintype.card_fin, level_sum]
  have eq : h ^ d = ∏ _ : Lines t, h := by simp [size]
  rw [eq]
  refine prod_le_prod (fun _ _ => hh.le) fun a _ => ?_
  have le : (a.2.val : ℝ) + 1 ≤ ↑(level t a.1) := by exact_mod_cast a.2.isLt
  rw [axis_step, height]
  apply le_trans _ (le_abs_self _)
  nlinarith

variable {ι : Type*} [Fintype ι] {z : ι → ℝ × ℝ}

theorem weight_bound (m : ι → ℕ) (inj : Function.Injective z) (l : Grid m) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ (c : Grid m → ℂ) (M : ℝ),
      Bound (node m z h) c M → ‖c l‖ * h ^ (2 * m l.1) ≤ K * M := by
  classical
  obtain ⟨i, t⟩ := l
  let J := {a : Grid m // a.1 ≠ i}
  have diff (a : J) := separate (inj.ne (Ne.symm a.property))
  choose j ne using diff
  let side : Lines t ⊕ J → Fin 3 := Sum.elim Sigma.fst j
  let r (h : ℝ) : Lines t ⊕ J → ℝ :=
    Sum.elim (fun a => height (z i) a h) (fun a => axis (j a) (node m z h a.val))
  let gap (h : ℝ) := ∏ a : J, |axis (j a) (node m z h ⟨i, t⟩) - axis (j a) (node m z h a.val)|
  let size (h : ℝ) := ∏ a, (2 + |r h a|)
  have rcont (a : Lines t ⊕ J) : Continuous (fun h => r h a) := by
    cases a with
    | inl a =>
      change Continuous (height (z i) a)
      unfold height
      fun_prop
    | inr a => exact (continuous_axis (j a)).comp (continuous_node m z a.val)
  have sc : Continuous size := continuous_finsetProd _ fun a _ =>
    continuous_const.add (rcont a).abs
  have gc : Continuous gap := continuous_finsetProd _ fun a _ =>
    (((continuous_axis (j a)).comp (continuous_node m z ⟨i, t⟩)).sub
      ((continuous_axis (j a)).comp (continuous_node m z a.val))).abs
  have pos : 0 < gap 0 := by
    refine prod_pos fun a _ => abs_pos.mpr ?_
    simp [sub_ne_zero, ne a]
  let K := (size 0 + 1) / gap 0
  have hs : 0 < size 0 := prod_pos fun a _ => by positivity
  have lt : size 0 < K * gap 0 := by unfold K; rw [div_mul_cancel₀ _ pos.ne']; linarith
  have compare : ∀ᶠ h in 𝓝 (0 : ℝ), size h < K * gap h :=
    sc.continuousAt.eventually_lt (continuous_const.mul gc).continuousAt lt
  refine ⟨K, div_pos (by positivity) pos, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds compare,
    eventually_nhdsWithin_of_eventually_nhds (gc.continuousAt.eventually (lt_mem_nhds pos))]
    with h hh le gh
  change 0 < h at hh
  change 0 < gap h at gh
  intro c M bound
  have kill (l : Grid m) (hl : l ≠ ⟨i, t⟩) : ∃ a, axis (side a) (node m z h l) = r h a := by
    obtain ⟨i', s⟩ := l
    by_cases e : i' = i
    · subst i'
      obtain ⟨a, ha⟩ := local_kill (z i) (show s ≠ t by rintro rfl; contradiction) h
      exact ⟨.inl a, ha⟩
    · exact ⟨.inr ⟨⟨i', s⟩, e⟩, rfl⟩
  have estimate := bound.isolate ⟨i, t⟩ side (r h) kill
  rw [Fintype.prod_sum_type] at estimate
  apply le_of_mul_le_mul_right _ gh
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (local_gap (z i) t hh) gh.le) (norm_nonneg _)).trans
      (estimate.trans ?_)
  change size h * M ≤ K * M * gap h
  rw [mul_right_comm K]
  exact mul_le_mul_of_nonneg_right le.le bound.nonneg

end
end Max.Hypotheses.PolyMax.LocalSlice.Multiple
