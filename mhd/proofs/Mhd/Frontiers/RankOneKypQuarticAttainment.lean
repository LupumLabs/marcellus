import Mhd.Frontiers.RankOneKypQuartic

/-! Intrinsic compactness of competitive designs and price attainment. -/

namespace Mhd.RankOneKypQuartic

open RankOneKypCollisionBase Set

noncomputable section

variable {A B t : ℝ}

private def supply (A B s : ℝ) : ℝ :=
  (A - s) * ((g - 1) * (2 * (A - s) + 1) + 2 * (A - B))

/-- At resonance the Schur complement leaves a strictly positive correction. -/
private theorem supply_pos (hf : Feasible A B t) (hB : 0 < B) (ht : 0 < t)
    {s : ℝ} (hs : 0 < s) (hr : s * (A - s + 1) = B * (A - s)) : 0 < supply A B s := by
  have hg : 0 < g := by norm_num [g]
  have hd : A - s ≠ 0 := by
    intro he
    rw [he, zero_add, mul_one, mul_zero] at hr
    exact hs.ne' hr
  have hp : 0 < (A - s) * (A - s + 1) := by
    apply pos_of_mul_pos_left _ hs.le
    rw [mul_assoc, mul_comm (A - s + 1), hr]
    nlinarith only [mul_pos hB (sq_pos_of_ne_zero hd)]
  have he : m₂₂ B t s * supply A B s = D A B t s + g^2 * ((A - s) * (A - s + 1)) := by
    unfold D m₁₁ m₂₂ supply
    linear_combination (2 * (g + t * (B + s)) - g * t -
      t^2 * (s * (A - s + 1) - B * (A - s))) * hr
  apply pos_of_mul_pos_right _ (show 0 ≤ m₂₂ B t s by unfold m₂₂; positivity)
  rw [he]
  exact add_pos_of_nonneg_of_pos (hf s hs.le) (by positivity)

theorem Feasible.strict_guard (hf : Feasible A B t) (hA : 0 < A) (hB : 0 < B) (ht : 0 < t) :
    35 * (A - B)^2 < 2 * (A + B) + 1 := by
  let w := Real.sqrt ((A - B)^2 + 2 * (A + B) + 1)
  have hw : w^2 = (A - B)^2 + 2 * (A + B) + 1 := Real.sq_sqrt (by positivity)
  have hw₀ : 0 ≤ w := Real.sqrt_nonneg _
  have hw₁ : w < A + B + 1 := by
    by_contra! h
    nlinarith only [hw, mul_pos hA hB,
      pow_le_pow_left₀ (by positivity : 0 ≤ A + B + 1) h 2]
  let x := (A + B + 1 - w) / 2
  let y := (A + B + 1 + w) / 2
  have hx : 0 < x := half_pos (sub_pos.mpr hw₁)
  have hy : 0 < y := by unfold y; positivity
  have hx' := supply_pos hf hB ht hx (by unfold x; linear_combination -1/4 * hw)
  have hy' := supply_pos hf hB ht hy (by unfold y; linear_combination -1/4 * hw)
  have hd : (A - x) * (A - y) = -A := by
    unfold x y
    linear_combination -1/4 * hw
  have he : supply A B x * supply A B y =
      (4/25 * A) * (2 * (A + B) + 1 - 35 * (A - B)^2) := by
    unfold supply
    rw [mul_mul_mul_comm, hd]
    unfold x y g
    linear_combination 4/25 * A * hw
  exact sub_pos.mp (pos_of_mul_pos_right (he ▸ mul_pos hx' hy') (by positivity))

private theorem upper_bounds (hf : Feasible A B t) (hA : 0 < A) (hB : 0 < B)
    (ht : 0 < t) (hc : t ≤ 39/10) : A < 60 ∧ B < 58 := by
  have hs := hf A hA.le
  rw [determinant_self] at hs
  have h := nonneg_of_mul_nonneg_right hs hA
  have hb : B ≤ 19*A/20 + 133/390 := by
    apply le_of_mul_le_mul_left _ ht
    unfold g at h
    linarith only [h, hc, mul_le_mul_of_nonneg_left hc (mul_pos ht hA).le]
  have ha : A < 60 := by
    by_contra! h₆₀
    have hd : A/20 - 133/390 ≤ A - B := by linarith only [hb]
    have hsq := pow_le_pow_left₀ (by linarith only [h₆₀] : 0 ≤ A/20 - 133/390) hd 2
    linarith only [hf.strict_guard hA hB ht, hsq, hb, h₆₀, sq_nonneg (A - 60)]
  exact ⟨ha, by linarith only [hb, ha]⟩

/-- All positive feasible triples through price 3.9 lie strictly inside the spatial box. -/
theorem Feasible.intrinsic_box (hf : Feasible A B t) (hA : 0 < A) (hB : 0 < B)
    (ht : 0 < t) (hc : t ≤ 39/10) :
    1/228 < A ∧ A < 60 ∧ 1/10 < B ∧ B < 58 ∧ 2 < t := by
  obtain ⟨ha, hb⟩ := upper_bounds hf hA hB ht hc
  have hs := hf 0 le_rfl
  rw [determinant_zero] at hs
  have hg : 0 < g := by norm_num [g]
  have hh := nonneg_of_mul_nonneg_right hs (by positivity)
  unfold g at hh
  refine ⟨?_, ha, ?_, hb, hf.two_lt hA hB ht⟩
  · have he := mul_le_mul hc hb.le hB.le (by norm_num)
    linarith only [hh, mul_le_mul_of_nonneg_left he hA.le]
  · by_contra! h
    have he := mul_le_mul hc h hB.le (by norm_num)
    have hl : 1/2 < A := by linarith only [hh, mul_le_mul_of_nonneg_left he hA.le]
    have hd : A - 1/10 ≤ A - B := by linarith only [h]
    have hsq := pow_le_pow_left₀ (by linarith only [hl] : 0 ≤ A - 1/10) hd 2
    linarith only [hf.strict_guard hA hB ht, hsq, h, hl, sq_nonneg (A - 1/2)]

private def box : Set (ℝ × ℝ × ℝ) :=
  Icc (1/228) 60 ×ˢ Icc (1/10) 58 ×ˢ Icc 2 (39/10)

private def designs : Set (ℝ × ℝ × ℝ) := {p | Feasible p.1 p.2.1 p.2.2}

private theorem compact_designs : IsCompact (box ∩ designs) := by
  have hb : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  apply hb.inter_right
  rw [show designs = ⋂ s : ℝ, ⋂ (_ : 0 ≤ s), {p : ℝ × ℝ × ℝ | 0 ≤ D p.1 p.2.1 p.2.2 s}
    by ext p; simp [designs, Feasible]]
  refine isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_le continuous_const ?_
  unfold D m₁₁ m₂₂
  fun_prop

private theorem mem_designs (hf : Feasible A B t) (hA : 0 < A) (hB : 0 < B)
    (ht : 0 < t) (hc : t ≤ 39/10) : (A,B,t) ∈ box ∩ designs := by
  obtain ⟨ha, ha', hb, hb', hl⟩ := hf.intrinsic_box hA hB ht hc
  exact ⟨⟨⟨ha.le, ha'.le⟩, ⟨hb.le, hb'.le⟩, hl.le, hc⟩, hf⟩

/-- The competitive compact set attains the minimum over the original positive domain. -/
theorem attainment (r : Root) :
    ∃ A B t : ℝ, 0 < A ∧ 0 < B ∧ 0 < t ∧ Feasible A B t ∧
      ∀ a b u : ℝ, 0 < a → 0 < b → 0 < u → Feasible a b u → t ≤ u := by
  have hn : (box ∩ designs).Nonempty :=
    ⟨_, mem_designs (benchmark_feasible r) (A₀_pos r) (β_pos r) (price_pos r)
      ((price_bounds r).2.le.trans (by norm_num))⟩
  have hc : Continuous (fun p : ℝ × ℝ × ℝ => p.2.2) := continuous_snd.snd
  obtain ⟨⟨A,B,t⟩, hm, hmin⟩ := compact_designs.exists_isMinOn hn hc.continuousOn
  have hbox : (1/228 ≤ A ∧ A ≤ 60) ∧ (1/10 ≤ B ∧ B ≤ 58) ∧ (2 ≤ t ∧ t ≤ 39/10) := hm.1
  refine ⟨A,B,t, lt_of_lt_of_le (by norm_num) hbox.1.1,
    lt_of_lt_of_le (by norm_num) hbox.2.1.1, lt_of_lt_of_le (by norm_num) hbox.2.2.1,
    hm.2, ?_⟩
  intro a b u ha hb hu hf
  rcases le_total u (39/10) with he | he
  · exact hmin (mem_designs hf ha hb hu he)
  · exact hbox.2.2.2.trans he

end
end Mhd.RankOneKypQuartic
