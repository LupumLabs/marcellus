import Max.Hypotheses.PolyMax.Meridian.Dual.Isolation

/-! # Alternating samples on a line through positive charges

Take a point on either side of each site. A sufficiently small translation
of the line preserves the strict signs at all these fixed samples.
-/

namespace Max.Hypotheses.PolyMax.Meridian

open Electrostatics Filter Topology Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {q t : Fin (n+1) → ℝ} {p : Fin (n+1) → Space} {a e v : Space}

theorem alternating_samples (pos : ∀ i, 0 < q i) (unit : ‖e‖ = 1) (he : 0 < ⟪e,v⟫)
    (line : ∀ i, a + t i • e = p i) (order : StrictMono t) :
    ∃ L R : Fin (n+1) → ℝ, (∀ i, L i < R i) ∧ (∀ i j, i < j → R i < L j) ∧
      ∀ᶠ b in 𝓝 a, ∀ i, ⟪field p q (b + L i • e),v⟫ < 0 ∧
        0 < ⟪field p q (b + R i • e),v⟫ := by
  have side (i) : ∀ᶠ d in 𝓝[>] (0 : ℝ),
      ⟪field p q (a + (t i - d) • e),v⟫ < 0 ∧
      0 < ⟪field p q (a + (t i + d) • e),v⟫ := by
    have h := pole_sign pos unit he (b := t i) ⟨i,line i⟩
    obtain ⟨r,hr,good⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with d hd dr
    change 0 < d at hd
    have lt := sub_lt_self (t i) hd
    have gt := lt_add_of_pos_right (t i) hd
    have l := good (y := t i-d) (by simpa [Real.dist_eq, abs_of_pos hd] using dr) lt.ne
    have r := good (y := t i+d) (by simpa [Real.dist_eq, abs_of_pos hd] using dr) gt.ne'
    exact ⟨neg_of_mul_pos_right l (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr lt.le) (abs_nonneg _)), pos_of_mul_pos_right r
      (mul_nonneg (sub_nonneg.mpr gt.le) (abs_nonneg _))⟩
  have sep : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ i j, i < j → t i + d < t j - d := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases lt : i < j
    · have h : ∀ᶠ d in 𝓝 (0 : ℝ), t i + d < t j - d :=
        (continuousAt_const.add continuousAt_id).eventually_lt
          (continuousAt_const.sub continuousAt_id) (by simpa using order lt)
      exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ a _ => a
    exact Eventually.of_forall fun _ h => (lt h).elim
  obtain ⟨d,hd,signs,spread⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ))
    (a := (0:ℝ))).and ((eventually_all.mpr side).and sep)).exists
  change 0 < d at hd
  have c (s : ℝ) (avoid : ∀ j, s ≠ t j) :
      ContinuousAt (fun b => ⟪field p q (b + s • e),v⟫) a := by
    have away (j) : a + s • e ≠ p j := by
      rw [← line, ne_eq, add_right_inj]
      exact fun h => avoid j (smul_left_injective ℝ (norm_ne_zero_iff.mp
        (unit.trans_ne one_ne_zero)) h)
    exact ((analyticAt_field away q).continuousAt.comp
      (f := fun b : Space => b + s • e) (continuousAt_id.add continuousAt_const)).inner continuousAt_const
  refine ⟨fun i => t i - d, fun i => t i + d, fun _ => by dsimp; linarith, spread,
    eventually_all.mpr fun i => ?_⟩
  have none (j) : t i - d ≠ t j ∧ t i + d ≠ t j := by
    rcases lt_trichotomy i j with h | h | h
    · constructor <;> linarith [spread i j h]
    · subst j; constructor <;> linarith
    · constructor <;> linarith [spread j i h]
  exact ((c _ (fun j => (none j).1)).eventually (gt_mem_nhds (signs i).1)).and
    ((c _ (fun j => (none j).2)).eventually (lt_mem_nhds (signs i).2))

end
end Max.Hypotheses.PolyMax.Meridian
