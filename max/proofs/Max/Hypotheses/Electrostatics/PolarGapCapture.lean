import Max.Generated.StripSource
import Max.Hypotheses.Electrostatics.PolarGap

/-! # Captured Legendre root selection for a harmonic gap -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

open Aeneas Aeneas.Std Result WP MaxStripSource.strip JetControl
open scoped RealInnerProductSpace

set_option autoImplicit false

/-- Total on all word pairs, including empty bands. -/
theorem spectral_gap_spec (D m : U32) :
    if m.val < D.val then
      ∃ n, spectral_gap_node D m = ok (some n) ∧
        n.order.val = (D.val+m.val+1)/2 ∧ n.rank_from_right.val = m.val+1
    else spectral_gap_node D m = ok none := by
  simp only [spectral_gap_node, ge_iff_le, UScalar.le_equiv]
  split
  next h =>
    rw [if_neg (by omega)]
    obtain ⟨width, sub, vw, _⟩ := spec_imp_exists (U32.sub_spec (x := D) (y := m) h.le)
    obtain ⟨half, div, vh⟩ := spec_imp_exists (U32.div_spec width (y := 2#u32) (by decide))
    change half.val = width.val / 2 at vh
    obtain ⟨order, diff, vo, _⟩ := spec_imp_exists
      (U32.sub_spec (x := D) (y := half) (by omega))
    obtain ⟨rank, add, vr⟩ := spec_imp_exists
      (U32.add_spec (x := m) (y := 1#u32) (by scalar_tac))
    refine ⟨⟨order, rank⟩, ?_, ?_, vr⟩
    · simp only [sub, div, diff, add, bind_tc_ok]
    · change order.val = _
      omega
  next h => rw [if_pos (by omega)]

variable {D m : U32} {n : LegendreNode}

theorem selected (run : spectral_gap_node D m = ok (some n)) :
    m.val < D.val ∧ n.order.val = (D.val+m.val+1)/2 ∧ n.rank_from_right.val = m.val+1 := by
  have spec := spectral_gap_spec D m
  split at spec
  next h =>
    obtain ⟨k, eq, hk⟩ := spec
    obtain rfl := Option.some.inj (Result.ok.inj (eq.symm.trans run))
    exact ⟨h, hk⟩
  next => rw [spec] at run; cases Result.ok.inj run

theorem valid_rank (run : spectral_gap_node D m = ok (some n)) :
    0 < n.rank_from_right.val ∧ n.rank_from_right.val ≤ n.order.val := by
  obtain ⟨band, order, rank⟩ := selected run
  omega

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : ι → UnitNode Ambient} {w : ι → ℝ} {y : κ → UnitNode Ambient} {v : κ → ℝ}
  {s r : ℝ}

/-- Some active site reaches the selected root in every direction. -/
theorem spectral_gap_support (run : spectral_gap_node D m = ok (some n))
    (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (gap : ∀ j < D.val, m.val ≤ j → ∀ f, Band.Layer j f → evaluate x w f = 0)
    (a : UnitNode Ambient) :
    ∃ i, 0 < w i ∧ node n.order.val n.rank_from_right.val (valid_rank run) ≤ ⟪a.val, (x i).val⟫ := by
  obtain ⟨i, hi, largest⟩ := active_max a hw mass x
  obtain ⟨band, order, rank⟩ := selected run
  refine ⟨i, hi, ?_⟩
  suffices ∀ k (hk : 0 < k ∧ k ≤ n.order.val), k = m.val + 1 →
      node n.order.val k hk ≤ ⟪a.val, (x i).val⟫ from this _ _ rank
  rintro _ _ rfl
  exact support band order hw mass gap a largest

/-- The strip bound needs an exact angular gap after pooling the two measures. -/
theorem spectral_gap_strip (run : spectral_gap_node D m = ok (some n))
    (mom : TwoRadius x y w v r D.val)
    (pool : r = 1 ∨ ∀ j < D.val, m.val ≤ j → ∀ f, Band.Layer j f → evaluate y v f = 0)
    (hs : 0 ≤ s) (hs' : s ≤ 1)
    (outer : ∀ i, 0 < w i → xy (x i).val = 0 ∨ (x i).val 2 ^ 2 ≤ s)
    (inner : ∀ i, 0 < v i → (y i).val 2 ^ 2 = 1 ∨ (y i).val 2 ^ 2 ≤ s) :
    1-s ≤ 16 * (1 - node n.order.val n.rank_from_right.val (valid_rank run)) := by
  obtain ⟨a, cap⟩ := strip_axis hs hs'
  have gap := (pooled_gap_iff (m := m.val) mom).mpr pool
  have hw : ∀ i, 0 ≤ Sum.elim w v i := Sum.rec mom.outer mom.inner
  have mass : ∑ i, Sum.elim w v i = 1 := by
    rw [Fintype.sum_sum_type]
    exact mom.mass
  obtain ⟨i, active, hit⟩ := spectral_gap_support run hw mass gap a
  have site : xy (Sum.elim x y i).val = 0 ∨ (Sum.elim x y i).val 2 ^ 2 ≤ s := by
    cases i with
    | inl k => exact outer k active
    | inr k =>
      rcases inner k active with pole | belt
      · left
        have zero : (y k).val 0 = 0 := by nlinarith [Cubic.sphere_eq (y k), sq_nonneg ((y k).val 1)]
        change (y k).val 0 * (y k).val 1 = 0
        rw [zero, zero_mul]
      · exact Or.inr belt
  linarith [hit.trans (cap _ site)]

/-- info: 'Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap.spectral_gap_strip'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spectral_gap_strip

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap
