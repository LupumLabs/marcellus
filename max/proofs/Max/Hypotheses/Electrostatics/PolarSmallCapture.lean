import Max.Hypotheses.Electrostatics.PolarGapCapture
import Max.Hypotheses.Electrostatics.PolarResidualCapture
import Max.Hypotheses.Electrostatics.PolarSmall

/-! # Captured node selection for measured harmonic bands -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

open Aeneas Aeneas.Std Result MaxStripSource.strip JetControl
open scoped RealInnerProductSpace

set_option autoImplicit false

private theorem checked_word (k : ℕ) :
    match Option.ofResult (UScalar.tryMk .U32 k) with
    | some a => a.val = k
    | none => U32.max < k := by
  have h := UScalar.tryMk_eq .U32 k
  cases eq : UScalar.tryMk .U32 k <;> rw [eq] at h <;> simp only [Option.ofResult] at h ⊢
  · exact h.1
  · simp only [UScalar.inBounds, UScalarTy.numBits] at h
    scalar_tac

/-- Word overflow can only discard a rank already beyond the order. -/
theorem spectral_buffered_spec (D m q : U32) :
    if 0 < q.val ∧ m.val < D.val ∧ max m.val 1 + m.val*q.val + 1 ≤ (D.val+m.val+1)/2 then
      ∃ n, spectral_buffered_node D m q = ok (some n) ∧
        n.order.val = (D.val+m.val+1)/2 ∧ n.rank_from_right.val = max m.val 1 + m.val*q.val + 1
    else spectral_buffered_node D m q = ok none := by
  have base := spectral_gap_spec D m
  have prod : match U32.checked_mul m q with
    | some a => a.val = m.val*q.val
    | none => U32.max < m.val*q.val := checked_word _
  unfold spectral_buffered_node
  by_cases zero : q = 0#u32
  · subst q
    simp
  rw [if_neg zero]
  have hq : 0 < q.val := by scalar_tac
  split at base
  next band =>
    obtain ⟨n, run, order, rank⟩ := base
    have hi : n.order.val ≤ U32.max := by scalar_tac
    rw [run]
    simp only [lift, bind_tc_ok]
    cases eq : U32.checked_mul m q with
    | none =>
      rw [eq] at prod
      simp only at prod
      rw [if_neg (by omega)]
    | some a =>
      rw [eq] at prod
      simp only at prod
      let extra := if m = 0#u32 then 1#u32 else a
      have add : match U32.checked_add n.rank_from_right extra with
        | some v => v.val = n.rank_from_right.val + extra.val
        | none => U32.max < n.rank_from_right.val + extra.val := checked_word _
      have value : n.rank_from_right.val + extra.val = max m.val 1 + m.val*q.val + 1 := by
        unfold extra
        split
        next h => subst m; simp at rank ⊢; omega
        next h =>
          have hm : 0 < m.val := by scalar_tac
          omega
      simp only
      rw [show (if m = 0#u32 then ok 1#u32 else ok a) = ok extra by unfold extra; split <;> rfl]
      simp only [bind_tc_ok]
      cases eq' : U32.checked_add n.rank_from_right extra with
      | none =>
        rw [eq'] at add
        simp only at add
        rw [if_neg (by omega)]
      | some v =>
        rw [eq'] at add
        simp only at add
        simp only [UScalar.le_equiv]
        by_cases fits : v.val ≤ n.order.val
        · rw [if_pos fits, if_pos (by omega)]
          exact ⟨_, rfl, order, add.trans value⟩
        · rw [if_neg fits, if_neg (by omega)]
  next band =>
    rw [if_neg (by omega), base]
    simp only [lift, bind_tc_ok]

variable {D m q : U32} {n : LegendreNode}

theorem buffered_selected (run : spectral_buffered_node D m q = ok (some n)) :
    0 < q.val ∧ m.val < D.val ∧ n.order.val = (D.val+m.val+1)/2 ∧
    n.rank_from_right.val = max m.val 1 + m.val*q.val + 1 ∧
    n.rank_from_right.val ≤ n.order.val := by
  have spec := spectral_buffered_spec D m q
  split at spec
  next h =>
    obtain ⟨u, eq, order, rank⟩ := spec
    obtain rfl := Option.some.inj (Result.ok.inj (eq.symm.trans run))
    exact ⟨h.1, h.2.1, order, rank, by omega⟩
  next => rw [spec] at run; cases Result.ok.inj run

theorem buffered_rank (run : spectral_buffered_node D m q = ok (some n)) :
    0 < n.rank_from_right.val ∧ n.rank_from_right.val ≤ n.order.val := by
  obtain ⟨_, _, _, rank, hi⟩ := buffered_selected run
  omega

variable {ι : Type*} [Fintype ι] {x : ι → UnitNode Ambient} {w : ι → ℝ}

/-- The symbolic root certifies a bound on the midpoint, hence the affine
correction in the conclusion. The caller supplies a certified residual budget. -/
theorem spectral_buffered_support {R : ℝ} (run : spectral_buffered_node D m q = ok (some n))
    (a : UnitNode Ambient) (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (budget : residual (projection a x w) m.val D.val ≤ R)
    (precision : DensityPrecision n.order.val m.val q.val 1 (2*R)) :
    ∃ i, 0 < w i ∧ 2 * node n.order.val n.rank_from_right.val (buffered_rank run) - 1 ≤
      ⟪a.val, (x i).val⟫ := by
  obtain ⟨stride, band, order, rank, hi⟩ := buffered_selected run
  suffices ∀ k (hk : 0 < k ∧ k ≤ n.order.val), k = max m.val 1 + m.val*q.val + 1 →
      ∃ i, 0 < w i ∧ 2 * node n.order.val k hk - 1 ≤ ⟪a.val, (x i).val⟫ from this _ _ rank
  rintro _ hk rfl
  exact buffered_support band order stride hk.2 a hw mass budget precision

/-- Uniform row bounds use both captured words without floating-point arithmetic. -/
theorem captured_uniform_support {weight : U64} {ε : ℝ}
    (run : spectral_buffered_node D m q = ok (some n))
    (scale : spectral_residual_weight D m = ok (some weight))
    (a : UnitNode Ambient) (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (rows : ∀ d, m.val < d → d ≤ D.val → |projection a x w (normalized d)| ≤ ε)
    (precision : DensityPrecision n.order.val m.val q.val 1 (2*(weight.val * ε))) :
    ∃ i, 0 < w i ∧ 2 * node n.order.val n.rank_from_right.val (buffered_rank run) - 1 ≤
      ⟪a.val, (x i).val⟫ :=
  spectral_buffered_support run a hw mass (uniform_budget scale rows) precision

/-- At degree 80 with two free rows, tolerance 2⁻⁴² needs a wider stride.
Both the multiplier and the seventh root selection reduce in the kernel. -/
theorem stride_two_example (a : UnitNode Ambient) (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (rows : ∀ d, 2 < d → d ≤ 80 → |projection a x w (normalized d)| ≤ 1/2^42) :
    ¬ DensityPrecision 41 2 1 1 (2*(6552*(1/2^42))) ∧
    ∃ i, 0 < w i ∧ 2 * node 41 7 (by decide) - 1 ≤ ⟪a.val, (x i).val⟫ := by
  have run : spectral_buffered_node 80#u32 2#u32 2#u32 = ok (some ⟨41#u32, 7#u32⟩) := by rfl
  have scale : spectral_residual_weight 80#u32 2#u32 = ok (some 6552#u64) := by rfl
  constructor
  · norm_num [DensityPrecision, Nat.choose, Nat.factorial]
  · refine captured_uniform_support (ε := 1/2^42) run scale a hw mass rows ?_
    change DensityPrecision 41 2 2 1 (2*((6552:ℕ)*(1/2^42)))
    norm_num [DensityPrecision, Nat.choose, Nat.factorial]

/-- info: 'Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap.captured_uniform_support'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms captured_uniform_support

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap
