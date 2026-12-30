import Max.Hypotheses.PolyMax.Axial.Rolle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting zeros and forcing a gap in a reduced scalar field

A nonvanishing derivative of order `k` allows at most `k` distinct zeros.
A quantitative lower bound also prevents the whole interval from staying
near zero. The second conclusion is needed to trap a spatial component
inside a chart. Both arguments work for arbitrary finite derivative chains.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchChartDiff

open Set

set_option autoImplicit false
noncomputable section

variable {I : Set ℝ} {h : ℕ → ℝ → ℝ} {k : ℕ} {a b ε γ : ℝ}

/-- The functions are successive derivatives on the given set, including its endpoints. -/
def Chain (h : ℕ → ℝ → ℝ) (I : Set ℝ) (k : ℕ) : Prop :=
  ∀ i < k, ∀ t ∈ I, HasDerivAt (h i) (h (i + 1) t) t

/-- Interlacing counts distinct zeros even when some of them are multiple. -/
theorem count (interval : I.OrdConnected) (der : Chain h I k)
    (last : ∀ t ∈ I, h k t ≠ 0) : {t ∈ I | h 0 t = 0}.encard ≤ k := by
  induction k generalizing h with
  | zero =>
    have none : {t ∈ I | h 0 t = 0} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun t ht => last t ht.1 ht.2
    simp [none]
  | succ k ih =>
    have bound : {t ∈ I | h 1 t = 0}.encard ≤ k :=
      ih (h := fun i => h (i+1)) (fun i hi => der (i+1) (Nat.succ_lt_succ hi)) last
    have fin := finite_of_encard_le_coe bound
    rw [fin.encard_eq_coe_toFinset_card, ENat.coe_le_coe] at bound
    suffices step : ∀ s : Finset ℝ, (↑s : Set ℝ) ⊆ {t ∈ I | h 0 t = 0} →
        s.card ≤ k + 1 by
      have f := Axial.finite_of_card_bound step
      have good := step f.toFinset f.coe_toFinset.subset
      rw [f.encard_eq_coe_toFinset_card, ENat.coe_le_coe]
      exact good
    intro s hs
    refine le_trans (Finset.card_le_of_interleaved (t := fin.toFinset) ?_)
      (Nat.add_le_add_right bound 1)
    intro x hx y hy lt _
    have sub := interval.out (hs hx).1 (hs hy).1
    have first (z) (hz : z ∈ Icc x y) := der 0 (Nat.succ_pos _) z (sub hz)
    obtain ⟨z,hz,d⟩ := exists_hasDerivAt_eq_slope (h 0) (h 1) lt
      (fun t ht => (first t ht).continuousAt.continuousWithinAt)
      (fun t ht => first t (Ioo_subset_Icc_self ht))
    rw [(hs hx).2, (hs hy).2, sub_self, zero_div] at d
    exact ⟨z, fin.mem_toFinset.mpr ⟨sub (Ioo_subset_Icc_self hz), d⟩, hz⟩

/-- Cost of using the first and last quarters at each difference step. -/
def cost : ℕ → ℝ
  | 0 => 1
  | k+1 => 4 * 4^k * cost k

private theorem step {u v w l r d C : ℝ} (hd : 0 < d)
    (sep : d / 2 ≤ r - l) (eq : w = (v - u) / (r - l))
    (left : |u| * (d/4)^k ≤ C) (right : |v| * (d/4)^k ≤ C) :
    |w| * d^(k+1) ≤ 4 * 4^k * C := by
  have pos : 0 < r - l := lt_of_lt_of_le (by positivity) sep
  have slope : |w| * d ≤ 2 * (|v| + |u|) := by
    have e : |w| * (r - l) = |v - u| := by
      rw [eq,abs_div,abs_of_pos pos,div_mul_cancel₀ _ pos.ne']
    linarith only [e, abs_sub v u, mul_le_mul_of_nonneg_left sep (abs_nonneg w)]
  calc
    _ = 4^k * (|w| * d * (d / 4)^k) := by
      rw [div_pow,pow_succ]
      field_simp
    _ ≤ 4^k * (2 * (|v| + |u|) * (d/4)^k) := by gcongr
    _ ≤ _ := by
      rw [mul_assoc (4:ℝ) (4^k), mul_left_comm (4:ℝ) (4^k)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [left,right]

/-- A small scalar field on a full interval forces a small derivative somewhere. -/
theorem tiny (der : Chain h I k) (ab : a < b) (sub : Icc a b ⊆ I)
    (small : ∀ t ∈ Icc a b, |h 0 t| ≤ ε) :
    ∃ t ∈ Icc a b, |h k t| * (b-a)^k ≤ cost k * ε := by
  induction k generalizing a b with
  | zero => exact ⟨a,left_mem_Icc.mpr ab.le,by simpa [cost] using small a ⟨le_rfl,ab.le⟩⟩
  | succ k ih =>
    let c := a + (b-a)/4
    let d := b - (b-a)/4
    have trunc : Chain h I k := fun i hi => der i (Nat.lt_succ_of_lt hi)
    have ac : a < c := by unfold c; linarith
    have db : d < b := by unfold d; linarith
    have cd : c + (b-a)/2 = d := by unfold c d; ring
    have A : Icc a c ⊆ Icc a b := Icc_subset_Icc_right (by linarith)
    have B : Icc d b ⊆ Icc a b := Icc_subset_Icc_left (by linarith)
    obtain ⟨l,hl,el⟩ := ih trunc ac (A.trans sub) (fun t ht => small t (A ht))
    obtain ⟨r,hr,er⟩ := ih trunc db (B.trans sub) (fun t ht => small t (B ht))
    have sep : (b-a)/2 ≤ r-l := by linarith only [hl.2,hr.1,cd]
    have lr : l < r := by linarith
    have both : Icc l r ⊆ Icc a b := Icc_subset_Icc hl.1 hr.2
    have atK (z) (hz : z ∈ Icc l r) := der k (Nat.lt_succ_self _) z (sub (both hz))
    obtain ⟨t,ht,slope⟩ := exists_hasDerivAt_eq_slope (h k) (h (k+1)) lr
      (fun z hz => (atK z hz).continuousAt.continuousWithinAt)
      (fun z hz => atK z (Ioo_subset_Icc_self hz))
    rw [show c-a = (b-a)/4 by unfold c; ring] at el
    rw [show b-d = (b-a)/4 by unfold d; ring] at er
    refine ⟨t,both (Ioo_subset_Icc_self ht),?_⟩
    rw [cost, mul_assoc (4 * 4^k)]
    exact step (sub_pos.mpr ab) sep slope el er

/-- Some height in any sufficiently long interval lies outside the prescribed tolerance. -/
theorem gap (der : Chain h I k) (gain : ∀ t ∈ I, γ ≤ |h k t|) (ab : a < b)
    (sub : Icc a b ⊆ I) (strict : cost k * ε < γ * (b-a)^k) :
    ∃ t ∈ Icc a b, ε < |h 0 t| := by
  by_contra! small
  obtain ⟨t,ht,low⟩ := tiny der ab sub small
  have pos := sub_pos.mpr ab
  exact strict.not_ge ((mul_le_mul_of_nonneg_right (gain t (sub ht))
    (pow_nonneg pos.le k)).trans low)

end

end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchChartDiff
