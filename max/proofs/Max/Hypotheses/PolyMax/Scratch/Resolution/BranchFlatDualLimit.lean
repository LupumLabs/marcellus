import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatDualMinor
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatDualSeven
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatDualPhysical

/-! # An explicit exceptional class in seven coefficients

The class consists of harmonic tensors whose degree-four multiplication
matrix has all maximal minors zero. On its complement a quantitative
lower bound for even one minor suffices. On bounded parameters, uniform
smallness of these finitely many minors implies proximity to the class.
This last implication is qualitative and uses compactness.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatDualLimit

open Filter Topology Set Finset
open BranchFlatDualMatrix BranchFlatDualMinor BranchFlatDualSeven BranchFlatDualPhysical

set_option autoImplicit false
noncomputable section

variable {n b d W : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

/-- Real parameter set cut out by the maximal minors. -/
def Exceptional (a : Parameters) : Prop := ∀ σ, minor (form a) σ = 0

/-- Quantitative inequalities testing the same explicit polynomials. -/
def Thin (a : Parameters) (W : ℕ) : Prop :=
  ∀ σ, (2:ℝ)^W * |minor (form a) σ| < (2:ℝ)^135

def box : Set Parameters := Icc (fun _ => -12) (fun _ => 12)

/-- No common frame choice or spatial radius is required. -/
theorem necessary (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (failed : BranchFlatPopulation.Failed p q x b d) (cap : 4 ≤ b) :
    pack (tensor p q x) ∈ box ∧ Thin (pack (tensor p q x)) (d-4) := by
  have bd := BranchFlatDualPhysical.bounded live off
  have over (j : Fin 7) := abs_le.mp (BranchFlatDualSeven.bounded bd j)
  refine ⟨⟨fun j => (over j).1,fun j => (over j).2⟩,?_⟩
  obtain ⟨u,weak⟩ := obstruction failed cap
  intro σ
  rw [recover (BranchFlatDualPhysical.harmonic off q)]
  exact minors bd weak σ

theorem antitone {a : Parameters} {V : ℕ} (h : Thin a W) (le : V ≤ W) : Thin a V :=
  fun σ => lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) le) (abs_nonneg _)) (h σ)

private theorem entry (r : Row) (c : Column) : Continuous (fun a => table (form a) r c) := by
  simp only [table,Matrix.of_apply]
  refine continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ => ?_
  by_cases eq : combine c.2 k l = r
  · simp only [if_pos eq]
    exact BranchFlatDualSeven.continuous _ _ _
  simp only [if_neg eq]
  exact continuous_const

theorem continuous_minor (σ : Row → Column) : Continuous (fun a => minor (form a) σ) := by
  have h : Continuous (fun a => (table (form a)).submatrix id σ) :=
    continuous_pi fun i => continuous_pi fun j => entry i (σ j)
  exact h.matrix_det

/-- Any bounded parameter limit as the tests tighten lies in the common zero set. -/
theorem limit {a : ℕ → Parameters} {φ : ℕ → ℕ} {z : Parameters}
    (weak : ∀ i, Thin (a i) i) (mono : StrictMono φ)
    (conv : Tendsto (a ∘ φ) atTop (𝓝 z)) : Exceptional z := by
  intro σ
  have h := ((continuous_minor σ).tendsto z).comp conv
  have dec : Tendsto (fun i => (2:ℝ)^135 / (2:ℝ)^(φ i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ) < 2)).comp mono.tendsto_atTop)
  apply tendsto_nhds_unique h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) dec
  simp only [Function.comp_apply,Real.norm_eq_abs]
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (weak (φ i) σ).le

theorem proximity {ε : ℝ} (pos : 0 < ε) :
    ∃ W : ℕ, ∀ a ∈ box, Thin a W → ∃ v ∈ box, Exceptional v ∧ dist a v < ε := by
  by_contra! bad
  choose a mem low far using bad
  have compact : IsCompact box := isCompact_Icc
  obtain ⟨v,hv,φ,mono,conv⟩ := compact.tendsto_subseq mem
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp conv ε pos).exists
  exact hi.not_ge (far (φ i) v hv (limit low mono conv))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatDualLimit
