import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.Cone
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.Transfer
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.Schur
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ShiftedTail
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.FloorForms
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A weak hyperplane makes `diagonal_floor_transfer` sharp and shows the need for `ε ≤ σ` in
`core_tail_floor` and `0 < σ` in `cross_sq_le_missed_core_mul_shifted_tail`. Two
conforming detectors pass the substituted block test and fail the comparison, and the detector
projection is a conforming test certifying a strictly smaller floor than the weak projection. A
third hyperplane passes the exact Schur test where every uniform scalar margin is negative. A
line shows the cone radius cannot double, and another attains the sharp cone constant at radius
`1/40`. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.Controls

noncomputable section

section Lines

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem norm_sq_line (k u : E) :
    ‖(ℝ ∙ k).starProjection u‖ ^ 2 = inner ℝ k u ^ 2 / ‖k‖ ^ 2 := by
  rw [Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  rcases eq_or_ne ‖k‖ 0 with hk | hk
  · simp [hk]
  · field_simp

private theorem norm_sq_hyperplane (k u : E) :
    ‖(ℝ ∙ k)ᗮ.starProjection u‖ ^ 2 = ‖u‖ ^ 2 - inner ℝ k u ^ 2 / ‖k‖ ^ 2 := by
  have h := (ℝ ∙ k).norm_sq_eq_add_norm_sq_starProjection u
  rw [norm_sq_line] at h
  linarith

private theorem inner_line (k x y : E) :
    inner ℝ ((ℝ ∙ k).starProjection x) y = inner ℝ k x * inner ℝ k y / ‖k‖ ^ 2 := by
  rw [Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id, real_inner_smul_left]
  ring

private theorem inner_hyperplane (k x y : E) :
    inner ℝ ((ℝ ∙ k)ᗮ.starProjection x) y =
      inner ℝ x y - inner ℝ k x * inner ℝ k y / ‖k‖ ^ 2 := by
  rw [Submodule.starProjection_orthogonal_val, inner_sub_left, inner_line]

private theorem norm_sq_smul (c : ℝ) (u : E) : ‖c • u‖ ^ 2 = c ^ 2 * ‖u‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

end Lines

namespace Contraction

abbrev Space := EuclideanSpace ℝ (Fin 6)

/-- Normal of the weak hyperplane. The first two entries realize the contraction. -/
def normal : Space := !₂[441, -34100, 18459, 266, 9, 1]
def core : Space := !₂[1, 0, 0, 0, 0, 0]
def tail : Space := !₂[0, 1, 0, 0, 0, 0]
abbrev weak : Submodule ℝ Space := (ℝ ∙ normal)ᗮ

private theorem normal_sq : ‖normal‖ ^ 2 = 1503810000 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [normal, Fin.sum_univ_succ]

private theorem core_sq : ‖core‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [core, Fin.sum_univ_succ]

private theorem tail_sq : ‖tail‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [tail, Fin.sum_univ_succ]

private theorem normal_core : inner ℝ normal core = 441 := by
  norm_num [normal, core, PiLp.inner_apply, Fin.sum_univ_succ]

private theorem normal_tail : inner ℝ normal tail = -34100 := by
  norm_num [normal, tail, PiLp.inner_apply, Fin.sum_univ_succ]

private theorem core_tail : inner ℝ core tail = 0 := by
  norm_num [core, tail, PiLp.inner_apply, Fin.sum_univ_succ]

/-- The weak compression on the core and tail axes is the contraction
`[[1 - ε, 1/100], [1/100, α]]` with `α = 100/441` and `ε = 441/3410000`. -/
theorem contraction_compression :
    inner ℝ core tail = 0 ∧
      ‖weak.starProjection core‖ ^ 2 = 1 - 441 / 3410000 ∧
      inner ℝ (weak.starProjection core) tail = 1 / 100 ∧
      ‖weak.starProjection tail‖ ^ 2 = 100 / 441 := by
  refine ⟨core_tail, ?_, ?_, ?_⟩
  · rw [norm_sq_hyperplane, core_sq, normal_core, normal_sq]
    norm_num
  · rw [inner_hyperplane, core_tail, normal_core, normal_tail, normal_sq]
    norm_num
  · rw [norm_sq_hyperplane, tail_sq, normal_tail, normal_sq]
    norm_num

private theorem split_values (c d : ℝ) :
    ‖c • core + d • tail‖ ^ 2 = c ^ 2 + d ^ 2 ∧
      ‖weak.starProjection (c • core + d • tail)‖ ^ 2 =
        c ^ 2 + d ^ 2 - (441 * c - 34100 * d) ^ 2 / 1503810000 := by
  have hn : ‖c • core + d • tail‖ ^ 2 = c ^ 2 + d ^ 2 := by
    rw [norm_sq_add_of_inner_eq_zero (by
      rw [real_inner_smul_left, real_inner_smul_right, core_tail, mul_zero, mul_zero]),
      norm_sq_smul, norm_sq_smul, core_sq, tail_sq, mul_one, mul_one]
  refine ⟨hn, ?_⟩
  rw [norm_sq_hyperplane, hn, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    normal_core, normal_tail, normal_sq]
  ring

/-- Lemma 2 is sharp. The core floor `1 - ε` and the tail floor `α` hold with equality on
their axes, and `441 e₁ - 34100 e₂` has Rayleigh quotient `α - ε < α`. -/
theorem diagonal_floor_sharp :
    (∀ c : ℝ, (1 - 441 / 3410000) * ‖c • core‖ ^ 2 = ‖weak.starProjection (c • core)‖ ^ 2) ∧
      (∀ d : ℝ, 100 / 441 * ‖d • tail‖ ^ 2 = ‖weak.starProjection (d • tail)‖ ^ 2) ∧
      ‖weak.starProjection ((441 : ℝ) • core + (-34100 : ℝ) • tail)‖ ^ 2 =
        ((1 - 441 / 3410000) + 100 / 441 - 1) *
          ‖(441 : ℝ) • core + (-34100 : ℝ) • tail‖ ^ 2 ∧
      ‖weak.starProjection ((441 : ℝ) • core + (-34100 : ℝ) • tail)‖ ^ 2 <
        100 / 441 * ‖(441 : ℝ) • core + (-34100 : ℝ) • tail‖ ^ 2 := by
  have hc (c : ℝ) := split_values c 0
  have ht (d : ℝ) := split_values 0 d
  simp only [zero_smul, add_zero, zero_add] at hc ht
  obtain ⟨hn, hp⟩ := split_values 441 (-34100)
  refine ⟨fun c => ?_, fun d => ?_, ?_, ?_⟩
  · rw [(hc c).1, (hc c).2]
    ring
  · rw [(ht d).1, (ht d).2]
    ring
  · rw [hn, hp]
    norm_num
  · rw [hn, hp]
    norm_num

/-- Theorem 3 without `ε ≤ σ` is false. Take `σ = 0`, `ε = 441/3410000`, zero native kernels and
the exact weak trial `g = P v`. -/
theorem core_tail_floor_requires_tolerance :
    ¬ ∀ (α σ ε : ℝ) (v z g y : Space), 0 ≤ ε → α + σ ≤ 1 → z ∈ (⊥ : Submodule ℝ Space) →
      g ∈ weak → (1 - ε) * ‖v - z‖ ^ 2 ≤ dualLower v g → y ∈ (⊥ : Submodule ℝ Space)ᗮ →
      inner ℝ v y = 0 → (α + σ) * ‖y‖ ^ 2 ≤ ‖weak.starProjection y‖ ^ 2 →
      α * ‖v - (⊥ : Submodule ℝ Space).starProjection v + y‖ ^ 2 ≤
        ‖weak.starProjection (v - (⊥ : Submodule ℝ Space).starProjection v + y)‖ ^ 2 := by
  intro h
  obtain ⟨hcore, htail, -, hfail⟩ := diagonal_floor_sharp
  have horth : inner ℝ ((441 : ℝ) • core) ((-34100 : ℝ) • tail) = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, core_tail, mul_zero, mul_zero]
  have hv := h (100 / 441) 0 (441 / 3410000) ((441 : ℝ) • core) 0
    (weak.starProjection ((441 : ℝ) • core)) ((-34100 : ℝ) • tail) (by norm_num) (by norm_num)
    (Submodule.zero_mem _) (Submodule.starProjection_apply_mem _ _)
    (by rw [dualLower_projection, sub_zero, hcore]) (by simp) horth
    (by rw [add_zero, htail])
  rw [Submodule.starProjection_bot, zero_apply, sub_zero] at hv
  exact absurd hv (not_le.mpr hfail)

/-- `0 < σ` cannot be dropped from `missed_le_shifted_tail` or
`cross_sq_le_missed_core_mul_shifted_tail`. At `σ = 0` the coefficient `(1 - α - σ) / σ` is `0`,
while the tail has floor `α = 100/441`, missed energy `341/441` and, by
`contraction_compression`, cross pairing `1/100` with the orthogonal core. -/
theorem shifted_tail_requires_shift :
    inner ℝ core tail = 0 ∧ (100 / 441 + 0) * ‖tail‖ ^ 2 ≤ ‖weak.starProjection tail‖ ^ 2 ∧
      ‖tail‖ ^ 2 - ‖weak.starProjection tail‖ ^ 2 = 341 / 441 ∧
      ¬ ‖tail‖ ^ 2 - ‖weak.starProjection tail‖ ^ 2 ≤
        (1 - 100 / 441 - 0) / 0 * (‖weak.starProjection tail‖ ^ 2 - 100 / 441 * ‖tail‖ ^ 2) ∧
      ¬ inner ℝ (weak.starProjection core) tail ^ 2 ≤
        (1 - 100 / 441 - 0) / 0 * (‖core‖ ^ 2 - ‖weak.starProjection core‖ ^ 2) *
          (‖weak.starProjection tail‖ ^ 2 - 100 / 441 * ‖tail‖ ^ 2) := by
  obtain ⟨horth, -, hs, ht⟩ := contraction_compression
  refine ⟨horth, ?_, ?_, ?_, ?_⟩
  · rw [ht, tail_sq]
    norm_num
  · rw [ht, tail_sq]
    norm_num
  · rw [ht, tail_sq, div_zero, zero_mul]
    norm_num
  · rw [hs, div_zero, zero_mul, zero_mul]
    norm_num

end Contraction

abbrev Space := EuclideanSpace ℝ (Fin 3)

def e₁ : Space := !₂[1, 0, 0]
def e₂ : Space := !₂[0, 1, 0]
abbrev L : Submodule ℝ Space := ℝ ∙ e₁
abbrev H : Submodule ℝ Space := ℝ ∙ e₂

private theorem e₁_sq : ‖e₁‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [e₁, Fin.sum_univ_succ]

private theorem e₂_sq : ‖e₂‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [e₂, Fin.sum_univ_succ]

private theorem e₁_e₂ : inner ℝ e₁ e₂ = 0 := by
  norm_num [e₁, e₂, PiLp.inner_apply, Fin.sum_univ_succ]

private theorem sum_sq : ‖e₁ + e₂‖ ^ 2 = 2 := by
  rw [norm_sq_add_of_inner_eq_zero e₁_e₂, e₁_sq, e₂_sq]
  norm_num

/-- A weak gradient hyperplane `kᗮ` with a detector line `t ⊆ kᗮ` passes the substituted block
test when the inherited core floor is `α + δ`, the detector tail shift is nonnegative and the
detector cross block vanishes. The comparison at `α` still fails on `e₁ + e₂`. -/
private theorem substitution_fails (k t : Space) {α δ : ℝ} (hkt : inner ℝ k t = 0)
    (ht₁ : inner ℝ t e₁ = 0) (hcore : α + δ ≤ 1 - inner ℝ k e₁ ^ 2 / ‖k‖ ^ 2)
    (htail : α ≤ inner ℝ t e₂ ^ 2 / ‖t‖ ^ 2)
    (hfail : 2 - (inner ℝ k e₁ + inner ℝ k e₂) ^ 2 / ‖k‖ ^ 2 < α * 2) :
    ℝ ∙ t ≤ (ℝ ∙ k)ᗮ ∧ (∀ x ∈ L, ∀ y ∈ H, inner ℝ x y = 0) ∧
      (∀ x ∈ L, (α + δ) * ‖x‖ ^ 2 ≤ ‖(ℝ ∙ k)ᗮ.starProjection x‖ ^ 2) ∧
      (∀ y ∈ H, 0 ≤ ‖(ℝ ∙ t).starProjection y‖ ^ 2 - α * ‖y‖ ^ 2) ∧
      (∀ x ∈ L, ∀ y ∈ H, inner ℝ ((ℝ ∙ t).starProjection x) y = 0) ∧
      ¬ ∀ u ∈ L ⊔ H, α * ‖u‖ ^ 2 ≤ ‖(ℝ ∙ k)ᗮ.starProjection u‖ ^ 2 := by
  refine ⟨(Submodule.span_singleton_le_iff_mem _ _).mpr
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hkt), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [real_inner_smul_left, real_inner_smul_right, e₁_e₂, mul_zero, mul_zero]
  · intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [norm_sq_hyperplane, norm_sq_smul, e₁_sq, real_inner_smul_right]
    have h := mul_le_mul_of_nonneg_left hcore (sq_nonneg c)
    rw [mul_sub, mul_one, mul_div_assoc', ← mul_pow] at h
    linarith
  · intro y hy
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [norm_sq_line, norm_sq_smul, e₂_sq, real_inner_smul_right, mul_pow, mul_one,
      mul_div_assoc]
    nlinarith [mul_le_mul_of_nonneg_left htail (sq_nonneg d)]
  · intro x hx y _
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [inner_line, real_inner_smul_right, ht₁, mul_zero, zero_mul, zero_div]
  · intro h
    have hu := h (e₁ + e₂) (Submodule.add_mem_sup (Submodule.mem_span_singleton_self e₁)
      (Submodule.mem_span_singleton_self e₂))
    rw [norm_sq_hyperplane, sum_sq, inner_add_right] at hu
    linarith

namespace Detector

def kernel : Space := !₂[2, 2, 1]
def test : Space := !₂[0, 1, -2]
abbrev weak : Submodule ℝ Space := (ℝ ∙ kernel)ᗮ
abbrev T : Submodule ℝ Space := ℝ ∙ test

private theorem kernel_sq : ‖kernel‖ ^ 2 = 9 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [kernel, Fin.sum_univ_succ]

private theorem test_sq : ‖test‖ ^ 2 = 5 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [test, Fin.sum_univ_succ]

private theorem kernel_e₁ : inner ℝ kernel e₁ = 2 := by
  norm_num [kernel, e₁, PiLp.inner_apply, Fin.sum_univ_succ]

private theorem kernel_e₂ : inner ℝ kernel e₂ = 2 := by
  norm_num [kernel, e₂, PiLp.inner_apply, Fin.sum_univ_succ]

private theorem test_e₁ : inner ℝ test e₁ = 0 := by
  norm_num [test, e₁, PiLp.inner_apply, Fin.sum_univ_succ]

private theorem test_e₂ : inner ℝ test e₂ = 1 := by
  norm_num [test, e₂, PiLp.inner_apply, Fin.sum_univ_succ]

private theorem kernel_test : inner ℝ kernel test = 0 := by
  norm_num [kernel, test, PiLp.inner_apply, Fin.sum_univ_succ]

/-- The detector blocks of the counterexample have tail coefficient `1/5` and cross entry zero. The
true compression has entries `5/9` and `-4/9`. On `e₁ + e₂` the squared ratio is `9`. The
enclosure is an equality since the missed projection has rank one. -/
theorem adversary_entries :
    ‖weak.starProjection e₁‖ ^ 2 = 5 / 9 ∧ inner ℝ (weak.starProjection e₁) e₂ = -(4 / 9) ∧
      ‖weak.starProjection e₂‖ ^ 2 = 5 / 9 ∧ ‖T.starProjection e₁‖ ^ 2 = 0 ∧
      inner ℝ (T.starProjection e₁) e₂ = 0 ∧ ‖T.starProjection e₂‖ ^ 2 = 1 / 5 ∧
      ‖e₁ + e₂‖ ^ 2 = 2 ∧ ‖weak.starProjection (e₁ + e₂)‖ ^ 2 = 2 / 9 ∧
      ‖e₁ + e₂‖ ^ 2 = 9 * ‖weak.starProjection (e₁ + e₂)‖ ^ 2 ∧
      (inner ℝ (weak.starProjection e₁) e₂ - inner ℝ (T.starProjection e₁) e₂) ^ 2 =
        (‖weak.starProjection e₁‖ ^ 2 - ‖T.starProjection e₁‖ ^ 2) *
          (‖weak.starProjection e₂‖ ^ 2 - ‖T.starProjection e₂‖ ^ 2) := by
  have h11 : ‖weak.starProjection e₁‖ ^ 2 = 5 / 9 := by
    rw [norm_sq_hyperplane, e₁_sq, kernel_e₁, kernel_sq]
    norm_num
  have h12 : inner ℝ (weak.starProjection e₁) e₂ = -(4 / 9) := by
    rw [inner_hyperplane, e₁_e₂, kernel_e₁, kernel_e₂, kernel_sq]
    norm_num
  have h22 : ‖weak.starProjection e₂‖ ^ 2 = 5 / 9 := by
    rw [norm_sq_hyperplane, e₂_sq, kernel_e₂, kernel_sq]
    norm_num
  have t11 : ‖T.starProjection e₁‖ ^ 2 = 0 := by
    rw [norm_sq_line, test_e₁]
    norm_num
  have t12 : inner ℝ (T.starProjection e₁) e₂ = 0 := by
    rw [inner_line, test_e₁, zero_mul, zero_div]
  have t22 : ‖T.starProjection e₂‖ ^ 2 = 1 / 5 := by
    rw [norm_sq_line, test_e₂, test_sq]
    norm_num
  have hw : ‖weak.starProjection (e₁ + e₂)‖ ^ 2 = 2 / 9 := by
    rw [norm_sq_hyperplane, sum_sq, inner_add_right, kernel_e₁, kernel_e₂, kernel_sq]
    norm_num
  refine ⟨h11, h12, h22, t11, t12, t22, sum_sq, hw, ?_, ?_⟩
  · rw [sum_sq, hw]
    norm_num
  · rw [h11, h12, h22, t11, t12, t22]
    norm_num

/-- The inference "detector blocks pass the block test, hence factor `5/2`" is false. With
`α = 4/25` and inherited core room `δ = 9/100`, the substituted Schur hypotheses hold with
`γ = 0` and the floor `α` fails. -/
theorem detector_substitution_fails :
    T ≤ weak ∧ (∀ x ∈ L, ∀ y ∈ H, inner ℝ x y = 0) ∧
      (∀ x ∈ L, (4 / 25 + 9 / 100) * ‖x‖ ^ 2 ≤ ‖weak.starProjection x‖ ^ 2) ∧
      (∀ y ∈ H, 0 ≤ ‖T.starProjection y‖ ^ 2 - 4 / 25 * ‖y‖ ^ 2) ∧
      (∀ x ∈ L, ∀ y ∈ H, inner ℝ (T.starProjection x) y = 0) ∧
      ¬ ∀ u ∈ L ⊔ H, 4 / 25 * ‖u‖ ^ 2 ≤ ‖weak.starProjection u‖ ^ 2 :=
  substitution_fails kernel test kernel_test test_e₁
    (by rw [kernel_e₁, kernel_sq]; norm_num) (by rw [test_e₂, test_sq]; norm_num)
    (by rw [kernel_e₁, kernel_e₂, kernel_sq]; norm_num)

/-- In `floor_iff_exists_test` the test matters. For `h = e₁ + e₂` no `g ∈ weak` scores above
`P h`, which certifies the floor `1/9`. The detector projection `P_T h ∈ weak` scores
`1/10 ‖h‖²`: it certifies `1/10` and not `1/9`. -/
theorem test_choice_matters :
    (∀ g ∈ weak, dualLower (e₁ + e₂) g ≤ dualLower (e₁ + e₂) (weak.starProjection (e₁ + e₂))) ∧
      dualLower (e₁ + e₂) (weak.starProjection (e₁ + e₂)) = 1 / 9 * ‖e₁ + e₂‖ ^ 2 ∧
      1 / 9 * ‖e₁ + e₂‖ ^ 2 ≤ ‖weak.starProjection (e₁ + e₂)‖ ^ 2 ∧
      T.starProjection (e₁ + e₂) ∈ weak ∧
      dualLower (e₁ + e₂) (T.starProjection (e₁ + e₂)) = 1 / 10 * ‖e₁ + e₂‖ ^ 2 ∧
      1 / 10 * ‖e₁ + e₂‖ ^ 2 ≤ ‖weak.starProjection (e₁ + e₂)‖ ^ 2 ∧
      ¬ 1 / 9 * ‖e₁ + e₂‖ ^ 2 ≤ dualLower (e₁ + e₂) (T.starProjection (e₁ + e₂)) := by
  have hw := (adversary_entries.2.2.2.2.2.2.2).1
  have hT : T.starProjection (e₁ + e₂) ∈ weak :=
    detector_substitution_fails.1 (T.starProjection_apply_mem _)
  have hbest : dualLower (e₁ + e₂) (weak.starProjection (e₁ + e₂)) = 1 / 9 * ‖e₁ + e₂‖ ^ 2 := by
    rw [dualLower_projection, hw, sum_sq]
    norm_num
  have hdet : dualLower (e₁ + e₂) (T.starProjection (e₁ + e₂)) = 1 / 10 * ‖e₁ + e₂‖ ^ 2 := by
    rw [dualLower_projection, norm_sq_line, inner_add_right, test_e₁, test_e₂, test_sq, sum_sq]
    norm_num
  refine ⟨fun g hg => ?_, hbest, ?_, hT, hdet, ?_, ?_⟩
  · rw [dualLower_projection]
    exact dualLower_le_projection_sq weak _ hg
  · exact (floor_iff_exists_test weak _ _).mpr
      ⟨_, weak.starProjection_apply_mem _, hbest.symm.le⟩
  · exact (floor_iff_exists_test weak _ _).mpr ⟨_, hT, hdet.symm.le⟩
  · rw [hdet, sum_sq]
    norm_num

end Detector

namespace Threshold

def kernel : Space := !₂[3, 3, 2]
def test : Space := !₂[0, 2, -3]
abbrev weak : Submodule ℝ Space := (ℝ ∙ kernel)ᗮ
abbrev T : Submodule ℝ Space := ℝ ∙ test

private theorem kernel_sq : ‖kernel‖ ^ 2 = 22 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [kernel, Fin.sum_univ_succ]

private theorem test_sq : ‖test‖ ^ 2 = 13 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [test, Fin.sum_univ_succ]

private theorem kernel_e₁ : inner ℝ kernel e₁ = 3 := by
  norm_num [kernel, e₁, PiLp.inner_apply, Fin.sum_univ_succ]

private theorem kernel_e₂ : inner ℝ kernel e₂ = 3 := by
  norm_num [kernel, e₂, PiLp.inner_apply, Fin.sum_univ_succ]

private theorem test_e₁ : inner ℝ test e₁ = 0 := by
  norm_num [test, e₁, PiLp.inner_apply, Fin.sum_univ_succ]

private theorem test_e₂ : inner ℝ test e₂ = 2 := by
  norm_num [test, e₂, PiLp.inner_apply, Fin.sum_univ_succ]

private theorem kernel_test : inner ℝ kernel test = 0 := by
  norm_num [kernel, test, PiLp.inner_apply, Fin.sum_univ_succ]

/-- The threshold adversary: true compression `13/22`, `-9/22`, detector tail `4/13`, and
squared ratio `11/2 > 441/100` on `e₁ + e₂`. -/
theorem threshold_entries :
    ‖weak.starProjection e₁‖ ^ 2 = 13 / 22 ∧ inner ℝ (weak.starProjection e₁) e₂ = -(9 / 22) ∧
      ‖T.starProjection e₂‖ ^ 2 = 4 / 13 ∧ ‖weak.starProjection (e₁ + e₂)‖ ^ 2 = 4 / 11 ∧
      2 * ‖e₁ + e₂‖ ^ 2 = 11 * ‖weak.starProjection (e₁ + e₂)‖ ^ 2 ∧ (441 / 100 : ℝ) < 11 / 2 := by
  have hw : ‖weak.starProjection (e₁ + e₂)‖ ^ 2 = 4 / 11 := by
    rw [norm_sq_hyperplane, sum_sq, inner_add_right, kernel_e₁, kernel_e₂, kernel_sq]
    norm_num
  refine ⟨?_, ?_, ?_, hw, ?_, by norm_num⟩
  · rw [norm_sq_hyperplane, e₁_sq, kernel_e₁, kernel_sq]
    norm_num
  · rw [inner_hyperplane, e₁_e₂, kernel_e₁, kernel_e₂, kernel_sq]
    norm_num
  · rw [norm_sq_line, test_e₂, test_sq]
    norm_num
  · rw [sum_sq, hw]
    norm_num

/-- The substituted block test fails at the threshold `α = 100/441` itself. -/
theorem threshold_substitution_fails :
    T ≤ weak ∧ (∀ x ∈ L, ∀ y ∈ H, inner ℝ x y = 0) ∧
      (∀ x ∈ L, (100 / 441 + 41 / 1764) * ‖x‖ ^ 2 ≤ ‖weak.starProjection x‖ ^ 2) ∧
      (∀ y ∈ H, 0 ≤ ‖T.starProjection y‖ ^ 2 - 100 / 441 * ‖y‖ ^ 2) ∧
      (∀ x ∈ L, ∀ y ∈ H, inner ℝ (T.starProjection x) y = 0) ∧
      ¬ ∀ u ∈ L ⊔ H, 100 / 441 * ‖u‖ ^ 2 ≤ ‖weak.starProjection u‖ ^ 2 :=
  substitution_fails kernel test kernel_test test_e₁
    (by rw [kernel_e₁, kernel_sq]; norm_num) (by rw [test_e₂, test_sq]; norm_num)
    (by rw [kernel_e₁, kernel_e₂, kernel_sq]; norm_num)

end Threshold

namespace ExactSchur

def e₃ : Space := !₂[0, 0, 1]
def kernel : Space := !₂[3, 4, 5]
abbrev weak : Submodule ℝ Space := (ℝ ∙ kernel)ᗮ
abbrev core : Submodule ℝ Space := Submodule.span ℝ {e₁, e₂}

private theorem e₃_sq : ‖e₃‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [e₃, Fin.sum_univ_succ]

private theorem kernel_sq : ‖kernel‖ ^ 2 = 50 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [kernel, Fin.sum_univ_succ]

private theorem kernel_e₁ : inner ℝ kernel e₁ = 3 := by
  norm_num [kernel, e₁, PiLp.inner_apply, Fin.sum_univ_succ]

private theorem kernel_e₂ : inner ℝ kernel e₂ = 4 := by
  norm_num [kernel, e₂, PiLp.inner_apply, Fin.sum_univ_succ]

private theorem kernel_e₃ : inner ℝ kernel e₃ = 5 := by
  norm_num [kernel, e₃, PiLp.inner_apply, Fin.sum_univ_succ]

private theorem e₁_e₃ : inner ℝ e₁ e₃ = 0 := by
  norm_num [e₁, e₃, PiLp.inner_apply, Fin.sum_univ_succ]

private theorem core_values (a b : ℝ) :
    ‖a • e₁ + b • e₂‖ ^ 2 = a ^ 2 + b ^ 2 ∧
      ‖weak.starProjection (a • e₁ + b • e₂)‖ ^ 2 = a ^ 2 + b ^ 2 - (3 * a + 4 * b) ^ 2 / 50 := by
  have hn : ‖a • e₁ + b • e₂‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [norm_sq_add_of_inner_eq_zero (by
      rw [real_inner_smul_left, real_inner_smul_right, e₁_e₂, mul_zero, mul_zero]),
      norm_sq_smul, norm_sq_smul, e₁_sq, e₂_sq, mul_one, mul_one]
  refine ⟨hn, ?_⟩
  rw [norm_sq_hyperplane, hn, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    kernel_e₁, kernel_e₂, kernel_sq]
  ring

/-- `floor_of_exact_schur` gives the floor `α = 1/4` on `e₁ + e₃` where every uniform scalar
margin of `weighted_schur_form` is negative. The pointwise room of `e₁` is `57/100`, the shifted
tail of `e₃` is `1/4`, and the squared cross pairing `9/100` is below their product. A margin
`δ` uniform on `core = span {e₁, e₂}` is at most `1/4`, which is admissible, and a cross load
`γ` for the pair needs `9/25 ≤ γ²`, so `δ - γ² ≤ -11/100`. -/
theorem exact_schur_beats_margin :
    e₁ ∈ core ∧ inner ℝ e₁ e₃ = 0 ∧
      ‖weak.starProjection e₁‖ ^ 2 - 1 / 4 * ‖e₁‖ ^ 2 = 57 / 100 ∧
      ‖weak.starProjection e₃‖ ^ 2 - 1 / 4 * ‖e₃‖ ^ 2 = 1 / 4 ∧
      inner ℝ (weak.starProjection e₁) e₃ ^ 2 = 9 / 100 ∧
      1 / 4 * ‖e₁ + e₃‖ ^ 2 ≤ ‖weak.starProjection (e₁ + e₃)‖ ^ 2 ∧
      (∀ x ∈ core, (1 / 4 + 1 / 4) * ‖x‖ ^ 2 ≤ ‖weak.starProjection x‖ ^ 2) ∧
      (∀ δ : ℝ, (∀ x ∈ core, (1 / 4 + δ) * ‖x‖ ^ 2 ≤ ‖weak.starProjection x‖ ^ 2) →
        δ ≤ 1 / 4) ∧
      (∀ γ : ℝ, inner ℝ (weak.starProjection e₁) e₃ ^ 2 ≤
        γ ^ 2 * ‖e₁‖ ^ 2 * (‖weak.starProjection e₃‖ ^ 2 - 1 / 4 * ‖e₃‖ ^ 2) →
          9 / 25 ≤ γ ^ 2) := by
  have hA : ‖weak.starProjection e₁‖ ^ 2 - 1 / 4 * ‖e₁‖ ^ 2 = 57 / 100 := by
    rw [norm_sq_hyperplane, e₁_sq, kernel_e₁, kernel_sq]
    norm_num
  have hD : ‖weak.starProjection e₃‖ ^ 2 - 1 / 4 * ‖e₃‖ ^ 2 = 1 / 4 := by
    rw [norm_sq_hyperplane, e₃_sq, kernel_e₃, kernel_sq]
    norm_num
  have hs : inner ℝ (weak.starProjection e₁) e₃ ^ 2 = 9 / 100 := by
    rw [inner_hyperplane, e₁_e₃, kernel_e₁, kernel_e₃, kernel_sq]
    norm_num
  refine ⟨Submodule.subset_span (Set.mem_insert _ _), e₁_e₃, hA, hD, hs, ?_, ?_, ?_, ?_⟩
  · exact floor_of_exact_schur weak e₁_e₃ (by rw [hA]; norm_num) (by rw [hD]; norm_num)
      (by rw [hs, hA, hD]; norm_num)
  · intro x hx
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
    rw [(core_values a b).1, (core_values a b).2]
    nlinarith [sq_nonneg (4 * a - 3 * b)]
  · intro δ hδ
    have h := hδ _ (Submodule.mem_span_pair.mpr ⟨3, 4, rfl⟩)
    rw [(core_values 3 4).1, (core_values 3 4).2] at h
    linarith
  · intro γ hγ
    rw [hs, e₁_sq, hD] at hγ
    linarith

end ExactSchur

namespace ConeRadius

abbrev Space := EuclideanSpace ℝ (Fin 2)

def gradient : Space := !₂[10, -17]
def core : Space := !₂[1, 0]
def tail : Space := !₂[0, 1 / 20]
abbrev weak : Submodule ℝ Space := ℝ ∙ gradient

private theorem gradient_sq : ‖gradient‖ ^ 2 = 389 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [gradient, Fin.sum_univ_succ]

private theorem core_sq : ‖core‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [core, Fin.sum_univ_succ]

private theorem tail_sq : ‖tail‖ ^ 2 = 1 / 400 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [tail, Fin.sum_univ_succ]

private theorem core_tail : inner ℝ core tail = 0 := by
  norm_num [core, tail, PiLp.inner_apply, Fin.sum_univ_succ]

private theorem gradient_core : inner ℝ gradient core = 10 := by
  norm_num [gradient, core, PiLp.inner_apply, Fin.sum_univ_succ]

private theorem gradient_tail : inner ℝ gradient tail = -(17 / 20) := by
  norm_num [gradient, tail, PiLp.inner_apply, Fin.sum_univ_succ]

/-- The cone radius `1/40` cannot be doubled. Core floor `100/389 ≥ 1/4`, tail ratio `1/20`, and
squared ratio `155989/33489 > 441/100`. -/
theorem cone_radius_control :
    inner ℝ core tail = 0 ∧ ‖weak.starProjection core‖ ^ 2 = 100 / 389 * ‖core‖ ^ 2 ∧
      ‖core‖ ^ 2 ≤ 4 * ‖weak.starProjection core‖ ^ 2 ∧ 400 * ‖tail‖ ^ 2 = ‖core‖ ^ 2 ∧
      33489 * ‖core + tail‖ ^ 2 = 155989 * ‖weak.starProjection (core + tail)‖ ^ 2 ∧
      441 * ‖weak.starProjection (core + tail)‖ ^ 2 < 100 * ‖core + tail‖ ^ 2 := by
  have hc : ‖weak.starProjection core‖ ^ 2 = 100 / 389 := by
    rw [norm_sq_line, gradient_core, gradient_sq]
    norm_num
  have hs : ‖core + tail‖ ^ 2 = 401 / 400 := by
    rw [norm_sq_add_of_inner_eq_zero core_tail, core_sq, tail_sq]
    norm_num
  have hp : ‖weak.starProjection (core + tail)‖ ^ 2 = 33489 / 155600 := by
    rw [norm_sq_line, inner_add_right, gradient_core, gradient_tail, gradient_sq]
    norm_num
  refine ⟨core_tail, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc, core_sq]
    norm_num
  · rw [hc, core_sq]
    norm_num
  · rw [tail_sq, core_sq]
    norm_num
  · rw [hs, hp]
    norm_num
  · rw [hs, hp]
    norm_num

end ConeRadius

namespace ConeSharp

abbrev Space := EuclideanSpace ℝ (Fin 2)

def gradient : Space := !₂[1, Real.sqrt 3]
def core : Space := !₂[1, 0]
def tail : Space := !₂[0, -(1 / 40)]
abbrev weak : Submodule ℝ Space := ℝ ∙ gradient

private theorem sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private theorem gradient_sq : ‖gradient‖ ^ 2 = 4 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [gradient, Fin.sum_univ_succ]

private theorem core_tail : inner ℝ core tail = 0 := by
  norm_num [core, tail, PiLp.inner_apply, Fin.sum_univ_succ]

private theorem gradient_core : inner ℝ gradient core = 1 := by
  norm_num [gradient, core, PiLp.inner_apply, Fin.sum_univ_succ]

private theorem gradient_tail : inner ℝ gradient tail = -(Real.sqrt 3 / 40) := by
  norm_num [gradient, tail, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

/-- `cone_comparison_sharp` is attained at radius `1/40`. Core floor exactly `1/4`,
`1600 ‖tail‖² = ‖core‖²` and equality in the bound with constant `(1603 - 80√3)/6404`. -/
theorem cone_comparison_sharp_attained :
    inner ℝ core tail = 0 ∧ ‖core‖ ^ 2 = 4 * ‖weak.starProjection core‖ ^ 2 ∧
      1600 * ‖tail‖ ^ 2 = ‖core‖ ^ 2 ∧
      (1603 - 80 * Real.sqrt 3) * ‖core + tail‖ ^ 2 =
        6404 * ‖weak.starProjection (core + tail)‖ ^ 2 := by
  have hc : ‖core‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [core, Fin.sum_univ_succ]
  have ht : ‖tail‖ ^ 2 = 1 / 1600 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [tail, Fin.sum_univ_succ]
  refine ⟨core_tail, ?_, by rw [ht, hc]; norm_num, ?_⟩
  · rw [norm_sq_line, gradient_core, gradient_sq, hc]
    norm_num
  · rw [norm_sq_add_of_inner_eq_zero core_tail, hc, ht, norm_sq_line, inner_add_right,
      gradient_core, gradient_tail, gradient_sq]
    linear_combination (-(1601 / 1600 : ℝ)) * sqrt_three_sq

end ConeSharp

/-- The supplied order-48 squared ratio `10⁶/248079` has square root in
`(2.0077285683, 2.0077285684)`, and the cone constant `102464/23409` is below `441/100`. -/
theorem decimal_facts :
    (2.0077285683 : ℝ) ^ 2 * 248079 < 1000000 ∧ 1000000 < (2.0077285684 : ℝ) ^ 2 * 248079 ∧
      (102464 / 23409 : ℝ) < 441 / 100 := by
  norm_num

/-- The reciprocals of the order-64 and order-96 weak-quotient thresholds,
`10⁶/243173` and `10⁶/237712`, have square roots in `(2.0278803346, 2.0278803347)` and
`(2.0510414961, 2.0510414962)`, so `2.02788` and `2.05104` lie below them. -/
theorem refutation_decimal_facts :
    (2.0278803346 : ℝ) ^ 2 * 243173 < 1000000 ∧ 1000000 < (2.0278803347 : ℝ) ^ 2 * 243173 ∧
      (2.0510414961 : ℝ) ^ 2 * 237712 < 1000000 ∧
      1000000 < (2.0510414962 : ℝ) ^ 2 * 237712 ∧
      (2.02788 : ℝ) < 2.0278803346 ∧ (2.05104 : ℝ) < 2.0510414961 := by
  norm_num

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.Controls
