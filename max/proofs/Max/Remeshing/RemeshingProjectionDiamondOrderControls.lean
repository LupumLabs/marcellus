import Max.Remeshing.RemeshingProjectionDiamondOrder
import Max.Remeshing.RemeshingProjectionGramOrderControls

/-! # Controls for the diamond order certificate

`garbled_lower_entries` applies `closed_read_le_of_gram` to the line fixture of
`RemeshingProjectionGramOrderControls` with the Gram function replaced by the constant `!![37]` for
`t < s`: all hypotheses hold, and the bound follows for the word `[lines 2, lines 1, lines 0]`,
whose last two steps descend. With `weight` the field of `Max.SimplexBernsteinDiamond`,
`weight_read_zero` writes `load 0` as a multiple of `gram 0 0 *ᵥ weight 0`, and
`weight_read_fails` shows that for every center `a ≠ 0` no multiple of `gram a a *ᵥ weight a`
equals `load a`.
-/

namespace Max.RemeshingProjectionDiamondOrderControls

open RemeshingProjectionCycle RemeshingProjectionGramOrder RemeshingProjectionOrderControls
  RemeshingProjectionGramOrderControls RemeshingProjectionDiamondOrder SimplexBernsteinDiamond
  Matrix
open scoped InnerProductSpace

set_option autoImplicit false

section Garbled

/-- `gramOf rays s t` for `s ≤ t`, and the constant matrix `!![37]` for `t < s`. -/
noncomputable def garbleGram (s t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  if s ≤ t then gramOf rays s t else !![37]

/-- `garbleGram 1 0 0 0` differs from `⟪rays 1 0, rays 0 0⟫_ℝ`. `Certificate` holds on `{0, 1, 2}`
for the line fixture with `garbleGram`, `unitFrames` and the constant field `![1]`. The word
`[lines 2, lines 1, lines 0]` satisfies `Visits` for `loop 2 1` and ends at `0`, and the read
`axis 0` satisfies `⟪axis 0, rays 0 j⟫_ℝ = 1 * (garbleGram 0 0 *ᵥ ![1]) j`. For every input in the
span of `rays 0` the absolute signed read of `axis 0` is at most `|1|` times the norm of
`∑ j, ![1] j • rays 0 j` times the root of twice the loss. -/
theorem garbled_lower_entries :
    let w := [lines 2, lines 1, lines 0]
    garbleGram 1 0 0 0 ≠ ⟪rays 1 0, rays 0 0⟫_ℝ ∧
      Certificate ({0, 1, 2} : Set ℝ) lines rays garbleGram unitFrames (fun _ => ![1]) ∧
      Visits ({0, 1, 2} : Set ℝ) lines (loop 2 1) w ∧ loop 2 1 w.length = 0 ∧
      (∀ j, ⟪axis 0, rays 0 j⟫_ℝ = 1 * (garbleGram 0 0 *ᵥ ![1]) j) ∧
      ∀ x ∈ Submodule.span ℝ (Set.range (rays 0)),
        |⟪axis 0, wordMap w x - x⟫_ℝ| ≤
          |1| * ‖∑ j, (![1] : Fin 1 → ℝ) j • rays 0 j‖ * Real.sqrt (2 * loss w x) := by
  intro w
  have agree (s t : ℝ) (h : s ≤ t) : garbleGram s t = gramOf rays s t := if_pos h
  obtain ⟨realizes, orthogonal, positive, fixes, into, cross, rise, fall⟩ := lines_certificate
  obtain ⟨-, visits, closed, read, -, -⟩ := input_needed
  have certificate :
      Certificate ({0, 1, 2} : Set ℝ) lines rays garbleGram unitFrames (fun _ => ![1]) := by
    refine ⟨fun s hs t ht hst i j => ?_, fun s hs i i' h => ?_, fun s hs i => ?_, fixes, into,
      fun s hs t ht hst i j => ?_, fun s hs t ht hst i => ?_, fun s hs t ht hst i => ?_⟩
    · rw [agree s t hst]
      exact realizes s hs t ht hst i j
    · rw [agree s s le_rfl]
      exact orthogonal s hs i i' h
    · rw [agree s s le_rfl]
      exact positive s hs i
    · rw [agree s t hst.le]
      exact cross s hs t ht hst i j
    · rw [agree t t le_rfl, agree s t hst.le]
      exact rise s hs t ht hst i
    · rw [agree s s le_rfl, agree s t hst.le]
      exact fall s hs t ht hst i
  have read' (j : Fin 1) : ⟪axis 0, rays 0 j⟫_ℝ = 1 * (garbleGram 0 0 *ᵥ ![1]) j := by
    rw [agree 0 0 le_rfl]
    exact read j
  obtain ⟨realizes', orthogonal', positive', fixes', into', cross', rise', fall'⟩ := certificate
  refine ⟨?_, ⟨realizes', orthogonal', positive', fixes', into', cross', rise', fall'⟩, visits,
    closed, read', fun x hx => ?_⟩
  · have i10 : ⟪rays 1 0, rays 0 0⟫_ℝ = 3 / 5 := by
      simpa [rays, idx_forward.1, idx_forward.2.1] using ray_inner.2.2.2.1
    rw [i10]
    norm_num [garbleGram]
  · exact closed_read_le_of_gram {0, 1, 2} lines rays garbleGram unitFrames (fun _ => ![1])
      realizes' orthogonal' positive' fixes' into' cross' rise' fall' w (loop 2 1) 0 1 (axis 0) x
      visits closed read' hx

end Garbled

section Weight

/-- At the center `0`,
`load 0 = (1 / 12) • (gram 0 0 *ᵥ SimplexBernsteinDiamond.weight 0)`. -/
theorem weight_read_zero :
    load 0 = (1 / 12 : ℝ) • (gram 0 0 *ᵥ SimplexBernsteinDiamond.weight 0) := by
  rw [gram_zero_weight, smul_smul]
  norm_num

/-- For every center `a ≠ 0`, no real `c` gives
`load a j = c * (gram a a *ᵥ SimplexBernsteinDiamond.weight a) j` for
both `j`. -/
theorem weight_read_fails {a : ℝ} (ha : a ∈ centers) (nonzero : a ≠ 0) :
    ¬ ∃ c : ℝ, ∀ j, load a j = c * (gram a a *ᵥ SimplexBernsteinDiamond.weight a) j := by
  rintro ⟨c, hc⟩
  have hab := abs_le_of_center ha
  have shift := load_eq_shift hab
  have σpos := startScale_pos hab
  set σ := startScale a with hσ
  set z := startShift a with hz
  set d : Fin 2 → ℝ := (12 * c - σ) • SimplexBernsteinDiamond.weight a + σ • ![z, 0] with hd
  have kernel : gram a a *ᵥ d = 0 := by
    funext j
    have sj := congrFun shift j
    simp only [Pi.smul_apply, smul_eq_mul, mulVec_sub, Pi.sub_apply] at sj
    simp only [hd, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    rw [hc j] at sj
    linarith
  have dz := eq_zero_of_mulVec_eq_zero (gram_det_ne ha) kernel
  have d0 := congrFun dz 0
  have d1 := congrFun dz 1
  simp only [hd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, SimplexBernsteinDiamond.weight,
    Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.zero_apply] at d0 d1
  obtain ⟨lo, hi⟩ := abs_le.mp hab
  have a2 : a ^ 2 ≤ 1 / 16 := by nlinarith
  have gap : -6 + 11 * a ^ 2 ≠ 0 := by nlinarith
  have scale : 12 * c - σ = 0 := by
    rcases mul_eq_zero.mp (by linarith : (12 * c - σ) * (-6 + 11 * a ^ 2) = 0) with h | h
    · exact h
    · exact absurd h gap
  rw [scale, zero_mul, zero_add] at d0
  have zzero : z = 0 := by
    rcases mul_eq_zero.mp d0 with h | h
    · exact absurd h σpos.ne'
    · exact h
  have den : 0 < 6 * (3 * a ^ 4 - a ^ 2 + 2) := by nlinarith [sq_nonneg (a ^ 2 - 1 / 6)]
  rw [hz, startShift, div_eq_zero_iff] at zzero
  rcases zzero with h | h
  · have pos : 0 < 81 * a ^ 4 + 77 * a ^ 2 + 178 := by positivity
    rcases mul_eq_zero.mp h with h | h
    · exact nonzero (pow_eq_zero_iff two_ne_zero |>.mp h)
    · exact absurd h pos.ne'
  · exact absurd h den.ne'

end Weight

end Max.RemeshingProjectionDiamondOrderControls

/-- info: 'Max.RemeshingProjectionDiamondOrderControls.garbled_lower_entries' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionDiamondOrderControls.garbled_lower_entries

/-- info: 'Max.RemeshingProjectionDiamondOrderControls.weight_read_fails' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionDiamondOrderControls.weight_read_fails
