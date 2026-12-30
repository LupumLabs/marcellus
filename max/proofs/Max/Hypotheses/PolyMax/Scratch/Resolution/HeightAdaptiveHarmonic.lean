import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveLinear

/-! # The harmonic chart with measured cubic error

At the same pair (k,j) as the enlarged linear chart, use the binary
quadrics when the second response is large and the linear term small.
The radius gap/2^(k+120) leaves enough room for the diagonal stretch
of the harmonic plane and for the common grid at depth k+142.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveHarmonic

open Electrostatics Conditioned SplitScale BranchFlatMoment BranchFlatCost BranchSpectrum
open HeightAdaptiveScale HeightMomentFrame HeightMomentIsolation BranchBinarySlice
open HeightAdaptiveKernelCover HeightAdaptiveFrame BranchFlatField BranchHarmonicPlane

set_option autoImplicit false
noncomputable section

variable {n j k : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {c : Space}
  {ι : Type} [Fintype ι] {v : ι → Space} {R A B r : ℝ}

theorem residual (box : UnitBox v) (live : ∃ i, q i ≠ 0) (root : Equilibrium p q c)
    (weak : HeightAdaptiveCubic.Weak p q c k) (order : j ≤ 2*k+74)
    (flat : Flat p q c (level k j)) (eq : R = gap p c / (2:ℝ)^(k+120))
    (roots : ∀ i, Equilibrium p q (point c R v i)) (a : Fin 3) :
    Cost v (fun i => BranchFlatNormal.leading p q c (v i) a) (1 / (2:ℝ)^(j+28)) := by
  have gp := gap_pos root.1
  have sp := slope_pos live root.1
  have rp : 0 < R := by rw [eq]; positivity
  have tiny : 2^(k+20)*R ≤ gap p c := by
    rw [eq,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) gp.le
  have rem := HeightAdaptiveCubic.residual box root.1 weak rp tiny a
  have part := (linear_cost v flat a).scale R
  have h := (rem.add part).scale (-(gap p c / (slope p q c * R^2)))
  refine (h.mono ?_).congr ?_
  · rw [abs_neg,abs_of_pos (by positivity),abs_of_pos rp]
    exact harmonic gp sp order eq
  intro i
  rw [show field p q (c+R • v i) = 0 from (roots i).2,root.2,PiLp.zero_apply,
    BranchFlatNormal.leading,PiLp.smul_apply,smul_eq_mul]
  field_simp
  ring

theorem model (live : ∃ i, q i ≠ 0) (root : Equilibrium p q c)
    (weak : HeightAdaptiveCubic.Weak p q c k) (order : j ≤ 2*k+74)
    (flat : Flat p q c (level k j)) (eq : R = gap p c / (2:ℝ)^(k+120))
    (plane : Plane p q c A B r) (high : 1 ≤ 2^(j+10)*A) :
    Model p q c R (width r) := by
  intro ι _ v w link box roots
  apply BranchHarmonicFit.normalized_fit root.1 plane link
  intro a
  apply (residual ((compression plane link).box box) live root weak order flat eq roots a).mono
  rw [div_le_iff₀ (by positivity),BranchHarmonicPlane.factor,
    show j+28 = j+10+18 by omega,pow_add _ (j+10) 18]
  linarith only [high]

theorem chart (live : ∃ i, q i ≠ 0) (root : Equilibrium p q c)
    (weak : HeightAdaptiveCubic.Weak p q c k) (order : j ≤ 2*k+74)
    (flat : Flat p q c (level k j)) (high : Large p q c j) : Chart p q (grid k) 0 c := by
  obtain ⟨U,A,data⟩ := BranchHarmonicTriad.adapted root.1 q
  have center := HeightMomentFrame.root U root
  have lower := BranchHarmonicPeak.amplitude live center.1 data.toTop
    (BranchBinaryFrame.large U root.1 high)
  have ap := pos_of_mul_pos_right (zero_lt_one.trans_le lower) (by positivity)
  obtain ⟨B,r,h⟩ := plane center.1 data ap
  let R := gap p c / (2:ℝ)^(k+120)
  have eq : R = gap (U ∘ p) (U c) / (2:ℝ)^(k+120) := by rw [gap_eq]
  have gp := gap_pos root.1
  have rp : 0 < R := by unfold R; positivity
  have tiny : 128*R ≤ gap p c := by
    rw [show R = _ from rfl,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left ((by norm_num : (128:ℝ) ≤ 2^7).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))) gp.le
  have scale (a) : HeightMomentBox.radius p c (grid k) ≤ width r a * R := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (widths h a).1 rp.le)
    change gap p c / (2:ℝ)^(k+162) ≤ 1/262144 * (gap p c / 2^(k+120))
    rw [pow_add _ k 162,pow_add _ k 120]
    field_simp
    norm_num
  exact HeightAdaptiveFrame.chart live root.1 rp tiny scale (fun a => (widths h a).2)
    (model live center (weak.rotate root.1 U) order (BranchBinaryFrame.flat U root.1 flat) eq
      h lower)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveHarmonic
