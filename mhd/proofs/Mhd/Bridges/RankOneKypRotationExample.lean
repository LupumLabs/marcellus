import Mhd.Bridges.RankOneKypRotationBridge
import Mhd.Frontiers.RankOneKypFiniteRecovery

/-! Two adjacent grid cuts certify a common storage at distinct frequencies. -/

namespace Mhd.RankOneKypRotationExample

open Mhd.Generated.RankOneKypRotation.rotation.kernel
open RankOneKypRotationBridge RankOneKypRotation RankOneKypSparseLift
open RankOneKypCostSaturation RankOneKypRecoveryArcs RankOneKypFiniteRecovery

noncomputable section

private def sample : RotationSlice :=
  ⟨32246#i16, 10942#i16, 13854#i16, 16123#i16, (-7082)#i16, (-2403)#i16⟩

private def chart := scaled (decode sample) (1 / 53052)
def ratio : ℝ := 100001 / 100000
def scale : ℝ := (22929 / 100) / coefficient ratio

private theorem endpoints {y : ℝ} (hy : y = 22263 / 53052 ∨ y = 22264 / 53052) :
    chart.admissible y ratio scale := by
  have hq : 0 < scale := by norm_num [scale, coefficient, ratio]
  simp only [Slice.admissible, Slice.lifted, Block.matrix_psd_iff _ hq]
  rcases hy with rfl | rfl <;>
    norm_num [Block.passes,
      Slice.block14, Slice.block23, chart, scaled, decode, sample, scale, coefficient, ratio]

/-- The integer checker supplies the crossing. Neither algebraic rotation is rounded. -/
theorem terminal_witness :
    ∃ U a b W, TerminalFeasible U a b W (100001 / 100000) ∧
      32 * W ^ 2 * (100001 / 100000) * (7 - 5 * (100001 / 100000)) = 22929 / 100 := by
  have hs : (decode sample).Valid := by constructor <;> norm_num [decode, sample]
  have hu : (0 : ℝ) < 1 / 53052 := by norm_num
  have hl : locate sample 22263#i16 = .ok (.Ok .Below) := by rfl
  have hh : locate sample 22264#i16 = .ok (.Ok .Above) := by rfl
  have hb := bracket_of_cuts (ρ := ratio) (q := scale) hs hu (by norm_num) (by norm_num) hl hh
    (endpoints (.inl (by norm_num))) (endpoints (.inr (by norm_num)))
  obtain ⟨w, a, b, hf⟩ := hb.feasible (scaled_valid hs hu)
    (by norm_num [ratio]) (by norm_num [ratio])
  refine ⟨_, a, b, _, hf.reconstruct, ?_⟩
  change 32 * (Real.sqrt scale)^2 * ratio * (7 - 5 * ratio) = 22929 / 100
  rw [cost_eq, Real.sq_sqrt hf.scale_pos.le, scale, mul_div_cancel₀ _ (by norm_num [coefficient, ratio])]

/-- Keep a positive ratio opening when recovering strict feasibility. -/
theorem strict_witness :
    ∃ U a b W ρ t m, RankOneKypWitness.StrictFeasible U a b W ρ t m ∧
      200001 / 200000 < ρ ∧ 32 * W ^ 2 * ρ * (7 - 5 * ρ) < 2293 / 10 := by
  obtain ⟨U, a, b, W, hf, hj⟩ := terminal_witness
  let S : Set Coordinates := {p | 200001 / 200000 < p.2.2.1 ∧
    32 * p.2.1 ^ 2 * p.2.2.1 * (7 - 5 * p.2.2.1) < 2293 / 10}
  have hop : IsOpen S := by
    have h₁ : Continuous (fun p : Coordinates => p.2.2.1) := by fun_prop
    have h₂ : Continuous (fun p : Coordinates =>
        32 * p.2.1 ^ 2 * p.2.2.1 * (7 - 5 * p.2.2.1)) := by fun_prop
    exact (isOpen_lt (continuous_const (y := (200001 / 200000 : ℝ))) h₁).inter
      (isOpen_lt h₂ (continuous_const (y := (2293 / 10 : ℝ))))
  have hm : (U, W, 100001 / 100000, 4 / 3) ∈ S :=
    ⟨by norm_num, hj.trans_lt (by norm_num)⟩
  obtain ⟨p, hp, m, hs⟩ := mem_closure_iff.mp
    (TerminalFeasible.mem_closure_strictDomain hf) S hop hm
  exact ⟨_, _, _, _, _, _, m, hs, hp⟩

/-- Project out X while retaining the coordinate Y seen by both pencils. -/
def realized (s : Slice) (y : ℝ) : Prop :=
  s.Valid ∧ s.admissible y ratio scale ∧ ∃ x, s.Compatible x y

private def fixedX : ℝ := 349755 / 1000000

private def atY (y : ℝ) : Slice :=
  { chart with
    P := fixedX * (chart.Z * fixedX + chart.linear y) / chart.det
    B := y * (chart.Z * (y + chart.H) + chart.V * (fixedX + chart.K)) / chart.det }

def midpoint (s t : Slice) : Slice :=
  ⟨(s.Z+t.Z)/2, (s.V+t.V)/2, (s.P+t.P)/2, (s.B+t.B)/2, (s.H+t.H)/2, (s.K+t.K)/2⟩

private theorem realized_at {y : ℝ} (hy : y = 419663 / 1000000 ∨ y = 419664 / 1000000) :
    realized (atY y) y := by
  have hq : 0 < scale := by norm_num [scale, coefficient, ratio]
  refine ⟨?_, ?_, fixedX, ?_⟩
  · rcases hy with rfl | rfl <;> constructor <;>
      norm_num [atY, fixedX, Slice.linear, Slice.det, chart, scaled, decode, sample]
  · simp only [Slice.admissible, Slice.lifted, Block.matrix_psd_iff _ hq]
    rcases hy with rfl | rfl <;> norm_num [Block.passes, Slice.block14, Slice.block23,
      atY, fixedX, Slice.linear, Slice.det, chart, scaled, decode, sample, scale, coefficient, ratio]
  · rcases hy with rfl | rfl <;> constructor <;> norm_num [atY, fixedX, Slice.linear, Slice.det,
      Slice.constant, Slice.slope, chart, scaled, decode, sample]

/-- At the same cost, ratio and V/Z, averaging two feasible points keeps all four
PSD constraints but loses compatibility, even allowing a fresh choice of X. -/
theorem incompatible_midpoint :
    ∃ s t : Slice, ∃ y₁ y₂ : ℝ, s.Z = t.Z ∧ s.V = t.V ∧ realized s y₁ ∧ realized t y₂ ∧
      let m := midpoint s t
      let y := (y₁ + y₂) / 2
      m.Valid ∧ m.admissible y ratio scale ∧ ¬ ∃ x, m.Compatible x y := by
  let y₁ : ℝ := 419663 / 1000000
  let y₂ : ℝ := 419664 / 1000000
  refine ⟨atY y₁, atY y₂, y₁, y₂, rfl, rfl, realized_at (.inl rfl), realized_at (.inr rfl), ?_⟩
  let m := midpoint (atY y₁) (atY y₂)
  let y := (y₁ + y₂) / 2
  have hv : m.Valid := by
    constructor <;> norm_num [m, midpoint, atY, fixedX, Slice.linear, Slice.det, chart,
      scaled, decode, sample, y₁, y₂]
  refine ⟨hv, ?_, ?_⟩
  · have hq : 0 < scale := by norm_num [scale, coefficient, ratio]
    simp only [Slice.admissible, Slice.lifted, Block.matrix_psd_iff _ hq]
    norm_num [Block.passes, Slice.block14, Slice.block23, midpoint, atY, fixedX, Slice.linear,
      Slice.det, chart, scaled, decode, sample, y₁, y₂, scale, coefficient, ratio]
  · rintro ⟨x, hx⟩
    have he : fixedX = m.rootX y := by
      apply hv.eq_root (by norm_num [fixedX])
      norm_num [m, midpoint, atY, fixedX, Slice.linear, Slice.det, chart, scaled,
        decode, sample, y, y₁, y₂]
    have hx' : x = fixedX := (hv.eq_root hx.x_pos hx.first).trans he.symm
    have h := hx.second
    rw [hx'] at h
    norm_num [midpoint, atY, fixedX, Slice.linear, Slice.det, Slice.constant, Slice.slope,
      chart, scaled, decode, sample, y₁, y₂] at h

end
end Mhd.RankOneKypRotationExample
