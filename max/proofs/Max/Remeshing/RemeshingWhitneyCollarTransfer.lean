import Mathlib.LinearAlgebra.BilinearForm.Properties
import Max.BackwardEuler.RecurrentStepCertificate
import Max.Remeshing.RemeshingWhitneyCollarCutoff

/-! # Quartic bounds along complete Whitney collar relations -/

namespace Max.RemeshingWhitneyCollarTransfer

set_option autoImplicit false

open RemeshingWhitneyCollarRelation (State join mem_join)
open RecurrentStepCertificate (Path)
open RemeshingWhitneyCollarCutoff (supply)

noncomputable section

abbrev SectionState {V : Type*} (width : V → ℕ) (v : V) :=
  State (Fin (width v) → ℝ)

/-- Gluing shares both vectors at the same section index. Physical assembly
must assign the same midpoint order to both sides of that section. -/
structure Block {V : Type*} (width : V → ℕ) (u v : V) where
  relation : Submodule ℝ (SectionState width u × SectionState width v)
  dilation : ℝ
  dilation_ge_one : 1 ≤ dilation
  transfer : ∀ {x y}, (x, y) ∈ relation → 0 ≤ supply y →
    dilation ^ 4 * supply y ≤ supply x

namespace Block

open Aeneas.Std
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel (Rational)
open MaxPlanarWhitneyRemeshSource.whitney_remesh.kernel (slack_psd)
open EllipsoidCurlWordReplay (Valid value)
open RemeshingWhitneyCollarCutoff (Cutoff restricted restricted_psd_iff quartic_transfer_mul)

/-- The bounded inputs must decode to the three entries of the actual cell form. -/
structure CellWords (A : Matrix (Fin 2) (Fin 2) ℝ) where
  left : Rational
  cross : Rational
  right : Rational
  left_valid : Valid left
  right_valid : Valid right
  left_entry : A 0 0 = (value left : ℝ)
  cross_entry : A 0 1 = (value cross : ℝ)
  right_entry : A 1 1 = (value right : ℝ)

/-- Each returned Boolean decides the real cutoff inequality for the bound cell.
Arithmetic refusal is outside the Boolean result. -/
theorem cell_check_iff {K : Matrix (Fin 3) (Fin 3) ℝ} (symmetric : K.IsSymm)
    {η : Fin 3 → ℝ} {α : ℝ} (w : CellWords (restricted K η α)) {b : Bool}
    (run : slack_psd w.left w.cross w.right = .ok (some b)) :
    b = true ↔ (restricted K η α).PosSemidef := by
  have psd := restricted_psd_iff symmetric η α
  dsimp only at psd
  rw [psd, w.left_entry, w.cross_entry, w.right_entry,
    PlanarWhitneyRemesh.slack_psd_decides w.left_valid w.right_valid run]
  constructor
  · rintro ⟨left, right, det⟩
    exact ⟨by exact_mod_cast left, by exact_mod_cast right, by exact_mod_cast det⟩
  · rintro ⟨left, right, det⟩
    exact ⟨by exact_mod_cast left, by exact_mod_cast right, by exact_mod_cast det⟩

variable {V : Type*} {width : V → ℕ} {u v : V}

def ofCutoff (B : RemeshingWhitneyCollarCutoff.Block (width u) (width v)) {s : ℝ}
    (hs : 1 < s) (cert : RemeshingWhitneyCollarCutoff.Certificate B s) : Block width u v where
  relation := B.relation
  dilation := s
  dilation_ge_one := hs.le
  transfer h _ := quartic_transfer_mul B hs cert h

/-- Each captured verdict uses words with proved entry equalities for the
same assembled block, cutoff, and dilation. -/
def ofCellChecks (B : RemeshingWhitneyCollarCutoff.Block (width u) (width v)) {s : ℝ}
    (hs : 1 < s) (η : Cutoff B)
    (words : (t : Fin B.cells) →
      CellWords (restricted (B.stiffness t) (B.values η.value t) (s ^ 4 - 1)⁻¹))
    (runs : ∀ t, slack_psd (words t).left (words t).cross (words t).right = .ok (some true)) :
    Block width u v :=
  ofCutoff B hs ⟨η, fun t => (cell_check_iff (B.symmetric t) (words t) (runs t)).mp rfl⟩

end Block

namespace Controls

open Aeneas.Std Matrix
open MaxPlanarWhitneyRemeshSource.whitney_remesh.kernel (slack_psd)
open EllipsoidCurlWordReplay (Valid value)
open RemeshingWhitneyCollarCutoff (plane restricted)

private def fixtureStiffness : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2, -2, 0; -2, 4, -2; 0, -2, 2]

private def fixtureCutoff : Fin 3 → ℝ := ![0, 1 / 8, 1 / 8]

private def fixtureWords : Block.CellWords (restricted fixtureStiffness fixtureCutoff (1 / 15)) := by
  refine ⟨⟨31#i128, 60#i128⟩, ⟨61#i128, 120#i128⟩, ⟨23#i128, 12#i128⟩,
    by norm_num [Valid], by norm_num [Valid], ?_, ?_, ?_⟩
  all_goals
    norm_num [restricted, plane, fixtureStiffness, fixtureCutoff, mul_apply, diagonal_apply,
      Fin.sum_univ_three, cons_val_two, vecHead, vecTail, vecMul, dotProduct, cons_val,
      transpose_apply, value]

/-- Replay the extracted check on an exact cell fixture with a nonconstant cutoff. -/
theorem cell_fixture_psd : (restricted fixtureStiffness fixtureCutoff (1 / 15)).PosSemidef := by
  have symmetric : fixtureStiffness.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have run : slack_psd fixtureWords.left fixtureWords.cross
      fixtureWords.right = .ok (some true) := by cbv
  exact (Block.cell_check_iff symmetric fixtureWords run).mp rfl

end Controls

namespace CollarPath

variable {V : Type*} {width : V → ℕ} {u v : V}

def dilation : {v : V} → Path (Block width) u v → ℝ
  | _, .nil => 1
  | _, .snoc p b => dilation p * b.dilation
termination_by structural _ p => p

def relation : {v : V} → Path (Block width) u v →
    Submodule ℝ (SectionState width u × SectionState width v)
  | _, .nil => LinearMap.ker
    (LinearMap.fst ℝ (SectionState width u) (SectionState width u) - LinearMap.snd ℝ _ _)
  | _, .snoc p b => join (relation p) b.relation
termination_by structural _ p => p

theorem dilation_ge_one (p : Path (Block width) u v) : 1 ≤ dilation p := by
  induction p with
  | nil => exact le_rfl
  | snoc p b ih => exact one_le_mul_of_one_le_of_one_le ih b.dilation_ge_one

/-- A passive terminal cap propagates nonnegative supply back through the
whole chain. Both halves of each intermediate state are matched. -/
theorem transfer (p : Path (Block width) u v) {x : SectionState width u}
    {y : SectionState width v} (related : (x, y) ∈ relation p)
    (passive : 0 ≤ supply y) : dilation p ^ 4 * supply y ≤ supply x := by
  induction p with
  | nil =>
    change x - y = 0 at related
    have eq := sub_eq_zero.mp related
    simp [dilation, eq]
  | snoc p b ih =>
    obtain ⟨z, hx, hy⟩ := (mem_join _ _ _ _).mp related
    have step := b.transfer hy passive
    have mid : 0 ≤ supply z := (mul_nonneg (by positivity) passive).trans step
    rw [dilation, mul_pow, mul_assoc]
    exact (mul_le_mul_of_nonneg_left step (by positivity)).trans (ih hx mid)

/-- Combine terminal observation and original-mass gain estimates with
the geometric size comparison. A family needs a uniform prefactor. -/
theorem gain_le_quartic (p : Path (Block width) u v) {x : SectionState width u}
    {y : SectionState width v} (related : (x, y) ∈ relation p)
    (passive : 0 ≤ supply y) {R C G B ρ period excess : ℝ}
    (sourceBound : supply x ≤ R) (observation : period ^ 2 ≤ C * supply y)
    (gain : excess ≤ G * period ^ 2) (size : (dilation p)⁻¹ ≤ B * ρ)
    (hC : 0 ≤ C) (hG : 0 ≤ G) :
    excess ≤ G * C * R * B ^ 4 * ρ ^ 4 := by
  have hD : 0 < dilation p := lt_of_lt_of_le zero_lt_one (dilation_ge_one p)
  have endBound : supply y ≤ R * ((dilation p)⁻¹) ^ 4 := by
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hD _), mul_comm]
    exact (transfer p related passive).trans sourceBound
  have hR : 0 ≤ R := (mul_nonneg (by positivity) passive).trans
    ((transfer p related passive).trans sourceBound)
  have scaledSize : ((dilation p)⁻¹) ^ 4 ≤ (B * ρ) ^ 4 :=
    pow_le_pow_left₀ (inv_nonneg.mpr hD.le) size 4
  calc
    excess ≤ G * period ^ 2 := gain
    _ ≤ G * (C * supply y) := mul_le_mul_of_nonneg_left observation hG
    _ ≤ G * C * (R * ((dilation p)⁻¹) ^ 4) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left endBound (mul_nonneg hG hC)
    _ ≤ G * C * R * (B * ρ) ^ 4 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left scaledSize (mul_nonneg (mul_nonneg hG hC) hR)
    _ = G * C * R * B ^ 4 * ρ ^ 4 := by ring

end CollarPath

/-- Group all signed cycle displacements in each cell before applying the
dual energy bound. The cell form can use the original inverse material. -/
theorem signed_readout_sq_le {T X : Type*} [Fintype T] [AddCommGroup X] [Module ℝ X]
    (metric : T → LinearMap.BilinForm ℝ X) (area : T → ℝ)
    (area_pos : ∀ t, 0 < area t) (symm : ∀ t, (metric t).IsSymm)
    (nonneg : ∀ t x, 0 ≤ metric t x x) (direction field : T → X) :
    (∑ t, metric t (direction t) (field t)) ^ 2 ≤
      (∑ t, metric t (direction t) (direction t) / area t) *
        (∑ t, area t * metric t (field t) (field t)) := by
  let B : LinearMap.BilinForm ℝ (T → X) := ∑ t, area t •
    (metric t).comp (LinearMap.proj t) (LinearMap.proj t)
  have eval (x y : T → X) : B x y = ∑ t, area t * metric t (x t) (y t) := by
    simp [B]
  have positive (x : T → X) : 0 ≤ B x x := by
    rw [eval]
    exact Finset.sum_nonneg fun t _ => mul_nonneg (area_pos t).le (nonneg t (x t))
  have symmetric : LinearMap.IsSymm B := by
    apply LinearMap.BilinForm.isSymm_iff.mp
    refine ⟨fun x y => ?_⟩
    rw [eval, eval]
    exact Finset.sum_congr rfl fun t _ => by rw [(symm t).eq (x t) (y t)]
  let dual (t : T) := (area t)⁻¹ • direction t
  have cross : B dual field = ∑ t, metric t (direction t) (field t) := by
    rw [eval]
    apply Finset.sum_congr rfl
    intro t _
    simp only [dual, LinearMap.BilinForm.smul_left]
    field_simp [(area_pos t).ne']
  have norm : B dual dual = ∑ t, metric t (direction t) (direction t) / area t := by
    rw [eval]
    apply Finset.sum_congr rfl
    intro t _
    simp only [dual, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
    field_simp [(area_pos t).ne']
  simpa only [cross, norm, eval field field] using
    B.apply_sq_le_of_symm positive symmetric dual field

end

end Max.RemeshingWhitneyCollarTransfer

/-- info: 'Max.RemeshingWhitneyCollarTransfer.Block.cell_check_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyCollarTransfer.Block.cell_check_iff

/-- info: 'Max.RemeshingWhitneyCollarTransfer.Controls.cell_fixture_psd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyCollarTransfer.Controls.cell_fixture_psd

/-- info: 'Max.RemeshingWhitneyCollarTransfer.CollarPath.gain_le_quartic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyCollarTransfer.CollarPath.gain_le_quartic

/-- info: 'Max.RemeshingWhitneyCollarTransfer.signed_readout_sq_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyCollarTransfer.signed_readout_sq_le
