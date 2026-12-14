import Max.Remeshing.RemeshingQuadraticEnvelope
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The four-piece stable-feed certificate

Both edges are available at the sole vertex. The third coordinate halves on
each edge. The feed edge transfers some of it into the neutral plane.
-/

namespace Max.RemeshingQuadraticEnvelope.StableFeed

set_option autoImplicit false

open RecurrentStepCertificate (Path)
open RemeshingPhaseCertificate (ArrivalDefect Certificate evolve gain propagate)
open scoped BigOperators Matrix

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

abbrev State := EuclideanSpace ℝ (Fin 3)

inductive Label where
  | rotation
  | feed

abbrev Edge (_ _ : Unit) := Label

def edgeMatrix : Label → Matrix (Fin 3) (Fin 3) ℚ
  | .rotation => !![3/5, -4/5, 0; 4/5, 3/5, 0; 0, 0, 1/2]
  | .feed => !![1, 0, 1/8; 0, 1, 0; 0, 0, 1/2]

/-- Cross columns ordered first by the sign in coordinate zero, then by the sign
in coordinate one. The same order is used for source and destination indices. -/
def cross : Fin 4 → ℚ × ℚ :=
  ![(-1/4, -1/4), (-1/4, 1/4), (1/4, -1/4), (1/4, 1/4)]

/-- Each row gives the weights for one pulled-back destination piece. -/
def closureWeight : Label → Fin 4 → Fin 4 → ℚ
  | .rotation => ![![153/400, 187/400, 27/400, 33/400],
    ![27/400, 153/400, 33/400, 187/400],
    ![187/400, 33/400, 153/400, 27/400],
    ![33/400, 27/400, 187/400, 153/400]]
  | .feed => ![![3/8, 1/8, 3/8, 1/8], ![1/8, 3/8, 1/8, 3/8],
    ![0, 0, 3/4, 1/4], ![0, 0, 1/4, 3/4]]

/-- The closure difference has only a third-coordinate diagonal entry. -/
def bottomSlack : Label → Fin 4 → ℚ
  | .rotation => fun _ => 15/16
  | .feed => ![61/64, 61/64, 57/64, 57/64]

noncomputable section

def action (_ _ : Unit) (e : Label) : State →ₗ[ℝ] State :=
  ((edgeMatrix e).map (fun a : ℚ => (a : ℝ))).toEuclideanLin

private theorem action_apply (e : Label) (x : State) (i : Fin 3) :
    (action () () e x) i = ∑ j, (edgeMatrix e i j : ℝ) * x j := rfl

private theorem rotation_apply (x : State) :
    action () () .rotation x = !₂[3/5 * x 0 - 4/5 * x 1, 4/5 * x 0 + 3/5 * x 1, x 2 / 2] := by
  apply PiLp.ext
  intro i
  fin_cases i <;> norm_num [action_apply, edgeMatrix, PiLp.toLp_apply,
    Fin.sum_univ_three, Matrix.cons_val] <;> ring

private theorem feed_apply (x : State) :
    action () () .feed x = !₂[x 0 + x 2 / 8, x 1, x 2 / 2] := by
  apply PiLp.ext
  intro i
  fin_cases i <;> norm_num [action_apply, edgeMatrix, PiLp.toLp_apply,
    Fin.sum_univ_three, Matrix.cons_val] <;> ring

def mass (x : State) : ℝ := ‖x‖ ^ 2

theorem mass_eq (x : State) : mass x = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  rw [mass, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- Quadratic with neutral block `I₂`, cross column `cross i`, and bottom entry `5/4`. -/
def piece (i : Fin 4) (x : State) : ℝ :=
  (x 0) ^ 2 + (x 1) ^ 2 + 2 * ((cross i).1 * x 0 + (cross i).2 * x 1) * x 2 +
    (5/4) * (x 2) ^ 2

theorem three_quarters_mass_le_piece (i : Fin 4) (x : State) :
    (3/4 : ℝ) * mass x ≤ piece i x := by
  have h : piece i x - (3/4 : ℝ) * mass x =
      (1/4) * (x 0 + 4 * (cross i).1 * x 2) ^ 2 + (1/4) * (x 1 + 4 * (cross i).2 * x 2) ^ 2 := by
    fin_cases i <;> norm_num [piece, cross, mass_eq, Matrix.cons_val] <;> ring
  rw [← sub_nonneg, h]
  positivity

theorem piece_pos (i : Fin 4) {x : State} (hx : x ≠ 0) : 0 < piece i x :=
  (mul_pos (by norm_num) (pow_pos (norm_pos_iff.mpr hx) 2)).trans_le (three_quarters_mass_le_piece i x)

theorem piece_le_three_halves_mass (i : Fin 4) (x : State) : piece i x ≤ (3/2 : ℝ) * mass x := by
  have h : (3/2 : ℝ) * mass x - piece i x =
      (1/2) * (x 0 - 2 * (cross i).1 * x 2) ^ 2 + (1/2) * (x 1 - 2 * (cross i).2 * x 2) ^ 2 := by
    fin_cases i <;> norm_num [piece, cross, mass_eq, Matrix.cons_val] <;> ring
  rw [← sub_nonneg, h]
  positivity

/-- Averaging cancels both cross terms and leaves a nonnegative transverse slack. -/
def lowerRow : ConvexRow piece mass where
  weight _ := 1/4
  weight_nonneg _ := by norm_num
  sum_weight := by norm_num [Fin.sum_univ_four]
  slack x := (1/4) * (x 2) ^ 2
  slack_nonneg x := by positivity
  identity x := by
    norm_num [piece, cross, mass_eq, Fin.sum_univ_four, Matrix.cons_val]
    ring

theorem bottomSlack_ge (e : Label) (j : Fin 4) : (57/64 : ℚ) ≤ bottomSlack e j := by
  cases e <;> fin_cases j <;> norm_num [bottomSlack, Matrix.cons_val]

/-- The eight exact identities match the neutral and cross blocks, leaving only
the stated transverse slack. Each identity holds on the entire source space. -/
theorem closure_identity (e : Label) (j : Fin 4) (x : State) :
    ∑ i, (closureWeight e j i : ℝ) * piece i x =
      piece j (action () () e x) + (bottomSlack e j : ℝ) * (x 2) ^ 2 := by
  cases e <;> fin_cases j <;>
    norm_num [closureWeight, bottomSlack, piece, cross, rotation_apply, feed_apply,
      PiLp.toLp_apply, Fin.sum_univ_four, Matrix.cons_val] <;> ring

def closureRow (e : Label) (j : Fin 4) : ConvexRow piece (fun x => piece j (action () () e x)) where
  weight i := closureWeight e j i
  weight_nonneg i := by
    cases e <;> fin_cases j <;> fin_cases i <;> norm_num [closureWeight, Matrix.cons_val]
  sum_weight := by
    cases e <;> fin_cases j <;> norm_num [closureWeight, Fin.sum_univ_four, Matrix.cons_val]
  slack x := (bottomSlack e j : ℝ) * (x 2) ^ 2
  slack_nonneg x := by
    have h : 0 ≤ bottomSlack e j := le_trans (by norm_num) (bottomSlack_ge e j)
    exact mul_nonneg (by exact_mod_cast h) (sq_nonneg _)
  identity := closure_identity e j

theorem certificate : Certificate (Edge := Edge) action (fun _ => mass) (fun _ => maxValue piece)
    (fun _ => 1) (fun _ => 3/2) :=
  toPhaseCertificate (Index := fun _ => Fin 4) action (fun _ => mass) (fun _ => piece)
    (fun _ => 1) (fun _ => 3/2) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => by simpa only [one_mul] using lowerRow) (fun _ => piece_le_three_halves_mass)
    (fun e j => closureRow e j)

/-- Every word in both edges has squared Euclidean gain at most `3/2`. -/
theorem squared_gain {v w : Unit} (p : Path Edge v w) (x : State) :
    mass (propagate action p x) ≤ (3/2 : ℝ) * mass x := by
  simpa only [div_one] using certificate.physical_propagate_le p x

/-- Each injected error is bounded using its remaining suffix, with factor one
for the empty suffix. -/
theorem norm_evolve_le_gains {v w : Unit} (p : Path Edge v w)
    (d : ArrivalDefect (fun _ => State) p) (x : State) :
    ‖evolve action p d x‖ ≤ gain (fun _ => 1) (fun _ => 3/2) p * ‖x‖ +
      ∑ i, gain (fun _ => 1) (fun _ => 3/2) (p.suffixAfter i).2 * ‖d i‖ :=
  certificate.norm_evolve_le_gains (fun _ => normSeminorm ℝ State) (fun _ _ => rfl) p d x

/-- The first rotation row has no global single-piece selector. For each proposed
source piece, a rational vector violates its domination of destination piece zero. -/
theorem rotation_no_single_source (i : Fin 4) :
    ∃ x : State, piece i x < piece 0 (action () () .rotation x) := by
  refine ⟨!₂[-4 * (cross i).1, 0, 1/8], ?_⟩
  fin_cases i <;> norm_num [piece, cross, rotation_apply, PiLp.toLp_apply, Matrix.cons_val]

/-- The invariant neutral plane is the kernel of the transverse coordinate. -/
def neutralPlane : Submodule ℝ State := (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) 2).ker

@[simp] theorem mem_neutralPlane {x : State} : x ∈ neutralPlane ↔ x 2 = 0 := LinearMap.mem_ker

theorem transverse_halves (e : Label) (x : State) : (action () () e x) 2 = (1/2 : ℝ) * x 2 := by
  cases e <;> norm_num [rotation_apply, feed_apply, PiLp.toLp_apply, Matrix.cons_val] <;> ring

theorem neutralPlane_invariant (e : Label) : neutralPlane ≤ neutralPlane.comap (action () () e) := by
  intro x hx
  change action () () e x ∈ neutralPlane
  rw [mem_neutralPlane, transverse_halves, mem_neutralPlane.mp hx, mul_zero]

private theorem rotation_halving_forces_zero {z : State}
    (half : action () () .rotation z = (1/2 : ℝ) • z) :
    z 0 = 0 ∧ z 1 = 0 := by
  have h₀ := congrArg (fun a : State => a 0) half
  have h₁ := congrArg (fun a : State => a 1) half
  norm_num [rotation_apply, PiLp.toLp_apply, Matrix.cons_val, PiLp.smul_apply, smul_eq_mul] at h₀ h₁
  constructor <;> linarith only [h₀, h₁]

/-- An invariant complement would contain a vector with transverse coordinate one.
It would have to halve under both edges. Rotation forces its first two coordinates
to vanish, and the feed edge changes its first coordinate. -/
theorem no_common_invariant_complement : ¬ ∃ C : Submodule ℝ State, IsCompl neutralPlane C ∧
    ∀ e : Label, C ≤ C.comap (action () () e) := by
  rintro ⟨C, compl, invariant⟩
  have base : !₂[(0 : ℝ), 0, 1] ∈ neutralPlane ⊔ C := by rw [compl.sup_eq_top]; trivial
  obtain ⟨n, hn, z, hz, sum⟩ := Submodule.mem_sup.mp base
  have hz₂ : z 2 = 1 := by
    simpa [mem_neutralPlane.mp hn, PiLp.toLp_apply, Matrix.cons_val] using
      congrArg (fun a : State => a 2) sum
  have half (e : Label) : action () () e z = (1/2 : ℝ) • z := by
    let y := action () () e z - (1/2 : ℝ) • z
    have hyC : y ∈ C := C.sub_mem (invariant e hz) (C.smul_mem _ hz)
    have hyN : y ∈ neutralPlane := by
      simp only [mem_neutralPlane, y, PiLp.sub_apply, transverse_halves, PiLp.smul_apply,
        smul_eq_mul, sub_self]
    have hy : y ∈ neutralPlane ⊓ C := ⟨hyN, hyC⟩
    rw [compl.disjoint.eq_bot, Submodule.mem_bot] at hy
    exact sub_eq_zero.mp hy
  have hz₀ := (rotation_halving_forces_zero (half .rotation)).1
  have hf := congrArg (fun a : State => a 0) (half .feed)
  norm_num [feed_apply, PiLp.toLp_apply, Matrix.cons_val, PiLp.smul_apply, smul_eq_mul] at hf
  linarith only [hf, hz₀, hz₂]

end

end Max.RemeshingQuadraticEnvelope.StableFeed

/-- info: 'Max.RemeshingQuadraticEnvelope.StableFeed.piece_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingQuadraticEnvelope.StableFeed.piece_pos

/-- info: 'Max.RemeshingQuadraticEnvelope.StableFeed.closure_identity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingQuadraticEnvelope.StableFeed.closure_identity

/-- info: 'Max.RemeshingQuadraticEnvelope.StableFeed.squared_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingQuadraticEnvelope.StableFeed.squared_gain

/-- info: 'Max.RemeshingQuadraticEnvelope.StableFeed.norm_evolve_le_gains' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingQuadraticEnvelope.StableFeed.norm_evolve_le_gains

/-- info: 'Max.RemeshingQuadraticEnvelope.StableFeed.rotation_no_single_source' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingQuadraticEnvelope.StableFeed.rotation_no_single_source

/-- info: 'Max.RemeshingQuadraticEnvelope.StableFeed.no_common_invariant_complement' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingQuadraticEnvelope.StableFeed.no_common_invariant_complement
