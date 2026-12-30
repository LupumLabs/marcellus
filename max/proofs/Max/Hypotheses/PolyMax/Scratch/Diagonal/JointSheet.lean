import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCylinder
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCone
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCover

/-! # An individual equation pays for every direction touching it

The charge counts one row per direction. All old observations are
debited by evaluation rank. The equation itself removes at least
one dimension, and at higher degree we remove all its multiples.
In particular the direction and apex of a cylindrical or conical
exception can be chosen after the entire experiment.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSheet

open Electrostatics Set Module JointCurve JointNull JointSpan JointCharge JointHits
open Resolution Resolution.HeightApolloniusJet Resolution.HeightApolloniusDimension
open Resolution.HeightApolloniusCross Resolution.HeightApolloniusHilbert MvPolynomial
open JointPolynomial Filter Topology
open JointRuling JointTraces
open JointSection JointCover

set_option autoImplicit false
noncomputable section

variable {κ : Type} {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {I : Finset κ} {U B S : Finset Space} {g : κ → Space → Space}
  {P Q : Poly} {d N : ℕ}

theorem zero (P : Poly) : sheet P = locus P P := by
  ext x
  simp [sheet,locus]

theorem cut_single (dp : P.totalDegree ≤ d) : Cut (tests d) (sheet P) := by
  rw [zero]
  exact cut dp dp

theorem cylinder (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (net : (∑ i, q i) ≠ 0) (ne : P ≠ 0) (dp : P.totalDegree ≤ d)
    {u : Space} (hu : u ≠ 0) (c : JointCylinder.Parallel P u) : Cheap p q d (sheet P) :=
  ⟨_,Subset.rfl,cut_single dp,JointCylinder.absent hp hq net ne hu c⟩

theorem cone (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    {a : Space} (net : (∑ i, q i) ≠ 0 ∨ a ∈ range p) (ne : P ≠ 0) (dp : P.totalDegree ≤ d)
    (c : JointCone.Radial P a) : Cheap p q d (sheet P) :=
  ⟨_,Subset.rfl,cut_single dp,JointCone.absent hp hq net ne c⟩

theorem vanishing (ne : P ≠ 0) (dp : P.totalDegree + d ≤ N) :
    JointRank.rank (tests N) (sheet P) + finrank ℝ (Low d) ≤ finrank ℝ (Low N) := by
  let y := fun x : sheet P => vec.symm x.val
  have small := Submodule.finrank_mono
    (vanishes (y := y) (P := P) (fun x => x.property) dp)
  rw [size ne] at small
  rw [rank_eq]
  exact (Nat.add_le_add_left small _).trans_eq (values y N).finrank_range_add_finrank_ker

theorem price (h : Charged p q tests B I U g) (ne : P ≠ 0)
    (dp : P.totalDegree + d ≤ N) (absent : Absent p q (sheet P))
    (old : S ⊆ B) (inside : (S : Set Space) ⊆ sheet P) :
    6 * ((hits U g I (sheet P)).card + JointRank.rank (tests N) S)
      + (d+1)*(d+2)*(d+3) ≤ (N+1)*(N+2)*(N+3) := by
  have q := JointRank.bound h (cut_single (by omega)) absent old inside (fd N)
  have r := vanishing ne dp
  rw [← dimension,← dimension]
  omega

theorem budget (h : Charged p q tests B I U g) (ne : P ≠ 0)
    (dp : P.totalDegree ≤ d) (absent : Absent p q (sheet P)) :
    6 * ((hits U g I (sheet P)).card + 1) ≤ (d+1)*(d+2)*(d+3) := by
  have le := price (N := d) (d := 0) h ne dp absent (Finset.empty_subset _) (by simp)
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSheet
