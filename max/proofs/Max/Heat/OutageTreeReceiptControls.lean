import Max.Heat.OutageTreeReceipt
import Mathlib.Data.Fin.Embedding
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Exact controls for the physical tree receipt -/

namespace Max.OutageTreeReceipt.Controls

open Finset Max.OutageReceipt

/- Labels 1 through 4 use vertices 0 through 3. Vertices 4 and 5 are the unlabeled
   branch vertices u and v. The edge order is 1u, 2u, uv, v3, v4. -/
def quartet : EdgeRegister (Fin 4) (Fin 6) (Fin 5) where
  terminal := Fin.castLEEmb (by decide)
  ends := ![(0, 4), (1, 4), (4, 5), (5, 2), (5, 3)]

private def quartetSide : Fin 5 → Fin 6 → Bool := ![
  fun v => v == 0,
  fun v => v == 1,
  fun v => v == 5 || v == 2 || v == 3,
  fun v => v == 2,
  fun v => v == 3]

def quartetTree : ReducedTree quartet where
  side := quartetSide
  crossesOwnCut := by decide
  staysOnSide := by decide
  separatesTerminals := by decide
  terminalWalk := by
    intro i j
    exact (quartet.connectedBool_eq_true (separatingEdges quartet quartetSide i j)
      (quartet.terminal i) (quartet.terminal j)).mp (by revert i j; decide)
  middleTerminal := by decide

theorem quartet_isTree : (quartet.retained univ).IsTree := by
  refine ⟨?_, quartetTree.retained_all_acyclic⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨4, fun v => (quartet.connectedBool_eq_true univ 4 v).mp ?_⟩
  revert v
  decide

def quartetRows : Fin 5 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (2, 3)]

private def quartetMatrix : Matrix (Fin 5) (Fin 5) ℚ :=
  !![1, 1, 0, 0, 0;
     1, 0, 1, 1, 0;
     1, 0, 1, 0, 1;
     0, 1, 1, 1, 0;
     0, 0, 0, 1, 1]

theorem quartet_incidence : incidence (quartetTree.readPaths quartetRows) = quartetMatrix :=
  Matrix.ext (by decide)

def quartetDecoder : Decoder (quartetTree.readPaths quartetRows) where
  inverse := !![1/2, 1/2, 0, -1/2, 0;
                1/2, -1/2, 0, 1/2, 0;
                -1/2, 0, 1/2, 1/2, -1/2;
                0, 1/2, -1/2, 0, 1/2;
                0, -1/2, 1/2, 0, 1/2]
  leftInverse := by
    rw [quartet_incidence]
    exact Matrix.ext (by decide +kernel)

def quartetRetentions : Fin 5 → ℚ := ![1/2, 2/3, 3/5, 3/4, 4/5]

theorem quartet_retention_interior : ∀ e, 0 < quartetRetentions e ∧ quartetRetentions e < 1 :=
  by decide +kernel

def quartetReceipt : Reads (Fin 5) := ⟨3/25, ![3/10, 9/25, 7/20, 3/10, 19/100]⟩

theorem quartet_physical_reads : ReducedTree.physicalReads quartet quartetRows quartetRetentions =
    quartetReceipt := by
  rw [quartetTree.physicalReads_eq_formula quartetRows quartetRetentions
    (fun e => (quartet_retention_interior e).1)]
  have base : allRetained quartetRetentions = quartetReceipt.noWire := by decide +kernel
  have pairs : ∀ r, pairFormula quartetRetentions (quartetTree.readPaths quartetRows r) =
      quartetReceipt.pair r := by decide +kernel
  exact congrArg₂ Reads.mk base (funext pairs)

theorem quartet_decodes_receipt :
    quartetDecoder.decode quartetReceipt = .ok ⟨quartetRetentions, quartet_retention_interior⟩ := by
  rw [← quartet_physical_reads]
  exact quartetTree.decode_physicalReads quartetRows quartetDecoder ⟨quartetRetentions, quartet_retention_interior⟩

private def quartetZeroCentral : Fin 5 → ℚ := ![1/2, 2/3, 0, 3/4, 4/5]

/-- A zero central retention gives a zero divisor for normalization, while a wire
across that cut can still yield a positive physical response. -/
theorem quartet_zero_read_denominator :
    maskResponse quartet quartetZeroCentral ⊥ = 0 ∧
      maskResponse quartet quartetZeroCentral (pairWire 0 2) = 1/5 := by
  constructor
  · rw [quartetTree.no_wire_response]
    decide +kernel
  · rw [quartetTree.pair_wire_response_sum]
    decide +kernel

theorem quartet_refuses_zero_base :
    quartetDecoder.decode (ReducedTree.physicalReads quartet quartetRows quartetZeroCentral) =
      .error .nonpositiveBase := by
  apply Decoder.decode_nonpositiveBase
  exact quartet_zero_read_denominator.1.le

private def changedPairRead : Reads (Fin 5) :=
  ⟨quartetReceipt.noWire, fun r => quartetReceipt.pair r + if r = 0 then 1/100 else 0⟩

/-- An in-range reconstruction must also replay the entire received table. -/
theorem quartet_refuses_inconsistent_reads :
    quartetDecoder.decode changedPairRead = .error .inconsistentReads := by
  have refusal : (match quartetDecoder.decode changedPairRead with
      | .error .inconsistentReads => true
      | _ => false) = true := by decide +kernel
  cases outcome : quartetDecoder.decode changedPairRead with
  | error reason => cases reason <;> simp_all
  | ok q => simp [outcome] at refusal

private def labeledLine : EdgeRegister (Fin 3) (Fin 3) (Fin 2) where
  terminal := Function.Embedding.refl _
  ends := ![(0, 1), (1, 2)]

/-- If the degree-two midpoint is labeled, replacing the two series edges by a
single retained bit loses information about the terminal partition. -/
theorem labeled_midpoint_series_contraction_invalid :
    ¬ ∃ recover : Bool → Partition (Fin 3),
      ∀ kept : Finset (Fin 2), recover (decide (kept = univ)) = labeledLine.partition kept := by
  rintro ⟨recover, h⟩
  have one : (labeledLine.partition {0}).r 0 1 :=
    (labeledLine.connectedBool_eq_true {0} 0 1).mp (by decide)
  have none : ¬ (labeledLine.partition ∅).r 0 1 := by
    intro hconn
    have htrue := (labeledLine.connectedBool_eq_true ∅ 0 1).mpr hconn
    have hfalse : labeledLine.connectedBool ∅ 0 1 = false := by decide
    simp [hfalse] at htrue
  have same : labeledLine.partition {0} = labeledLine.partition ∅ := by
    calc
      _ = recover false := (h {0}).symm
      _ = _ := h ∅
  exact none (same ▸ one)

end Max.OutageTreeReceipt.Controls
