import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendTrace
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendRows

/-! # Counting the product on the same physical roots

The rows are positions in the original regular sample. For each
of the selected positions and each out-of-pair sender, the transfer
starts at that very position. All the transfer losses are counted
before applying the sparse-component exclusion.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendProduct

open Electrostatics BranchCircleInverse BranchPairsData BranchPairsGeneric BranchPairsRayBasin
open BranchPairsRayWeakWide BranchPairsRayWeakStrip BranchPairsRaySendZone
open BranchPairsRaySendPath BranchPairsRaySendLoss BranchPairsRaySendCommon
open BranchPairsRaySendShift BranchPairsRaySendRows BranchPairsRayWeakFloor
open Diagonal Level RayIntegral JointTailCensus JointWeakFloor
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section


variable {n m e d L K : ℕ} {a : Data (N m)} {z : Fin (2*m) → Space}
  {B R h δ s γ τ ε : ℝ}

def Hub (q : Fin n → ℝ) (j : Fin n) := ∀ i, |q i| ≤ |q j|

def stops (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) (ε : ℝ) :=
  (Finset.univ.erase j).filter fun i => Loses p q i j x ε

def product {k : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {u : Fin k → Space}
    (v : Sample p q 0 u) (τ : ℝ) (d L K : ℕ) (j : Fin n) (ε : ℝ) :=
  ∑ x ∈ rows v, ((stops p q j x ε).card : ℝ≥0∞) *
    BranchPairsRaySendTrace.weight v τ d L K x

theorem largest [NeZero n] (q : Fin n → ℝ) : ∃ j, Hub q j := by
  obtain ⟨j,_,best⟩ := Finset.exists_max_image Finset.univ (fun i => |q i|) Finset.univ_nonempty
  exact ⟨j,fun i => best i (Finset.mem_univ i)⟩

theorem legal {q : Fin (N m) → ℝ} {i j : Fin (N m)} (big : Hub q j)
    (mem : i ∈ donors j) : i ≠ j ∧ |q i| ≤ |q j| :=
  ⟨fun eq => (Finset.mem_filter.mp mem).2 (congrArg slot eq),big i⟩

theorem shared (hp : 0 < h) (packet : Packet a R h (1/2)) (b : Basin a z B R h δ)
    (loss : All a h ε) :
    ∃ T ⊆ rows b.sample, 2*m-5 ≤ T.card ∧ ∀ x ∈ T, ∀ j : Fin (N m),
      donors j ⊆ stops a.1 a.2 j x ε := by
  refine ⟨(rowset h z).image z,Finset.image_mono z (Finset.subset_univ _),?_,?_⟩
  · rw [Finset.card_image_of_injective _ b.sample.inj]
    exact BranchPairsRaySendRows.count hp packet b
  intro x hx j i hi
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
  have diff : slot i ≠ slot j := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨fun eq => diff (congrArg slot eq),Finset.mem_univ _⟩,
      loss i j diff _ (Level.zero_iff.mp (b.sample.reg k)) (Finset.mem_filter.mp hk).2⟩

theorem lower (v : Sample a.1 a.2 0 z) (T : Finset Space) (sub : T ⊆ rows v)
    (many : 2*m-5 ≤ T.card) (j : Fin (N m))
    (loss : ∀ x ∈ T, donors j ⊆ stops a.1 a.2 j x ε)
    (area : ∀ x ∈ rows v, ENNReal.ofReal (1-γ) ≤ BranchPairsRaySendTrace.weight v τ d L K x) :
    ((2*m-5 : ℕ) : ℝ≥0∞) * (2*m : ℕ) * ENNReal.ofReal (1-γ) ≤ product v τ d L K j ε := by
  have part (x) (hx : x ∈ T) : ((2*m:ℕ) : ℝ≥0∞) * ENNReal.ofReal (1-γ) ≤
      ((stops a.1 a.2 j x ε).card : ℝ≥0∞) * BranchPairsRaySendTrace.weight v τ d L K x := by
    have c := Finset.card_le_card (loss x hx)
    rw [total] at c
    exact mul_le_mul' (Nat.cast_le.mpr c) (area x (sub hx))
  have pay := Finset.sum_le_sum part
  rw [Finset.sum_const,nsmul_eq_mul] at pay
  rw [mul_assoc]
  exact (mul_le_mul_left (Nat.cast_le.mpr many) _).trans
    (pay.trans (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => bot_le))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendProduct
