import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCertificate

/-! # Per-root accounting for directed senders

Every sender certified at this original root is excluded from its
actual loss list. A large list forces that many distinct senders with
changes beyond the isotropic cutoff. The sharper disjunction uses
the direction of each change as well as its size.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCensus

open Electrostatics Conditioned Resolution.SplitScale JointWeakDeleteCertificate
open JointWeakDeleteMerge JointWeakDeleteDirect JointWeakDeleteProjected
open JointWeakDeleteSignal JointMixedOwners JointMixedRoot JointMixedStar
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {i j : Fin n}

def survivors (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) :=
  (senders j).filter fun i => Checked p q i j x

def unpaid (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) :=
  (senders j).filter fun i => ¬Checked p q i j x

theorem split (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) :
    (survivors p q j x).card + (unpaid p q j x).card = n-1 := by
  rw [survivors,unpaid,Finset.card_filter_add_card_filter_not,JointMixedStar.count]

theorem subset (active : ∃ i, q i ≠ 0) (j : Fin n) (x : Space) :
    send p q j x ⊆ unpaid p q j x := by
  intro i h
  obtain ⟨hi,stop⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨hi,fun ck => survives active ck stop⟩

theorem ledger (active : ∃ i, q i ≠ 0) (j : Fin n) (x : Space) :
    (survivors p q j x).card + losses p q j x ≤ n-1 :=
  (Nat.add_le_add_left (Finset.card_le_card (subset active j x)) _).trans_eq (split p q j x)

theorem directional (gain : Gain p q x L) (mem : i ∈ unpaid p q j x) :
    gap p x * slope p q x < 2^(L+12) * signal p q i j x ∨
      ∀ u, fderiv ℝ (field p q) x u = RaySignedPair.change (q i) x (p j) (p i) →
        reach p x L < 2 * ‖u‖ := by
  refine or_iff_not_imp_left.mpr fun low u eq => ?_
  apply lt_of_not_ge
  exact fun small => (Finset.mem_filter.mp mem).2
    (Or.inl ⟨L,gain,⟨u,eq.trans (value p q i j x).symm,small⟩,le_of_not_gt low⟩)

theorem expensive (active : ∃ i, q i ≠ 0) (root : Nondegenerate p q x)
    (gain : Gain p q x L) (mem : i ∈ unpaid p q j x) :
    gap p x * slope p q x < 2^(2*L+19) * signal p q i j x :=
  lt_of_not_ge fun pay => (Finset.mem_filter.mp mem).2 (paid active root gain pay)

theorem threshold (active : ∃ i, q i ≠ 0) (root : Nondegenerate p q x)
    (gain : Gain p q x L) (j : Fin n) :
    losses p q j x ≤ ((senders j).filter fun i =>
      gap p x * slope p q x < 2^(2*L+19) * signal p q i j x).card := by
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
    expensive active root gain (subset active j x hi)⟩

theorem total (active : ∃ i, q i ≠ 0) (root : Nondegenerate p q x)
    (gain : Gain p q x L) (j : Fin n) :
    (losses p q j x : ℝ) * (gap p x * slope p q x) ≤
      2^(2*L+19) * ∑ i ∈ senders j, signal p q i j x := by
  have each (i) (hi : i ∈ send p q j x) :=
    (expensive active root gain (subset active j x hi)).le
  have le := Finset.sum_le_sum each
  rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at le
  exact le.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
      (fun _ _ _ => norm_nonneg _)) (by positivity))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCensus
