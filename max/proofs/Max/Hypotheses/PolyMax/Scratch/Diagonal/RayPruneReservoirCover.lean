import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirDegree
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedShrink

/-! # A common shortened array for every covered original sample

Choose the centers and order before looking at the gain test.
One signed configuration arbitrarily close to the compressed
physical data retains all qualifying named roots. Neither the
original array nor its selected roots need attain the maximum.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirCover

open Electrostatics Challenge Resolution.SplitScale RayPruneReservoirMoments
open RayPruneReservoirCone RayPruneReservoirShort RayPruneReservoirWindow
open JointWeakDeleteClaim Filter

set_option autoImplicit false
noncomputable section

variable {n k N t : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c : Fin t → Space} {z : Fin k → Space}

def fee (t N : ℕ) := price t (2*N+2)

def Covered (p : Fin n → Space) (q : Fin n → ℝ) (c : Fin t → Space) (N : ℕ)
    (x : Space) := ∃ j L η, Fits p q (c j) x N L η

theorem formula (t N : ℕ) :
    6 * fee t N = 12 + t * ((2*N+3)*(2*N+4)*(2*N+5) + 6) := by
  have h := Resolution.HeightApolloniusDimension.dimension (2*N+2)
  unfold fee price
  linear_combination t * h

theorem shrink (active : ∃ i, q i ≠ 0) (inj : Function.Injective z)
    (reg : ∀ i, Nondegenerate p q (z i)) (ok : ∀ i, Covered p q c N (z i)) :
    ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ 0 < (live w).card ∧ (live w).card ≤ fee t N ∧
      (∑ i, w i * q i) = ∑ i, q i ∧
      (∀ a, Same p q (fun j => w j * q j) (c a) (2*N+2)) ∧
      ∃ᶠ B in nhds (take w p,charges w q), ∃ y : Fin k → Space, Function.Injective y ∧
        ∀ i, Nondegenerate B.1 B.2 (y i) ∧ Owns p q (z i) (y i) := by
  obtain ⟨w,nn,pos,len,net,same⟩ := reduce p q c (2*N+2)
  refine ⟨w,nn,pos,len,net,same,?_⟩
  choose j L η h using ok
  exact RayPruneReservoirDegree.joint active pos inj reg (L := L) (fun i => (h i).gain)
    (fun i => region active (reg i).1 nn (same (j i)) (h i))

theorem cap (active : ∃ i, q i ≠ 0) (inj : Function.Injective z)
    (reg : ∀ i, Nondegenerate p q (z i)) (ok : ∀ i, Covered p q c N (z i)) :
    k ≤ maxCount (fee t N) := by
  obtain ⟨_,_,pos,len,_,_,near⟩ := shrink active inj reg ok
  obtain ⟨_,_,inj',live'⟩ := near.exists
  have a := JointWeakDeleteCount.regular_bound pos inj' fun i => (live' i).1
  rw [Fintype.card_fin] at a
  exact a.trans (maxCount_mono pos len)

theorem subset (active : ∃ i, q i ≠ 0) {T : Finset Space}
    (reg : ∀ x ∈ T, Nondegenerate p q x) (ok : ∀ x ∈ T, Covered p q c N x) :
    T.card ≤ maxCount (fee t N) := by
  let z (i : Fin T.card) := (T.equivFin.symm i).val
  have inj : Function.Injective z := Subtype.val_injective.comp T.equivFin.symm.injective
  exact cap active inj (fun i => reg _ (T.equivFin.symm i).property)
    (fun i => ok _ (T.equivFin.symm i).property)

theorem step {D B a : ℕ} (active : ∃ i, q i ≠ 0) (inj : Function.Injective z)
    (reg : ∀ i, Nondegenerate p q (z i)) (ok : ∀ i, Covered p q c N (z i))
    (small : 4 * fee t N ≤ 3 * n) (cost : maxCount n ≤ D*k + B*n^a) :
    JointMixedShrink.Step n D B a := by
  obtain ⟨_,_,pos,len,_,_,near⟩ := shrink active inj reg ok
  obtain ⟨_,_,inj',live'⟩ := near.exists
  exact JointMixedShrink.from_sample pos ((Nat.mul_le_mul_left _ len).trans small)
    inj' (fun i => (live' i).1) cost

/-- On one shortened physical array the k surviving roots are distinct. -/
theorem actual (active : ∃ i, q i ≠ 0) (inj : Function.Injective z)
    (reg : ∀ i, Nondegenerate p q (z i)) (ok : ∀ i, Covered p q c N (z i)) :
    ∃ m : ℕ, 0 < m ∧ m ≤ fee t N ∧
      ∃ (P : Fin m → Space) (Q : Fin m → ℝ) (y : Fin k → Space), Function.Injective y ∧
        ∀ i, Nondegenerate P Q (y i) ∧ Owns p q (z i) (y i) := by
  obtain ⟨_,_,pos,len,_,_,near⟩ := shrink active inj reg ok
  obtain ⟨B,y,inj',live'⟩ := near.exists
  exact ⟨_,pos,len,B.1,B.2,y,inj',live'⟩

/-- Open direct polynomial estimate. A candidate test is the squared radial
tail allowance minus the squared norm of the shared degree-(2N+1) model.
It should be nonnegative at each covered root and strictly negative on
its regularity boundary, allowing a single small upward shift and a
polynomial peak count. The proved cap above uses physical compression. -/
def Direct : Prop :=
  ∀ {n k N : ℕ} [NeZero n] (p : Fin n → Space) (q : Fin n → ℝ)
    (c : Fin 1 → Space) (z : Fin k → Space), (∃ i, q i ≠ 0) → Function.Injective z →
    (∀ i, Nondegenerate p q (z i)) → (∀ i, Covered p q c N (z i)) → k ≤ (4*N+2)^3

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirCover
