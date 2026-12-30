import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Assignment
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Split

/-! # Concentrating the real angular mass on a few signings -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Angular

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Sheet Lift Electrostatics

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {s : Finset (Fin n)} {y : Space}

def patterns (n : ℕ) := 8^3 * (2*n+1)^3

/-- A finite request rule controls one trace on all real-position lifts.
The number of possible requests and the cost of completing each request
are separate bounds. -/
theorem few_signs_of_requests (p : Fin n → Space) (q : Fin n → ℝ) (W : Point n → ℝ)
    (resolve : Signs n → Finset (Signs n)) (K L : ℕ) (size : ∀ b, (resolve b).card ≤ L)
    (get : ∀ {m : ℕ} (x : Fin m → Space) (u : Fin m → Signs n),
      (∀ j i, x j ≠ p i) → ∃ b : Fin m → Signs n, (univ.image b).card ≤ K ∧
        (∑ j, W (signed p (u j) (x j))) ≤
          ((univ.filter fun j => u j ∈ resolve (b j)).card : ℝ)) :
    ∃ S : Finset (Signs n), S.card ≤ K * L ∧
      (∑ z ∈ realLifts p q, W z) ≤ ∑ v ∈ S, ({x | Nondegenerate p (charges q v) x}.ncard : ℝ) := by
  let T := realLifts p q
  let f := T.equivFin.symm
  let z (j : Fin T.card) := (f j).val
  have mem (j) := mem_realLifts.mp (show z j ∈ realLifts p q from (f j).property)
  choose u x val using fun j => lift_of_real (mem j).1.root (mem j).2
  have ok (j) : Nondegenerate p (charges q (u j)) (x j) :=
    signed_iff.mp (by rw [← val]; exact (mem j).1)
  obtain ⟨b,small,le⟩ := get x u (fun j => (ok j).1.1)
  let S := (univ.image b).biUnion resolve
  have card : S.card ≤ K * L :=
    (card_biUnion_le_card_mul _ _ L (fun i _ => size i)).trans (Nat.mul_le_mul_right _ small)
  let rows (v : Signs n) := univ.filter fun j => u j = v
  refine ⟨S,card,?_⟩
  have bound (v) : (rows v).card ≤ {x | Nondegenerate p (charges q v) x}.ncard := by
    have each {j} (hj : j ∈ rows v) : u j = v := (mem_filter.mp hj).2
    rw [← ENat.coe_le_coe,← Set.encard_coe_eq_coe_finsetCard,
      (regular_finite p (charges q v)).cast_ncard_eq]
    refine Set.encard_le_encard_of_injOn (f := x) ?_ ?_
    · intro j hj
      exact each hj ▸ ok j
    intro i hi j hj eq
    apply f.injective
    apply Subtype.ext
    change z i = z j
    rw [val,val,each hi,each hj,eq]
  have all : (∑ z ∈ realLifts p q, W z) = ∑ j, W (signed p (u j) (x j)) := by
    rw [← T.sum_coe_sort]
    exact (f.sum_comp (fun v => W v.val)).symm.trans
      (sum_congr rfl fun j _ => congrArg W (val j))
  rw [all]
  refine le.trans ?_
  rw [← Nat.cast_sum,Nat.cast_le]
  have sub : (univ.filter fun j => u j ∈ resolve (b j)) ⊆ S.biUnion rows := by
    intro j hj
    have hu : u j ∈ S := mem_biUnion.mpr
      ⟨b j,mem_image_of_mem _ (mem_univ j),(mem_filter.mp hj).2⟩
    exact mem_biUnion.mpr ⟨_,hu,mem_filter.mpr ⟨mem_univ j,rfl⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun v _ => bound v))

theorem upper_of_list {K B : ℕ} {w : ℝ}
    (bound : ∀ v, {x | Nondegenerate p (charges q v) x}.encard ≤ (B : ℕ∞))
    (cover : ∃ S : Finset (Signs n), S.card ≤ K ∧
      w ≤ ∑ v ∈ S, ({x | Nondegenerate p (charges q v) x}.ncard : ℝ)) :
    w ≤ ((K * B : ℕ) : ℝ) := by
  obtain ⟨S,small,le⟩ := cover
  have card (v) : {x | Nondegenerate p (charges q v) x}.ncard ≤ B := by
    rw [← ENat.coe_le_coe,(regular_finite p (charges q v)).cast_ncard_eq]
    exact bound v
  refine le.trans ((sum_le_sum (g := fun _ => (B:ℝ)) fun v _ =>
    Nat.cast_le.mpr (card v)).trans ?_)
  rw [sum_const,nsmul_eq_mul,← Nat.cast_mul,Nat.cast_le]
  exact Nat.mul_le_mul_right _ small

/-- One common list of signings for the whole fiber. The list is allowed
to depend on the edge set and center. Only simple lifts enter. -/
theorem few_signs (p : Fin n → Space) (q : Fin n → ℝ) (e : Equiv.Perm (Fin n))
    (cut : s ≠ univ) (away : ∀ i, y ≠ p i) :
    ∃ S : Finset (Signs n), S.card ≤ patterns n * 2^(n-s.card) ∧
      realMass p q e s y ≤ ∑ v ∈ S, ({x | Nondegenerate p (charges q v) x}.ncard : ℝ) := by
  refine few_signs_of_requests p q (fun z => (kernel p e s y z).re)
    (signings e s) (patterns n) (2^(n-s.card)) (fun b => (card_signings e cut b).le) ?_
  intro m x u off
  obtain ⟨t,le⟩ := assign p e s x y u
  exact ⟨request p e x y t,request_bound off away e t,le⟩

/-- Polynomial control of the real counts for all signings suffices
for polynomial control of the grouped real mass on a spanning path. -/
theorem real_upper (e : Equiv.Perm (Fin n)) (i : Fin n) (away : ∀ j, y ≠ p j) {B : ℕ}
    (bound : ∀ v, {x | Nondegenerate p (charges q v) x}.encard ≤ (B : ℕ∞)) :
    realMass p q e (univ.erase i) y ≤ patterns n * 2 * (B : ℝ) := by
  have pos : 0 < n := i.val.zero_le.trans_lt i.isLt
  obtain ⟨S,small,le⟩ := few_signs p q e (erase_ne_self.mpr (mem_univ i)) away
  rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
    show n-(n-1) = 1 by omega,pow_one] at small
  have result := upper_of_list bound ⟨S,small,le⟩
  simpa using result

end
end Max.Hypotheses.PolyMax.ComplexDegree.Angular
