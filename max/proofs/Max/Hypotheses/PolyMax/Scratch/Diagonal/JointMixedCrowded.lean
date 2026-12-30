import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedPeel

/-! # Paying for mixed components through their actual folds

At the original linear depth, charge a region for up to n^51 distinct
mixed components. Remove them and repeat whenever that makes another
region cheap. Even the iterated removal costs O(n^55) per transfer.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCrowded

open Electrostatics Set JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeleteMerge
open JointMixedComponent JointMixedMinority JointMixedRegions JointPolynomialPrice
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {i j : Fin n} {T : Finset Space} {C U : Block}

def hit (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (U C : Block) :=
  Visits p q i j (linear n) C U

def crowded (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (T : Finset Space) :=
  JointMixedPeel.core (hit p q i j) (fun _ => n^51) (mixed p q i j T)

def removed (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (T : Finset Space) :=
  mixed p q i j T \ crowded p q i j T

theorem sub : crowded p q i j T ⊆ mixed p q i j T := JointMixedPeel.subset ..

theorem many (hc : C ∈ crowded p q i j T) (h : hit p q i j U C) :
    n^51 < ((crowded p q i j T).filter (hit p q i j U)).card :=
  JointMixedPeel.dense _ _ _ U C hc h

/-- A single visited region of low occupancy suffices, even at a fold
that is not the last time in the component. -/
theorem sparse (hc : C ∈ mixed p q i j T) (h : hit p q i j U C)
    (low : ((mixed p q i j T).filter (hit p q i j U)).card ≤ n^51) :
    C ∈ removed p q i j T :=
  Finset.mem_sdiff.mpr ⟨hc,fun f => (many f h).not_ge
    ((Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans low)⟩

/-- Every remaining pair reaches a region shared with at least n^51
other remaining pairs, witnessed on the actual singular set. -/
theorem peak (r : Ready p q) (d : Directed q i j) (hc : C ∈ crowded p q i j T) :
    ∃ w ∈ C, w ∈ singular p q (merge q i j) ∧ IsMaxOn Prod.fst C w ∧
      n^51 < ((crowded p q i j T).filter (hit p q i j (zone p q i j (linear n) w))).card := by
  obtain ⟨w,hw,s,h⟩ := fold r d (sub hc)
  exact ⟨w,hw,s,h,many hc ⟨w,hw,s,rfl⟩⟩

theorem split (r : Ready p q) (d : Directed q i j) (T : Finset Space) :
    JointMixedPacking.count p q i j T =
      (removed p q i j T).card + (crowded p q i j T).card := by
  rw [cardinality r d,removed,Finset.card_sdiff_add_card_eq_card sub]

theorem linear_inventory :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n},
      q i ≠ 0 → Directed q i j → ∃ A : Finset Block,
        A.card ≤ K*n^4 ∧ ∀ U C, hit p q i j U C → U ∈ A := by
  obtain ⟨K,h⟩ := inventory
  refine ⟨K*2^3,?_⟩
  intro n _ p q i j nz d
  obtain ⟨A,cost,mem⟩ := h (p := p) nz d (linear n)
  refine ⟨A,cost.trans ?_,?_⟩
  · have hn := Nat.pos_of_ne_zero (NeZero.ne n)
    have le := (JointPolynomialPrice.range n).1
    calc
      _ ≤ K*n*(2*n)^3 := by gcongr; omega
      _ = _ := by ring
  rintro U C ⟨w,_,s,eq⟩
  exact (mem U).mpr ⟨w,s,eq⟩

theorem price :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n},
      Ready p q → Directed q i j → ∀ T : Finset Space, (removed p q i j T).card ≤ K*n^55 := by
  obtain ⟨K,h⟩ := linear_inventory
  refine ⟨K,?_⟩
  intro n _ p q i j r d T
  obtain ⟨A,size,cover⟩ := h (p := p) (r.prepared.active i) d
  have pay := JointMixedPeel.count (hit p q i j) (fun _ => n^51)
    (mixed p q i j T) A (fun U C _ h => cover U C h)
  rw [Finset.sum_const,smul_eq_mul,← cardinality r d,split r d] at pay
  have bound := Nat.mul_le_mul_right (n^51) size
  rw [mul_assoc,← pow_add,show 4+51 = 55 by rfl] at bound
  change (removed p q i j T).card + (crowded p q i j T).card ≤
    (crowded p q i j T).card + A.card*n^51 at pay
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCrowded
