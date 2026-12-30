import Max.Hypotheses.PolyMax.Sheet.Imbalance
import Max.Hypotheses.PolyMax.Sheet.Monic
import Max.Hypotheses.PolyMax.Sheet.Packing

/-! # A square-root saving on the positive sheet

The block size and the weight moment enter separately. The final
estimate can use any uniform choices satisfying the packing bounds.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Reference

open Finset

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {C : ℝ} {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n} {t : ℝ}

theorem count_simple {J : Type*} [Fintype J] {x : J → Space}
    (hc : 1 ≤ C) (weights : Packing.Weights C) (blocks : Packing.Blocks (2*C) L)
    (hn : L ≤ n) (hp : Function.Injective p) (ht : 0 < t)
    (reg : ∀ z, Relative.system p q j t z = 0 →
      Function.Bijective (fderiv ℝ (Relative.system p q j t) z))
    (inj : Function.Injective x) (root : ∀ a, Soft.soft p q j t (x a) = 0) :
    Fintype.card J ≤ L * Monic.K L * 2^n * n^2 * (n.sqrt+1) := by
  obtain ⟨I,_,z,distinct,all,simple,le⟩ := Imbalance.positive_sample ht reg inj root
  choose s y anchor eq using fun i =>
    Proper.graph p q j ht (z i) ((all _).mpr (Set.mem_range_self i))
  let χ (i : I) := ∏ k : Relative.Ratio j, polarity (s i k.val)
  have graph (i : I) : ∃ u a, u j = true ∧ z i = Relative.lift p j t u a ∧
      χ i = ∏ k : Relative.Ratio j, polarity (u k.val) :=
    ⟨s i,y i,anchor i,eq i,rfl⟩
  obtain ⟨h,𝓔,size,refs,cover⟩ := blocks n hn p hp j
  have total := count ht graph h 𝓔 hc refs cover
    (fun E he => weights p hp Eᶜ j (mem_compl.mpr (refs E he).1))
    (fun E he => Monic.discrepancy ht (refs E he).1 (refs E he).2.1 distinct all simple graph)
  have bound : Fintype.card J ≤ 𝓔.card * (Monic.K L * 2^n * n^2 * (n.sqrt+1)) := by
    exact_mod_cast le.trans total
  rw [mul_assoc L,mul_assoc L,mul_assoc L]
  exact bound.trans (Nat.mul_le_mul_right _ size)

open Electrostatics Filter Topology in
/-- The augmented count includes the poles and infinity. -/
theorem physical {J : Type*} [Fintype J] {x : J → Space}
    (hc : 1 ≤ C) (weights : Packing.Weights C) (blocks : Packing.Blocks (2*C) L)
    (hn : L ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (full : affineSpan ℝ (Set.range p) = ⊤) (mass : ∑ i, q i ≠ 0) (j : Fin n)
    (inj : Function.Injective x) (reg : ∀ a, Nondegenerate p q (x a)) :
    Fintype.card J + (n+1) ≤ L * Monic.K L * 2^n * n^2 * (n.sqrt+1) := by
  obtain ⟨t,⟨y,distinct,roots⟩,ht⟩ := ((Soft.augment hp hq mass j inj reg).and
    self_mem_nhdsWithin).exists
  obtain ⟨_,_,all,uniq,zeros⟩ :=
    Imbalance.regularize (j := j) (t := t) (q := q) ht full distinct roots
  simpa only [Fintype.card_sum,Fintype.card_option,Fintype.card_fin] using
    count_simple hc weights blocks hn hp ht all uniq zeros

end
end Max.Hypotheses.PolyMax.Sheet.Reference
