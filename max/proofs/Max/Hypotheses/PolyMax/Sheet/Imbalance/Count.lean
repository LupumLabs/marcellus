import Max.Hypotheses.PolyMax.Sheet.Imbalance.Test

/-! # Counting the physical orthant with the full degree subtracted -/

namespace Max.Hypotheses.PolyMax.Sheet.Imbalance

open Relative Bidegree.Truncated
open Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {j : Fin n} {p : Fin n → Space} {q : Fin n → ℝ} {t : ℝ}

open Orthant (order)

private theorem finite (reg : ∀ z, system p q j t z = 0 →
    Function.Bijective (fderiv ℝ (system p q j t) z)) :
    {z | system p q j t z = 0}.Finite := by
  by_contra bad
  obtain ⟨A,sub,fin,size⟩ := Set.Infinite.exists_subset_ncard_eq bad
    (Bidegree.budget (degrees j) 4 + 1)
  letI := fin.fintype
  have le := Relative.count (z := fun z : A => z.val) Subtype.val_injective
    (fun z => sub z.property) (fun z => reg _ (sub z.property))
  rw [Set.fintypeCard_eq_ncard,size] at le
  omega

/-- Extend any list of distinct positive roots to the complete real sample. -/
theorem positive_sample {J : Type*} [Fintype J] {x : J → Space} (ht : 0 < t)
    (reg : ∀ z, system p q j t z = 0 → Function.Bijective (fderiv ℝ (system p q j t) z))
    (inj : Function.Injective x) (root : ∀ a, Soft.soft p q j t (x a) = 0) :
    ∃ (I : Type) (_ : Fintype I) (z : I → Point j), Function.Injective z ∧
      (∀ u, system p q j t u = 0 ↔ u ∈ range z) ∧
      (∀ i, Function.Bijective (fderiv ℝ (system p q j t) (z i))) ∧
      (Fintype.card J : ℝ) ≤ ∑ i, if ∀ l, 0 < v j (z i) l then (1 : ℝ) else 0 := by
  classical
  let S := {z | system p q j t z = 0}
  letI := (finite reg).fintype
  let z := (Subtype.val : S → Point j)
  have all (u) : system p q j t u = 0 ↔ u ∈ range z :=
    ⟨fun h => ⟨⟨u,h⟩,rfl⟩,by rintro ⟨i,rfl⟩; exact i.property⟩
  let pos (i : S) := ∀ l, 0 < v j (z i) l
  let s := fun _ : Fin n => true
  have eq : charges q s = q := by ext; simp [charges,polarity,s]
  have lifts (a) : system p q j t (lift p j t s (x a)) = 0 :=
    system_zero ht rfl (by rw [eq]; exact root a)
  let f : J → {i : S // pos i} := fun a => ⟨⟨_,lifts a⟩,fun l => by
    change 0 < v j (lift p j t s (x a)) l
    rw [v_lift ht (by rfl)]
    simpa [polarity,s] using div_pos (radial_pos ht p (x a) j) (radial_pos ht p (x a) l)⟩
  have uniq : Function.Injective f := by
    intro a b h
    have same : lift p j t s (x a) = lift p j t s (x b) :=
      congrArg (fun k => z k.val) h
    exact inj (Relative.recover ht rfl rfl same).2
  refine ⟨S,inferInstance,z,Subtype.val_injective,all,fun i => reg _ i.property,?_⟩
  have small := Fintype.card_le_of_injective f uniq
  rw [Fintype.card_subtype] at small
  rw [← Finset.sum_filter]
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using
    (Nat.cast_le (α := ℝ)).mpr small

/-- A finite list of positive roots costs at most three halves times
the discrepancy. Every real root of the lift must be simple. -/
theorem count {J : Type*} [Fintype J] {x : J → Space} (ht : 0 < t)
    (reg : ∀ z, system p q j t z = 0 → Function.Bijective (fderiv ℝ (system p q j t) z))
    (inj : Function.Injective x) (root : ∀ a, Soft.soft p q j t (x a) = 0) :
    2 * Fintype.card J + 3 * Bidegree.budget (degrees j) 4 ≤
      6 * window (n-1) (order n) := by
  obtain ⟨I,_,z,distinct,all,simple,le⟩ := positive_sample ht reg inj root
  have hz (i) := (all _).mpr (mem_range_self i)
  have graph (i : I) : ∃ s y, z i = lift p j t s y := by
    obtain ⟨s,y,_,eq⟩ := Proper.graph p q j ht (z i) (hz i)
    exact ⟨s,y,eq⟩
  have test := discrepancy ht distinct all simple (order n)
  have total := Orthant.count_sharp ht graph _ (fun i => positive ht (hz i) (simple i)) test
  have bound := le.trans total
  have result : 2*(Fintype.card J:ℝ) + 3*Bidegree.budget (degrees j) 4 ≤
      6*(window (n-1) (order n):ℝ) := by linarith only [bound]
  exact_mod_cast result

end
end Max.Hypotheses.PolyMax.Sheet.Imbalance
