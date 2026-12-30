import Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcColumn
import Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcPacking

/-! # A bounded number of rows can match any projective direction

Observe both starts and all reached positions from every source. Two rows
conflict if any of these observations are parallel, including antiparallel.
The observer and the column need not agree across the two rows. The cost
uses four free labels. It applies unchanged on every companion subset.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcConflict

open Finset DeleteWitness ArcCount ArcColumn

set_option autoImplicit false
noncomputable section


open scoped Classical

variable {n : ℕ}

abbrev View (n : ℕ) := Option (Fin n) × Fin n

def views (A : Table n) := cols A ×ˢ (univ : Finset (Fin n))

def sight (A : Table n) (j : View n) (x : Space) := ArcColumn.read A j.1 x - A.p j.2

def same (A : Table n) (x y : Space) :=
  ∃ j ∈ views A, ∃ k ∈ views A, ∃ t : ℝ, t ≠ 0 ∧ sight A k y = t • sight A j x

def loss (n : ℕ) := ((n+1)*n)^2 * price n 1

theorem sym {A : Table n} {x y : Space} (a : same A x y) : same A y x := by
  obtain ⟨j,hj,k,hk,t,ne,e⟩ := a
  exact ⟨k,hk,j,hj,t⁻¹,inv_ne_zero ne,by rw [e,inv_smul_smul₀ ne]⟩

variable [NeZero n] {A : Table n} {d : ℕ} {T : Finset Space}

theorem self (A : Table n) (x : Space) : same A x x := by
  have h : (none,0) ∈ views A := by simp [views,cols]
  exact ⟨_,h,_,h,1,one_ne_zero,(one_smul _ _).symm⟩

theorem cost (h : Hard A d) (sub : T ⊆ A.T) (x : Space) :
    (T.filter (same A x)).card ≤ loss n := by
  let B (r : View n × View n) := T.filter fun y =>
    ∃ t : ℝ, t ≠ 0 ∧ sight A r.2 y = t • sight A r.1 x
  let V := views A
  have inc : T.filter (same A x) ⊆ (V ×ˢ V).biUnion B := by
    intro y hy
    obtain ⟨hy,j,hj,k,hk,a⟩ := mem_filter.mp hy
    exact mem_biUnion.mpr ⟨(j,k),mem_product.mpr ⟨hj,hk⟩,mem_filter.mpr ⟨hy,a⟩⟩
  have one (r) (hr : r ∈ V ×ˢ V) : (B r).card ≤ price n 1 := by
    have win := (mem_product.mp (mem_product.mp hr).2).1
    apply line_count h win ((filter_subset _ T).trans sub) (A.p r.2.2) (sight A r.1 x)
    intro y hy
    obtain ⟨t,_,e⟩ := (mem_filter.mp hy).2
    exact ⟨t,by rw [← e,sight,add_sub_cancel]⟩
  have card : V.card ≤ (n+1)*n := by
    unfold V views
    rw [card_product,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (ArcColumn.size A)
  calc
    _ ≤ _ := card_le_card inc
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _r ∈ V ×ˢ V, price n 1 := sum_le_sum one
    _ = V.card^2 * price n 1 := by simp [sq]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left card _)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcConflict
