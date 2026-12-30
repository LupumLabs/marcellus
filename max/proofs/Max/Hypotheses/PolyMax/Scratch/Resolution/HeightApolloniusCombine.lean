import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusPivot
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRatio

/-! # Multiplying actual square laws with polynomial degree cost

Each overlap contributes a product of squared distances to the
denominator. They are nonzero on the whole retained sample. This is
an operation on cleared square identities, so there is no assumption
of a common sign of the rational square roots at different positions.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCombine

open HeightApolloniusBinary HeightApolloniusJet HeightApolloniusSquare
open HeightApolloniusRestriction HeightApolloniusObservation Finset MvPolynomial
open scoped Classical symmDiff

set_option autoImplicit false
noncomputable section

variable {n d e : ℕ} {p : Fin n → Space} {S : Set Space} {x : Space}
  {v w : Bits n}

def poly (p : Fin n → Space) (U : Finset (Fin n)) := ∏ i ∈ U, radial (p i)

def Resolved (p : Fin n → Space) (S : Set Space) (d : ℕ) (w : Bits n) : Prop :=
  ∃ P Q, HeightApolloniusRatio.Law S p (support w) P Q d

theorem degree (p : Fin n → Space) (U : Finset (Fin n)) :
    (poly p U).totalDegree ≤ 2*n := by
  have card : U.card ≤ n := by simpa using card_le_univ U
  have le : (poly p U).totalDegree ≤ 2*U.card := by
    apply (totalDegree_finsetProd ..).trans
    simpa [radii,mul_comm] using sum_le_sum (s := U) fun i _ => radii_degree p i
  exact le.trans (by omega)

theorem actual (p : Fin n → Space) (x : Space) (U : Finset (Fin n)) :
    read x (poly p U) = product p U x := by
  simp only [poly,map_prod,radial_eval,product]

theorem live (off : ∀ i, x ≠ p i) (U : Finset (Fin n)) : read x (poly p U) ≠ 0 := by
  rw [actual,product]
  exact prod_ne_zero_iff.mpr fun i _ => pow_ne_zero 2 (dist_ne_zero.mpr (off i))

theorem shared (p : Fin n → Space) (x : Space) (v w : Bits n) :
    product p (support v) x * product p (support w) x =
      product p (support (v+w)) x * read x (poly p (support v ∩ support w))^2 := by
  have sym (a b : Finset (Fin n)) : a ∆ b = (a ∪ b) \ (a ∩ b) := by
    ext i
    rw [mem_symmDiff,mem_sdiff,mem_union,mem_inter]
    tauto
  have sub : support v ∩ support w ⊆ support v ∪ support w :=
    inter_subset_left.trans subset_union_left
  rw [HeightApolloniusBinary.add,sym,actual]
  simp only [product]
  rw [← prod_union_inter,← prod_sdiff sub]
  ring

theorem raise (h : Resolved p S d w) (le : d ≤ e) : Resolved p S e w := by
  obtain ⟨P,Q,H⟩ := h
  exact ⟨P,Q,H.num.trans le,H.den.trans le,H.live,H.holds⟩

theorem join (off : ∀ x ∈ S, ∀ i, x ≠ p i) (a : Resolved p S d v) (b : Resolved p S e w) :
    Resolved p S (d+e+2*n) (v+w) := by
  obtain ⟨P,Q,h⟩ := a
  obtain ⟨A,B,g⟩ := b
  let R := poly p (support v ∩ support w)
  refine ⟨P*A,Q*B*R,((totalDegree_mul ..).trans (Nat.add_le_add h.num g.num)).trans
    (Nat.le_add_right ..),?_,?_,?_⟩
  · exact (totalDegree_mul ..).trans (Nat.add_le_add
      ((totalDegree_mul ..).trans (Nat.add_le_add h.den g.den)) (degree ..))
  · intro x hx
    rw [map_mul,map_mul]
    exact mul_ne_zero (mul_ne_zero (h.live x hx) (g.live x hx)) (live (off x hx) _)
  intro x hx
  rw [map_mul,map_mul,map_mul,mul_pow,h.holds x hx,g.holds x hx,mul_mul_mul_comm,
    shared]
  unfold R
  ring

theorem combine (off : ∀ x ∈ S, ∀ i, x ≠ p i) (T : Finset (Bits n))
    (good : ∀ w ∈ T, Resolved p S d w) :
    Resolved p S (T.card*(d+2*n)) (∑ w ∈ T, w) := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨1,1,by simp,by simp,by simp,by simp [product,HeightApolloniusBinary.support]⟩
  | @insert w T ne ih =>
    rw [sum_insert ne,card_insert_of_notMem ne]
    have h := join off (good w (mem_insert_self ..)) (ih fun _ h => good _ (mem_insert_of_mem h))
    exact raise h (by exact le_of_eq (by ring))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCombine
