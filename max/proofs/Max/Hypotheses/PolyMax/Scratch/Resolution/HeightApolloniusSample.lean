import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusPhysical

/-! # The finite-sample obstruction to a function-field inference

On N distinct positions one can prescribe arbitrary signs, even a
different sign at every position, for every distance product. A
polynomial of degree at most N−1 realizes each choice. Thus a square
identity checked solely at occupied positions has no exclusion power
without further degree or extension control. The theorem for large
physical samples gives both finite interpolation and independence
on every supporting plane or sphere.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSample

open HeightApolloniusForm HeightApolloniusRestriction HeightApolloniusIndependent
open HeightApolloniusTransfer Challenge MvPolynomial Finset
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n K : ℕ} {T : Finset Space} {p : Fin n → Space}

theorem pair (x y : Space) :
    ∃ P : Pol, P.totalDegree ≤ 1 ∧ (x ≠ y → read x P = 1 ∧ read y P = 0) := by
  by_cases eq : x = y
  · exact ⟨0,by simp,fun h => (h eq).elim⟩
  have ne : ∃ j, x j ≠ y j := by
    by_contra! bad
    exact eq (by ext j; exact bad j)
  obtain ⟨j,h⟩ := ne
  refine ⟨(X j - C (y j))*C ((x j-y j)⁻¹),?_,fun _ => ?_⟩
  · exact (totalDegree_mul ..).trans (by
      rw [totalDegree_C,Nat.add_zero]
      exact (totalDegree_sub_C_le ..).trans_eq (totalDegree_X _))
  simp [HeightApolloniusRestriction.read,sub_ne_zero.mpr h]

theorem interpolate (T : Finset Space) (f : Space → ℝ) :
    ∃ P : Pol, P.totalDegree ≤ T.card - 1 ∧ ∀ x ∈ T, read x P = f x := by
  choose L hL e using pair
  let W (x : Space) := ∏ y ∈ T.erase x, L x y
  have self (x : Space) : read x (W x) = 1 := by
    unfold W
    rw [map_prod]
    exact prod_eq_one fun y h => (e x y (mem_erase.mp h).1.symm).1
  have drop (x : Space) (hx : x ∈ T) (y : Space) (ne : y ≠ x) : read x (W y) = 0 := by
    unfold W
    rw [map_prod]
    exact prod_eq_zero (mem_erase.mpr ⟨ne.symm,hx⟩) (e y x ne).2
  refine ⟨∑ x ∈ T, C (f x)*W x,totalDegree_finsetSum_le fun x hx => ?_,fun x hx => ?_⟩
  · apply (totalDegree_mul ..).trans
    rw [totalDegree_C,zero_add]
    apply (totalDegree_finsetProd _ _).trans
    apply (sum_le_sum (fun i _ => hL x i)).trans
    simp [card_erase_of_mem hx]
  rw [map_sum,sum_eq_single_of_mem x hx]
  · rw [map_mul,self,mul_one,HeightApolloniusRestriction.read,eval_C]
  exact fun y _ ne => by rw [map_mul,drop x hx y ne,mul_zero]

def Signed (T : Finset Space) (p : Fin n → Space) (s : Finset (Fin n)) :=
  ∀ a : Space → ℝ, (∀ y ∈ T, a y ^ 2 = 1) →
    ∃ P : Pol, P.totalDegree ≤ T.card - 1 ∧ ∀ y ∈ T,
      read y P = a y * ∏ i ∈ s, dist y (p i) ∧ (read y P)^2 = product p s y

theorem signed (T : Finset Space) (p : Fin n → Space) (s : Finset (Fin n)) :
    Signed T p s := by
  intro a ha
  obtain ⟨P,d,h⟩ := interpolate T (fun y => a y * ∏ i ∈ s, dist y (p i))
  exact ⟨P,d,fun y hy => ⟨h y hy,by rw [h y hy,mul_pow,ha y hy,one_mul,product,prod_pow]⟩⟩

theorem simultaneous (price : Limited T K) (many : K < T.card)
    (hn : 4 ≤ n) (gp : GeneralPosition p) (inj : Function.Injective p)
    (off : ∀ y ∈ T, ∀ i, y ≠ p i) :
    ∃ t : Finset (Fin n), n ≤ t.card + 1 ∧ ∀ s ⊆ t, s.Nonempty →
      Signed T p s ∧ ∀ A, Holds T A → ¬Square A p s := by
  have large : K < (T : Set Space).encard := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast many
  obtain ⟨t,size,test⟩ := HeightApolloniusIndependent.all price large hn gp inj off
  exact ⟨t,size,fun s sub hs => ⟨signed T p s,fun A h => test A h s sub hs⟩⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSample
