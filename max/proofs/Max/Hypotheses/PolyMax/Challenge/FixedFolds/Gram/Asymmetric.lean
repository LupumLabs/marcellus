import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Gram.Capacity

/-! # Excluding two sites on the same bisector

A bisector determines one coordinate of each incident site. Two such
sites leave at most ten independent coordinates.
-/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Gram

open Set

set_option autoImplicit false
noncomputable section

private theorem bisector (K : IntermediateField ℚ ℝ) (x y z : Space)
    (u : Fin 3) (hne : x u ≠ y u) (hd : dist x z = dist y z)
    (hx : ∀ a, x a ∈ K) (hy : ∀ a, y a ∈ K) (hz : ∀ a, a ≠ u → z a ∈ K) :
    z u ∈ K := by
  let c (a : Fin 3) := (x a - z a)^2 - (y a - z a)^2
  have sum : ∑ a, c a = 0 := by
    rw [dist_eq_norm,dist_eq_norm] at hd
    have eq : ‖x-z‖ ^ 2 = ‖y-z‖ ^ 2 := by rw [hd]
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq] at eq
    simpa [c,Finset.sum_sub_distrib,sub_eq_zero] using eq
  have mem : c u ∈ K := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at sum
    rw [eq_neg_of_add_eq_zero_left sum]
    exact K.neg_mem (K.sum_mem fun a ha =>
      K.sub_mem (K.pow_mem (K.sub_mem (hx a) (hz a (Finset.mem_erase.mp ha).1)) 2)
        (K.pow_mem (K.sub_mem (hy a) (hz a (Finset.mem_erase.mp ha).1)) 2))
  have eq : z u = (x u ^ 2 - y u ^ 2 - c u) / (2 * (x u - y u)) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne))).mpr
    dsimp [c]
    ring
  rw [eq]
  exact K.div_mem (K.sub_mem (K.sub_mem (K.pow_mem (hx u) 2) (K.pow_mem (hy u) 2)) mem)
    (K.mul_mem (by simp) (K.sub_mem (hx u) (hy u)))

/-- The other two labels cannot both lie on the same bisector. -/
theorem asymmetric {p : Fin 4 → Space} {s : Set (Fin 4 × Fin 3)} (hs : 11 ≤ s.ncard)
    (ind : AlgebraicIndependent ℚ (fun i : s => p i.val.1 i.val.2))
    (inj : Function.Injective p) {i j k l : Fin 4} (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (dk : dist (p i) (p k) = dist (p j) (p k)) (dl : dist (p i) (p l) = dist (p j) (p l)) :
    False := by
  obtain ⟨u,hu⟩ : ∃ u, p i u ≠ p j u := by
    by_contra! h
    exact ij (inj (by ext a; exact h a))
  let T : Set (Fin 4 × Fin 3) := {(k,u),(l,u)}
  have sz : Nat.card (↥Tᶜ) ≤ 10 := by
    have eq := ncard_add_ncard_compl T
    have card : T.ncard = 2 := ncard_pair (by simp [kl])
    rw [card,Nat.card_prod,Nat.card_fin,Nat.card_fin] at eq
    rw [Nat.card_coe_set_eq]
    omega
  apply dependent hs ind (fun z : ↥Tᶜ => p z.val.1 z.val.2) sz
  intro K h a b
  have rest (m v) (hm : (m,v) ∉ T) : p m v ∈ K := h ⟨(m,v),hm⟩
  have side (m : Fin 4) (hm : dist (p i) (p m) = dist (p j) (p m)) : p m u ∈ K :=
    bisector K _ _ _ u hu hm (fun v => rest i v (by simp [T,ik,il]))
      (fun v => rest j v (by simp [T,jk,jl])) (fun v hv => rest m v (by simp [T,hv]))
  have all : p a b ∈ K := by
    by_cases ht : (a,b) ∈ T
    · simp [T] at ht
      rcases ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact side _ dk
      · exact side _ dl
    exact rest a b ht
  exact isAlgebraic_algebraMap (⟨_,all⟩ : K)

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Gram
