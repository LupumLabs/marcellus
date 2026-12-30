import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCost

/-! # Spatial coordinates and unsquared distances each cost one

A second occurrence of the same distance uses its quadratic equation,
freeing one radical slot and paying two spatial degrees. No equation
between different distances is used. The reduction holds even at
coincident sites and zero distances.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRadii

open HeightApolloniusSpace HeightApolloniusCost Finset

set_option autoImplicit false
noncomputable section

variable {I J : Type*} {p : I → Space} {x : J → Space}

theorem coordinate (j : Fin 3) : Cost p x 1 (fun z => x z j) := by
  apply test
  intro e a U h
  let b (k) := a k + if k = j then 1 else 0
  have fit (k) : b k + U.card ≤ 1+e := by
    have := h k
    unfold b
    split <;> omega
  have eq : (fun z => x z j) * word p x a U = word p x b U := by
    funext z
    simp only [Pi.mul_apply,word,b,pow_add,prod_mul_distrib]
    simp [mul_comm,mul_assoc]
  exact eq.symm ▸ basis p x b U fit

theorem translated (j : Fin 3) (u : Space) : Cost p x 1 (fun z => (x z - u) j) :=
  minus (coordinate j) (fixed _)

theorem squared (u : Space) : Cost p x 2 (fun z => dist (x z) u ^ 2) := by
  apply change (total (F := fun j z => (x z-u) j ^ 2) univ
    (fun j _ => power (translated j u) 2))
  intro z
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq]

theorem radius (i : I) : Cost p x 1 (fun z => dist (x z) (p i)) := by
  classical
  apply test
  intro e a U h
  by_cases hi : i ∈ U
  · have fit (j) : a j + (U.erase i).card ≤ e-1 := by
      have := h j
      have := card_erase_add_one hi
      omega
    have eq : (fun z => dist (x z) (p i)) * word p x a U =
        (fun z => dist (x z) (p i)^2) * word p x a (U.erase i) := by
      funext z
      simp only [Pi.mul_apply,word,sq]
      rw [← mul_prod_erase U (fun i => dist (x z) (p i)) hi]
      ring
    have le : 2+(e-1) ≤ 1+e := by
      have := h 0
      have := card_pos.mpr ⟨i,hi⟩
      omega
    rw [eq]
    exact mono p x le (squared _ _ _ (basis p x a _ fit))
  have fit (j) : a j + (insert i U).card ≤ 1+e := by
    rw [card_insert_of_notMem hi]
    have := h j
    omega
  have eq : (fun z => dist (x z) (p i)) * word p x a U = word p x a (insert i U) := by
    funext z
    simp only [Pi.mul_apply,word,prod_insert hi]
    ring
  rw [eq]
  exact basis p x a _ fit

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRadii
