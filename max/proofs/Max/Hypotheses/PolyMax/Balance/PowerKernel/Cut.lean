import Max.Hypotheses.PolyMax.Balance.PowerKernel.Rolle

/-! # A plane of weights cut by one linear condition

Positive node values y give the weights c / y ^ α, for nonzero c and
positive α. Suppose the weights of every sample lie in one space with no
nonzero vector vanishing at two nodes, and no two samples have
proportional node values. Relative to the weights of one sample, those
of every other are ξ(1 + a x) with one parameter x and a slope a at each
node, distinct across the nodes. The node values are then translated
real powers of x, and a nonzero linear condition on them is a
combination of those powers with fewer zeros than nodes.
-/

namespace Max.Hypotheses.PolyMax.PowerKernel

open Finset

set_option autoImplicit false
noncomputable section

variable {α : ℝ}

/-- Proportional weights give proportional values. -/
theorem scale (hα : 0 < α) {c y z ρ : ℝ} (hc : c ≠ 0) (hy : 0 < y) (hz : 0 < z) (hρ : 0 < ρ)
    (h : c / y ^ α = ρ * (c / z ^ α)) : y = ρ ^ (-(1/α)) * z := by
  have a := (Real.rpow_pos_of_pos hy α).ne'
  have b := (Real.rpow_pos_of_pos hz α).ne'
  have root {r : ℝ} (hr : 0 < r) : (r ^ α) ^ (1/α) = r := by
    rw [← Real.rpow_mul hr.le,mul_one_div_cancel hα.ne',Real.rpow_one]
  have cross : c * z ^ α = c * (ρ * y ^ α) := by
    rw [← mul_div_assoc,div_eq_div_iff a b] at h
    linarith
  have power : y ^ α = ρ⁻¹ * z ^ α :=
    (eq_inv_mul_iff_mul_eq₀ hρ.ne').mpr (mul_left_cancel₀ hc cross).symm
  rw [← root hy,power,Real.mul_rpow (inv_pos.mpr hρ).le (Real.rpow_pos_of_pos hz α).le,
    root hz,Real.inv_rpow hρ.le,← Real.rpow_neg hρ.le]

variable {k : ℕ} {c A : Fin (k+2) → ℝ} {E : Type*} {y : E → Fin (k+2) → ℝ}

/-- Take finitely many samples with positive node values y, no two of them
proportional, whose weights c / y ^ α lie in a space with no nonzero vector
vanishing at two nodes, for nonzero c and positive α. If their node values
satisfy one nonzero linear condition, there are fewer samples than nodes. -/
theorem cut {K : Submodule ℝ (Fin (k+2) → ℝ)}
    (thin : ∀ v ∈ K, ∀ j l, j ≠ l → v j = 0 → v l = 0 → v = 0)
    (nz : ∀ j, c j ≠ 0) (hα : 0 < α) (ne : A ≠ 0) (T : Finset E)
    (pos : ∀ P ∈ T, ∀ j, 0 < y P j)
    (mem : ∀ P ∈ T, (fun j => c j / y P j ^ α) ∈ K)
    (zero : ∀ P ∈ T, ∑ j, A j * y P j = 0)
    (sep : ∀ P ∈ T, ∀ P' ∈ T, ∀ κ : ℝ, (∀ j, y P j = κ * y P' j) → P = P') :
    T.card ≤ k+1 := by
  classical
  rcases Nat.lt_or_ge T.card 2 with few | two
  · omega
  obtain ⟨R,hR,P₀,hP₀,RP⟩ := one_lt_card.mp two
  let w : E → Fin (k+2) → ℝ := fun P j => c j / y P j ^ α
  have wne (P) (hP : P ∈ T) (j) : w P j ≠ 0 :=
    div_ne_zero (nz j) (Real.rpow_pos_of_pos (pos P hP j) α).ne'
  have ratio (P) (hP : P ∈ T) (j) : 0 < w P j / w R j := by
    have a := Real.rpow_pos_of_pos (pos P hP j) α
    have b := Real.rpow_pos_of_pos (pos R hR j) α
    have cj := nz j
    have a' := a.ne'
    have b' := b.ne'
    have eq : w P j / w R j = y R j ^ α / y P j ^ α := by
      simp only [w]
      field_simp
    rw [eq]
    exact div_pos b a
  let ξ : E → ℝ := fun P => w P 0 / w R 0
  let u : E → Fin (k+2) → ℝ := fun P j => w P j - ξ P * w R j
  have umem (P) (hP : P ∈ T) : u P ∈ K := K.sub_mem (mem P hP) (K.smul_mem (ξ P) (mem R hR))
  have u0 (P) : u P 0 = 0 := by
    simp only [u,ξ]
    rw [div_mul_cancel₀ _ (wne R hR 0),sub_self]
  have ξpos (P) (hP : P ∈ T) : 0 < ξ P := ratio P hP 0
  have star : u P₀ 1 ≠ 0 := by
    intro z
    have all := thin _ (umem P₀ hP₀) 0 1 Fin.zero_ne_one (u0 P₀) z
    refine RP (sep R hR P₀ hP₀ ((ξ P₀)⁻¹ ^ (-(1/α))) fun j => ?_)
    have eq : w P₀ j = ξ P₀ * w R j := sub_eq_zero.mp (congrFun all j)
    refine scale hα (nz j) (pos R hR j) (pos P₀ hP₀ j) (inv_pos.mpr (ξpos P₀ hP₀)) ?_
    change w R j = (ξ P₀)⁻¹ * w P₀ j
    rw [eq,inv_mul_cancel_left₀ (ξpos P₀ hP₀).ne']
  let a : Fin (k+2) → ℝ := fun j => u P₀ j / w R j
  let x : E → ℝ := fun P => u P 1 / u P₀ 1 / ξ P
  have param (P) (hP : P ∈ T) (j) : w P j = ξ P * (1 + a j * x P) * w R j := by
    have member : (fun i => u P i - u P 1 / u P₀ 1 * u P₀ i) ∈ K :=
      K.sub_mem (umem P hP) (K.smul_mem (u P 1 / u P₀ 1) (umem P₀ hP₀))
    have all := thin _ member 0 1 Fin.zero_ne_one (by rw [u0 P,u0 P₀,mul_zero,sub_zero])
      (by rw [div_mul_cancel₀ _ star,sub_self])
    have eq : u P j = u P 1 / u P₀ 1 * u P₀ j := sub_eq_zero.mp (congrFun all j)
    have ξne : ξ P ≠ 0 := (ξpos P hP).ne'
    have wR := wne R hR j
    have split : w P j = ξ P * w R j + u P j := by
      simp only [u]
      ring
    rw [split,eq]
    simp only [a,x]
    field_simp
  have ppos (P) (hP : P ∈ T) (j) : 0 < 1 + a j * x P := by
    have r := ratio P hP j
    rw [param P hP j,mul_div_assoc,div_self (wne R hR j),mul_one] at r
    exact (pos_iff_pos_of_mul_pos r).mp (ξpos P hP)
  have nodes (P) (hP : P ∈ T) (j) :
      y P j = ξ P ^ (-(1/α)) * value (1/α) (a j) (x P) * y R j := by
    rw [scale hα (nz j) (pos P hP j) (pos R hR j) (mul_pos (ξpos P hP) (ppos P hP j))
      (param P hP j),Real.mul_rpow (ξpos P hP).le (ppos P hP j).le,value]
  have roots (P) (hP : P ∈ T) : ∑ j, A j * y R j * value (1/α) (a j) (x P) = 0 := by
    have z := zero P hP
    have factor : ∑ j, A j * y P j = ξ P ^ (-(1/α)) *
        ∑ j, A j * y R j * value (1/α) (a j) (x P) := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by
        rw [nodes P hP j]
        ring
    rw [factor] at z
    exact (mul_eq_zero.mp z).resolve_left (Real.rpow_pos_of_pos (ξpos P hP) _).ne'
  have slopes : Function.Injective a := by
    intro j l eq
    by_contra jl
    have member : (fun i => u P₀ i - a j * w R i) ∈ K :=
      K.sub_mem (umem P₀ hP₀) (K.smul_mem (a j) (mem R hR))
    have zj : u P₀ j - a j * w R j = 0 := by
      simp only [a]
      rw [div_mul_cancel₀ _ (wne R hR j),sub_self]
    have zl : u P₀ l - a j * w R l = 0 := by
      rw [eq]
      simp only [a]
      rw [div_mul_cancel₀ _ (wne R hR l),sub_self]
    have all := thin _ member j l jl zj zl
    have at0 : u P₀ 0 - a j * w R 0 = 0 := congrFun all 0
    have at1 : u P₀ 1 - a j * w R 1 = 0 := congrFun all 1
    rw [u0 P₀,zero_sub,neg_eq_zero] at at0
    have flat := (mul_eq_zero.mp at0).resolve_right (wne R hR 0)
    rw [flat,zero_mul,sub_zero] at at1
    exact star at1
  have distinct : Set.InjOn x T := by
    intro P hP P' hP' eq
    refine sep P hP P' hP' (ξ P ^ (-(1/α)) / ξ P' ^ (-(1/α))) fun j => ?_
    have scale' := (Real.rpow_pos_of_pos (ξpos P' hP') (-(1/α))).ne'
    rw [nodes P hP j,nodes P' hP' j,eq]
    field_simp
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have lt := count (c := fun j => A j * y R j) slopes (one_div_pos.mpr hα)
    univ (T.image x) ⟨i,mem_univ i,mul_ne_zero hi (pos R hR i).ne'⟩
    (fun z hz j _ => by
      obtain ⟨P,hP,rfl⟩ := mem_image.mp hz
      exact ppos P hP j)
    (fun z hz => by
      obtain ⟨P,hP,rfl⟩ := mem_image.mp hz
      exact roots P hP)
  rw [card_image_of_injOn distinct,card_univ,Fintype.card_fin] at lt
  omega

end
end Max.Hypotheses.PolyMax.PowerKernel
