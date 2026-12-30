import Max.Hypotheses.PolyMax.Projective.Level.Transport

/-! # Regularity of the moment rows away from shared roots -/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Level

open Finset Polynomial

set_option autoImplicit false
noncomputable section

variable {n a : ℕ} {t c : Fin n → ℝ} {α : ℝ} {Q P : ℝ[X]}

/-- No complex root of Q is a zero of the Cauchy transform of the weights. -/
def Free (t c : Fin n → ℝ) (α : ℝ) (Q : ℝ[X]) : Prop :=
  ∀ u : ℂ, (Q.map Complex.ofRealHom).eval u = 0 →
    (∑ j, (↑(c j / Q.eval (t j) ^ α) : ℂ) / ((t j : ℂ) - u)) ≠ 0

/-- The vanishing rows of Q kill complex tests of degree below their number. -/
theorem rows_test {k : ℕ} (rows : ∀ m < k, ∑ j, c j * t j ^ m / (Q.eval (t j))^α = 0)
    {R : ℂ[X]} (small : R.natDegree < k) :
    ∑ j, (↑(c j / (Q.eval (t j))^α) : ℂ) * R.eval (t j : ℂ) = 0 := by
  rw [sum_eval (fun j => (t j : ℂ)) _ R small]
  refine sum_eq_zero fun i hi => ?_
  have cast : ∑ j, (↑(c j / (Q.eval (t j))^α) : ℂ) * (t j : ℂ) ^ i =
      (↑(∑ j, c j * t j ^ i / (Q.eval (t j))^α) : ℂ) := by
    push_cast
    exact sum_congr rfl fun j _ => by ring
  rw [cast,rows i (mem_range.mp hi),Complex.ofReal_zero,mul_zero]

/-- A direction with vanishing drifts kills complex tests of degree below their number. -/
theorem drift_test (hα : α ≠ 0) {k : ℕ} (flat : ∀ m < k, drift t c α Q P m = 0)
    {R : ℂ[X]} (small : R.natDegree < k) :
    ∑ j, (↑(c j * P.eval (t j) / (Q.eval (t j))^(α+1)) : ℂ) * R.eval (t j : ℂ) = 0 := by
  rw [sum_eval (fun j => (t j : ℂ)) _ R small]
  refine sum_eq_zero fun i hi => ?_
  have zero := flat i (mem_range.mp hi)
  rw [drift,mul_eq_zero,or_iff_right (neg_ne_zero.mpr hα)] at zero
  have cast : ∑ j, (↑(c j * P.eval (t j) / (Q.eval (t j))^(α+1)) : ℂ) * (t j : ℂ) ^ i =
      (↑(∑ j, c j * P.eval (t j) * t j ^ i / (Q.eval (t j))^(α+1)) : ℂ) := by
    push_cast
    exact sum_congr rfl fun j _ => by ring
  rw [cast,zero,Complex.ofReal_zero,mul_zero]

private theorem cancel {b r q p d x y : ℂ} (hr : r ≠ 0) (hq : q ≠ 0) (hd : d ≠ 0)
    (eq : p * x = q / d + q * y) : b / r / d = b * p / (r * q) * x - b / r * y := by
  rw [show b * p / (r * q) * x = b / (r * q) * (p * x) by ring,eq]
  field_simp
  ring

/-- Without a shared root, a direction that fixes all 2a+2 rows to first order is zero. -/
theorem regular (h : Q ∈ Phase.rows t c α (a+1) (2*a+1))
    (free : Free t c α Q) (hα : α ≠ 0) (deg : P.natDegree < 2*a+2)
    (flat : ∀ m < 2*a+2, drift t c α Q P m = 0) : P = 0 := by
  obtain ⟨monic,size,pos,rows⟩ := h
  by_contra ne
  let S := Q.map Complex.ofRealHom
  let T := P.map Complex.ofRealHom
  have T0 : T ≠ 0 := (Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr ne
  have S0 : S ≠ 0 := (monic.map _).ne_zero
  have dS : S.natDegree = 2*a+2 := (natDegree_map _).trans size
  have dT : T.natDegree < 2*a+2 := (natDegree_map _).trans_lt deg
  obtain ⟨u,hu⟩ : ∃ u, T.rootMultiplicity u < S.rootMultiplicity u := by
    by_contra all
    have le : S.roots ≤ T.roots := Multiset.le_iff_count.mpr fun u => by
      rw [count_roots,count_roots]
      exact not_lt.mp fun lt => all ⟨u,lt⟩
    have card := (Multiset.card_le_card le).trans (card_roots' T)
    rw [IsAlgClosed.card_roots_eq_natDegree,dS] at card
    omega
  obtain ⟨V,hV,nd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd T T0 u
  obtain ⟨B,hB⟩ := (le_rootMultiplicity_iff S0).mp (Nat.succ_le_of_lt hu)
  set p := T.rootMultiplicity u
  let D := V /ₘ (X - C u)
  have κ0 : V.eval u ≠ 0 := fun eq => nd (dvd_iff_isRoot.mpr eq)
  have B0 : B ≠ 0 := fun eq => S0 (by rw [hB,eq,mul_zero])
  have V0 : V ≠ 0 := fun eq => T0 (by rw [hV,eq,mul_zero])
  have dB : (C (V.eval u)⁻¹ * B).natDegree < 2*a+2 := by
    have eq := dS
    rw [hB,((monic_X_sub_C u).pow (p+1)).natDegree_mul' B0,natDegree_pow,natDegree_X_sub_C] at eq
    exact (natDegree_C_mul_le _ _).trans_lt (by omega)
  have dD : (C (V.eval u)⁻¹ * D).natDegree < 2*a+1 := by
    have lt := dT
    rw [hV,((monic_X_sub_C u).pow p).natDegree_mul' V0,natDegree_pow,natDegree_X_sub_C] at lt
    refine (natDegree_C_mul_le _ _).trans_lt ?_
    rw [natDegree_divByMonic _ (monic_X_sub_C u),natDegree_X_sub_C]
    omega
  have split : V = C (V.eval u) + (X - C u) * D := by
    conv_lhs => rw [← modByMonic_add_div V (X - C u),modByMonic_X_sub_C_eq_C_eval]
  have unit : (C (V.eval u) : ℂ[X]) * C (V.eval u)⁻¹ = 1 := by
    rw [← C_mul,mul_inv_cancel₀ κ0,C_1]
  have identity : T * (C (V.eval u)⁻¹ * B) =
      (X - C u) ^ p * B + S * (C (V.eval u)⁻¹ * D) := by
    rw [hV,hB,pow_succ]
    linear_combination ((X - C u) ^ p * B) * unit +
      ((X - C u) ^ p * (C (V.eval u)⁻¹ * B)) * split
  have root : S.eval u = 0 := by
    rw [hB]
    simp
  have key : ∑ j, (↑(c j / Q.eval (t j) ^ α) : ℂ) / ((t j : ℂ)-u) =
      ∑ j, (↑(c j * P.eval (t j) / (Q.eval (t j))^(α+1)) : ℂ) *
        (C (V.eval u)⁻¹ * B).eval (t j : ℂ) -
      ∑ j, (↑(c j / (Q.eval (t j))^α) : ℂ) * (C (V.eval u)⁻¹ * D).eval (t j : ℂ) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have pj := (pos (t j)).ne'
    have qj := Complex.ofReal_ne_zero.mpr pj
    have rj := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (pos (t j)) α).ne'
    have eS : S.eval (t j : ℂ) = (↑(Q.eval (t j)) : ℂ) := eval_map_apply Complex.ofRealHom (t j)
    have eT : T.eval (t j : ℂ) = (↑(P.eval (t j)) : ℂ) := eval_map_apply Complex.ofRealHom (t j)
    have eW : (↑(Q.eval (t j)) : ℂ) =
        ((t j : ℂ)-u) * (((t j : ℂ)-u) ^ p * B.eval (t j : ℂ)) := by
      rw [← eS,hB,pow_succ]
      simp only [eval_mul,eval_pow,eval_sub,eval_X,eval_C]
      ring
    have off : (t j : ℂ)-u ≠ 0 := fun eq => qj (by rw [eW,eq,zero_mul])
    have eI := congrArg (eval (t j : ℂ)) identity
    simp only [eval_mul,eval_add,eval_pow,eval_sub,eval_X,eval_C] at eI
    rw [eT,eS,eq_div_of_mul_eq off ((mul_comm _ _).trans eW.symm)] at eI
    simp only [eval_mul,eval_C]
    rw [Real.rpow_add_one pj]
    push_cast
    exact cancel rj qj off eI
  rw [drift_test hα flat dB,rows_test rows dD,sub_zero] at key
  exact free u root key

end
end Max.Hypotheses.PolyMax.Projective.Moments.Level
