import Max.Hypotheses.PolyMax.Parabola.Hessian
import Max.Hypotheses.PolyMax.Parabola.Level
import Max.Hypotheses.PolyMax.Projective.Level.Transport

/-! # The spatial Hessian as the drift of the three rows -/

namespace Max.Hypotheses.PolyMax.Parabola

open Electrostatics Polynomial Set
open scoped Classical

set_option autoImplicit false
noncomputable section

open Challenge Projective.Moments Finset

variable {n : ℕ} {t c : Fin n → ℝ} {x v w : Space}

/-- Half the directional variation of squared distance, as a polynomial in the site. -/
def variation (x v : Space) : ℝ[X] :=
  C (-(v 1)) * X^2 + C (-(v 0)) * X + C (inner ℝ x v)

theorem eval_variation (x v : Space) (a : ℝ) :
    (variation x v).eval a = inner ℝ (x - site a) v := by
  simp [variation,site,PiLp.inner_apply,Fin.sum_univ_three,Matrix.cons_val_two]
  ring

theorem variation_degree (x v : Space) : (variation x v).natDegree < 3 := by
  unfold variation
  compute_degree!

/-- Off the plane every polynomial of degree at most two is such a variation. -/
theorem variation_onto (off : x 2 ≠ 0) {P : ℝ[X]} (deg : P.natDegree ≤ 2) :
    ∃ v : Space, ∀ a, P.eval a = inner ℝ (x - site a) v := by
  refine ⟨!₂[-P.coeff 1,-P.coeff 2,(P.coeff 0 + x 0 * P.coeff 1 + x 1 * P.coeff 2)/x 2],
    fun a => ?_⟩
  rw [eval_eq_sum_range' (show P.natDegree < 3 by omega)]
  simp [site,PiLp.inner_apply,Fin.sum_univ_three,Matrix.cons_val_two,sum_range_succ]
  field_simp
  ring

theorem variation_faithful (off : x 2 ≠ 0) (zero : ∀ a, inner ℝ (x - site a) v = 0) :
    v = 0 := by
  have z := zero 0
  have p := zero 1
  have m := zero (-1)
  simp [site,PiLp.inner_apply,Fin.sum_univ_three,Matrix.cons_val_two] at z p m
  have v₀ : v 0 = 0 := by linarith
  have v₁ : v 1 = 0 := by linarith
  have v₂ : v 2 = 0 := by
    rw [v₀,v₁] at z
    simpa [off] using z
  ext i
  fin_cases i <;> assumption

private theorem quint (off : x 2 ≠ 0) (a : ℝ) :
    (quartic x).eval a ^ (3/2+1 : ℝ) = dist x (site a)^5 := by
  rw [Real.rpow_add (positive off a),cube,Real.rpow_one,eval_quartic]
  ring

/-- At an equilibrium off the plane the field Jacobian pairs two variations
through the drifts of the three rows. -/
theorem inner_jacobian (h : x ∈ outside t c) {P R : ℝ[X]}
    (hP : ∀ a, P.eval a = inner ℝ (x - site a) v)
    (hR : ∀ a, R.eval a = inner ℝ (x - site a) w) (small : R.natDegree < 3) :
    inner ℝ (jacobian (site ∘ t) c x v) w =
      2 * ∑ m ∈ range 3, R.coeff m * Level.drift t c (3/2) (quartic x) P m := by
  have mass := mass_zero h.2 (mem_iff.mp h.1)
  have term (j) : inner ℝ ((c j / dist x ((site ∘ t) j)^3) • v -
      (3 * c j / dist x ((site ∘ t) j)^5 * inner ℝ (x - (site ∘ t) j) v) •
        (x - (site ∘ t) j)) w =
      weight (site ∘ t) c x j * inner ℝ v w -
        3 * c j / dist x (site (t j))^5 * P.eval (t j) * R.eval (t j) := by
    rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,hP,hR]
    rfl
  rw [← Level.drift_eval t c (3/2) (quartic x) P small,jacobian_apply,sum_inner]
  simp_rw [term]
  rw [sum_sub_distrib,← sum_mul,mass,zero_mul,zero_sub,mul_sum,mul_sum,← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [quint h.2]
  ring

/-- The Hessian is nondegenerate exactly when no nonzero polynomial of degree
at most two fixes the three rows to first order. -/
theorem hessian_iff_drift (h : x ∈ outside t c) :
    HasNondegenerateHessianAt (potential c (site ∘ t)) x ↔
      ∀ P : ℝ[X], P.natDegree ≤ 2 →
        (∀ m < 3, Level.drift t c (3/2) (quartic x) P m = 0) → P = 0 := by
  have away := (mem_iff.mp h.1).1
  rw [hessian_iff away,fderiv_field away]
  let J := jacobian (site ∘ t) c x
  have kernel : Function.Bijective J ↔ ∀ v, J v = 0 → v = 0 := by
    constructor
    · exact fun bij v hv => bij.1 (hv.trans (map_zero J).symm)
    · intro triv
      have inj : Function.Injective J.toLinearMap :=
        LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr triv)
      exact ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  rw [kernel]
  constructor
  · intro triv P deg flat
    obtain ⟨v,hP⟩ := variation_onto h.2 deg
    have zero : J v = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [inner_jacobian h hP (eval_variation x (J v)) (variation_degree x (J v))]
      exact mul_eq_zero_of_right _ (sum_eq_zero fun m hm => by
        rw [flat m (mem_range.mp hm),mul_zero])
    apply Polynomial.funext
    intro a
    rw [hP,triv v zero,inner_zero_right,eval_zero]
  · intro reg v zero
    have flat (m) (hm : m < 3) :
        Level.drift t c (3/2) (quartic x) (variation x v) m = 0 := by
      obtain ⟨w,hw⟩ := variation_onto (x := x) h.2 (P := X^m)
        ((natDegree_X_pow_le m).trans (by omega))
      have eq := inner_jacobian h (eval_variation x v) hw
        ((natDegree_X_pow_le m).trans_lt hm)
      rw [show jacobian (site ∘ t) c x v = 0 from zero,inner_zero_left (𝕜 := ℝ)] at eq
      simp only [coeff_X_pow] at eq
      simpa [sum_ite_eq',mem_range.mpr hm] using eq.symm
    have none := reg _ (by have := variation_degree x v; omega) flat
    apply variation_faithful h.2
    intro a
    rw [← eval_variation,none,eval_zero]

/-- The Hankel matrix of charge over the fifth power of distance. -/
def hankel (t c : Fin n → ℝ) (x : Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun m k => ∑ j, c j * t j ^ ((m : ℕ) + k) / dist x (site (t j)) ^ 5

private theorem drift_hankel (off : x 2 ≠ 0) {P : ℝ[X]} (deg : P.natDegree < 3) (m : Fin 3) :
    Level.drift t c (3/2) (quartic x) P m =
      -(3/2) * (hankel t c x).mulVec (fun k : Fin 3 => P.coeff k) m := by
  simp only [Level.drift,Matrix.mulVec,dotProduct,hankel,Matrix.of_apply,quint off,
    Fin.sum_univ_three,sum_mul]
  rw [← sum_add_distrib,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [eval_eq_sum_range' deg]
  simp only [sum_range_succ,sum_range_zero,Fin.val_zero,Fin.val_one,Fin.val_two]
  ring

/-- An equilibrium off the plane is nondegenerate exactly when the Hankel
determinant of charge over the fifth power of distance does not vanish. -/
theorem hessian_iff_hankel (h : x ∈ outside t c) :
    HasNondegenerateHessianAt (potential c (site ∘ t)) x ↔ (hankel t c x).det ≠ 0 := by
  rw [hessian_iff_drift h,Ne,← Matrix.exists_mulVec_eq_zero_iff,not_exists]
  constructor
  · rintro reg p ⟨ne,zero⟩
    let P : ℝ[X] := ∑ k : Fin 3, C (p k) * X ^ (k : ℕ)
    have deg : P.natDegree < 3 :=
      (natDegree_sum_le_of_forall_le (n := 2) _ _ fun i _ =>
        (natDegree_C_mul_X_pow_le _ _).trans (by omega)).trans_lt (by omega)
    have coeff : (fun k : Fin 3 => P.coeff k) = p := by
      funext k
      simp [P,coeff_X_pow,Fin.val_inj]
    have flat := reg P (by omega) fun m hm => by
      rw [drift_hankel h.2 deg ⟨m,hm⟩,coeff,zero,Pi.zero_apply,mul_zero]
    exact ne (coeff ▸ funext fun k => by rw [flat,coeff_zero]; rfl)
  · intro inj P deg flat
    have zero : (hankel t c x).mulVec (fun k : Fin 3 => P.coeff k) = 0 := by
      funext m
      have eq := flat m m.isLt
      rw [drift_hankel h.2 (by omega) m] at eq
      simpa using eq
    have none : (fun k : Fin 3 => P.coeff k) = 0 := by
      by_contra ne
      exact inj _ ⟨ne,zero⟩
    ext k
    rcases Nat.lt_or_ge k 3 with lt | ge
    · exact congrFun none ⟨k,lt⟩
    · exact coeff_eq_zero_of_natDegree_lt (by omega)

end
end Max.Hypotheses.PolyMax.Parabola
