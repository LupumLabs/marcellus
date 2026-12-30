import Max.Hypotheses.PolyMax.Height.Dependence.Kernel

/-! # Exponent boxes and integer polynomial relations

A positive stride in each coordinate allows the final polynomial to
use selected powers of the output variables. In the incidence map only
the squares of the charges are rational functions.
-/

namespace Max.Hypotheses.PolyMax.Height.Dependence

open MvPolynomial Finset

set_option autoImplicit false
noncomputable section

abbrev Box (σ : Type) (D : ℕ) := σ → Fin D

variable {σ : Type} [Fintype σ] {D L R B : ℕ}

/-- Exponents of the input monomial box. -/
def index (e : Box σ D) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (e i).val)

@[simp] theorem index_apply (e : Box σ D) (i : σ) : index e i = (e i).val := rfl

/-- Exponents of the output monomials, with a stride `s`. -/
def exponent (s : σ → ℕ) (e : Box σ D) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => s i * (e i).val)

@[simp] theorem exponent_apply (s : σ → ℕ) (e : Box σ D) (i : σ) :
    exponent s e i = s i * (e i).val := rfl

theorem exponent_injective {s : σ → ℕ} (pos : ∀ i, 0 < s i) :
    Function.Injective (exponent (D := D) s) := by
  intro e f h
  exact funext fun i => Fin.ext (Nat.mul_left_cancel (pos i) (DFunLike.congr_fun h i))

theorem index_injective : Function.Injective (index (σ := σ) (D := D)) := by
  intro e f h
  exact funext fun i => Fin.ext (DFunLike.congr_fun h i)

theorem shift_degree (e : Box σ D) (i : σ) :
    (monomial (index e) (1 : ℤ)).degreeOf i < D := by
  refine lt_of_le_of_lt (degreeOf_le_iff.mpr ?_) (e i).isLt
  intro m hm
  have eq : m = index e := mem_singleton.mp (support_monomial_subset hm)
  exact eq ▸ le_refl _

variable [DecidableEq σ]

@[simp] theorem card_box (σ : Type) [Fintype σ] [DecidableEq σ] (D : ℕ) :
    Fintype.card (Box σ D) = D ^ Fintype.card σ := by
  unfold Box
  rw [Fintype.card_fun,Fintype.card_fin]

omit [Fintype σ] in
theorem independent {ι : Type} [Fintype ι] {e : ι → σ →₀ ℕ}
    (inj : Function.Injective e) (c : ι → ℤ) (active : ∃ i, c i ≠ 0) :
    (∑ i, monomial (e i) (c i)) ≠ 0 := by
  classical
  obtain ⟨i,nz⟩ := active
  intro eq
  have h := congrArg (coeff (e i)) eq
  simp [coeff_sum,coeff_monomial,inj.eq_iff,nz] at h

def build (s : σ → ℕ) (c : Box σ D → ℤ) : Poly σ :=
  ∑ e, monomial (exponent s e) (c e)

theorem build_degree {s : σ → ℕ} {a : ℕ} (le : ∀ i, s i ≤ a) (c : Box σ D → ℤ) :
    (build s c).totalDegree ≤ a * (Fintype.card σ * D) := by
  apply totalDegree_finsetSum_le
  intro e _
  refine (totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_fintype _ _ (by simp)]
  calc
    _ ≤ ∑ _ : σ, a*D := sum_le_sum fun i _ => Nat.mul_le_mul (le i) (e i).isLt.le
    _ = _ := by rw [sum_const,card_univ,smul_eq_mul,mul_left_comm]

theorem build_weight {c : Box σ D → ℤ}
    (cols : D ^ Fintype.card σ ≤ R)
    (small : ∀ e, (c e).natAbs ≤ 2^((B+5)*R^2)) (s : σ → ℕ) :
    weight (build s c) ≤ 2^((B+8)*R^2) := by
  refine (weight_sum_le _ _).trans ?_
  simp only [weight_monomial]
  refine (sum_le_card_nsmul _ _ _ (fun e _ => small e)).trans ?_
  rw [card_univ,card_box,smul_eq_mul]
  have lead : D ^ Fintype.card σ ≤ 2^(3*R^2) := by
    have le : R ≤ R^2 := Nat.le_self_pow (by decide) _
    exact cols.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  exact (Nat.mul_le_mul_right _ lead).trans_eq (by rw [← pow_add]; congr 1; ring)

/-- Equality of the coefficient vectors on the box implies polynomial equality. -/
theorem relation {ι : Type} [Fintype ι] (P : ι → Poly σ) (pos : 0 < R)
    (cols : Fintype.card ι ≤ 2*R) (rows : L ^ Fintype.card σ ≤ R)
    (more : L ^ Fintype.card σ < Fintype.card ι)
    (fits : ∀ i j, (P i).degreeOf j < L) (small : ∀ i, weight (P i) ≤ 2^(B*R)) :
    ∃ c : ι → ℤ, (∃ i, c i ≠ 0) ∧ (∀ i, (c i).natAbs ≤ 2^((B+5)*R^2)) ∧
      ∑ i, C (c i) * P i = 0 := by
  obtain ⟨c,active,le,null⟩ := bounded_kernel (B := B)
    (fun i (e : Box σ L) => (P i).coeff (index e)) pos cols
    (by rwa [card_box]) (by rwa [card_box])
    (fun i e => (coeff_le_weight _ _).trans (small i))
  refine ⟨c,active,le,MvPolynomial.ext _ _ fun d => ?_⟩
  simp only [coeff_sum,coeff_C_mul,coeff_zero]
  by_cases h : ∀ j, d j < L
  · let e : Box σ L := fun j => ⟨d j,h j⟩
    have eq : index e = d := by ext; rfl
    rw [← eq]
    exact null e
  refine sum_eq_zero fun i _ => ?_
  have outside : d ∉ (P i).support :=
    fun hd => h fun j => (monomial_le_degreeOf j hd).trans_lt (fits i j)
  rw [notMem_support_iff.mp outside,mul_zero]

end
end Max.Hypotheses.PolyMax.Height.Dependence
