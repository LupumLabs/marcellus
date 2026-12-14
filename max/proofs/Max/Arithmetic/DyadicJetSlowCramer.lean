import Max.Arithmetic.DyadicJetSlow
import Max.Arithmetic.MinorDenominators

/-! §4. Coordinate minors are ratios of full determinants.
Replacing any number of half columns by ordinary columns is allowed. -/

namespace Max.Arithmetic.DyadicJetSlow

open Matrix PowerSeries DyadicJetIntegral MinorDenominators

set_option autoImplicit false

noncomputable section

/-- The argument is y or y+1/2. The scale includes the extracted column
constant, with any initial charge. -/
structure Node where
  y : R
  moving : Bool
  scale : ℚ

variable {n k : ℕ} {ι : Type*}

/-- Coefficient degrees now index rows. The row scale d is common to
the reference and incoming families. -/
def columns (d : Fin n → ℚ) (b : ι → Node) (s : PowerSeries ℚ) : Matrix (Fin n) ι ℚ :=
  Matrix.of fun i j => d i * coeff i.val (if (b j).moving then s * half (b j).y
    else binomialSeries ℚ ((b j).y : ℚ)) * (b j).scale

def Node.arg (b : Node) : ℚ := if b.moving then (b.y : ℚ) + 1/2 else (b.y : ℚ)

theorem columns_one (d : Fin n → ℚ) (b : ι → Node) (i : Fin n) (j : ι) :
    columns d b 1 i j = d i * Ring.choose (b j).arg i.val * (b j).scale := by
  cases h : (b j).moving <;>
    simp [columns, Node.arg, h, half, -binomialSeries_add]

theorem columns_ne_zero (d : Fin n → ℚ) (b : Fin n → Node)
    (hd : ∀ i, d i ≠ 0) (hb : ∀ i, (b i).scale ≠ 0)
    (hinj : Function.Injective fun i => (b i).arg) : (columns d b 1).det ≠ 0 := by
  have e : columns d b 1 =
      diagonal d * (Matrix.of fun i j : Fin n => Ring.choose (b i).arg j.val)ᵀ *
        diagonal (fun i => (b i).scale) := by
    ext i j
    rw [columns_one, mul_diagonal, diagonal_mul, transpose_apply, of_apply]
  rw [e, det_mul, det_mul, det_diagonal, det_diagonal, det_transpose, choose_det]
  exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)
    (div_ne_zero (det_vandermonde_ne_zero_iff.mpr hinj)
      (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))))
    (Finset.prod_ne_zero_iff.mpr fun i _ => hb i)

private lemma order (b : Fin n → Node) :
    ∃ (m r : ℕ) (σ : Fin (m+r) ≃ Fin n),
      (∀ i : Fin m, (b (σ (i.castAdd r))).moving = false) ∧
      ∀ j : Fin r, (b (σ (j.natAdd m))).moving = true := by
  let p := fun i => (b i).moving = false
  let l := (Fintype.equivFin {i // p i}).symm
  let h := (Fintype.equivFin {i // ¬ p i}).symm
  refine ⟨_, _, finSumFinEquiv.symm.trans ((Equiv.sumCongr l h).trans (Equiv.sumCompl p)), ?_, ?_⟩
  · intro i
    simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact (l i).property
  · intro j
    simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.sumCompl_apply_inr]
    exact Bool.eq_true_of_not_eq_false (h j).property

/-- Regroup each selection independently, so exchanges need not preserve rank. -/
theorem columns_transfer (d : Fin n → ℚ) (b : Fin n → Node) {e : ℚ}
    (he : e = 1/2 ∨ e = -(1/2)) :
    ∃ u : R, IsUnit u ∧ (columns d b (slow e)).det = (u : ℚ) * (columns d b 1).det := by
  obtain ⟨m, r, σ, hl, hr⟩ := order b
  have size : m+r = n := by simpa using Fintype.card_congr σ
  subst n
  let x := fun i : Fin m => (b (σ (i.castAdd r))).y
  let y := fun i : Fin r => (b (σ (i.natAdd m))).y
  let c := fun i => (b (σ i)).scale
  have eq (s : PowerSeries ℚ) : columns d b s =
      (diagonal d * (matrix x y s)ᵀ * diagonal c).submatrix id σ.symm := by
    ext i j
    obtain ⟨j, rfl⟩ := σ.surjective j
    cases j using Fin.addCases <;>
      simp [columns, matrix, grid, jet, x, y, c, hl, hr]
  obtain ⟨u, hu, h⟩ := full_transfer x y he
  refine ⟨u, hu, ?_⟩
  simp only [eq, det_permute', det_mul, det_transpose, h]
  ring

def replace (b : Fin n → Node) (a : ι → Node) (r : Fin k ↪ Fin n)
    (c : Fin k → ι) (i : Fin n) : Node := by
  classical
  exact if h : i ∈ Set.range r then a (c h.choose) else b i

private lemma replace_eq (d : Fin n → ℚ) (b : Fin n → Node) (a : ι → Node)
    (r : Fin k ↪ Fin n) (c : Fin k → ι) (s : PowerSeries ℚ) :
    exchange (columns d b s) (columns d a s) r c = columns d (replace b a r c) s := by
  classical
  ext i j
  by_cases hj : j ∈ Set.range r
  · simp only [exchange, replace, dif_pos hj, columns, of_apply]
  · simp only [exchange, replace, dif_neg hj, columns, of_apply]

def coordinates (d : Fin n → ℚ) (b : Fin n → Node) (a : ι → Node) (s : PowerSeries ℚ) :=
  (columns d b s)⁻¹ * columns d a s

theorem ratio (d : Fin n → ℚ) (b : Fin n → Node) (a : ι → Node)
    (r : Fin k ↪ Fin n) (c : Fin k → ι) (s : PowerSeries ℚ) (hb : (columns d b s).det ≠ 0) :
    (columns d (replace b a r c) s).det / (columns d b s).det =
      ((coordinates d b a s).submatrix r c).det := by
  have h := exchange_ratio (columns d b s) hb (coordinates d b a s) r c
  rwa [coordinates, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hb), replace_eq] at h

private lemma compare_div {x y u v : ℚ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hu' : padicValRat 2 u = 0) (hv' : padicValRat 2 v = 0) :
    (u*x / (v*y) = 0 ↔ x/y = 0) ∧ padicValRat 2 (u*x / (v*y)) = padicValRat 2 (x/y) := by
  rw [mul_div_mul_comm]
  have nz := div_ne_zero hu hv
  refine ⟨by simp [nz], ?_⟩
  by_cases z : x/y = 0
  · simp [z]
  rw [padicValRat.mul nz z, padicValRat.div hu hv, hu', hv', sub_zero, zero_add]

/-- Transfer every signed Cramer ratio up to valuation, including singular
replacements. Only the simplified reference must be nonsingular. -/
theorem coordinate_minor (d : Fin n → ℚ) (b : Fin n → Node) (a : ι → Node)
    (r : Fin k ↪ Fin n) (c : Fin k → ι) {e : ℚ} (he : e = 1/2 ∨ e = -(1/2))
    (hb : (columns d b 1).det ≠ 0) :
    (((coordinates d b a (slow e)).submatrix r c).det = 0 ↔
      ((coordinates d b a 1).submatrix r c).det = 0) ∧
    padicValRat 2 ((coordinates d b a (slow e)).submatrix r c).det =
      padicValRat 2 ((coordinates d b a 1).submatrix r c).det := by
  obtain ⟨u, hu, h⟩ := columns_transfer d (replace b a r c) he
  obtain ⟨v, hv, g⟩ := columns_transfer d b he
  obtain ⟨un, ud⟩ := (unit_iff u).mp hu
  obtain ⟨vn, vd⟩ := (unit_iff v).mp hv
  have hn : (columns d b (slow e)).det ≠ 0 := g.symm ▸ mul_ne_zero vn hb
  rw [← ratio d b a r c _ hn, ← ratio d b a r c _ hb, h, g]
  exact compare_div un vn ud vd

theorem coordinate (d : Fin n → ℚ) (b : Fin n → Node) (a : ι → Node)
    (i : Fin n) (j : ι) {e : ℚ} (he : e = 1/2 ∨ e = -(1/2))
    (hb : (columns d b 1).det ≠ 0) :
    (coordinates d b a (slow e) i j = 0 ↔ coordinates d b a 1 i j = 0) ∧
    padicValRat 2 (coordinates d b a (slow e) i j) =
      padicValRat 2 (coordinates d b a 1 i j) := by
  let r : Fin 1 ↪ Fin n := ⟨fun _ => i, Function.injective_of_subsingleton _⟩
  simpa only [det_fin_one, submatrix_apply, show r 0 = i from rfl] using
    coordinate_minor d b a r (fun _ => j) he hb

/-- All denominator budgets therefore transfer, including the one-bit
allowance for a losing assignment. -/
theorem bounded_iff (d : Fin n → ℚ) (b : Fin n → Node) (a : ι → Node)
    (budget : ℕ) {e : ℚ} (he : e = 1/2 ∨ e = -(1/2)) (hb : (columns d b 1).det ≠ 0) :
    Bounded 2 budget (coordinates d b a (slow e)) ↔ Bounded 2 budget (coordinates d b a 1) := by
  refine forall_congr' fun k => forall_congr' fun r => forall_congr' fun c => ?_
  by_cases h : Function.Injective r
  · exact iff_of_eq (congrArg (fun v => -(budget : ℤ) ≤ v)
      (coordinate_minor d b a ⟨r, h⟩ c he hb).2)
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i, j, eq, ne⟩ := h
  have z (s : PowerSeries ℚ) : ((coordinates d b a s).submatrix r c).det = 0 :=
    det_zero_of_row_eq ne (by funext t; simp only [submatrix_apply, eq])
  rw [z, z]

end
end Max.Arithmetic.DyadicJetSlow
