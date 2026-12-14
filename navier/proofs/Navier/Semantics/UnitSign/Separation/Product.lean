import Navier.Semantics.UnitSign.Separation.Hadamard
import Navier.Semantics.UnitSign.Separation.Discriminant
import Mathlib.Analysis.Polynomial.MahlerMeasure

/-! The Davenport-Mahler product bound for disjoint pairs of distinct roots.

`f : ℤ[X]` of degree `t ≥ 1`, `F = f` over `ℂ`, with distinct roots. Select a set `J` of roots
and assign each `k ∈ J` a partner root `π k ∉ J` of no larger modulus. In the Vandermonde
matrix replace the row of each `k ∈ J` by the divided difference
`(row k - row (π k)) / (r k - r (π k))`: the determinant divides by `∏ (r k - r (π k))`
(`det_eq_prod_mul_det_rows`; partners outside `J` keep every source row unchanged). An ordinary
row has norm `≤ √t max(1, |r|)^(t - 1)`, a divided-difference row `≤ √s max(1, |r k|)^(t - 1)`,
`s = ∑_{j < t} j^2`, because entry `j` is a sum of `j` monomials of degree `j - 1` in `r k` and
its partner. Hadamard's inequality and `1 ≤ |a|^(t - 1) |det V|` (the integer discriminant)
give `1 ≤ ∏_{k ∈ J} |r k - r (π k)| √s^#J √t^(t - #J) M(F)^(t - 1)`.

For conjugate pairs the partner is `conj z`, of equal modulus and negative imaginary part, so a
set of roots with positive imaginary part qualifies as it is (`one_le_conj_gaps`). The indexed
form does not need `π` injective. -/

namespace Navier.Semantics.UnitSign.Separation

open Polynomial Matrix Finset ComplexConjugate

set_option autoImplicit false

noncomputable section

/-- Row operations against partners outside `J`: if `V k = V (π k) + c k • D k` for `k ∈ J`,
then `det V = (∏_{k ∈ J} c k) det W`, `W` with row `D k` for `k ∈ J` and `V k` otherwise. -/
theorem det_eq_prod_mul_det_rows {n : Type*} [Fintype n] [DecidableEq n] {R : Type*}
    [CommRing R] (V D : Matrix n n R) (J : Finset n) (π : n → n) (c : n → R)
    (hπ : ∀ k ∈ J, π k ∉ J) (hD : ∀ k ∈ J, V k = V (π k) + c k • D k) :
    V.det = (∏ k ∈ J, c k) * (Matrix.of fun k => if k ∈ J then D k else V k).det := by
  suffices h : ∀ J' ⊆ J, V.det =
      (∏ k ∈ J', c k) * (Matrix.of fun k => if k ∈ J' then D k else V k).det from
    h J subset_rfl
  intro J' hJ'
  induction J' using Finset.induction_on with
  | empty =>
    simp only [prod_empty, notMem_empty, if_false, one_mul]
    rfl
  | insert a J' ha ih =>
    have hJ'J : J' ⊆ J := (subset_insert _ _).trans hJ'
    have haJ : a ∈ J := hJ' (mem_insert_self _ _)
    set W : Matrix n n R := Matrix.of fun k => if k ∈ J' then D k else V k with hW
    have hWa : W a = V a := by
      show (if a ∈ J' then D a else V a) = V a
      rw [if_neg ha]
    have hπJ' : π a ∉ J' := fun h => hπ a haJ (hJ'J h)
    have hWπ : W (π a) = V (π a) := by
      show (if π a ∈ J' then D (π a) else V (π a)) = V (π a)
      rw [if_neg hπJ']
    have hπa : π a ≠ a := fun h => hπ a haJ (by rw [h]; exact haJ)
    have hnew : (Matrix.of fun k => if k ∈ insert a J' then D k else V k) =
        W.updateRow a (D a) := by
      ext k j
      by_cases hk : k = a
      · subst hk
        simp
      · simp [W, hk]
    rw [ih hJ'J, prod_insert ha, hnew]
    suffices h : W.det = c a * (W.updateRow a (D a)).det by rw [h]; ring
    have hself : W = W.updateRow a (W (π a) + c a • D a) := by
      rw [hWπ, ← hD a haJ, ← hWa, updateRow_eq_self]
    have hzero : (W.updateRow a (W (π a))).det = 0 := by
      refine det_zero_of_row_eq hπa.symm ?_
      rw [updateRow_self, updateRow_ne hπa]
    conv_lhs => rw [hself]
    rw [det_updateRow_add, det_updateRow_smul, hzero, zero_add]

/-- Ordinary Vandermonde row: `‖(r^j)_{j < t}‖ ≤ √t max(1, |r|)^(t - 1)`. -/
theorem row_norm_le {t : ℕ} (z : ℂ) :
    √(∑ j : Fin t, ‖z ^ (j : ℕ)‖ ^ 2) ≤ √t * max 1 ‖z‖ ^ (t - 1) := by
  have hM : 1 ≤ max 1 ‖z‖ := le_max_left _ _
  have hterm (j : Fin t) : ‖z ^ (j : ℕ)‖ ^ 2 ≤ (max 1 ‖z‖ ^ (t - 1)) ^ 2 := by
    rw [norm_pow]
    gcongr
    calc ‖z‖ ^ (j : ℕ) ≤ max 1 ‖z‖ ^ (j : ℕ) := by gcongr; exact le_max_right _ _
      _ ≤ max 1 ‖z‖ ^ (t - 1) := pow_le_pow_right₀ hM (by omega)
  calc √(∑ j : Fin t, ‖z ^ (j : ℕ)‖ ^ 2) ≤ √(∑ _j : Fin t, (max 1 ‖z‖ ^ (t - 1)) ^ 2) :=
        Real.sqrt_le_sqrt (sum_le_sum fun j _ => hterm j)
    _ = √t * max 1 ‖z‖ ^ (t - 1) := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]

/-- Divided-difference entry `∑_{i < j} z^i w^(j - 1 - i)`, `|w| ≤ |z|`, is at most
`j max(1, |z|)^(t - 1)` for `j < t`. -/
theorem diff_entry_le {t j : ℕ} (hj : j < t) {z w : ℂ} (hw : ‖w‖ ≤ ‖z‖) :
    ‖∑ i ∈ range j, z ^ i * w ^ (j - 1 - i)‖ ≤ j * max 1 ‖z‖ ^ (t - 1) := by
  have hM : 1 ≤ max 1 ‖z‖ := le_max_left _ _
  have hz : ‖z‖ ≤ max 1 ‖z‖ := le_max_right _ _
  calc ‖∑ i ∈ range j, z ^ i * w ^ (j - 1 - i)‖
      ≤ ∑ i ∈ range j, ‖z ^ i * w ^ (j - 1 - i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range j, max 1 ‖z‖ ^ (t - 1) := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [norm_mul, norm_pow, norm_pow]
      calc ‖z‖ ^ i * ‖w‖ ^ (j - 1 - i) ≤ max 1 ‖z‖ ^ i * max 1 ‖z‖ ^ (j - 1 - i) := by
            gcongr
            exact hw.trans hz
        _ = max 1 ‖z‖ ^ (j - 1) := by rw [← pow_add]; congr 1; omega
        _ ≤ max 1 ‖z‖ ^ (t - 1) := pow_le_pow_right₀ hM (by omega)
    _ = j * max 1 ‖z‖ ^ (t - 1) := by rw [sum_const, card_range, nsmul_eq_mul]

/-- Divided-difference row: norm at most `√(∑_{j < t} j^2) max(1, |z|)^(t - 1)`. -/
theorem diff_row_norm_le {t : ℕ} {z w : ℂ} (hw : ‖w‖ ≤ ‖z‖) :
    √(∑ j : Fin t, ‖∑ i ∈ range (j : ℕ), z ^ i * w ^ ((j : ℕ) - 1 - i)‖ ^ 2) ≤
      √(∑ j ∈ range t, (j : ℝ) ^ 2) * max 1 ‖z‖ ^ (t - 1) := by
  have hM : 0 ≤ max 1 ‖z‖ ^ (t - 1) := by positivity
  calc √(∑ j : Fin t, ‖∑ i ∈ range (j : ℕ), z ^ i * w ^ ((j : ℕ) - 1 - i)‖ ^ 2)
      ≤ √(∑ j : Fin t, ((j : ℕ) * max 1 ‖z‖ ^ (t - 1)) ^ 2) := by
        refine Real.sqrt_le_sqrt (sum_le_sum fun j _ => ?_)
        gcongr
        exact diff_entry_le j.isLt hw
    _ = √((∑ j ∈ range t, (j : ℝ) ^ 2) * (max 1 ‖z‖ ^ (t - 1)) ^ 2) := by
        congr 1
        rw [sum_mul, ← Fin.sum_univ_eq_sum_range (fun j => (j : ℝ) ^ 2 * _)]
        exact sum_congr rfl fun j _ => by ring
    _ = √(∑ j ∈ range t, (j : ℝ) ^ 2) * max 1 ‖z‖ ^ (t - 1) := by
        rw [Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq hM]

/-- The product bound for enumerated distinct roots and partners outside `J` of no larger
modulus. -/
theorem one_le_prod_gaps_indexed (f : ℤ[X]) {t : ℕ} (ht : f.natDegree = t) (h1 : 0 < t)
    (r : Fin t → ℂ) (hr : Function.Injective r)
    (hF : f.map (Int.castRingHom ℂ) = C (f.leadingCoeff : ℂ) * ∏ i, (X - C (r i)))
    (J : Finset (Fin t)) (π : Fin t → Fin t) (hπ : ∀ k ∈ J, π k ∉ J)
    (hmod : ∀ k ∈ J, ‖r (π k)‖ ≤ ‖r k‖) :
    1 ≤ (∏ k ∈ J, ‖r k - r (π k)‖) * √(∑ j ∈ range t, (j : ℝ) ^ 2) ^ #J * √t ^ (t - #J) *
      (‖(f.leadingCoeff : ℂ)‖ * ∏ i, max 1 ‖r i‖) ^ (t - 1) := by
  classical
  set a : ℂ := (f.leadingCoeff : ℂ)
  set s : ℝ := ∑ j ∈ range t, (j : ℝ) ^ 2
  let D : Matrix (Fin t) (Fin t) ℂ :=
    Matrix.of fun k j => ∑ i ∈ range (j : ℕ), r k ^ i * r (π k) ^ ((j : ℕ) - 1 - i)
  have hD : ∀ k ∈ J, vandermonde r k = vandermonde r (π k) + (r k - r (π k)) • D k := by
    intro k _
    funext j
    simp only [vandermonde_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, D, of_apply]
    rw [mul_comm, geom_sum₂_mul]
    ring
  have hdet := det_eq_prod_mul_det_rows (vandermonde r) D J π (fun k => r k - r (π k)) hπ hD
  set W : Matrix (Fin t) (Fin t) ℂ :=
    Matrix.of fun k => if k ∈ J then D k else vandermonde r k
  have hrow (k : Fin t) : √(∑ j, ‖W k j‖ ^ 2) ≤
      (if k ∈ J then √s else √t) * max 1 ‖r k‖ ^ (t - 1) := by
    by_cases hk : k ∈ J
    · simp only [W, of_apply, hk, if_true, D]
      exact diff_row_norm_le (hmod k hk)
    · simp only [W, of_apply, hk, if_false, vandermonde_apply]
      exact row_norm_le (r k)
  have hW : ‖W.det‖ ≤ √s ^ #J * √t ^ (t - #J) * (∏ i, max 1 ‖r i‖) ^ (t - 1) := by
    calc ‖W.det‖ ≤ ∏ k, √(∑ j, ‖W k j‖ ^ 2) := norm_det_le_prod_row W
      _ ≤ ∏ k, (if k ∈ J then √s else √t) * max 1 ‖r k‖ ^ (t - 1) :=
          prod_le_prod (fun _ _ => Real.sqrt_nonneg _) fun k _ => hrow k
      _ = √s ^ #J * √t ^ (t - #J) * (∏ i, max 1 ‖r i‖) ^ (t - 1) := by
          rw [prod_mul_distrib, prod_ite, prod_const, prod_const, prod_pow]
          congr 3
          · congr 1
            ext k
            simp
          · rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ,
              Fintype.card_fin]
            congr 2
            ext k
            simp
  have hV := one_le_lead_pow_mul_vandermonde f ht h1 r hr hF
  rw [hdet, norm_mul, norm_prod] at hV
  calc (1 : ℝ) ≤ ‖a‖ ^ (t - 1) * ((∏ k ∈ J, ‖r k - r (π k)‖) * ‖W.det‖) := hV
    _ ≤ ‖a‖ ^ (t - 1) * ((∏ k ∈ J, ‖r k - r (π k)‖) *
        (√s ^ #J * √t ^ (t - #J) * (∏ i, max 1 ‖r i‖) ^ (t - 1))) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- Conjugation fixes the roots of an integer polynomial over `ℂ` as a set. -/
theorem isRoot_conj_int {f : ℤ[X]} {z : ℂ} (hz : (f.map (Int.castRingHom ℂ)).IsRoot z) :
    (f.map (Int.castRingHom ℂ)).IsRoot (conj z) := by
  have h := hz.eq_zero
  rw [eval_map] at h
  rw [IsRoot, eval_map]
  have e := hom_eval₂ f (Int.castRingHom ℂ) (starRingEnd ℂ) z
  rw [h, map_zero, RingHom.ext_int ((starRingEnd ℂ).comp (Int.castRingHom ℂ))
    (Int.castRingHom ℂ)] at e
  exact e.symm

/-- Davenport-Mahler for conjugate pairs: `f : ℤ[X]` of degree `t ≥ 1` with distinct complex
roots, `S` any set of its roots with positive imaginary part:
`1 ≤ (∏_{z ∈ S} |z - conj z|) √(∑_{j < t} j^2)^#S √t^(t - #S) M(f)^(t - 1)`. -/
theorem one_le_conj_gaps (f : ℤ[X]) (hdeg : 0 < f.natDegree)
    (hnd : (f.map (Int.castRingHom ℂ)).roots.Nodup) (S : Finset ℂ)
    (hS : ∀ z ∈ S, (f.map (Int.castRingHom ℂ)).IsRoot z ∧ 0 < z.im) :
    1 ≤ (∏ z ∈ S, ‖z - conj z‖) * √(∑ j ∈ range f.natDegree, (j : ℝ) ^ 2) ^ #S *
      √f.natDegree ^ (f.natDegree - #S) *
        (f.map (Int.castRingHom ℂ)).mahlerMeasure ^ (f.natDegree - 1) := by
  classical
  set F := f.map (Int.castRingHom ℂ) with hFdef
  have hinj : Function.Injective (Int.castRingHom ℂ) := RingHom.injective_int _
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hdeg
  have hF0 : F ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hf0
  have hFdeg : F.natDegree = f.natDegree := natDegree_map_eq_of_injective hinj f
  set l := F.roots.toList with hl
  have hcard : F.roots.card = F.natDegree := (IsAlgClosed.splits F).natDegree_eq_card_roots.symm
  have hlen : l.length = f.natDegree := by rw [hl, Multiset.length_toList, hcard, hFdeg]
  have hlnd : l.Nodup := by rw [hl]; exact Multiset.coe_nodup.mp (by simpa using hnd)
  set r : Fin l.length → ℂ := l.get
  have hr : Function.Injective r := List.nodup_iff_injective_get.mp hlnd
  have hrootsr : F.roots = univ.val.map r := by
    rw [Fin.univ_val_map, List.ofFn_get, hl, Multiset.coe_toList]
  have hmemr (z : ℂ) (hz : F.IsRoot z) : ∃ i, r i = z := by
    have : z ∈ l := by
      rw [hl, Multiset.mem_toList, mem_roots hF0]
      exact hz
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp this
    exact ⟨i, hi⟩
  have hroot_r (i : Fin l.length) : F.IsRoot (r i) := by
    have : r i ∈ F.roots := by rw [hrootsr]; exact Multiset.mem_map_of_mem _ (mem_univ_val i)
    exact (mem_roots hF0).mp this
  have hF : F = C (f.leadingCoeff : ℂ) * ∏ i, (X - C (r i)) := by
    have h := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
    rw [leadingCoeff_map_of_injective hinj, hrootsr, Multiset.map_map] at h
    rw [← h]
    rfl
  have hpartner (k : Fin l.length) : ∃ i, r i = conj (r k) :=
    hmemr _ (isRoot_conj_int (hroot_r k))
  choose π hπr using hpartner
  set J : Finset (Fin l.length) := univ.filter fun k => r k ∈ S
  have hJS : J.image r = S := by
    ext z
    simp only [mem_image, mem_filter, mem_univ, true_and, J]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact hk
    · intro hz
      obtain ⟨i, hi⟩ := hmemr z (hS z hz).1
      exact ⟨i, hi ▸ hz, hi⟩
  have hπJ : ∀ k ∈ J, π k ∉ J := by
    intro k hk hk'
    simp only [mem_filter, mem_univ, true_and, J] at hk hk'
    have h1 := (hS _ hk).2
    have h2 := (hS _ hk').2
    rw [hπr, Complex.conj_im] at h2
    linarith
  have hmod : ∀ k ∈ J, ‖r (π k)‖ ≤ ‖r k‖ := fun k _ => by rw [hπr, Complex.norm_conj]
  have hmain := one_le_prod_gaps_indexed f hlen.symm (hlen ▸ hdeg) r hr (hFdef ▸ hF) J π hπJ hmod
  have hcardJ : #J = #S := by rw [← hJS, card_image_of_injective _ hr]
  have hprodJ : ∏ k ∈ J, ‖r k - r (π k)‖ = ∏ z ∈ S, ‖z - conj z‖ := by
    rw [← hJS, prod_image fun x _ y _ h => hr h]
    exact prod_congr rfl fun k _ => by rw [hπr]
  have hmahler : F.mahlerMeasure = ‖(f.leadingCoeff : ℂ)‖ * ∏ i, max 1 ‖r i‖ := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, leadingCoeff_map_of_injective hinj,
      hrootsr, Multiset.map_map, Finset.prod_map_val]
    rfl
  rw [hprodJ, hcardJ, ← hmahler, hlen] at hmain
  exact hmain

end

end Navier.Semantics.UnitSign.Separation

/-- info: 'Navier.Semantics.UnitSign.Separation.det_eq_prod_mul_det_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Separation.det_eq_prod_mul_det_rows

/-- info: 'Navier.Semantics.UnitSign.Separation.one_le_prod_gaps_indexed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Separation.one_le_prod_gaps_indexed

/-- info: 'Navier.Semantics.UnitSign.Separation.one_le_conj_gaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Separation.one_le_conj_gaps
