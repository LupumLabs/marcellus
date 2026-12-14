import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.PowerSeries.Exp

/-! Hermite rank for the one-variable blocks of the structured interpolation jets. -/

namespace Max.Arithmetic.InterpolationJetRank

open scoped BigOperators PowerSeries
open Polynomial Finset

set_option autoImplicit false

variable {F : Type*} [Field F] [CharZero F]

/-- The transpose of Hermite evaluation pairs a monomial with the Taylor coefficient
at each of the distinct integer nodes. -/
noncomputable def hermiteColumn {F : Type*} [CommSemiring F]
    (m L : ℕ) (c : ℕ) : Fin m × Fin L → F :=
  fun row => ((X ^ c : F[X]).taylor (row.2.val : F)).coeff row.1

omit [CharZero F] in
private theorem pow_X_sub_C_dvd_of_taylor {q : F[X]} {x : F} {m : ℕ}
    (h : ∀ b < m, (q.taylor x).coeff b = 0) :
    (X - C x) ^ m ∣ q := by
  let e := taylorEquiv x
  apply (map_dvd_iff e).mp
  change (taylor x ((X - C x) ^ m)) ∣ taylor x q
  have hX : taylor x (X - C x) = X := by
    rw [map_sub, taylor_X, taylor_C, add_sub_cancel_right]
  simpa only [taylor_pow, hX] using (Polynomial.X_pow_dvd_iff.mpr h : X ^ m ∣ q.taylor x)

private theorem eq_zero_of_taylor {m L : ℕ} {q : F[X]}
    (hdeg : q.natDegree < m * L)
    (hvanish : ∀ (a : Fin L) (b : Fin m), (q.taylor (a.val : F)).coeff b = 0) :
    q = 0 := by
  classical
  by_contra hq
  let f (a : Fin L) : F[X] := (X - C (a.val : F)) ^ m
  have hprod : (∏ a, f a) ∣ q := by
    apply Fintype.prod_dvd_of_coprime
    · intro a b hab
      have hne : (a.val : F) ≠ (b.val : F) := by
        exact_mod_cast (Fin.val_ne_of_ne hab)
      exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit).pow
    · exact fun a => pow_X_sub_C_dvd_of_taylor fun b hb => hvanish a ⟨b, hb⟩
  have hm : ∀ a, (f a).Monic := fun _ => (monic_X_sub_C _).pow _
  have hdeg_prod : (∏ a, f a).natDegree = m * L := by
    rw [natDegree_prod _ _ (fun a _ => (hm a).ne_zero)]
    simp only [f, natDegree_pow, natDegree_X_sub_C, mul_one, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_comm]
  exact (not_le_of_gt hdeg) (hdeg_prod ▸ natDegree_le_of_dvd hprod hq)

/-- The first `m * L` columns of confluent evaluation are independent. -/
theorem linearIndependent_hermiteColumns (m L : ℕ) :
    LinearIndependent F (fun c : Fin (m * L) => hermiteColumn (F := F) m L c.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg c
  let q : F[X] := ∑ j : Fin (m * L), C (g j) * X ^ j.val
  have hcoeff (b : Fin (m * L)) : q.coeff b = g b := by
    rw [show q = ∑ j : Fin (m * L), monomial j.val (g j) by
      simp [q, C_mul_X_pow_eq_monomial]]
    rw [finsetSum_coeff, Finset.sum_eq_single_of_mem b (mem_univ b)]
    · simp
    · intro j _ hj
      simp [coeff_monomial, show j.val ≠ b.val from Fin.val_ne_of_ne hj]
  have hdeg : q.natDegree < m * L := by
    by_cases hq : q = 0
    · simpa [hq] using Nat.zero_lt_of_lt c.isLt
    rw [natDegree_lt_iff_degree_lt hq, degree_lt_iff_coeff_zero]
    intro n hn
    simp only [q, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    apply sum_eq_zero
    intro i _
    have hi : n ≠ (i : ℕ) := by omega
    simp [hi]
  have hvanish (a : Fin L) (b : Fin m) : (q.taylor (a.val : F)).coeff b = 0 := by
    have h := congrFun hg (b, a)
    simpa [q, hermiteColumn, map_sum, taylor_mul, taylor_C, finsetSum_coeff, coeff_C_mul,
      Pi.smul_apply, smul_eq_mul] using h
  rw [← hcoeff, eq_zero_of_taylor hdeg hvanish, coeff_zero]


/-- A coefficient column of the series `X^b exp(ℓ X)`. -/
noncomputable def expColumn (m L : ℕ) (c : ℕ) : Fin m × Fin L → F :=
  fun row => PowerSeries.coeff c (PowerSeries.X ^ row.1.val *
    PowerSeries.rescale (row.2.val : F) (PowerSeries.exp F))

private theorem expColumn_eq_scaled (m L c : ℕ) (row : Fin m × Fin L) :
    expColumn (F := F) m L c row =
      (c.factorial : F)⁻¹ * (row.1.val.factorial : F) * hermiteColumn m L c row := by
  set b := row.1.val
  set l : F := (row.2.val : F)
  simp only [expColumn, hermiteColumn, Polynomial.taylor_X_pow, Polynomial.coeff_X_add_C_pow,
    PowerSeries.coeff_X_pow_mul']
  split_ifs with hb
  · rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    simp only [one_div, map_inv₀, map_natCast]
    change l ^ (c - b) * ((c - b).factorial : F)⁻¹ =
      (c.factorial : F)⁻¹ * (b.factorial : F) * (l ^ (c - b) * (c.choose b : F))
    have h : (c.choose b : F) * (b.factorial : F) * ((c - b).factorial : F) =
        (c.factorial : F) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hb
    have hc : (c.factorial : F) ≠ 0 := by exact_mod_cast c.factorial_ne_zero
    have hd : ((c - b).factorial : F) ≠ 0 := by exact_mod_cast (c - b).factorial_ne_zero
    field_simp
    linear_combination -l ^ (c - b) * h
  · rw [Nat.choose_eq_zero_of_lt (by omega : c < b), Nat.cast_zero, mul_zero, mul_zero]

private theorem linearIndependent_expColumns (m L : ℕ) :
    LinearIndependent F (fun c : Fin (m * L) => expColumn (F := F) m L c.val) := by
  let e : (Fin m × Fin L → F) ≃ₗ[F] (Fin m × Fin L → F) :=
    LinearEquiv.piCongrRight fun row : Fin m × Fin L =>
      LinearEquiv.smulOfNeZero F F (row.1.val.factorial : F)
        (by exact_mod_cast row.1.val.factorial_ne_zero)
  let u (c : Fin (m * L)) : Fˣ :=
    Units.mk0 (c.val.factorial : F) (by exact_mod_cast c.val.factorial_ne_zero)
  have h := ((linearIndependent_hermiteColumns (F := F) m L).map' e.toLinearMap
    (LinearMap.ker_eq_bot.mpr e.injective)).units_smul (fun c => (u c)⁻¹)
  have heq : (fun c : Fin (m * L) => expColumn (F := F) m L c.val) =
      (fun c => (u c)⁻¹) • (e.toLinearMap ∘ fun c => hermiteColumn m L c.val) := by
    funext c r
    simp [e, u, expColumn_eq_scaled, mul_assoc, Units.smul_def]
  exact heq ▸ h

/-- The rows indexed by transverse degree, longitudinal degree, and exponential node. -/
abbrev Row (K L : ℕ) := Σ a : Fin K, Fin (K - a.val) × Fin L

/-- Number of prescribed jet degrees strictly below `d`, retaining multiplicities. -/
def rankCount (K L d : ℕ) : ℕ :=
  ∑ a : Fin K, min (d - a.val) ((K - a.val) * L)

/-- Indexed degrees can coincide across different transverse blocks. -/
abbrev DegreeIndex (K L : ℕ) := Σ a : Fin K, Fin ((K - a.val) * L)

theorem rankCount_eq_card (K L d : ℕ) :
    rankCount K L d =
      ({i : DegreeIndex K L | i.1.val + i.2.val < d} : Finset (DegreeIndex K L)).card := by
  let e : {i : DegreeIndex K L // i.1.val + i.2.val < d} ≃
      (Σ a : Fin K, Fin (min (d - a.val) ((K - a.val) * L))) :=
    { toFun := fun i => ⟨i.val.1, ⟨i.val.2.val, lt_min (by have := i.property; omega) i.val.2.isLt⟩⟩
      invFun := fun i => ⟨⟨i.1, ⟨i.2.val, (lt_min_iff.mp i.2.isLt).2⟩⟩, by
        change i.1.val + i.2.val < d
        have := (lt_min_iff.mp i.2.isLt).1
        omega⟩
      left_inv := by rintro ⟨⟨a, c⟩, h⟩; rfl
      right_inv := by rintro ⟨a, c⟩; rfl }
  simpa [Fintype.card_subtype, Fintype.card_sigma, rankCount] using (Fintype.card_congr e).symm

private noncomputable def includeBlock (K L : ℕ) (a : Fin K) :
    (Fin (K - a.val) × Fin L → F) →ₗ[F] (Row K L → F) where
  toFun v r := if h : r.1 = a then v (h ▸ r.2) else 0
  map_add' v w := by ext r; by_cases h : r.1 = a <;> simp [h]
  map_smul' c v := by ext r; by_cases h : r.1 = a <;> simp [h]

/-- A coefficient column in the coordinates aligned with the exponential direction. -/
noncomputable def alignedColumn (K L : ℕ) (a : Fin K) (c : ℕ) : Row K L → F :=
  includeBlock K L a (expColumn (K - a.val) L c)

theorem alignedColumn_apply (K L : ℕ) (a : Fin K) (c : ℕ) (r : Row K L) :
    alignedColumn (F := F) K L a c r =
      if h : r.1 = a then expColumn (K - a.val) L c (h ▸ r.2) else 0 :=
  rfl

private theorem linearIndependent_alignedPrefix (K L d : ℕ) :
    LinearIndependent F (fun j : (Σ a : Fin K, Fin (min (d - a.val) ((K - a.val) * L))) =>
      alignedColumn (F := F) K L j.1 j.2.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hblock : ∑ c : Fin (min (d - j.1.val) ((K - j.1.val) * L)),
      g ⟨j.1, c⟩ • expColumn (F := F) (K - j.1.val) L c.val = 0 := by
    funext r
    have h := congrFun hg ⟨j.1, r⟩
    rw [Fintype.sum_sigma] at h
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, alignedColumn,
      LinearMap.coe_mk, AddHom.coe_mk, includeBlock] at h ⊢
    rw [Finset.sum_eq_single j.1] at h
    · simpa using h
    · intro a _ ha
      simp [Ne.symm ha]
    · simp
  let emb : Fin (min (d - j.1.val) ((K - j.1.val) * L)) ↪ Fin ((K - j.1.val) * L) :=
    Fin.castLEEmb (min_le_right _ _)
  have h := (linearIndependent_expColumns (F := F) (K - j.1.val) L).comp emb emb.injective
  exact (Fintype.linearIndependent_iff.mp h) _ hblock j.2

private theorem expColumn_mem_fullSpan (m L : ℕ) (c : ℕ) :
    expColumn (F := F) m L c ∈ Submodule.span F
      (Set.range (fun i : Fin (m * L) => expColumn (F := F) m L i.val)) := by
  have h := linearIndependent_expColumns (F := F) m L
  let hb := basisOfLinearIndependentOfCardEqFinrank' _ h
    (by simp [Module.finrank_fintype_fun_eq_card, Fintype.card_prod])
  have hs := hb.span_eq
  dsimp only [hb] at hs
  rw [coe_basisOfLinearIndependentOfCardEqFinrank'] at hs
  rw [hs]
  exact Submodule.mem_top

private theorem span_alignedPrefix (K L d : ℕ) :
    Submodule.span F {v | ∃ (a : Fin K) (c : ℕ), a.val + c < d ∧
      v = alignedColumn (F := F) K L a c} =
      Submodule.span F
        (Set.range (fun j : (Σ a : Fin K, Fin (min (d - a.val) ((K - a.val) * L))) =>
          alignedColumn K L j.1 j.2.val)) := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, c, hd, rfl⟩
    by_cases hc : c < (K - a.val) * L
    · exact Submodule.subset_span ⟨⟨a, c, lt_min (by omega) hc⟩, rfl⟩
    · let incl := includeBlock (F := F) K L a
      have h := Submodule.mem_map_of_mem (f := incl) (expColumn_mem_fullSpan (F := F) (K - a.val) L c)
      rw [Submodule.map_span] at h
      apply (Submodule.span_mono ?_) h
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨⟨a, i.val, lt_min (by omega) i.isLt⟩, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨a, c⟩, rfl⟩
    exact Submodule.subset_span ⟨a, c, by have := (lt_min_iff.mp c.isLt).1; omega, rfl⟩

/-- Exact rank of the coefficient columns of degree less than `d` in aligned coordinates. -/
theorem finrank_alignedColumns (K L d : ℕ) :
    Module.finrank F (Submodule.span F {v | ∃ (a : Fin K) (c : ℕ),
      a.val + c < d ∧ v = alignedColumn (F := F) K L a c}) = rankCount K L d := by
  classical
  rw [span_alignedPrefix, finrank_span_eq_card (linearIndependent_alignedPrefix K L d)]
  simp [rankCount, Fintype.card_sigma]

end Max.Arithmetic.InterpolationJetRank
