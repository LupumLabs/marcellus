import Max.Hypotheses.PolyMax.Challenge.Annulus.Obstruction
import Max.Hypotheses.PolyMax.Annulus.Fractional

/-! # Independent geometric and strength thresholds on general-position grids -/

namespace Max.Hypotheses.PolyMax.Challenge

open Filter Topology Set
open Annulus.Distance

set_option autoImplicit false
noncomputable section

namespace Grid

open Annulus.Fractional

variable {n : ℕ} {H Q : ℝ} {b : Fin n → Fin 3 → ℤ} {q : Fin n → ℝ}

/-- A general-position integer grid gives a full four-column margin. -/
theorem geometry (four : 4 ≤ n) (gp : GeneralPosition (latticeSite ∘ b))
    (size : (n:ℝ) ≤ H) (coords : ∀ i j, |(b i j : ℝ)| ≤ H) :
    Geometry (latticeSite ∘ b) (H^50) := by
  have hH : 2 ≤ H := (by exact_mod_cast (show 2 ≤ n by omega) : (2:ℝ) ≤ n).trans size
  have le : H ≤ H^50 := le_self_pow₀ (by linarith) (by decide)
  exact ⟨hH.trans le,size.trans le,fun i => (Annulus.Integer.site_norm hH coords i).trans
    (pow_le_pow_right₀ (by linarith) (by decide)),margin four gp hH coords⟩

private theorem strong (q : Fin n → ℝ) (Q : ℝ) :
    ∃ u : Fin (n-(weak q Q).card) ↪ Fin n, ∀ i j, |q i| ≤ Q * |q (u j)| := by
  classical
  let S := (weak q Q)ᶜ
  have card : S.card = n-(weak q Q).card := by simp [S,Finset.card_compl]
  let u := (Finset.equivFinOfCardEq card).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have mem (j) : u j ∈ S := ((Finset.equivFinOfCardEq card).symm j).property
  refine ⟨u,fun i j => le_of_not_gt fun h => ?_⟩
  exact (Finset.mem_compl.mp (mem j)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,h⟩)

/-- A few arbitrarily weak labels are harmless. Relative strength is measured
against exp(δ n log n), even on grids whose height grows faster than a power. -/
theorem two_scales {ε η : ℝ} (pe : 0 < ε) (ph : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ {b : Fin n → Fin 3 → ℤ} {q : Fin n → ℝ} {H : ℝ},
      Function.Injective b → (∀ i, q i ≠ 0) → GeneralPosition (latticeSite ∘ b) →
      (n:ℝ) ≤ H → (∀ i j, |(b i j : ℝ)| ≤ H) →
      (n:ℝ)^η * Real.log H ≤ δ*(n:ℝ)^((1:ℝ)/3) →
      ((weak q (Real.exp (δ*n*Real.log n))).card : ℝ) ≤ δ*n →
      (isolatedLocus (latticeSite ∘ b) q).encard ≤ (⌊Real.exp (ε*n)⌋₊ : ℕ) := by
  obtain ⟨ρ,pr,test⟩ := threshold pe ph
  let δ := min (ρ/50) (1/2)
  have pd : 0 < δ := by unfold δ; positivity
  have le : 50*δ ≤ ρ := by linarith [show δ ≤ ρ/50 from min_le_left ..]
  have half : δ ≤ 1/2 := min_le_right ..
  refine ⟨δ,pd,?_⟩
  filter_upwards [test,eventually_ge_atTop 4,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with n bound four ln b q H inj active gp size coords small few
  have np : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have log : 1 ≤ Real.log n := ln
  let Q := Real.exp (δ*n*Real.log n)
  have hQ : H ≤ Q := by
    unfold Q
    rw [← Real.log_le_iff_le_exp (zero_lt_one.trans_le (np.trans size))]
    have frac : (n:ℝ)^((1:ℝ)/3) ≤ n := Real.rpow_le_self_of_one_le np (by norm_num)
    exact ((le_mul_of_one_le_left (Real.log_nonneg (np.trans size))
      (Real.one_le_rpow np ph.le)).trans small).trans
      ((mul_le_mul_of_nonneg_left frac pd.le).trans (le_mul_of_one_le_right (by positivity) log))
  obtain ⟨u,spread⟩ := strong q Q
  have live : (weak q Q).card < n := by
    have h := few.trans (mul_le_mul_of_nonneg_right half (Nat.cast_nonneg n))
    exact Nat.cast_lt (α := ℝ) |>.mp (by change ((weak q Q).card : ℝ) ≤ _ at h; linarith)
  have ctrl := controlled four gp (size.trans hQ) (fun i j => (coords i j).trans hQ)
    (fun j => active (u j)) spread
  refine bound (Nat.sub_pos_of_lt live) (latticeSite_injective.comp inj) ctrl
    ((geometry four gp size coords).restrict u.injective) ?_ ?_ ?_
  · rw [Nat.sub_sub_self live.le]
    exact few.trans (mul_le_mul_of_nonneg_right (by linarith : δ ≤ ρ) (Nat.cast_nonneg _))
  · rw [Real.log_pow]
    push_cast
    linarith only [small,mul_le_mul_of_nonneg_right le
      (by positivity : 0 ≤ (n:ℝ)^((1:ℝ)/3))]
  unfold Q
  rw [Real.log_pow,Real.log_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right le
    (show 0 ≤ (n:ℝ)*Real.log n from mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans log))]

/-- Polynomial grid height suffices even when relative charge sizes exceed
every fixed exponential on a sublinear exceptional set. -/
theorem few_weak (A : ℕ) {ε : ℝ} (pe : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ {b : Fin n → Fin 3 → ℤ} {q : Fin n → ℝ},
      Function.Injective b → (∀ i, q i ≠ 0) → GeneralPosition (latticeSite ∘ b) →
      (∀ i j, |(b i j : ℝ)| ≤ (n:ℝ)^A) →
      ((weak q (Real.exp (δ*n*Real.log n))).card : ℝ) ≤ δ*n →
      (isolatedLocus (latticeSite ∘ b) q).encard ≤ (⌊Real.exp (ε*n)⌋₊ : ℕ) := by
  obtain ⟨δ,pd,cmp⟩ := two_scales pe (by norm_num : (0:ℝ) < 1/6)
  refine ⟨δ,pd,?_⟩
  filter_upwards [cmp,small_power (A+1) pd,eventually_ge_atTop 1]
    with n test log hn b q inj active gp coords few
  have np : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact test inj active gp (le_self_pow₀ np (Nat.succ_ne_zero A))
    (fun i j => (coords i j).trans (pow_le_pow_right₀ np (Nat.le_succ A))) log few

/-- The integer-strength R3.H2 count on these grids. No regularity assumption
on equilibria outside the counted subset is needed. -/
theorem integer_spread (A : ℕ) {ε : ℝ} (pe : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ {b : Fin n → Fin 3 → ℤ} {p : Fin n → ℤ},
      Function.Injective b → (∀ i, p i ≠ 0) → GeneralPosition (latticeSite ∘ b) →
      (∀ i j, |(b i j : ℝ)| ≤ (n:ℝ)^A) → (∀ i, |(p i : ℝ)| ≤ Real.exp (δ*n*Real.log n)) →
      (nondegenerateEquilibria (fun i => (p i : ℝ)) (latticeSite ∘ b)).encard ≤
        (⌊Real.exp (ε*n)⌋₊ : ℕ) := by
  classical
  obtain ⟨δ,pd,cmp⟩ := few_weak A pe
  refine ⟨δ,pd,?_⟩
  filter_upwards [cmp] with n test b p inj active gp coords size
  have empty : weak (fun i => (p i : ℝ)) (Real.exp (δ*n*Real.log n)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j mem
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp mem).2
    exact hi.not_ge ((size i).trans (le_mul_of_one_le_right (Real.exp_pos _).le
      (by change (1:ℝ) ≤ |(p j:ℝ)|; exact_mod_cast Int.one_le_abs (active j))))
  exact (encard_mono (le_isolated _ (Subset.refl _))).trans
    (test inj (fun i => Int.cast_ne_zero.mpr (active i)) gp coords
      (by rw [empty,Finset.card_empty,Nat.cast_zero]; positivity))

end Grid

end
end Max.Hypotheses.PolyMax.Challenge
