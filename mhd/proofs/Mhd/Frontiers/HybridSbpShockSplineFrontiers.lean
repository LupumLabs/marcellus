import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mhd.Frontiers.CollocatedSbpAndTwoTempFrontiers

/-!
# In-House Frontier Theorems

Machine-checked Lean 4 proofs (zero `sorry`, zero custom axioms) covering:

1. **Section 1 (& SBP 4/2 Factorization, 1D Free-Slip MAC
   Adjointness/Poincaré, Conditional Pressure-Stabilization Sign Law & Conditional Modal Schur
   Bound, Stretched-Grid Shear Distortion, and Universal Nonnegative-Transfer Impossibility)**
   - `sbp42_factorization_and_dominance`
   - `free_slip_mac_1d_adjoint_and_poincare`
   - `conditional_sign_law_and_modal_schur_bound`
   - `two_scale_scalar_penalty_incompatibility`
   - `stretched_21_sbp_uniqueness_and_vol_adjoint`
   - `volume_transfer_exact_shear_distortion`
   - `universal_nonnegative_transfer_impossibility_wall_local`
   - `universal_nonnegative_transfer_impossibility_unrestricted`
   - `general_n_nonnegative_transfer_impossibility`
   - `wider_stencil_escapes_nearest_neighbor_on_31313`
   - `two_point_affine_exact_forces_uniform_grid`

2. **Section 2 (& Downstream Sonic Threshold `19/15`,
   Canonical `s = 3/2` Gap & Weak Transonic Factorization, Five Algebraic Two-Slab Trapping
   Margins up to `s <= 5/4`, Interval-Wide `[63/50, 19/15)` Exchange-vs-Sonic Disjointness, and
   Exact `g(s) <= 1` Flat-Ceiling Collapse Criterion)**
   - `downstream_sonic_threshold_19_15`
   - `canonical_s32_gap_and_weak_germ_factorization`
   - `two_slab_trapping_extended_to_five_fourths`
   - `subcritical_two_slab_exchange_sonic_disjointness`
   - `flat_entropy_ceiling_sonic_collapse_at_101_80`

3. **Section 3 (& Elementary Degree-Free Bulk Floor `585/64`,
   Third-Jet `C^2`-Flux Seam Conditions & Repair Bubble, Universal Wall-Jet Minimax Optimality
   of `(p0, p1) = (0, 1/4)`, Coefficient-Level Degree-`<= 10` Completeness, and Closed-Form
   `bulkConductingJacRow` Obstructions `> 342/25` and `> 37/2`)**
   - `elementary_bulk_floor_585_64`
   - `third_jet_c2_flux_conditions_and_repair_bubble`
   - `wall_jet_minimax_optimality`
   - `single_piece_c2_flux_deg10_obstruction`
   - `deg10_coeff_list_obstruction`
   - `unique_deg8_c2_flux_bulk_obstruction`
-/

namespace Mhd
namespace HybridSbpShockSplineFrontiers

open scoped BigOperators

/-! ## Section 1: & (SBP 4/2, Stabilization & Stretched Transfer) -/

/-- Assembled 1D SBP 2/1 derivative action `(T v)_i` on `n + 1` nodes (`n >= 8`, unit `h = 1`). -/
noncomputable def sbp21Action (n : ℕ) (_hn : 8 ≤ n) (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  if h0 : i.val = 0 then
    v ⟨1, by omega⟩ - v ⟨0, by omega⟩
  else if hN : i.val = n then
    v ⟨n, by omega⟩ - v ⟨n - 1, by omega⟩
  else
    (v ⟨i.val + 1, by omega⟩ - v ⟨i.val - 1, by omega⟩) / 2

/-- Left-boundary entries (`i <= 3`) of the SBP 4/2 factorization matrix `A`. -/
noncomputable def factorALeft (i j : ℕ) : ℝ :=
  if i = 0 then
    if j = 0 then 28 / 17 else if j = 1 then -8 / 17 else if j = 2 then -3 / 17 else 0
  else if i = 1 then
    if j = 1 then 1 else 0
  else if i = 2 then
    if j = 1 then -8 / 43 else if j = 2 then 59 / 43 else if j = 3 then -8 / 43 else 0
  else if i = 3 then
    if j = 0 then -4 / 49 else if j = 1 then 5 / 49 else if j = 2 then -8 / 49
    else if j = 3 then 64 / 49 else if j = 4 then -8 / 49 else 0
  else 0

/-- Exact assembled entry `A_{i, j}` of the SBP 4/2 factorization matrix on `n + 1` nodes
(`n >= 8`), symmetric across the right boundary `i -> n - i, j -> n - j`. -/
noncomputable def factorAEntry (n : ℕ) (i j : Fin (n + 1)) : ℝ :=
  if i.val ≤ 3 then factorALeft i.val j.val
  else if n ≤ i.val + 3 then factorALeft (n - i.val) (n - j.val)
  else if j.val = i.val then 8 / 6
  else if j.val + 1 = i.val ∨ j.val = i.val + 1 then -1 / 6
  else 0

private lemma factorAEntry_row_sum (n : ℕ) (hn : 8 ≤ n) (w : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (∑ j : Fin (n + 1), factorAEntry n i j * w j) =
      if h0 : i.val = 0 then
        (28 / 17) * w ⟨0, by omega⟩ - (8 / 17) * w ⟨1, by omega⟩ - (3 / 17) * w ⟨2, by omega⟩
      else if h1 : i.val = 1 then
        w ⟨1, by omega⟩
      else if h2 : i.val = 2 then
        -(8 / 43) * w ⟨1, by omega⟩ + (59 / 43) * w ⟨2, by omega⟩ - (8 / 43) * w ⟨3, by omega⟩
      else if h3 : i.val = 3 then
        -(4 / 49) * w ⟨0, by omega⟩ + (5 / 49) * w ⟨1, by omega⟩ - (8 / 49) * w ⟨2, by omega⟩ +
          (64 / 49) * w ⟨3, by omega⟩ - (8 / 49) * w ⟨4, by omega⟩
      else if hr0 : i.val = n then
        (28 / 17) * w ⟨n, by omega⟩ - (8 / 17) * w ⟨n - 1, by omega⟩ -
          (3 / 17) * w ⟨n - 2, by omega⟩
      else if hr1 : i.val = n - 1 then
        w ⟨n - 1, by omega⟩
      else if hr2 : i.val = n - 2 then
        -(8 / 43) * w ⟨n - 1, by omega⟩ + (59 / 43) * w ⟨n - 2, by omega⟩ -
          (8 / 43) * w ⟨n - 3, by omega⟩
      else if hr3 : i.val = n - 3 then
        -(4 / 49) * w ⟨n, by omega⟩ + (5 / 49) * w ⟨n - 1, by omega⟩ -
          (8 / 49) * w ⟨n - 2, by omega⟩ + (64 / 49) * w ⟨n - 3, by omega⟩ -
          (8 / 49) * w ⟨n - 4, by omega⟩
      else
        -(1 / 6) * w ⟨i.val - 1, by omega⟩ + (8 / 6) * w i -
          (1 / 6) * w ⟨i.val + 1, by omega⟩ := by
  have eval_on : ∀ (S : Finset (Fin (n + 1))),
      (∀ j : Fin (n + 1), j ∉ S → factorAEntry n i j * w j = 0) →
      (∑ j : Fin (n + 1), factorAEntry n i j * w j) = ∑ j ∈ S, factorAEntry n i j * w j := by
    intro S hzero
    exact (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => hzero j hj).symm
  by_cases h0 : i.val = 0
  · rw [dif_pos h0]
    have hsub := eval_on {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} (by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hj0 : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
      have hj1 : j.val ≠ 1 := fun h => hj.2.1 (Fin.ext h)
      have hj2 : j.val ≠ 2 := fun h => hj.2.2 (Fin.ext h)
      simp [factorAEntry, factorALeft, h0, hj0, hj1, hj2])
    rw [hsub]
    simp [Finset.sum_insert, Finset.sum_singleton, factorAEntry, factorALeft, h0]
    ring
  · rw [dif_neg h0]
    by_cases h1 : i.val = 1
    · rw [dif_pos h1]
      have hsub := eval_on {⟨1, by omega⟩} (by
        intro j hj
        simp only [Finset.mem_singleton] at hj
        have hj1 : j.val ≠ 1 := fun h => hj (Fin.ext h)
        simp [factorAEntry, factorALeft, h1, hj1])
      rw [hsub]
      simp [factorAEntry, factorALeft, h1]
    · rw [dif_neg h1]
      by_cases h2 : i.val = 2
      · rw [dif_pos h2]
        have hsub := eval_on {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} (by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          have hj1 : j.val ≠ 1 := fun h => hj.1 (Fin.ext h)
          have hj2 : j.val ≠ 2 := fun h => hj.2.1 (Fin.ext h)
          have hj3 : j.val ≠ 3 := fun h => hj.2.2 (Fin.ext h)
          simp [factorAEntry, factorALeft, h2, hj1, hj2, hj3])
        rw [hsub]
        simp [Finset.sum_insert, Finset.sum_singleton, factorAEntry, factorALeft, h2]
        ring
      · rw [dif_neg h2]
        by_cases h3 : i.val = 3
        · rw [dif_pos h3]
          have hsub := eval_on {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} (by
            intro j hj
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            have hj0 : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
            have hj1 : j.val ≠ 1 := fun h => hj.2.1 (Fin.ext h)
            have hj2 : j.val ≠ 2 := fun h => hj.2.2.1 (Fin.ext h)
            have hj3 : j.val ≠ 3 := fun h => hj.2.2.2.1 (Fin.ext h)
            have hj4 : j.val ≠ 4 := fun h => hj.2.2.2.2 (Fin.ext h)
            simp [factorAEntry, factorALeft, h3, hj0, hj1, hj2, hj3, hj4])
          rw [hsub]
          simp [Finset.sum_insert, Finset.sum_singleton, factorAEntry, factorALeft, h3]
          ring
        · rw [dif_neg h3]
          by_cases hr0 : i.val = n
          · rw [dif_pos hr0]
            have hsub := eval_on {⟨n, by omega⟩, ⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩} (by
              intro j hj
              have hjlt := j.isLt
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
              have hjn0 : n - j.val ≠ 0 := fun h => hj.1 (Fin.ext (by dsimp only; omega))
              have hjn1 : n - j.val ≠ 1 := fun h => hj.2.1 (Fin.ext (by dsimp only; omega))
              have hjn2 : n - j.val ≠ 2 := fun h => hj.2.2 (Fin.ext (by dsimp only; omega))
              have hi3 : ¬ i.val ≤ 3 := by omega
              have hir : n ≤ i.val + 3 := by omega
              have hni : n - i.val = 0 := by omega
              simp [factorAEntry, factorALeft, hi3, hir, hni, hjn0, hjn1, hjn2])
            rw [hsub]
            have hne01 : (⟨n, by omega⟩ : Fin (n + 1)) ≠ ⟨n - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            have hne02 : (⟨n, by omega⟩ : Fin (n + 1)) ≠ ⟨n - 2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            have hne12 : (⟨n - 1, by omega⟩ : Fin (n + 1)) ≠ ⟨n - 2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            rw [Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_insert (by simp [hne12]), Finset.sum_singleton]
            have hi3 : ¬ i.val ≤ 3 := (by omega); have hir : n ≤ i.val + 3 := (by omega); have hni : n - i.val = 0 := (by omega)
            have hnn1 : n - (n - 1) = 1 := (by omega); have hnn2 : n - (n - 2) = 2 := (by omega)
            simp [factorAEntry, factorALeft, hi3, hir, hni, hnn1, hnn2]; ring
          · rw [dif_neg hr0]
            by_cases hr1 : i.val = n - 1
            · rw [dif_pos hr1]
              have hi3 : ¬ i.val ≤ 3 := (by omega); have hir : n ≤ i.val + 3 := (by omega); have hni : n - i.val = 1 := (by omega)
              have hsub := eval_on {⟨n - 1, by omega⟩} (by
                intro j hj; have hjlt := j.isLt; simp only [Finset.mem_singleton] at hj
                have hjn1 : n - j.val ≠ 1 := fun h => hj (Fin.ext (by dsimp only; omega))
                simp [factorAEntry, factorALeft, hi3, hir, hni, hjn1])
              rw [hsub, Finset.sum_singleton]
              have hnn1 : n - (n - 1) = 1 := (by omega)
              simp [factorAEntry, factorALeft, hi3, hir, hni, hnn1]
            · rw [dif_neg hr1]
              by_cases hr2 : i.val = n - 2
              · rw [dif_pos hr2]
                have hi3 : ¬ i.val ≤ 3 := (by omega); have hir : n ≤ i.val + 3 := (by omega); have hni : n - i.val = 2 := (by omega)
                have hsub := eval_on {⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 3, by omega⟩} (by
                  intro j hj; have hjlt := j.isLt
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
                  have hjn1 : n - j.val ≠ 1 := fun h => hj.1 (Fin.ext (by dsimp only; omega))
                  have hjn2 : n - j.val ≠ 2 := fun h => hj.2.1 (Fin.ext (by dsimp only; omega))
                  have hjn3 : n - j.val ≠ 3 := fun h => hj.2.2 (Fin.ext (by dsimp only; omega))
                  simp [factorAEntry, factorALeft, hi3, hir, hni, hjn1, hjn2, hjn3])
                rw [hsub]
                have hne12 : (⟨n - 1, by omega⟩ : Fin (n + 1)) ≠ ⟨n - 2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
                have hne13 : (⟨n - 1, by omega⟩ : Fin (n + 1)) ≠ ⟨n - 3, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
                have hne23 : (⟨n - 2, by omega⟩ : Fin (n + 1)) ≠ ⟨n - 3, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
                rw [Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]), Finset.sum_singleton]
                have hnn1 : n - (n - 1) = 1 := (by omega); have hnn2 : n - (n - 2) = 2 := (by omega); have hnn3 : n - (n - 3) = 3 := (by omega)
                simp [factorAEntry, factorALeft, hi3, hir, hni, hnn1, hnn2, hnn3]; ring
              · rw [dif_neg hr2]
                by_cases hr3 : i.val = n - 3
                · rw [dif_pos hr3]
                  have hi3 : ¬ i.val ≤ 3 := (by omega); have hir : n ≤ i.val + 3 := (by omega); have hni : n - i.val = 3 := (by omega)
                  have hsub := eval_on
                    {⟨n, by omega⟩, ⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 3, by omega⟩, ⟨n - 4, by omega⟩} (by
                    intro j hj; have hjlt := j.isLt
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
                    have hjn0 : n - j.val ≠ 0 := fun h => hj.1 (Fin.ext (by dsimp only; omega))
                    have hjn1 : n - j.val ≠ 1 := fun h => hj.2.1 (Fin.ext (by dsimp only; omega))
                    have hjn2 : n - j.val ≠ 2 := fun h => hj.2.2.1 (Fin.ext (by dsimp only; omega))
                    have hjn3 : n - j.val ≠ 3 := fun h => hj.2.2.2.1 (Fin.ext (by dsimp only; omega))
                    have hjn4 : n - j.val ≠ 4 := fun h => hj.2.2.2.2 (Fin.ext (by dsimp only; omega))
                    simp [factorAEntry, factorALeft, hi3, hir, hni, hjn0, hjn1, hjn2, hjn3, hjn4])
                  rw [hsub]
                  have hfin : ∀ a b : ℕ, (ha : a < n + 1) → (hb : b < n + 1) → a ≠ b →
                      (⟨a, ha⟩ : Fin (n + 1)) ≠ ⟨b, hb⟩ := fun _ _ _ _ hab h => hab (congrArg Fin.val h)
                  rw [Finset.sum_insert (by simp [hfin _ _ _ _ (by omega : n ≠ n - 1), hfin _ _ _ _ (by omega : n ≠ n - 2),
                        hfin _ _ _ _ (by omega : n ≠ n - 3), hfin _ _ _ _ (by omega : n ≠ n - 4)]),
                      Finset.sum_insert (by simp [hfin _ _ _ _ (by omega : n - 1 ≠ n - 2), hfin _ _ _ _ (by omega : n - 1 ≠ n - 3),
                        hfin _ _ _ _ (by omega : n - 1 ≠ n - 4)]),
                      Finset.sum_insert (by simp [hfin _ _ _ _ (by omega : n - 2 ≠ n - 3), hfin _ _ _ _ (by omega : n - 2 ≠ n - 4)]),
                      Finset.sum_insert (by simp [hfin _ _ _ _ (by omega : n - 3 ≠ n - 4)]), Finset.sum_singleton]
                  have hnn1 : n - (n - 1) = 1 := (by omega); have hnn2 : n - (n - 2) = 2 := (by omega)
                  have hnn3 : n - (n - 3) = 3 := (by omega); have hnn4 : n - (n - 4) = 4 := (by omega)
                  simp [factorAEntry, factorALeft, hi3, hir, hni, hnn1, hnn2, hnn3, hnn4]; ring
                · rw [dif_neg hr3]
                  have hi3 : ¬ i.val ≤ 3 := by omega
                  have hir : ¬ n ≤ i.val + 3 := by omega
                  have hsub := eval_on {⟨i.val - 1, by omega⟩, i, ⟨i.val + 1, by omega⟩} (by
                    intro j hj
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
                    have hjm : j.val + 1 ≠ i.val := fun h => hj.1 (Fin.ext (by dsimp only; omega))
                    have hje : j.val ≠ i.val := fun h => hj.2.1 (Fin.ext h)
                    have hjp : j.val ≠ i.val + 1 := fun h => hj.2.2 (Fin.ext h)
                    simp [factorAEntry, hi3, hir, hje, hjm, hjp])
                  rw [hsub]
                  have hne_mi : (⟨i.val - 1, by omega⟩ : Fin (n + 1)) ≠ i := by
                    intro h; have := congrArg Fin.val h; dsimp at this; omega
                  have hne_mp : (⟨i.val - 1, by omega⟩ : Fin (n + 1)) ≠ ⟨i.val + 1, by omega⟩ := by
                    intro h; have := congrArg Fin.val h; dsimp at this; omega
                  have hne_ip : i ≠ ⟨i.val + 1, by omega⟩ := by
                    intro h; have := congrArg Fin.val h; dsimp at this; omega
                  rw [Finset.sum_insert (by simp [hne_mi, hne_mp]),
                      Finset.sum_insert (by simp [hne_ip]), Finset.sum_singleton]
                  have h1 : i.val - 1 ≠ i.val := by omega
                  have h2 : i.val - 1 + 1 = i.val := by omega
                  simp [factorAEntry, hi3, hir, h1, h2]
                  ring

private lemma factorALeft_eq_zero_of_col_ge5 (r c : ℕ) (hc : 5 ≤ c) :
    factorALeft r c = 0 := by
  have h0 : c ≠ 0 := by omega
  have h1 : c ≠ 1 := by omega
  have h2 : c ≠ 2 := by omega
  have h3 : c ≠ 3 := by omega
  have h4 : c ≠ 4 := by omega
  simp [factorALeft, h0, h1, h2, h3, h4]

private lemma factorALeft_eq_zero_of_row_le2_col4 (r : ℕ) (hr : r ≤ 2) :
    factorALeft r 4 = 0 := by
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> simp [factorALeft]

/-- assembled all-`n` (`n >= 8`) SBP 4/2 factorization `A (T v) = F v` and quadratic-form
coercivity:
1. For EVERY `n >= 8` and EVERY grid vector `v : Fin (n + 1) → ℝ` satisfying `v 0 = 0` and `v n = 0`,
   the assembled matrix product `(A (T v))_i` equals `sbp42Action n hn v i` at EVERY node
   `i : Fin (n + 1)` (including row 0, row 1, row 2, row 3, all interior rows, and all right
   boundary rows `n - 3..n`).
2. Exact row diagonal dominance `>= 3/4` on every row `i` and exact column diagonal dominance
   `>= 1/5` on every column `j` (explicitly handling the `n = 8` center column `j = 4`, whose two
   off-diagonals both have magnitude `8/49`, giving `8/6 - 16/49 = 148/147 >= 1/5`).
3. Assembled quadratic-form coercivity: for EVERY `u : Fin (n + 1) → ℝ`,
   `(2 / 5) * ∑ i, (u i)^2 <= ∑ i, ∑ j, u i * factorAEntry n i j * u j`. -/
theorem sbp42_factorization_and_dominance
    (n : ℕ) (hn : 8 ≤ n)
    (v u : Fin (n + 1) → ℝ)
    (hv0 : v ⟨0, by omega⟩ = 0) (hvn : v ⟨n, by omega⟩ = 0) :
    (∀ i : Fin (n + 1),
      (∑ j : Fin (n + 1), factorAEntry n i j * sbp21Action n hn v j) =
        CollocatedSbpAndTwoTempFrontiers.sbp42Action n hn v i) ∧
    (∀ i : Fin (n + 1),
      (3 / 4 : ℝ) ≤ factorAEntry n i i -
        ∑ j ∈ Finset.univ.erase i, |factorAEntry n i j|) ∧
    (∀ j : Fin (n + 1),
      (1 / 5 : ℝ) ≤ factorAEntry n j j -
        ∑ i ∈ Finset.univ.erase j, |factorAEntry n i j|) ∧
    ((2 / 5 : ℝ) * (∑ i : Fin (n + 1), (u i) ^ 2) ≤
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), u i * factorAEntry n i j * u j) := by
  -- 1. Assembled factorization A (T v) = F v at every node i.
  have hfact : ∀ i : Fin (n + 1),
      (∑ j : Fin (n + 1), factorAEntry n i j * sbp21Action n hn v j) =
        CollocatedSbpAndTwoTempFrontiers.sbp42Action n hn v i := by
    intro i
    rw [factorAEntry_row_sum n hn (sbp21Action n hn v) i]
    unfold CollocatedSbpAndTwoTempFrontiers.sbp42Action
    by_cases h0 : i.val = 0
    · rw [dif_pos h0, dif_pos h0]
      simp only [sbp21Action, show (1 : ℕ) ≠ 0 by omega,
        show (1 : ℕ) ≠ n by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ n by omega,
        ↓reduceDIte, hv0]
      ring
    · rw [dif_neg h0, dif_neg h0]
      by_cases h1 : i.val = 1
      · rw [dif_pos h1, dif_pos h1]
        simp only [sbp21Action, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ n by omega, ↓reduceDIte]
        ring
      · rw [dif_neg h1, dif_neg h1]
        by_cases h2 : i.val = 2
        · rw [dif_pos h2, dif_pos h2]
          simp only [sbp21Action, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ n by omega,
            show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ n by omega,
            show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ n by omega, ↓reduceDIte, hv0]
          ring
        · rw [dif_neg h2, dif_neg h2]
          by_cases h3 : i.val = 3
          · rw [dif_pos h3, dif_pos h3]
            simp only [sbp21Action,
              show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ n by omega,
              show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ n by omega,
              show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ n by omega,
              show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ n by omega, ↓reduceDIte, hv0]
            ring
          · rw [dif_neg h3, dif_neg h3]
            by_cases hr0 : i.val = n
            · rw [dif_pos hr0, dif_pos hr0]
              simp only [sbp21Action, show n ≠ 0 by omega,
                show n - 1 ≠ 0 by omega, show n - 1 ≠ n by omega,
                show n - 2 ≠ 0 by omega, show n - 2 ≠ n by omega, ↓reduceDIte]
              have heq1 : (⟨n - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := Fin.ext (by dsimp only; omega)
              have heq2 : (⟨n - 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
              have heq3 : (⟨n - 2 + 1, by omega⟩ : Fin (n + 1)) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              have heq4 : (⟨n - 2 - 1, by omega⟩ : Fin (n + 1)) = ⟨n - 3, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [heq1, heq2, heq3, heq4, hvn]
              ring
            · rw [dif_neg hr0, dif_neg hr0]
              by_cases hr1 : i.val = n - 1
              · rw [dif_pos hr1, dif_pos hr1]
                simp only [sbp21Action, show n - 1 ≠ 0 by omega, show n - 1 ≠ n by omega, ↓reduceDIte]
                have heq1 : (⟨n - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := Fin.ext (by dsimp only; omega)
                have heq2 : (⟨n - 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [heq1, heq2]
                ring
              · rw [dif_neg hr1, dif_neg hr1]
                by_cases hr2 : i.val = n - 2
                · rw [dif_pos hr2, dif_pos hr2]
                  simp only [sbp21Action, show n - 1 ≠ 0 by omega, show n - 1 ≠ n by omega,
                    show n - 2 ≠ 0 by omega, show n - 2 ≠ n by omega,
                    show n - 3 ≠ 0 by omega, show n - 3 ≠ n by omega, ↓reduceDIte]
                  have heq1 : (⟨n - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := Fin.ext (by dsimp only; omega)
                  have heq2 : (⟨n - 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
                  have heq3 : (⟨n - 2 + 1, by omega⟩ : Fin (n + 1)) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                  have heq4 : (⟨n - 2 - 1, by omega⟩ : Fin (n + 1)) = ⟨n - 3, by omega⟩ := Fin.ext (by dsimp only; omega)
                  have heq5 : (⟨n - 3 + 1, by omega⟩ : Fin (n + 1)) = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
                  have heq6 : (⟨n - 3 - 1, by omega⟩ : Fin (n + 1)) = ⟨n - 4, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [heq1, heq2, heq3, heq4, heq5, heq6, hvn]
                  ring
                · rw [dif_neg hr2, dif_neg hr2]
                  by_cases hr3 : i.val = n - 3
                  · rw [dif_pos hr3, dif_pos hr3]
                    simp only [sbp21Action, show n ≠ 0 by omega,
                      show n - 1 ≠ 0 by omega, show n - 1 ≠ n by omega,
                      show n - 2 ≠ 0 by omega, show n - 2 ≠ n by omega,
                      show n - 3 ≠ 0 by omega, show n - 3 ≠ n by omega,
                      show n - 4 ≠ 0 by omega, show n - 4 ≠ n by omega, ↓reduceDIte]
                    have heq1 : (⟨n - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := Fin.ext (by dsimp only; omega)
                    have heq2 : (⟨n - 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
                    have heq3 : (⟨n - 2 + 1, by omega⟩ : Fin (n + 1)) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                    have heq4 : (⟨n - 2 - 1, by omega⟩ : Fin (n + 1)) = ⟨n - 3, by omega⟩ := Fin.ext (by dsimp only; omega)
                    have heq5 : (⟨n - 3 + 1, by omega⟩ : Fin (n + 1)) = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
                    have heq6 : (⟨n - 3 - 1, by omega⟩ : Fin (n + 1)) = ⟨n - 4, by omega⟩ := Fin.ext (by dsimp only; omega)
                    have heq7 : (⟨n - 4 + 1, by omega⟩ : Fin (n + 1)) = ⟨n - 3, by omega⟩ := Fin.ext (by dsimp only; omega)
                    have heq8 : (⟨n - 4 - 1, by omega⟩ : Fin (n + 1)) = ⟨n - 5, by omega⟩ := Fin.ext (by dsimp only; omega)
                    rw [heq1, heq2, heq3, heq4, heq5, heq6, heq7, heq8, hvn]
                    ring
                  · rw [dif_neg hr3, dif_neg hr3]
                    simp only [sbp21Action,
                      show i.val - 1 ≠ 0 by omega, show i.val - 1 ≠ n by omega,
                      show i.val ≠ 0 by omega, show i.val ≠ n by omega,
                      show i.val + 1 ≠ 0 by omega, show i.val + 1 ≠ n by omega, ↓reduceDIte]
                    have heq1 : (⟨i.val - 1 + 1, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp only; omega)
                    have heq2 : (⟨i.val - 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨i.val - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
                    have heq3 : (⟨i.val + 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨i.val + 2, by omega⟩ := Fin.ext rfl
                    have heq4 : (⟨i.val + 1 - 1, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp only; omega)
                    rw [heq1, heq2, heq3, heq4]
                    ring
  -- Mirror symmetry: factorAEntry n (n - a) (n - b) = factorAEntry n a b.
  have hsym : ∀ a b : Fin (n + 1),
      factorAEntry n ⟨n - a.val, by omega⟩ ⟨n - b.val, by omega⟩ = factorAEntry n a b := by
    intro a b
    unfold factorAEntry
    by_cases ha3 : a.val ≤ 3
    · have hna : ¬ n - a.val ≤ 3 := by omega
      have hnr : n ≤ n - a.val + 3 := by omega
      have hba : n - (n - a.val) = a.val := by omega
      have hbb : n - (n - b.val) = b.val := by omega
      simp [ha3, hna, hnr, hba, hbb]
    · by_cases har : n ≤ a.val + 3
      · have hna : n - a.val ≤ 3 := by omega
        simp [ha3, har, hna]
      · have hna : ¬ n - a.val ≤ 3 := by omega
        have hnr : ¬ n ≤ n - a.val + 3 := by omega
        simp only [ha3, har, hna, hnr, ↓reduceIte]
        by_cases hba : b.val = a.val
        · simp [hba]
        · have h1 : n - b.val ≠ n - a.val := by omega
          simp only [hba, h1, ↓reduceIte]
          by_cases hadj : b.val + 1 = a.val ∨ b.val = a.val + 1
          · have hadj' : n - b.val + 1 = n - a.val ∨ n - b.val = n - a.val + 1 := by omega
            simp [hadj, hadj']
          · have hadj' : ¬ (n - b.val + 1 = n - a.val ∨ n - b.val = n - a.val + 1) := by omega
            simp [hadj, hadj']
  -- Helper: mirror bijection on Finset.univ.erase.
  have hmirror_erase : ∀ (k : Fin (n + 1)) (f : Fin (n + 1) → ℝ),
      (∑ x ∈ Finset.univ.erase k, f x) =
      ∑ x ∈ Finset.univ.erase (⟨n - k.val, by omega⟩ : Fin (n + 1)), f ⟨n - x.val, by omega⟩ := by
    intro k f
    refine Finset.sum_nbij (fun x => ⟨n - x.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
      intro heq; apply hx; have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega)
    · intro a _ b _ hab
      have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)
    · intro y hy
      have hylt := y.isLt
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hy
      refine ⟨⟨n - y.val, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
      intro heq; apply hy; have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by dsimp only; omega)
    · intro x _; congr 1; exact Fin.ext (by dsimp only; omega)
  -- 2. Exact row diagonal dominance >= 3/4 on every row i (using mirror symmetry for i >= n - 3).
  have hrow_dom : ∀ i : Fin (n + 1),
      (3 / 4 : ℝ) ≤ factorAEntry n i i - ∑ j ∈ Finset.univ.erase i, |factorAEntry n i j| := by
    have hfin : ∀ a b : ℕ, (ha : a < n + 1) → (hb : b < n + 1) → a ≠ b →
        (⟨a, ha⟩ : Fin (n + 1)) ≠ ⟨b, hb⟩ := fun _ _ _ _ hab h => hab (congrArg Fin.val h)
    have off_on : ∀ (i : Fin (n + 1)) (S : Finset (Fin (n + 1))),
        (∀ j ∈ Finset.univ.erase i, j ∉ S → |factorAEntry n i j| = 0) →
        (∑ j ∈ Finset.univ.erase i, |factorAEntry n i j|) ≤ ∑ j ∈ S, |factorAEntry n i j| := by
      intro i S hzero
      calc
        (∑ j ∈ Finset.univ.erase i, |factorAEntry n i j|)
            = ∑ j ∈ (Finset.univ.erase i) ∩ S, |factorAEntry n i j| := by
              symm
              refine Finset.sum_subset Finset.inter_subset_left fun j hj hnot => ?_
              exact hzero j hj fun hS => hnot (Finset.mem_inter.mpr ⟨hj, hS⟩)
        _ ≤ ∑ j ∈ S, |factorAEntry n i j| :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => abs_nonneg _
    have hrow_left : ∀ i : Fin (n + 1), i.val ≤ n - 4 →
        (3 / 4 : ℝ) ≤ factorAEntry n i i - ∑ j ∈ Finset.univ.erase i, |factorAEntry n i j| := by
      intro i hi_hi
      by_cases h0 : i.val = 0
      · have hle := off_on i {⟨1, by omega⟩, ⟨2, by omega⟩} (by
          intro j hj hS
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
          have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext (by omega))
          have hj1 : j.val ≠ 1 := fun h => hS.1 (Fin.ext h)
          have hj2 : j.val ≠ 2 := fun h => hS.2 (Fin.ext h)
          simp [factorAEntry, factorALeft, h0, hj0, hj1, hj2])
        have hdiag : factorAEntry n i i = 28 / 17 := by simp [factorAEntry, factorALeft, h0]
        have hsum : (∑ j ∈ ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (n + 1))), |factorAEntry n i j|) =
            11 / 17 := by
          rw [Finset.sum_insert (by simp [hfin _ _ _ _ (by omega : 1 ≠ 2)]), Finset.sum_singleton]
          simp [factorAEntry, factorALeft, h0]; norm_num
        linarith
      · by_cases h1 : i.val = 1
        · have hle := off_on i ∅ (by
            intro j hj _
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
            have hj1 : j.val ≠ 1 := fun h => hj (Fin.ext (by omega))
            simp [factorAEntry, factorALeft, h1, hj1])
          have hdiag : factorAEntry n i i = 1 := by simp [factorAEntry, factorALeft, h1]
          rw [Finset.sum_empty] at hle; linarith
        · by_cases h2 : i.val = 2
          · have hle := off_on i {⟨1, by omega⟩, ⟨3, by omega⟩} (by
              intro j hj hS
              simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
              have hj2 : j.val ≠ 2 := fun h => hj (Fin.ext (by omega))
              have hj1 : j.val ≠ 1 := fun h => hS.1 (Fin.ext h)
              have hj3 : j.val ≠ 3 := fun h => hS.2 (Fin.ext h)
              simp [factorAEntry, factorALeft, h2, hj1, hj2, hj3])
            have hdiag : factorAEntry n i i = 59 / 43 := by simp [factorAEntry, factorALeft, h2]
            have hsum : (∑ j ∈ ({⟨1, by omega⟩, ⟨3, by omega⟩} : Finset (Fin (n + 1))), |factorAEntry n i j|) =
                16 / 43 := by
              rw [Finset.sum_insert (by simp [hfin _ _ _ _ (by omega : 1 ≠ 3)]), Finset.sum_singleton]
              simp [factorAEntry, factorALeft, h2]; norm_num
            linarith
          · by_cases h3 : i.val = 3
            · have hle := off_on i {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩} (by
                intro j hj hS
                simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
                have hj3 : j.val ≠ 3 := fun h => hj (Fin.ext (by omega))
                have hj0 : j.val ≠ 0 := fun h => hS.1 (Fin.ext h)
                have hj1 : j.val ≠ 1 := fun h => hS.2.1 (Fin.ext h)
                have hj2 : j.val ≠ 2 := fun h => hS.2.2.1 (Fin.ext h)
                have hj4 : j.val ≠ 4 := fun h => hS.2.2.2 (Fin.ext h)
                simp [factorAEntry, factorALeft, h3, hj0, hj1, hj2, hj3, hj4])
              have hdiag : factorAEntry n i i = 64 / 49 := by simp [factorAEntry, factorALeft, h3]
              have hsum : (∑ j ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩} :
                  Finset (Fin (n + 1))), |factorAEntry n i j|) = 25 / 49 := by
                rw [Finset.sum_insert (by simp),
                    Finset.sum_insert (by simp [hfin _ _ _ _ (by omega : 1 ≠ 2),
                      hfin _ _ _ _ (by omega : 1 ≠ 4)]),
                    Finset.sum_insert (by simp [hfin _ _ _ _ (by omega : 2 ≠ 4)]),
                    Finset.sum_singleton]
                simp [factorAEntry, factorALeft, h3]; norm_num
              linarith
            · have hi3 : ¬ i.val ≤ 3 := by omega
              have hir : ¬ n ≤ i.val + 3 := by omega
              have hle := off_on i {⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} (by
                intro j hj hS
                simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
                have hje : j.val ≠ i.val := fun h => hj (Fin.ext h)
                have hjm : j.val + 1 ≠ i.val := fun h => hS.1 (Fin.ext (by dsimp only; omega))
                have hjp : j.val ≠ i.val + 1 := fun h => hS.2 (Fin.ext h)
                simp [factorAEntry, hi3, hir, hje, hjm, hjp])
              have hdiag : factorAEntry n i i = 8 / 6 := by simp [factorAEntry, hi3, hir]
              have hsum : (∑ j ∈ ({⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} :
                  Finset (Fin (n + 1))), |factorAEntry n i j|) = 2 / 6 := by
                rw [Finset.sum_insert (by simp [hfin _ _ _ _ (by omega : i.val - 1 ≠ i.val + 1)]),
                    Finset.sum_singleton]
                have h1 : i.val - 1 ≠ i.val := by omega
                have h2 : i.val - 1 + 1 = i.val := by omega
                simp [factorAEntry, hi3, hir, h1, h2]; norm_num
              linarith
    intro i
    by_cases hi : i.val ≤ n - 4
    · exact hrow_left i hi
    · let im : Fin (n + 1) := ⟨n - i.val, by omega⟩
      have hm := hrow_left im (by dsimp [im]; omega)
      have hdiag_eq : factorAEntry n im im = factorAEntry n i i := hsym i i
      have hsum_eq : (∑ j ∈ Finset.univ.erase i, |factorAEntry n i j|) =
          ∑ j ∈ Finset.univ.erase im, |factorAEntry n im j| := by
        rw [hmirror_erase i]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 := hsym i ⟨n - j.val, by omega⟩
        have h2 : (⟨n - (⟨n - j.val, by omega⟩ : Fin (n + 1)).val, by omega⟩ : Fin (n + 1)) = j :=
          Fin.ext (by dsimp only; omega)
        rw [h2] at h1
        exact congrArg abs h1.symm
      rw [hdiag_eq, ← hsum_eq] at hm
      exact hm
  -- 3. Exact column diagonal dominance >= 1/5 on every column j (including n = 8 center j = 4!).
  have hcol_dom : ∀ j : Fin (n + 1),
      (1 / 5 : ℝ) ≤ factorAEntry n j j - ∑ i ∈ Finset.univ.erase j, |factorAEntry n i j| := by
    intro j
    have hfin : ∀ a b : ℕ, (ha : a < n + 1) → (hb : b < n + 1) → a ≠ b →
        (⟨a, ha⟩ : Fin (n + 1)) ≠ ⟨b, hb⟩ := fun _ _ _ _ hab h => hab (congrArg Fin.val h)
    have off_col : ∀ (k : Fin (n + 1)) (S : Finset (Fin (n + 1))),
        (∀ i ∈ Finset.univ.erase k, i ∉ S → |factorAEntry n i k| = 0) →
        (∑ i ∈ Finset.univ.erase k, |factorAEntry n i k|) ≤ ∑ i ∈ S, |factorAEntry n i k| := by
      intro k S hzero
      calc
        (∑ i ∈ Finset.univ.erase k, |factorAEntry n i k|)
            = ∑ i ∈ (Finset.univ.erase k) ∩ S, |factorAEntry n i k| := by
              symm
              refine Finset.sum_subset Finset.inter_subset_left fun i hi hnot => ?_
              exact hzero i hi fun hS => hnot (Finset.mem_inter.mpr ⟨hi, hS⟩)
        _ ≤ ∑ i ∈ S, |factorAEntry n i k| :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => abs_nonneg _
    -- Prove for k.val <= n - 4, then mirror symmetry covers k >= n - 3.
    have hleft_half : ∀ k : Fin (n + 1), k.val ≤ n - 4 →
        (1 / 5 : ℝ) ≤ factorAEntry n k k - ∑ i ∈ Finset.univ.erase k, |factorAEntry n i k| := by
      intro k hk_hi
      by_cases h0 : k.val = 0
      · have hle := off_col k {⟨3, by omega⟩} (by
          intro i hi hS
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
          simp only [Finset.mem_singleton] at hS
          have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext (by omega))
          have hi3 : i.val ≠ 3 := fun h => hS (Fin.ext h)
          by_cases hle3 : i.val ≤ 3
          · have h12 : i.val = 1 ∨ i.val = 2 := by omega
            rcases h12 with h12 | h12 <;> simp [factorAEntry, factorALeft, h12, h0]
          · by_cases hir : n ≤ i.val + 3
            · have hge5 : 5 ≤ n - k.val := by omega
              simp [factorAEntry, hle3, hir, factorALeft_eq_zero_of_col_ge5 _ _ hge5]
            · have ha : k.val ≠ i.val := by omega
              have hb : k.val + 1 ≠ i.val := by omega
              have hc : k.val ≠ i.val + 1 := by omega
              simp [factorAEntry, hle3, hir, ha, hb, hc])
        have hdiag : factorAEntry n k k = 28 / 17 := by simp [factorAEntry, factorALeft, h0]
        have hsum : (∑ i ∈ ({⟨3, by omega⟩} : Finset (Fin (n + 1))), |factorAEntry n i k|) = 4 / 49 := by
          simp [factorAEntry, factorALeft, h0]; norm_num
        linarith
      · by_cases h1 : k.val = 1
        · have hle := off_col k {⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} (by
            intro i hi hS
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
            have hi1 : i.val ≠ 1 := fun h => hi (Fin.ext (by omega))
            have hi0 : i.val ≠ 0 := fun h => hS.1 (Fin.ext h)
            have hi2 : i.val ≠ 2 := fun h => hS.2.1 (Fin.ext h)
            have hi3 : i.val ≠ 3 := fun h => hS.2.2 (Fin.ext h)
            have hle3 : ¬ i.val ≤ 3 := by omega
            by_cases hir : n ≤ i.val + 3
            · have hge5 : 5 ≤ n - k.val := by omega
              simp [factorAEntry, hle3, hir, factorALeft_eq_zero_of_col_ge5 _ _ hge5]
            · have ha : k.val ≠ i.val := by omega
              have hb : k.val + 1 ≠ i.val := by omega
              have hc : k.val ≠ i.val + 1 := by omega
              simp [factorAEntry, hle3, hir, ha, hb, hc])
          have hdiag : factorAEntry n k k = 1 := by simp [factorAEntry, factorALeft, h1]
          have hsum : (∑ i ∈ ({⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin (n + 1))),
              |factorAEntry n i k|) = 8 / 17 + 8 / 43 + 5 / 49 := by
            rw [Finset.sum_insert (by simp),
                Finset.sum_insert (by simp [hfin _ _ _ _ (by omega : 2 ≠ 3)]),
                Finset.sum_singleton]
            simp [factorAEntry, factorALeft, h1]; norm_num
          linarith
        · by_cases h2 : k.val = 2
          · have hle := off_col k {⟨0, by omega⟩, ⟨3, by omega⟩} (by
              intro i hi hS
              simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
              have hi2 : i.val ≠ 2 := fun h => hi (Fin.ext (by omega))
              have hi0 : i.val ≠ 0 := fun h => hS.1 (Fin.ext h)
              have hi3 : i.val ≠ 3 := fun h => hS.2 (Fin.ext h)
              by_cases hle3 : i.val ≤ 3
              · have hi1 : i.val = 1 := by omega
                simp [factorAEntry, factorALeft, hi1, h2]
              · by_cases hir : n ≤ i.val + 3
                · have hge5 : 5 ≤ n - k.val := by omega
                  simp [factorAEntry, hle3, hir, factorALeft_eq_zero_of_col_ge5 _ _ hge5]
                · have ha : k.val ≠ i.val := by omega
                  have hb : k.val + 1 ≠ i.val := by omega
                  have hc : k.val ≠ i.val + 1 := by omega
                  simp [factorAEntry, hle3, hir, ha, hb, hc])
            have hdiag : factorAEntry n k k = 59 / 43 := by simp [factorAEntry, factorALeft, h2]
            have hsum : (∑ i ∈ ({⟨0, by omega⟩, ⟨3, by omega⟩} : Finset (Fin (n + 1))),
                |factorAEntry n i k|) = 3 / 17 + 8 / 49 := by
              rw [Finset.sum_insert (by simp), Finset.sum_singleton]
              simp [factorAEntry, factorALeft, h2]; norm_num
            linarith
          · by_cases h3 : k.val = 3
            · have hle := off_col k {⟨2, by omega⟩, ⟨4, by omega⟩} (by
                intro i hi hS
                simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
                have hi3 : i.val ≠ 3 := fun h => hi (Fin.ext (by omega))
                have hi2 : i.val ≠ 2 := fun h => hS.1 (Fin.ext h)
                have hi4 : i.val ≠ 4 := fun h => hS.2 (Fin.ext h)
                by_cases hle3 : i.val ≤ 3
                · have h01 : i.val = 0 ∨ i.val = 1 := by omega
                  rcases h01 with h01 | h01 <;> simp [factorAEntry, factorALeft, h01, h3]
                · by_cases hir : n ≤ i.val + 3
                  · have hge5 : 5 ≤ n - k.val := by omega
                    simp [factorAEntry, hle3, hir, factorALeft_eq_zero_of_col_ge5 _ _ hge5]
                  · have ha : k.val ≠ i.val := by omega
                    have hb : k.val + 1 ≠ i.val := by omega
                    have hc : k.val ≠ i.val + 1 := by omega
                    simp [factorAEntry, hle3, hir, ha, hb, hc])
              have hdiag : factorAEntry n k k = 64 / 49 := by simp [factorAEntry, factorALeft, h3]
              have hsum : (∑ i ∈ ({⟨2, by omega⟩, ⟨4, by omega⟩} : Finset (Fin (n + 1))),
                  |factorAEntry n i k|) = 8 / 43 + 1 / 6 := by
                rw [Finset.sum_insert (by simp [hfin _ _ _ _ (by omega : 2 ≠ 4)]), Finset.sum_singleton]
                have h4r : ¬ n ≤ 4 + 3 := by omega
                simp [factorAEntry, factorALeft, h3, h4r]; norm_num
              linarith
            · -- Interior column 4 <= k.val <= n - 4: off-diagonals sit strictly at k - 1 and k + 1,
              -- each having magnitude <= 1/6 (since 8/49 < 1/6, covering BOTH n = 8 center k = 4
              -- with two 8/49 entries AND n >= 9 with 8/49 + 1/6 or 1/6 + 1/6).
              have hk3 : ¬ k.val ≤ 3 := by omega
              have hkr : ¬ n ≤ k.val + 3 := by omega
              have hle := off_col k {⟨k.val - 1, by omega⟩, ⟨k.val + 1, by omega⟩} (by
                intro i hi hS
                simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
                have hik : i.val ≠ k.val := fun h => hi (Fin.ext h)
                have him : i.val ≠ k.val - 1 := fun h => hS.1 (Fin.ext (by dsimp only; omega))
                have hip : i.val ≠ k.val + 1 := fun h => hS.2 (Fin.ext (by dsimp only; omega))
                by_cases hle3 : i.val ≤ 3
                · by_cases hk4 : k.val = 4
                  · have hle2 : i.val ≤ 2 := by omega
                    simp [factorAEntry, hle3, hk4, factorALeft_eq_zero_of_row_le2_col4 _ hle2]
                  · have hge5 : 5 ≤ k.val := by omega
                    simp [factorAEntry, hle3, factorALeft_eq_zero_of_col_ge5 _ _ hge5]
                · by_cases hir : n ≤ i.val + 3
                  · by_cases hkn4 : n - k.val = 4
                    · have hle2 : n - i.val ≤ 2 := by omega
                      simp [factorAEntry, hle3, hir, hkn4, factorALeft_eq_zero_of_row_le2_col4 _ hle2]
                    · have hge5 : 5 ≤ n - k.val := by omega
                      simp [factorAEntry, hle3, hir, factorALeft_eq_zero_of_col_ge5 _ _ hge5]
                  · have ha : k.val ≠ i.val := by omega
                    have hb : k.val + 1 ≠ i.val := by omega
                    have hc : k.val ≠ i.val + 1 := by omega
                    simp [factorAEntry, hle3, hir, ha, hb, hc])
              have hdiag : factorAEntry n k k = 8 / 6 := by simp [factorAEntry, hk3, hkr]
              have hbound_entry : ∀ i : Fin (n + 1), i ≠ k → |factorAEntry n i k| ≤ 1 / 6 := by
                intro i hik
                have hval : i.val ≠ k.val := fun h => hik (Fin.ext h)
                by_cases hle3 : i.val ≤ 3
                · by_cases hk4 : k.val = 4
                  · rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3) with
                      h | h | h | h <;> (simp [factorAEntry, factorALeft, h, hk4]; try norm_num)
                  · have hge5 : 5 ≤ k.val := by omega
                    simp [factorAEntry, hle3, factorALeft_eq_zero_of_col_ge5 _ _ hge5]
                · by_cases hir : n ≤ i.val + 3
                  · by_cases hkn4 : n - k.val = 4
                    · rcases (by omega : n - i.val = 0 ∨ n - i.val = 1 ∨ n - i.val = 2 ∨ n - i.val = 3) with
                        h | h | h | h <;> (simp [factorAEntry, factorALeft, hle3, hir, h, hkn4]; try norm_num)
                    · have hge5 : 5 ≤ n - k.val := by omega
                      simp [factorAEntry, hle3, hir, factorALeft_eq_zero_of_col_ge5 _ _ hge5]
                  · by_cases hadj : k.val + 1 = i.val ∨ k.val = i.val + 1
                    · simp [factorAEntry, hle3, hir, Ne.symm hval, hadj]; norm_num
                    · simp [factorAEntry, hle3, hir, Ne.symm hval, hadj]
              have hsum_le : (∑ i ∈ ({⟨k.val - 1, by omega⟩, ⟨k.val + 1, by omega⟩} :
                  Finset (Fin (n + 1))), |factorAEntry n i k|) ≤ 1 / 6 + 1 / 6 := by
                rw [Finset.sum_insert (by simp [hfin _ _ _ _ (by omega : k.val - 1 ≠ k.val + 1)]),
                    Finset.sum_singleton]
                have h1 := hbound_entry ⟨k.val - 1, by omega⟩ (fun h => by
                  have := congrArg Fin.val h; dsimp at this; omega)
                have h2 := hbound_entry ⟨k.val + 1, by omega⟩ (fun h => by
                  have := congrArg Fin.val h; dsimp at this; omega)
                linarith
              linarith
    by_cases hj : j.val ≤ n - 4
    · exact hleft_half j hj
    · -- Mirror j -> n - j (which has (n - j).val <= 3 <= n - 4).
      let jm : Fin (n + 1) := ⟨n - j.val, by omega⟩
      have hjm_le : jm.val ≤ n - 4 := by dsimp [jm]; omega
      have hm := hleft_half jm hjm_le
      have hdiag_eq : factorAEntry n jm jm = factorAEntry n j j := hsym j j
      have hsum_eq : (∑ i ∈ Finset.univ.erase j, |factorAEntry n i j|) =
          ∑ i ∈ Finset.univ.erase jm, |factorAEntry n i jm| := by
        rw [hmirror_erase j]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 := hsym ⟨n - i.val, by omega⟩ j
        have h2 : (⟨n - (⟨n - i.val, by omega⟩ : Fin (n + 1)).val, by omega⟩ : Fin (n + 1)) = i :=
          Fin.ext (by dsimp only; omega)
        rw [h2] at h1
        exact congrArg abs h1.symm
      rw [hdiag_eq, ← hsum_eq] at hm
      exact hm
  -- 4. Derive assembled quadratic-form coercivity u^T A u >= (2/5) ||u||^2 directly from row & col dominance.
  have hcoerc : (2 / 5 : ℝ) * (∑ i : Fin (n + 1), (u i) ^ 2) ≤
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), u i * factorAEntry n i j * u j := by
    have hsplit : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), u i * factorAEntry n i j * u j) =
        (∑ i : Fin (n + 1), factorAEntry n i i * (u i) ^ 2) +
        (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, u i * factorAEntry n i j * u j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    have hoff_bound :
        -(1 / 2 : ℝ) * (∑ i : Fin (n + 1), (∑ j ∈ Finset.univ.erase i, |factorAEntry n i j|) * (u i) ^ 2) -
        (1 / 2 : ℝ) * (∑ j : Fin (n + 1), (∑ i ∈ Finset.univ.erase j, |factorAEntry n i j|) * (u j) ^ 2) ≤
        ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, u i * factorAEntry n i j * u j := by
      -- For every (i, j), u_i * A_{ij} * u_j >= -(|A_{ij}| / 2) * (u_i^2 + u_j^2).
      have hterm : ∀ i : Fin (n + 1), ∀ j ∈ Finset.univ.erase i,
          -(|factorAEntry n i j| / 2) * ((u i) ^ 2 + (u j) ^ 2) ≤ u i * factorAEntry n i j * u j := by
        intro i j _
        have h1 : -( |factorAEntry n i j| * |u i * u j| ) ≤ factorAEntry n i j * (u i * u j) := by
          have := neg_abs_le (factorAEntry n i j * (u i * u j))
          rwa [abs_mul] at this
        have h2 : 2 * |u i * u j| ≤ (u i) ^ 2 + (u j) ^ 2 := by
          rw [abs_mul]
          have hsq : 0 ≤ (|u i| - |u j|) ^ 2 := sq_nonneg _
          have hu1 : |u i| ^ 2 = (u i) ^ 2 := sq_abs _
          have hu2 : |u j| ^ 2 = (u j) ^ 2 := sq_abs _
          nlinarith
        have h3 : |factorAEntry n i j| * |u i * u j| ≤ (|factorAEntry n i j| / 2) * ((u i) ^ 2 + (u j) ^ 2) := by
          have := mul_le_mul_of_nonneg_left h2 (abs_nonneg (factorAEntry n i j))
          linarith
        linarith
      have hsum_le :
          (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i,
            -(|factorAEntry n i j| / 2) * ((u i) ^ 2 + (u j) ^ 2)) ≤
          ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, u i * factorAEntry n i j * u j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hterm i j hj
      have hrew :
          (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i,
            -(|factorAEntry n i j| / 2) * ((u i) ^ 2 + (u j) ^ 2)) =
          -(1 / 2 : ℝ) * (∑ i : Fin (n + 1), (∑ j ∈ Finset.univ.erase i, |factorAEntry n i j|) * (u i) ^ 2) -
          (1 / 2 : ℝ) * (∑ j : Fin (n + 1), (∑ i ∈ Finset.univ.erase j, |factorAEntry n i j|) * (u j) ^ 2) := by
        have hbreak :
            (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i,
              -(|factorAEntry n i j| / 2) * ((u i) ^ 2 + (u j) ^ 2)) =
            -(1 / 2 : ℝ) * (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, |factorAEntry n i j| * (u i) ^ 2) -
            (1 / 2 : ℝ) * (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, |factorAEntry n i j| * (u j) ^ 2) := by
          rw [sub_eq_add_neg, ← neg_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hbreak]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
        · congr 1
          -- Swap ∑ i, ∑ j ∈ erase i  =  ∑ j, ∑ i ∈ erase j by passing through indicator on univ × univ.
          have hswap :
              (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, |factorAEntry n i j| * (u j) ^ 2) =
              ∑ j : Fin (n + 1), ∑ i ∈ Finset.univ.erase j, |factorAEntry n i j| * (u j) ^ 2 := by
            have hL : (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, |factorAEntry n i j| * (u j) ^ 2) =
                ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if j = i then 0 else |factorAEntry n i j| * (u j) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl, zero_add]
              refine Finset.sum_congr rfl fun j hj => by
                rw [if_neg (Finset.mem_erase.mp hj).1]
            have hR : (∑ j : Fin (n + 1), ∑ i ∈ Finset.univ.erase j, |factorAEntry n i j| * (u j) ^ 2) =
                ∑ j : Fin (n + 1), ∑ i : Fin (n + 1), if j = i then 0 else |factorAEntry n i j| * (u j) ^ 2 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), if_pos rfl, zero_add]
              refine Finset.sum_congr rfl fun i hi => by
                rw [if_neg (Ne.symm (Finset.mem_erase.mp hi).1)]
            rw [hL, hR, Finset.sum_comm]
          rw [hswap]
          refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      linarith
    have hdiag_comb :
        (2 / 5 : ℝ) * (∑ i : Fin (n + 1), (u i) ^ 2) ≤
        (∑ i : Fin (n + 1), factorAEntry n i i * (u i) ^ 2) -
        (1 / 2 : ℝ) * (∑ i : Fin (n + 1), (∑ j ∈ Finset.univ.erase i, |factorAEntry n i j|) * (u i) ^ 2) -
        (1 / 2 : ℝ) * (∑ i : Fin (n + 1), (∑ j ∈ Finset.univ.erase i, |factorAEntry n j i|) * (u i) ^ 2) := by
      have hcomb :
          (∑ i : Fin (n + 1), factorAEntry n i i * (u i) ^ 2) -
          (1 / 2 : ℝ) * (∑ i : Fin (n + 1), (∑ j ∈ Finset.univ.erase i, |factorAEntry n i j|) * (u i) ^ 2) -
          (1 / 2 : ℝ) * (∑ i : Fin (n + 1), (∑ j ∈ Finset.univ.erase i, |factorAEntry n j i|) * (u i) ^ 2) =
          ∑ i : Fin (n + 1),
            (factorAEntry n i i - (1 / 2) * (∑ j ∈ Finset.univ.erase i, |factorAEntry n i j|) -
              (1 / 2) * (∑ j ∈ Finset.univ.erase i, |factorAEntry n j i|)) * (u i) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hcomb, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hr := hrow_dom i
      have hc := hcol_dom i
      have hcoeff : (2 / 5 : ℝ) ≤ factorAEntry n i i -
          (1 / 2) * (∑ j ∈ Finset.univ.erase i, |factorAEntry n i j|) -
          (1 / 2) * (∑ j ∈ Finset.univ.erase i, |factorAEntry n j i|) := by linarith
      exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (u i))
    linarith
  exact ⟨hfact, hrow_dom, hcol_dom, hcoerc⟩

/-- Discrete 1D free-slip MAC gradient on `n` pressure cells and `n - 1` interior velocity faces:
`(G p)_j = (p_{j+1} - p_j) / h` (`j : Fin (n - 1)`). -/
noncomputable def macGrad1D (n : ℕ) (h : ℝ) (p : Fin n → ℝ) (j : Fin (n - 1)) : ℝ :=
  (p ⟨j.val + 1, by omega⟩ - p ⟨j.val, by omega⟩) / h

/-- Discrete 1D free-slip MAC divergence on `n - 1` interior faces (`u_{-1} = u_{n-1} = 0` at walls):
`(D u)_0 = u_0 / h`, `(D u)_{n-1} = -u_{n-2} / h`, `(D u)_i = (u_i - u_{i-1}) / h` for interior `i`. -/
noncomputable def macDiv1D (n : ℕ) (hn : 2 ≤ n) (h : ℝ) (u : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  if h0 : i.val = 0 then u ⟨0, by omega⟩ / h
  else if hl : i.val = n - 1 then -u ⟨n - 2, by omega⟩ / h
  else (u ⟨i.val, by omega⟩ - u ⟨i.val - 1, by omega⟩) / h

/-- discrete 1D free-slip MAC operator adjointness and all-`n` Neumann Poincaré spectral gap:
For EVERY `n >= 2`, grid spacing `h > 0` (domain length `L = n * h`), pressure `p : Fin n → ℝ`,
and interior face velocity `u : Fin (n - 1) → ℝ`:
1. Exact discrete free-slip adjointness `⟨G p, u⟩ = -⟨p, D u⟩` (so `L_MAC = -D G` is symmetric PSD
   with quadratic form `⟨p, L_MAC p⟩ = ∑ j, (macGrad1D n h p j)^2`).
2. For EVERY mean-zero pressure (`∑ i, p i = 0`), exact discrete Neumann Poincaré spectral gap
   `(2 / L^2) * ∑ i, (p i)^2 ≤ ∑ j, (macGrad1D n h p j)^2` (hence `>= 1 / L^2`). -/
theorem free_slip_mac_1d_adjoint_and_poincare
    (n : ℕ) (hn : 2 ≤ n) (h : ℝ) (hh : 0 < h)
    (p : Fin n → ℝ) (u : Fin (n - 1) → ℝ) :
    ((∑ j : Fin (n - 1), macGrad1D n h p j * u j) =
      -(∑ i : Fin n, p i * macDiv1D n hn h u i)) ∧
    ((∑ i : Fin n, p i) = 0 →
      (2 / ((n : ℝ) * h) ^ 2) * (∑ i : Fin n, (p i) ^ 2) ≤
        ∑ j : Fin (n - 1), (macGrad1D n h p j) ^ 2) := by
  have hhne : h ≠ 0 := ne_of_gt hh
  refine ⟨?_, ?_⟩
  · -- 1. Discrete integration by parts on free-slip MAC faces.
    have hsplit_g : (∑ j : Fin (n - 1), macGrad1D n h p j * u j) =
        (∑ j : Fin (n - 1), p ⟨j.val + 1, by omega⟩ * (u j / h)) -
        (∑ j : Fin (n - 1), p ⟨j.val, by omega⟩ * (u j / h)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [macGrad1D]; ring
    have hdiv_sum : (∑ i : Fin n, p i * macDiv1D n hn h u i) =
        (∑ j : Fin (n - 1), p ⟨j.val, by omega⟩ * (u j / h)) -
        (∑ j : Fin (n - 1), p ⟨j.val + 1, by omega⟩ * (u j / h)) := by
      -- Split macDiv1D into positive right-face term (0 <= i <= n - 2) minus left-face term (1 <= i <= n - 1).
      have hterm : ∀ i : Fin n, p i * macDiv1D n hn h u i =
          (if hi : i.val < n - 1 then p i * (u ⟨i.val, hi⟩ / h) else 0) -
          (if hi : 0 < i.val then p i * (u ⟨i.val - 1, by omega⟩ / h) else 0) := by
        intro i
        unfold macDiv1D
        by_cases h0 : i.val = 0
        · have hlt : i.val < n - 1 := by omega
          have hgt : ¬ 0 < i.val := by omega
          rw [dif_pos h0, dif_pos hlt, dif_neg hgt]
          have heq : (⟨i.val, hlt⟩ : Fin (n - 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [heq]; ring
        · by_cases hl : i.val = n - 1
          · have hlt : ¬ i.val < n - 1 := by omega
            have hgt : 0 < i.val := by omega
            rw [dif_neg h0, dif_pos hl, dif_neg hlt, dif_pos hgt]
            have heq : (⟨i.val - 1, by omega⟩ : Fin (n - 1)) = ⟨n - 2, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [heq]; ring
          · have hlt : i.val < n - 1 := by omega
            have hgt : 0 < i.val := by omega
            rw [dif_neg h0, dif_neg hl, dif_pos hlt, dif_pos hgt]; ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib]
      congr 1
      · have hfilt : (∑ i : Fin n, if hi : i.val < n - 1 then p i * (u ⟨i.val, hi⟩ / h) else 0) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < n - 1),
              if hi : i.val < n - 1 then p i * (u ⟨i.val, hi⟩ / h) else 0 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
          have hnot : ¬ i.val < n - 1 := by simpa using hi
          rw [dif_neg hnot]
        rw [hfilt]; symm
        refine Finset.sum_nbij (fun j : Fin (n - 1) => (⟨j.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
        · intro j _; simp [j.isLt]
        · intro a _ b _ hab; have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext hv
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨⟨i.val, hi⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
        · intro j _; rw [dif_pos j.isLt]
      · have hfilt : (∑ i : Fin n, if hi : 0 < i.val then p i * (u ⟨i.val - 1, by omega⟩ / h) else 0) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < i.val),
              if hi : 0 < i.val then p i * (u ⟨i.val - 1, by omega⟩ / h) else 0 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
          have hnot : ¬ 0 < i.val := by simpa using hi
          rw [dif_neg hnot]
        rw [hfilt]; symm
        refine Finset.sum_nbij (fun j : Fin (n - 1) => (⟨j.val + 1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
        · intro j _; simp
        · intro a _ b _ hab
          have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨⟨i.val - 1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
            Fin.ext (by dsimp only; omega)⟩
        · intro j _; rw [dif_pos (by dsimp only; omega)]
          have heq : (⟨j.val + 1 - 1, by omega⟩ : Fin (n - 1)) = j := Fin.ext (by dsimp only; omega)
          rw [heq]
    rw [hsplit_g, hdiv_sum]; ring
  · -- 2. Exact discrete Neumann Poincaré gap via pairwise telescoping + Cauchy-Schwarz.
    intro hmean
    -- Pairwise difference sum identity: ∑ a, ∑ b, (p a - p b)^2 = 2 * n * ∑ i, (p i)^2.
    have hpair : (∑ a : Fin n, ∑ b : Fin n, (p a - p b) ^ 2) =
        2 * (n : ℝ) * (∑ i : Fin n, (p i) ^ 2) := by
      have hexp : ∀ a b : Fin n, (p a - p b) ^ 2 = (p a) ^ 2 - 2 * (p a * p b) + (p b) ^ 2 :=
        fun _ _ => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
        hmean]
      ring
    -- Elementary Cauchy-Schwarz on any Finset S: (∑ j ∈ S, f j)^2 <= S.card * ∑ j ∈ S, (f j)^2.
    have hcs : ∀ (S : Finset (Fin (n - 1))) (f : Fin (n - 1) → ℝ),
        (∑ j ∈ S, f j) ^ 2 ≤ (S.card : ℝ) * (∑ j ∈ S, (f j) ^ 2) := by
      intro S f
      have hnn : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hid : (∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2) =
          2 * (S.card : ℝ) * (∑ x ∈ S, (f x) ^ 2) - 2 * (∑ x ∈ S, f x) ^ 2 := by
        have h1 : ∀ x y, (f x - f y) ^ 2 = (f x) ^ 2 - 2 * (f x * f y) + (f y) ^ 2 :=
          fun _ _ => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      linarith
    -- Telescoping: for any a.val <= b.val, p b - p a = ∑ j ∈ filter (a <= j < b), (p(j+1) - p(j)).
    have htele : ∀ (d : ℕ) (a b : Fin n), b.val = a.val + d →
        p b - p a = ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => a.val ≤ j.val ∧ j.val < b.val),
          (p ⟨j.val + 1, by omega⟩ - p ⟨j.val, by omega⟩) := by
      intro d
      induction d with
      | zero =>
        intro a b hab
        have hba : b = a := Fin.ext (by omega)
        have hemp : Finset.univ.filter (fun j : Fin (n - 1) => a.val ≤ j.val ∧ j.val < b.val) = ∅ := by
          ext j; simp; omega
        rw [hemp, hba, Finset.sum_empty, sub_self]
      | succ d ih =>
        intro a b hab
        have hblt := b.isLt
        let bm : Fin n := ⟨a.val + d, by omega⟩
        have hprev := ih a bm rfl
        let last : Fin (n - 1) := ⟨a.val + d, by omega⟩
        have hflt : Finset.univ.filter (fun j : Fin (n - 1) => a.val ≤ j.val ∧ j.val < b.val) =
            insert last (Finset.univ.filter (fun j : Fin (n - 1) => a.val ≤ j.val ∧ j.val < bm.val)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          dsimp [bm, last]
          omega
        have hnot : last ∉ Finset.univ.filter (fun j : Fin (n - 1) => a.val ≤ j.val ∧ j.val < bm.val) := by
          simp [bm, last]
        rw [hflt, Finset.sum_insert hnot, ← hprev]
        have heq1 : (⟨last.val + 1, by omega⟩ : Fin n) = b := Fin.ext (by dsimp [last]; omega)
        have heq2 : (⟨last.val, by omega⟩ : Fin n) = bm := Fin.ext (by dsimp [last, bm])
        rw [heq1, heq2]; ring
    -- Bound every (p a - p b)^2 <= n * ∑ j, (p(j+1) - p(j))^2.
    have hstep_sq : ∀ a b : Fin n,
        (p a - p b) ^ 2 ≤ (n : ℝ) * ∑ j : Fin (n - 1),
          (p ⟨j.val + 1, by omega⟩ - p ⟨j.val, by omega⟩) ^ 2 := by
      have hord : ∀ x y : Fin n, x.val ≤ y.val →
          (p y - p x) ^ 2 ≤ (n : ℝ) * ∑ j : Fin (n - 1),
            (p ⟨j.val + 1, by omega⟩ - p ⟨j.val, by omega⟩) ^ 2 := by
        intro x y hxy
        let S := Finset.univ.filter (fun j : Fin (n - 1) => x.val ≤ j.val ∧ j.val < y.val)
        have ht := htele (y.val - x.val) x y (by omega)
        rw [ht]
        have h1 := hcs S (fun j => p ⟨j.val + 1, by omega⟩ - p ⟨j.val, by omega⟩)
        have hcard : (S.card : ℝ) ≤ (n : ℝ) := by
          have hc : S.card ≤ n - 1 := by
            calc S.card ≤ (Finset.univ : Finset (Fin (n - 1))).card := Finset.card_le_univ S
              _ = n - 1 := Fintype.card_fin (n - 1)
          exact_mod_cast (le_trans hc (Nat.sub_le n 1))
        have hsum_le : (∑ j ∈ S, (p ⟨j.val + 1, by omega⟩ - p ⟨j.val, by omega⟩) ^ 2) ≤
            ∑ j : Fin (n - 1), (p ⟨j.val + 1, by omega⟩ - p ⟨j.val, by omega⟩) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        have hsum_nn : 0 ≤ ∑ j ∈ S, (p ⟨j.val + 1, by omega⟩ - p ⟨j.val, by omega⟩) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        calc
          (∑ j ∈ S, (p ⟨j.val + 1, by omega⟩ - p ⟨j.val, by omega⟩)) ^ 2
              ≤ (S.card : ℝ) * ∑ j ∈ S, (p ⟨j.val + 1, by omega⟩ - p ⟨j.val, by omega⟩) ^ 2 := h1
          _ ≤ (n : ℝ) * ∑ j ∈ S, (p ⟨j.val + 1, by omega⟩ - p ⟨j.val, by omega⟩) ^ 2 :=
                mul_le_mul_of_nonneg_right hcard hsum_nn
          _ ≤ (n : ℝ) * ∑ j : Fin (n - 1), (p ⟨j.val + 1, by omega⟩ - p ⟨j.val, by omega⟩) ^ 2 :=
                mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg n)
      intro a b
      rcases le_total a.val b.val with hab | hba
      · have heq : (p a - p b) ^ 2 = (p b - p a) ^ 2 := by ring
        rw [heq]; exact hord a b hab
      · exact hord b a hba
    have htotal : 2 * (n : ℝ) * (∑ i : Fin n, (p i) ^ 2) ≤
        (n : ℝ) ^ 3 * ∑ j : Fin (n - 1), (p ⟨j.val + 1, by omega⟩ - p ⟨j.val, by omega⟩) ^ 2 := by
      calc
        2 * (n : ℝ) * (∑ i : Fin n, (p i) ^ 2)
            = ∑ a : Fin n, ∑ b : Fin n, (p a - p b) ^ 2 := hpair.symm
        _ ≤ ∑ _a : Fin n, ∑ _b : Fin n,
              (n : ℝ) * ∑ j : Fin (n - 1), (p ⟨j.val + 1, by omega⟩ - p ⟨j.val, by omega⟩) ^ 2 :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hstep_sq a b
        _ = (n : ℝ) ^ 3 * ∑ j : Fin (n - 1), (p ⟨j.val + 1, by omega⟩ - p ⟨j.val, by omega⟩) ^ 2 := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    have hgrad_eq : (∑ j : Fin (n - 1), (macGrad1D n h p j) ^ 2) =
        (∑ j : Fin (n - 1), (p ⟨j.val + 1, by omega⟩ - p ⟨j.val, by omega⟩) ^ 2) / h ^ 2 := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [macGrad1D]; rw [div_pow, div_eq_mul_inv]
    rw [hgrad_eq]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hden_pos : 0 < ((n : ℝ) * h) ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hden_pos (sq_pos_of_pos hh)]
    nlinarith [htotal, sq_pos_of_pos hh, hn_pos]

/-- conditional pressure-stabilization sign law, fourth-order narrow-minus-wide interior
symbol identity, and conditional modal Schur-complement lower bound:
1. Conditional sign law: given `u_dot = -G p + r`, adjoint `⟨G p, u⟩ = -⟨p, B u⟩`, and nonnegative
   penalty pairing `⟨p, q⟩ >= 0` (boundary-completed penalty coercivity is a caller premise),
   `B u + q = 0` yields `⟨u_dot, u⟩ <= ⟨r, u⟩` whereas `B u - q = 0` yields `⟨u_dot, u⟩ >= ⟨r, u⟩`.
2. Fourth-order centered narrow-minus-wide interior symbol equals `(32 y^3 + 16 y^4) / (9 h^2)`.
3. Conditional modal Schur bound: given `p 0 = 0` and mode weights `mu i >= 1 / Lmax^2` for `i ≠ 0`,
   `∑ (mu i / (1 + mu i)) (p i)^2 >= (1 / (1 + Lmax^2)) ∑ (p i)^2`. (The separate 1D Neumann
   Poincaré bound is in `free_slip_mac_1d_adjoint_and_poincare`; multi-dimensional MAC
   operator equivalence to the native velocity norm is outside this theorem.) -/
theorem conditional_sign_law_and_modal_schur_bound
    {m k : ℕ} (hk : 0 < k)
    (u u_dot r Gp : Fin m → ℝ) (p q Bu : Fin k → ℝ)
    (hadj : (∑ a : Fin m, Gp a * u a) = -(∑ b : Fin k, p b * Bu b))
    (hmom : ∀ a : Fin m, u_dot a = -Gp a + r a)
    (hpKp : 0 ≤ ∑ b : Fin k, p b * q b)
    (y h Lmax : ℝ) (hh : h ≠ 0) (hL : 0 < Lmax)
    (mu : Fin k → ℝ) (hp0 : p ⟨0, hk⟩ = 0)
    (hmu : ∀ i : Fin k, i ≠ ⟨0, hk⟩ → 1 / Lmax ^ 2 ≤ mu i) :
    ((∀ b : Fin k, Bu b + q b = 0) →
      (∑ a : Fin m, u_dot a * u a) = -(∑ b : Fin k, p b * q b) + (∑ a : Fin m, r a * u a) ∧
      (∑ a : Fin m, u_dot a * u a) ≤ ∑ a : Fin m, r a * u a) ∧
    ((∀ b : Fin k, Bu b - q b = 0) →
      (∑ a : Fin m, u_dot a * u a) = (∑ b : Fin k, p b * q b) + (∑ a : Fin m, r a * u a) ∧
      (∑ a : Fin m, r a * u a) ≤ ∑ a : Fin m, u_dot a * u a) ∧
    (4 * y * (1 + y / 3) / h ^ 2 - 4 * y * (1 - y) * (1 + 2 * y / 3) ^ 2 / h ^ 2 =
      (32 * y ^ 3 + 16 * y ^ 4) / (9 * h ^ 2)) ∧
    ((1 / (1 + Lmax ^ 2)) * (∑ i : Fin k, (p i) ^ 2) ≤
      ∑ i : Fin k, (mu i / (1 + mu i)) * (p i) ^ 2) := by
  have hmom_sum : (∑ a : Fin m, u_dot a * u a) =
      (∑ b : Fin k, p b * Bu b) + (∑ a : Fin m, r a * u a) := by
    have h1 : (∑ a : Fin m, u_dot a * u a) =
        -(∑ a : Fin m, Gp a * u a) + (∑ a : Fin m, r a * u a) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hmom a]; ring
    rw [h1, hadj]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hplus
    have hBu : (∑ b : Fin k, p b * Bu b) = -(∑ b : Fin k, p b * q b) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hb := hplus b
      have hbu : Bu b = -q b := by linarith
      rw [hbu]; ring
    rw [hBu] at hmom_sum
    exact ⟨hmom_sum, by linarith⟩
  · intro hminus
    have hBu : (∑ b : Fin k, p b * Bu b) = ∑ b : Fin k, p b * q b := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have hb := hminus b
      have hbu : Bu b = q b := by linarith
      rw [hbu]
    rw [hBu] at hmom_sum
    exact ⟨hmom_sum, by linarith⟩
  · field_simp [hh]
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i = ⟨0, hk⟩
    · rw [hi, hp0]; simp
    · have hmui := hmu i hi
      have hL2 : 0 < Lmax ^ 2 := sq_pos_of_pos hL
      have hmu_pos : 0 < mu i := lt_of_lt_of_le (by positivity) hmui
      have h1mu : 0 < 1 + mu i := by linarith
      have h1L2 : 0 < 1 + Lmax ^ 2 := by linarith
      have hmul : 1 ≤ mu i * Lmax ^ 2 := by
        have h1 : (1 / Lmax ^ 2) * Lmax ^ 2 ≤ mu i * Lmax ^ 2 :=
          mul_le_mul_of_nonneg_right hmui (le_of_lt hL2)
        have h2 : (1 / Lmax ^ 2) * Lmax ^ 2 = 1 := by field_simp [ne_of_gt hL2]
        linarith
      have hfrac : 1 / (1 + Lmax ^ 2) ≤ mu i / (1 + mu i) := by
        rw [div_le_div_iff₀ h1L2 h1mu]
        nlinarith
      exact mul_le_mul_of_nonneg_right hfrac (sq_nonneg (p i))

/-- two-scale scalar-penalty incompatibility: there exists a positive cutoff `h0 > 0`
(depending only on `c, C > 0`) such that for EVERY `0 < h < h0`, NO single scalar `gamma` can
satisfy both `c * h^2 <= gamma` (coarse-half coercivity) and `gamma <= C * h^4` (fine-half
`L^2` boundedness). -/
theorem two_scale_scalar_penalty_incompatibility
    (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ h0 : ℝ, 0 < h0 ∧ ∀ h : ℝ, 0 < h → h < h0 →
      ¬ ∃ gamma : ℝ, c * h ^ 2 ≤ gamma ∧ gamma ≤ C * h ^ 4 := by
  refine ⟨min 1 (c / C), by positivity, ?_⟩
  intro h hh_pos hh_lt
  rintro ⟨gamma, hlo, hhi⟩
  have hh_lt1 : h < 1 := lt_of_lt_of_le hh_lt (min_le_left _ _)
  have hh_ltc : h < c / C := lt_of_lt_of_le hh_lt (min_le_right _ _)
  have hCh : C * h < c := (lt_div_iff₀' hC).mp hh_ltc
  have hh2_lt_h : h ^ 2 < h := by nlinarith
  have hCh2 : C * h ^ 2 < c := by nlinarith
  have hh2_pos : 0 < h ^ 2 := sq_pos_of_pos hh_pos
  have hch2_gt : C * h ^ 4 < c * h ^ 2 := by nlinarith
  linarith

/-- stretched 3-cell 2/1 SBP uniqueness and exact volume-weighted adjoint conservation:
1. Any positive diagonal nodal mass `w_0, w_1, w_2, w_3` paired with tridiagonal 2/1 SBP
   stiffness `Q` (`Q_{00} = -1/2, Q_{01} = 1/2`, interior `-1/2, 0, 1/2`, `Q_{32} = -1/2, Q_{33} = 1/2`)
   satisfying exact linear differentiation `D x = 1` on arbitrary positive cell widths
   `(h0, h1, h2)` uniquely forces `w = (h0/2, (h0+h1)/2, (h1+h2)/2, h2/2)`.
2. For this canonical dual mass `d`, the volume-weighted transfer `I_vol` satisfies both
   `I_vol(1) = 1` and exact constant-force adjoint conservation `I_vol^T d = h`. -/
theorem stretched_21_sbp_uniqueness_and_vol_adjoint
    (h0 h1 h2 w0 w1 w2 w3 : ℝ)
    (hh0 : 0 < h0) (hh1 : 0 < h1) (hh2 : 0 < h2)
    (hw0 : 0 < w0) (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3)
    (hdx0 : h0 / (2 * w0) = 1)
    (hdx1 : (h0 + h1) / (2 * w1) = 1)
    (hdx2 : (h1 + h2) / (2 * w2) = 1)
    (hdx3 : h2 / (2 * w3) = 1) :
    (w0 = h0 / 2 ∧ w1 = (h0 + h1) / 2 ∧ w2 = (h1 + h2) / 2 ∧ w3 = h2 / 2) ∧
    -- Exact constant reproduction and adjoint I_vol^T d = h:
    (h0 / (h0 + h1) + h1 / (h0 + h1) = 1 ∧
     h1 / (h1 + h2) + h2 / (h1 + h2) = 1 ∧
     (h0 / 2) * 1 + ((h0 + h1) / 2) * (h0 / (h0 + h1)) = h0 ∧
     ((h0 + h1) / 2) * (h1 / (h0 + h1)) + ((h1 + h2) / 2) * (h1 / (h1 + h2)) = h1 ∧
     ((h1 + h2) / 2) * (h2 / (h1 + h2)) + (h2 / 2) * 1 = h2) := by
  have h01 : h0 + h1 ≠ 0 := ne_of_gt (by linarith)
  have h12 : h1 + h2 ≠ 0 := ne_of_gt (by linarith)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have h : h0 = 2 * w0 := (div_eq_one_iff_eq (by linarith)).mp hdx0
    linarith
  · have h : h0 + h1 = 2 * w1 := (div_eq_one_iff_eq (by linarith)).mp hdx1
    linarith
  · have h : h1 + h2 = 2 * w2 := (div_eq_one_iff_eq (by linarith)).mp hdx2
    linarith
  · have h : h2 = 2 * w3 := (div_eq_one_iff_eq (by linarith)).mp hdx3
    linarith
  · field_simp [h01]
  · field_simp [h12]
  · field_simp [h01]; ring
  · field_simp [h01, h12]; ring
  · field_simp [h12]; ring

/-- exact all-grid shear-derivative formula for the volume-weighted transfer `I_vol`:
1. At every interior node `x_i` between cells of widths `hL, hR > 0`, the volume-weighted
   interpolant of `c(x) = x` has exact error `(I_vol c)_i - x_i = (hR - hL) / 2`.
2. Across any four consecutive positive widths `(hm2, hm1, hp0, hp1)`, the composed 2/1 SBP
   derivative equals `(hm2 + hm1 + hp0 + hp1) / (2 * (hm1 + hp0))`.
3. Specializations:
   - repeated `[4, 1, 2, 4]` gives `11 / 6`;
   - Any geometric stretch `(1, r, r^2, r^3)` (`r > 0`) gives `(r^2 + 1) / (2 * r) = 1 + (r - 1)^2 / (2 * r)`,
     strictly `> 1` whenever `r != 1`;
   - Transition `[1, 1, 1, M]` gives `(3 + M) / 4` (unbounded distortion as `M -> +oo`). -/
theorem volume_transfer_exact_shear_distortion
    (xi hm2 hm1 hp0 hp1 r M : ℝ)
    (hhm1 : 0 < hm1) (hhp0 : 0 < hp0) (hr : 0 < r) :
    let cL : ℝ := xi - hm1 / 2
    let cR : ℝ := xi + hp0 / 2
    let ivol_i : ℝ := (hm1 * cL + hp0 * cR) / (hm1 + hp0)
    let ivol_m1 : ℝ := (xi - hm1) + (hm1 - hm2) / 2
    let ivol_p1 : ℝ := (xi + hp0) + (hp1 - hp0) / 2
    (ivol_i - xi = (hp0 - hm1) / 2) ∧
    ((ivol_p1 - ivol_m1) / (hm1 + hp0) = (hm2 + hm1 + hp0 + hp1) / (2 * (hm1 + hp0))) ∧
    (((4 : ℝ) + 1 + 2 + 4) / (2 * (1 + 2)) = 11 / 6) ∧
    ((1 + r + r ^ 2 + r ^ 3) / (2 * (r + r ^ 2)) = 1 + (r - 1) ^ 2 / (2 * r)) ∧
    (r ≠ 1 → 1 < 1 + (r - 1) ^ 2 / (2 * r)) ∧
    (((1 : ℝ) + 1 + 1 + M) / (2 * (1 + 1)) = (3 + M) / 4) := by
  have hsum : hm1 + hp0 ≠ 0 := ne_of_gt (by linarith)
  have hrsum : r + r ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hrne : r ≠ 0 := ne_of_gt hr
  refine ⟨?_, ?_, by norm_num, ?_, ?_, by ring⟩
  · field_simp [hsum]; ring
  · field_simp [hsum]; ring
  · field_simp [hrsum, hrne]; ring
  · intro hne
    have hsq : 0 < (r - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hdiv : 0 < (r - 1) ^ 2 / (2 * r) := div_pos hsq (by linarith)
    linarith

/-- Universal Nonnegative-Transfer Impossibility Theorem (Part A: arbitrary stencil
bandwidth, wall-local `I >= 0`, and ARBITRARY nonnegative diagonal nodal mass `w >= 0`):
On any 3-cell mesh `(h0, h1, h2) > 0`, if ANY nonnegative `4 x 3` transfer matrix `I` satisfies
constant reproduction (`I(1) = 1`), interior affine exactness at nodes `1` and `2`, wall
locality (`I_{0,1} = I_{3,1} = 0`), and exact constant-force adjoint conservation `I^T w = h`
for ANY nonnegative nodal masses `(w0, w1, w2, w3) >= 0`, then necessarily
`h1^2 <= h0^2 + h2^2`.
Corollary: on the 2:1 symmetric stretched mesh `[1, 2, 1]`, NO such `(I, w)` exists! -/
theorem universal_nonnegative_transfer_impossibility_wall_local
    (h0 h1 h2 w0 w1 w2 w3 : ℝ)
    (I00 I02 I10 I11 I12 I20 I21 I22 I30 I32 : ℝ)
    (hh0 : 0 < h0) (hh1 : 0 < h1) (hh2 : 0 < h2)
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    (hI00 : 0 ≤ I00) (hI02 : 0 ≤ I02)
    (_hI10 : 0 ≤ I10) (_hI11 : 0 ≤ I11) (hI12 : 0 ≤ I12)
    (hI20 : 0 ≤ I20) (_hI21 : 0 ≤ I21) (_hI22 : 0 ≤ I22)
    (hI30 : 0 ≤ I30) (hI32 : 0 ≤ I32)
    -- Row sums = 1 at interior nodes 1 and 2:
    (hrow1 : I10 + I11 + I12 = 1)
    (hrow2 : I20 + I21 + I22 = 1)
    -- Exact interior affine reproduction (I c)_1 = x_1 = h0, (I c)_2 = x_2 = h0 + h1:
    (haff1 : I10 * (h0 / 2) + I11 * (h0 + h1 / 2) + I12 * (h0 + h1 + h2 / 2) = h0)
    (haff2 : I20 * (h0 / 2) + I21 * (h0 + h1 / 2) + I22 * (h0 + h1 + h2 / 2) = h0 + h1)
    -- Constant-force adjoint conservation I^T w = h (with wall locality I01 = I31 = 0):
    (hadj0 : w0 * I00 + w1 * I10 + w2 * I20 + w3 * I30 = h0)
    (hadj1 : w1 * I11 + w2 * I21 = h1)
    (hadj2 : w0 * I02 + w1 * I12 + w2 * I22 + w3 * I32 = h2) :
    h1 ^ 2 ≤ h0 ^ 2 + h2 ^ 2 := by
  have h1_rel : h1 * I11 ≤ h0 * I10 := by
    have hdiff : -(h0 / 2) * I10 + (h1 / 2) * I11 + (h1 + h2 / 2) * I12 = 0 := by nlinarith [hrow1, haff1]
    have hnn : 0 ≤ (h1 + h2 / 2) * I12 := by nlinarith
    linarith
  have h2_rel : h1 * I21 ≤ h2 * I22 := by
    have hdiff : -(h1 + h0 / 2) * I20 - (h1 / 2) * I21 + (h2 / 2) * I22 = 0 := by nlinarith [hrow2, haff2]
    have hnn : 0 ≤ (h1 + h0 / 2) * I20 := by nlinarith
    linarith
  have hw1I10 : w1 * I10 ≤ h0 := by linarith only [hadj0, mul_nonneg hw0 hI00, mul_nonneg hw2 hI20, mul_nonneg hw3 hI30]
  have hw2I22 : w2 * I22 ≤ h2 := by linarith only [hadj2, mul_nonneg hw0 hI02, mul_nonneg hw1 hI12, mul_nonneg hw3 hI32]
  have ht1 : h1 * (w1 * I11) ≤ h0 ^ 2 := by
    have h1a := mul_le_mul_of_nonneg_left h1_rel hw1
    have h1b := mul_le_mul_of_nonneg_left hw1I10 (le_of_lt hh0)
    have hr1 : h1 * (w1 * I11) = w1 * (h1 * I11) := by ring
    have hr2 : w1 * (h0 * I10) = h0 * (w1 * I10) := by ring
    have hr3 : h0 * h0 = h0 ^ 2 := by ring
    linarith only [h1a, h1b, hr1, hr2, hr3]
  have ht2 : h1 * (w2 * I21) ≤ h2 ^ 2 := by
    have h2a := mul_le_mul_of_nonneg_left h2_rel hw2
    have h2b := mul_le_mul_of_nonneg_left hw2I22 (le_of_lt hh2)
    have hr1 : h1 * (w2 * I21) = w2 * (h1 * I21) := by ring
    have hr2 : w2 * (h2 * I22) = h2 * (w2 * I22) := by ring
    have hr3 : h2 * h2 = h2 ^ 2 := by ring
    linarith only [h2a, h2b, hr1, hr2, hr3]
  have hsq : h1 ^ 2 = h1 * (w1 * I11) + h1 * (w2 * I21) := by rw [← mul_add, hadj1]; ring
  linarith only [hsq, ht1, ht2]

/-- Universal Nonnegative-Transfer Impossibility Theorem (Part B: arbitrary stencil
bandwidth, NO wall locality assumed, canonical 2/1 SBP dual-width masses `d`):
On any 3-cell mesh `(h0, h1, h2) > 0`, EVERY nonnegative row-stochastic transfer `I >= 0`
with interior affine exactness satisfies
`(I^T d)_1 <= (h0 + h2) / 2 + (h0^2 + h2^2) / h1` (assuming `(I^T d)_0 = h0` and `(I^T d)_2 = h2`).
Corollary: on `[1, 3, 1]`, `(I^T d)_1 <= 5/3 < 3 = h1`, proving NO nonnegative matrix of ANY
stencil width (even with full non-local wall coupling) can satisfy `I^T d = h`. -/
theorem universal_nonnegative_transfer_impossibility_unrestricted
    (h0 h1 h2 : ℝ)
    (I00 I01 I02 I10 I11 I12 I20 I21 I22 I30 I31 I32 : ℝ)
    (hh0 : 0 < h0) (hh1 : 0 < h1) (hh2 : 0 < h2)
    (hI00 : 0 ≤ I00) (_hI01 : 0 ≤ I01) (hI02 : 0 ≤ I02)
    (_hI10 : 0 ≤ I10) (_hI11 : 0 ≤ I11) (hI12 : 0 ≤ I12)
    (hI20 : 0 ≤ I20) (_hI21 : 0 ≤ I21) (_hI22 : 0 ≤ I22)
    (hI30 : 0 ≤ I30) (_hI31 : 0 ≤ I31) (hI32 : 0 ≤ I32)
    (hrow0 : I00 + I01 + I02 = 1)
    (hrow1 : I10 + I11 + I12 = 1)
    (hrow2 : I20 + I21 + I22 = 1)
    (hrow3 : I30 + I31 + I32 = 1)
    (haff1 : I10 * (h0 / 2) + I11 * (h0 + h1 / 2) + I12 * (h0 + h1 + h2 / 2) = h0)
    (haff2 : I20 * (h0 / 2) + I21 * (h0 + h1 / 2) + I22 * (h0 + h1 + h2 / 2) = h0 + h1)
    (hadj0 : (h0 / 2) * I00 + ((h0 + h1) / 2) * I10 + ((h1 + h2) / 2) * I20 + (h2 / 2) * I30 = h0)
    (hadj2 : (h0 / 2) * I02 + ((h0 + h1) / 2) * I12 + ((h1 + h2) / 2) * I22 + (h2 / 2) * I32 = h2) :
    (h0 / 2) * I01 + ((h0 + h1) / 2) * I11 + ((h1 + h2) / 2) * I21 + (h2 / 2) * I31 ≤
      (h0 + h2) / 2 + (h0 ^ 2 + h2 ^ 2) / h1 := by
  have hd0 : 0 ≤ h0 / 2 := by linarith
  have hd1 : 0 ≤ (h0 + h1) / 2 := by linarith
  have hd2 : 0 ≤ (h1 + h2) / 2 := by linarith
  have hd3 : 0 ≤ h2 / 2 := by linarith
  have h1_rel : h1 * I11 ≤ h0 * I10 := by
    have hdiff : -(h0 / 2) * I10 + (h1 / 2) * I11 + (h1 + h2 / 2) * I12 = 0 := by nlinarith [hrow1, haff1]
    have hnn : 0 ≤ (h1 + h2 / 2) * I12 := mul_nonneg (by linarith) hI12
    linarith
  have h2_rel : h1 * I21 ≤ h2 * I22 := by
    have hdiff : -(h1 + h0 / 2) * I20 - (h1 / 2) * I21 + (h2 / 2) * I22 = 0 := by nlinarith [hrow2, haff2]
    have hnn : 0 ≤ (h1 + h0 / 2) * I20 := mul_nonneg (by linarith) hI20
    linarith
  have hd1I10 : ((h0 + h1) / 2) * I10 ≤ h0 := by linarith only [hadj0, mul_nonneg hd0 hI00, mul_nonneg hd2 hI20, mul_nonneg hd3 hI30]
  have hd2I22 : ((h1 + h2) / 2) * I22 ≤ h2 := by linarith only [hadj2, mul_nonneg hd0 hI02, mul_nonneg hd1 hI12, mul_nonneg hd3 hI32]
  have hwall : (h0 / 2) * I01 + (h2 / 2) * I31 ≤ (h0 + h2) / 2 := by
    have ha := mul_le_mul_of_nonneg_left (by linarith only [hrow0, hI00, hI02] : I01 ≤ 1) hd0
    have hb := mul_le_mul_of_nonneg_left (by linarith only [hrow3, hI30, hI32] : I31 ≤ 1) hd3
    linarith only [ha, hb]
  have ht1 : h1 * (((h0 + h1) / 2) * I11) ≤ h0 ^ 2 := by
    have h1a := mul_le_mul_of_nonneg_left h1_rel hd1
    have h1b := mul_le_mul_of_nonneg_left hd1I10 (le_of_lt hh0)
    have hr1 : h1 * (((h0 + h1) / 2) * I11) = ((h0 + h1) / 2) * (h1 * I11) := by ring
    have hr2 : ((h0 + h1) / 2) * (h0 * I10) = h0 * (((h0 + h1) / 2) * I10) := by ring
    have hr3 : h0 * h0 = h0 ^ 2 := by ring
    linarith only [h1a, h1b, hr1, hr2, hr3]
  have ht2 : h1 * (((h1 + h2) / 2) * I21) ≤ h2 ^ 2 := by
    have h2a := mul_le_mul_of_nonneg_left h2_rel hd2
    have h2b := mul_le_mul_of_nonneg_left hd2I22 (le_of_lt hh2)
    have hr1 : h1 * (((h1 + h2) / 2) * I21) = ((h1 + h2) / 2) * (h1 * I21) := by ring
    have hr2 : ((h1 + h2) / 2) * (h2 * I22) = h2 * (((h1 + h2) / 2) * I22) := by ring
    have hr3 : h2 * h2 = h2 ^ 2 := by ring
    linarith only [h2a, h2b, hr1, hr2, hr3]
  have hint : ((h0 + h1) / 2) * I11 + ((h1 + h2) / 2) * I21 ≤ (h0 ^ 2 + h2 ^ 2) / h1 := by
    rw [le_div_iff₀ hh1]; linarith only [ht1, ht2]
  linarith only [hwall, hint]

/-- Part C (Unique 2-Point Interior Affine-Exact Transfer `I_lin`):
With 1-point walls (`I_{0,0} = I_{3,2} = 1`) and unique 2-point interior affine-exact weights
`I_{1,0} = h1/(h0+h1), I_{1,1} = h0/(h0+h1), I_{2,1} = h2/(h1+h2), I_{2,2} = h1/(h1+h2)`,
exact constant-force adjoint preservation `I_lin^T d = h` holds if and only if the grid is
strictly uniform (`h0 = h1 ∧ h1 = h2`). -/
theorem two_point_affine_exact_forces_uniform_grid
    (h0 h1 h2 : ℝ) (hh0 : 0 < h0) (hh1 : 0 < h1) (hh2 : 0 < h2) :
    (((h0 / 2) * 1 + ((h0 + h1) / 2) * (h1 / (h0 + h1)) = h0) ∧
     (((h0 + h1) / 2) * (h0 / (h0 + h1)) + ((h1 + h2) / 2) * (h2 / (h1 + h2)) = h1) ∧
     (((h1 + h2) / 2) * (h1 / (h1 + h2)) + (h2 / 2) * 1 = h2)) ↔
    (h0 = h1 ∧ h1 = h2) := by
  have h01 : h0 + h1 ≠ 0 := ne_of_gt (by linarith)
  have h12 : h1 + h2 ≠ 0 := ne_of_gt (by linarith)
  have e0 : (h0 / 2) * 1 + ((h0 + h1) / 2) * (h1 / (h0 + h1)) = (h0 + h1) / 2 := by field_simp [h01]
  have e1 : ((h0 + h1) / 2) * (h0 / (h0 + h1)) + ((h1 + h2) / 2) * (h2 / (h1 + h2)) = (h0 + h2) / 2 := by field_simp [h01, h12]
  have e2 : ((h1 + h2) / 2) * (h1 / (h1 + h2)) + (h2 / 2) * 1 = (h1 + h2) / 2 := by field_simp [h12]
  rw [e0, e1, e2]; constructor
  · rintro ⟨_, _, _⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨_, _⟩; exact ⟨by linarith, by linarith, by linarith⟩

/-- General-`n` Arbitrary-Bandwidth Nonnegative-Transfer Impossibility Theorem:
For ANY cell count `n >= 3`, ANY positive width vector `h : Fin n -> ℝ`, ANY interior cell `k`
(`0 < k.val ∧ k.val + 1 < n`), ANY nonnegative transfer matrix `I : Fin (n+1) -> Fin n -> ℝ`
with interior affine exactness (`∑ j, I i j * c_j = x_i` and `∑ j, I i j = 1` for `0 < i.val < n`),
and ANY nonnegative diagonal nodal masses `w : Fin (n+1) -> ℝ` satisfying `∑ i, w i * I i j = h j`:
letting `L_k = ∑_{j < k} h_j` and `R_k = ∑_{j > k} h_j`, the total interior mass delivered into
cell `k` obeys
`h k * (∑_{0 < i < n} w i * I i k) ≤ (2 * L_k - h 0) * L_k + (2 * R_k - h_{n-1}) * R_k`.
Consequently:
1. With wall decoupling (`I 0 k = 0 ∧ I n k = 0`), `h k ^ 2 ≤ (2 * L_k - h 0) * L_k + (2 * R_k - h_{n-1}) * R_k`;
2. Without wall decoupling, for canonical 2/1 SBP wall weights (`w 0 = h 0 / 2`, `w n = h_{n-1} / 2`,
   `I 0 k ≤ 1`, `I n k ≤ 1`),
   `2 * h k ^ 2 ≤ h k * (h 0 + h_{n-1}) + 2 * ((2 * L_k - h 0) * L_k + (2 * R_k - h_{n-1}) * R_k)`.
At `n = 3`, the wall-decoupled bound (1) reduces identically to `h_1^2 ≤ h_0^2 + h_2^2`, whereas
the canonical-wall-weight bound (2) reduces to `2 * h_1^2 ≤ h_1 * (h_0 + h_2) + 2 * (h_0^2 + h_2^2)`
(allowing e.g. `[1, 2, 1]` without wall decoupling, where `8 ≤ 8`). At `n = 5`, `[1, 1, 5, 1, 1]`
violates BOTH bounds (`25 > 12` and `50 > 34`). -/
theorem general_n_nonnegative_transfer_impossibility
    {n : ℕ} (hn : 3 ≤ n)
    (h : Fin n → ℝ) (w : Fin (n + 1) → ℝ) (I : Fin (n + 1) → Fin n → ℝ)
    (hh : ∀ j : Fin n, 0 < h j)
    (hw : ∀ i : Fin (n + 1), 0 ≤ w i)
    (hI : ∀ i : Fin (n + 1), ∀ j : Fin n, 0 ≤ I i j)
    (k : Fin n) (hk0 : 0 < k.val) (hkn : k.val + 1 < n)
    (hrow : ∀ i : Fin (n + 1), 0 < i.val → i.val < n → ∑ j : Fin n, I i j = 1)
    (haff : ∀ i : Fin (n + 1), 0 < i.val → i.val < n →
      ∑ j : Fin n, I i j * ((∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < j.val), h m) + h j / 2) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < i.val), h m)
    (hadj : ∀ j : Fin n, ∑ i : Fin (n + 1), w i * I i j = h j) :
    let h0 : ℝ := h ⟨0, by omega⟩
    let hlast : ℝ := h ⟨n - 1, by omega⟩
    let Lk : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), h j
    let Rk : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin n => k.val < j.val), h j
    let cap : ℝ := (2 * Lk - h0) * Lk + (2 * Rk - hlast) * Rk
    (h k * (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => 0 < i.val ∧ i.val < n),
        w i * I i k) ≤ cap) ∧
    ((I ⟨0, by omega⟩ k = 0 ∧ I ⟨n, by omega⟩ k = 0) → h k ^ 2 ≤ cap) ∧
    ((w ⟨0, by omega⟩ = h0 / 2 ∧ w ⟨n, by omega⟩ = hlast / 2 ∧
      I ⟨0, by omega⟩ k ≤ 1 ∧ I ⟨n, by omega⟩ k ≤ 1) →
      2 * h k ^ 2 ≤ h k * (h0 + hlast) + 2 * cap) := by
  intro h0 hlast Lk Rk cap
  let x : Fin (n + 1) → ℝ := fun i =>
    ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < i.val), h m
  let c : Fin n → ℝ := fun j =>
    (∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < j.val), h m) + h j / 2
  have hsum_mono : ∀ (a b : ℕ), a ≤ b →
      ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < a), h m ≤
        ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < b), h m := by
    intro a b hab
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      omega
    · intro m _ _
      exact le_of_lt (hh m)
  have h0_mem : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hk0
  have hlast_mem : (⟨n - 1, by omega⟩ : Fin n) ∈ Finset.univ.filter (fun j : Fin n => k.val < j.val) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hLk_ge : h0 ≤ Lk := Finset.single_le_sum (fun m _ => le_of_lt (hh m)) h0_mem
  have hRk_ge : hlast ≤ Rk := Finset.single_le_sum (fun m _ => le_of_lt (hh m)) hlast_mem
  have h2Lk_pos : 0 ≤ 2 * Lk - h0 := by have := hh ⟨0, by omega⟩; linarith
  have h2Rk_pos : 0 ≤ 2 * Rk - hlast := by have := hh ⟨n - 1, by omega⟩; linarith
  -- Exact sum of left and right disjoint halves:
  have htot_split : ∀ (a : ℕ), a ≤ n →
      (∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < a), h m) +
      (∑ m ∈ Finset.univ.filter (fun m : Fin n => a ≤ m.val), h m) = ∑ m : Fin n, h m := by
    intro a _
    have hdisj : Disjoint
        (Finset.univ.filter (fun m : Fin n => m.val < a))
        (Finset.univ.filter (fun m : Fin n => a ≤ m.val)) := by
      rw [Finset.disjoint_filter]
      intro m _ hlt hge; omega
    rw [← Finset.sum_union hdisj]
    congr 1
    ext m
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  -- Left nodes (1 <= i <= k): h k * I i k <= (2 * Lk - h0) * ∑_{j < k} I i j.
  have hleft_row : ∀ i : Fin (n + 1), 0 < i.val → i.val ≤ k.val →
      h k * I i k ≤ (2 * Lk - h0) * ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), I i j := by
    intro i hi0 hik
    have hin : i.val < n := by omega
    have hzero : ∑ j : Fin n, I i j * (c j - x i) = 0 := by
      have h1 : ∑ j : Fin n, I i j * (c j - x i) =
          (∑ j : Fin n, I i j * c j) - x i * (∑ j : Fin n, I i j) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, haff i hi0 hin, hrow i hi0 hin]
      ring
    have hdisj : Disjoint
        (Finset.univ.filter (fun j : Fin n => j.val < k.val))
        (Finset.univ.filter (fun j : Fin n => k.val ≤ j.val)) := by
      rw [Finset.disjoint_filter]
      intro j _ hlt hge; omega
    have hunion : Finset.univ =
        (Finset.univ.filter (fun j : Fin n => j.val < k.val)) ∪
        (Finset.univ.filter (fun j : Fin n => k.val ≤ j.val)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; omega
    have hsplit : (∑ j ∈ Finset.univ.filter (fun j : Fin n => k.val ≤ j.val), I i j * (c j - x i)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), I i j * (x i - c j) := by
      have hsum := hzero
      rw [hunion, Finset.sum_union hdisj] at hsum
      have hneg : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), I i j * (x i - c j) =
          -(∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), I i j * (c j - x i)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    have hge_k : (h k / 2) * I i k ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => k.val ≤ j.val), I i j * (c j - x i) := by
      have hk_mem : k ∈ Finset.univ.filter (fun j : Fin n => k.val ≤ j.val) := by simp
      have hterm_nn : ∀ j ∈ Finset.univ.filter (fun j : Fin n => k.val ≤ j.val),
          0 ≤ I i j * (c j - x i) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hxi_le_xj : x i ≤ ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < j.val), h m :=
          hsum_mono i.val j.val (by omega)
        have hcj_gt : 0 ≤ c j - x i := by dsimp [c]; have := hh j; linarith
        exact mul_nonneg (hI i j) hcj_gt
      have hsingle := Finset.single_le_sum hterm_nn hk_mem
      have hck_ge : h k / 2 ≤ c k - x i := by
        have hxi_le_xk : x i ≤ ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < k.val), h m :=
          hsum_mono i.val k.val hik
        dsimp [c]; linarith
      have hmul : (h k / 2) * I i k ≤ I i k * (c k - x i) := by
        have := mul_le_mul_of_nonneg_left hck_ge (hI i k)
        linarith
      linarith
    have hle_left : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), I i j * (x i - c j)) ≤
        (Lk - h0 / 2) * ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), I i j := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have hxi_le : x i ≤ Lk := hsum_mono i.val k.val hik
      have hcj_ge : h0 / 2 ≤ c j := by
        dsimp [c]
        by_cases hj0 : j.val = 0
        · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hjeq]
          have hnn : 0 ≤ ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < 0), h m :=
            Finset.sum_nonneg fun m _ => le_of_lt (hh m)
          linarith
        · have h0in : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ.filter (fun m : Fin n => m.val < j.val) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          have hsum0 : h0 ≤ ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < j.val), h m :=
            Finset.single_le_sum (fun m _ => le_of_lt (hh m)) h0in
          have := hh j
          have := hh ⟨0, by omega⟩
          linarith
      have hdiff : x i - c j ≤ Lk - h0 / 2 := by linarith
      have := mul_le_mul_of_nonneg_left hdiff (hI i j)
      linarith
    linarith
  -- Right nodes (k + 1 <= i < n): h k * I i k <= (2 * Rk - hlast) * ∑_{j > k} I i j.
  have hright_row : ∀ i : Fin (n + 1), k.val < i.val → i.val < n →
      h k * I i k ≤ (2 * Rk - hlast) * ∑ j ∈ Finset.univ.filter (fun j : Fin n => k.val < j.val), I i j := by
    intro i hik hin
    have hi0 : 0 < i.val := by omega
    have hzero : ∑ j : Fin n, I i j * (x i - c j) = 0 := by
      have h1 : ∑ j : Fin n, I i j * (x i - c j) =
          x i * (∑ j : Fin n, I i j) - ∑ j : Fin n, I i j * c j := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, haff i hi0 hin, hrow i hi0 hin]
      ring
    have hdisj : Disjoint
        (Finset.univ.filter (fun j : Fin n => j.val ≤ k.val))
        (Finset.univ.filter (fun j : Fin n => k.val < j.val)) := by
      rw [Finset.disjoint_filter]
      intro j _ hle hgt; omega
    have hunion : Finset.univ =
        (Finset.univ.filter (fun j : Fin n => j.val ≤ k.val)) ∪
        (Finset.univ.filter (fun j : Fin n => k.val < j.val)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; omega
    have hsplit : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ≤ k.val), I i j * (x i - c j)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => k.val < j.val), I i j * (c j - x i) := by
      have hsum := hzero
      rw [hunion, Finset.sum_union hdisj] at hsum
      have hneg : ∑ j ∈ Finset.univ.filter (fun j : Fin n => k.val < j.val), I i j * (c j - x i) =
          -(∑ j ∈ Finset.univ.filter (fun j : Fin n => k.val < j.val), I i j * (x i - c j)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    have hge_k : (h k / 2) * I i k ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ≤ k.val), I i j * (x i - c j) := by
      have hk_mem : k ∈ Finset.univ.filter (fun j : Fin n => j.val ≤ k.val) := by simp
      have hxi_ge_kp1 : ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < k.val + 1), h m ≤ x i :=
        hsum_mono (k.val + 1) i.val (by omega)
      have hterm_nn : ∀ j ∈ Finset.univ.filter (fun j : Fin n => j.val ≤ k.val),
          0 ≤ I i j * (x i - c j) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hjp1_le : ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < j.val + 1), h m ≤ x i :=
          hsum_mono (j.val + 1) i.val (by omega)
        have hstep : (∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < j.val), h m) + h j =
            ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < j.val + 1), h m := by
          have hj_notin : j ∉ Finset.univ.filter (fun m : Fin n => m.val < j.val) := by simp
          rw [add_comm, ← Finset.sum_insert hj_notin]
          congr 1; ext m; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (rfl | hm) <;> omega
          · intro hm
            by_cases hmj : m.val = j.val
            · left; exact Fin.ext hmj
            · right; omega
        have hdiff_nn : 0 ≤ x i - c j := by dsimp [c]; have := hh j; linarith
        exact mul_nonneg (hI i j) hdiff_nn
      have hsingle := Finset.single_le_sum hterm_nn hk_mem
      have hstep_k : (∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < k.val), h m) + h k =
          ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < k.val + 1), h m := by
        have hk_notin : k ∉ Finset.univ.filter (fun m : Fin n => m.val < k.val) := by simp
        rw [add_comm, ← Finset.sum_insert hk_notin]
        congr 1; ext m; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | hm) <;> omega
        · intro hm
          by_cases hmk : m.val = k.val
          · left; exact Fin.ext hmk
          · right; omega
      have hck_ge : h k / 2 ≤ x i - c k := by dsimp [c]; linarith
      have hmul : (h k / 2) * I i k ≤ I i k * (x i - c k) := by
        have := mul_le_mul_of_nonneg_left hck_ge (hI i k)
        linarith
      linarith
    have hle_right : (∑ j ∈ Finset.univ.filter (fun j : Fin n => k.val < j.val), I i j * (c j - x i)) ≤
        (Rk - hlast / 2) * ∑ j ∈ Finset.univ.filter (fun j : Fin n => k.val < j.val), I i j := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have hxi_ge : ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < k.val + 1), h m ≤ x i :=
        hsum_mono (k.val + 1) i.val (by omega)
      have htot_k : (∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < k.val + 1), h m) + Rk =
          ∑ m : Fin n, h m := by
        have heq : Finset.univ.filter (fun m : Fin n => k.val + 1 ≤ m.val) =
            Finset.univ.filter (fun m : Fin n => k.val < m.val) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have := htot_split (k.val + 1) (by omega)
        rw [heq] at this
        exact this
      have hcj_le : c j ≤ (∑ m : Fin n, h m) - hlast / 2 := by
        dsimp [c]
        by_cases hjl : j.val = n - 1
        · have hjeq : j = ⟨n - 1, by omega⟩ := Fin.ext hjl
          rw [hjeq]
          have hstep_last : (∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < n - 1), h m) + hlast =
              ∑ m : Fin n, h m := by
            have hlast_notin : (⟨n - 1, by omega⟩ : Fin n) ∉
                Finset.univ.filter (fun m : Fin n => m.val < n - 1) := by simp
            rw [add_comm, ← Finset.sum_insert hlast_notin]
            congr 1; ext m; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            by_cases hm : m.val = n - 1
            · left; exact Fin.ext hm
            · right; omega
          have := hh ⟨n - 1, by omega⟩
          linarith
        · have hrem : (∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < j.val), h m) +
              h j + hlast ≤ ∑ m : Fin n, h m := by
            have hdisj1 : Disjoint
                (Finset.univ.filter (fun m : Fin n => m.val < j.val))
                ({j, (⟨n - 1, by omega⟩ : Fin n)} : Finset (Fin n)) := by
              rw [Finset.disjoint_right]
              intro m hm hmem
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl
              · omega
              · dsimp at hmem; omega
            have hpair : ∑ m ∈ ({j, (⟨n - 1, by omega⟩ : Fin n)} : Finset (Fin n)), h m = h j + hlast := by
              have hne : j ≠ ⟨n - 1, by omega⟩ := fun heq => hjl (congrArg Fin.val heq)
              rw [Finset.sum_pair hne]
            have hsub := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ ((Finset.univ.filter (fun m : Fin n => m.val < j.val)) ∪
                {j, (⟨n - 1, by omega⟩ : Fin n)}))
              (fun m _ _ => le_of_lt (hh m))
            rw [Finset.sum_union hdisj1, hpair] at hsub
            linarith
          have := hh j
          have := hh ⟨n - 1, by omega⟩
          linarith
      have hdiff : c j - x i ≤ Rk - hlast / 2 := by linarith
      have := mul_le_mul_of_nonneg_left hdiff (hI i j)
      linarith
    linarith
  -- Sum over left interior nodes (0 < i <= k) and right interior nodes (k < i < n):
  have hS_split :
      (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => 0 < i.val ∧ i.val < n), w i * I i k) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => 0 < i.val ∧ i.val ≤ k.val), w i * I i k) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => k.val < i.val ∧ i.val < n), w i * I i k) := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun i : Fin (n + 1) => 0 < i.val ∧ i.val ≤ k.val))
        (Finset.univ.filter (fun i : Fin (n + 1) => k.val < i.val ∧ i.val < n)) := by
      rw [Finset.disjoint_filter]; intro i _ ha hb; omega
    rw [← Finset.sum_union hdisj]
    congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hsum_left :
      h k * (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => 0 < i.val ∧ i.val ≤ k.val), w i * I i k) ≤
        (2 * Lk - h0) * Lk := by
    calc
      h k * (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => 0 < i.val ∧ i.val ≤ k.val), w i * I i k)
        = ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => 0 < i.val ∧ i.val ≤ k.val),
            w i * (h k * I i k) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => 0 < i.val ∧ i.val ≤ k.val),
            w i * ((2 * Lk - h0) * ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), I i j) := by
            apply Finset.sum_le_sum
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact mul_le_mul_of_nonneg_left (hleft_row i hi.1 hi.2) (hw i)
      _ = (2 * Lk - h0) * ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val),
            ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => 0 < i.val ∧ i.val ≤ k.val), w i * I i j := by
            conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.mul_sum]; ring
      _ ≤ (2 * Lk - h0) * ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), h j := by
            apply mul_le_mul_of_nonneg_left _ h2Lk_pos
            apply Finset.sum_le_sum
            intro j _
            rw [← hadj j]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun i _ _ => mul_nonneg (hw i) (hI i j))
      _ = (2 * Lk - h0) * Lk := rfl
  have hsum_right :
      h k * (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => k.val < i.val ∧ i.val < n), w i * I i k) ≤
        (2 * Rk - hlast) * Rk := by
    calc
      h k * (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => k.val < i.val ∧ i.val < n), w i * I i k)
        = ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => k.val < i.val ∧ i.val < n),
            w i * (h k * I i k) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => k.val < i.val ∧ i.val < n),
            w i * ((2 * Rk - hlast) * ∑ j ∈ Finset.univ.filter (fun j : Fin n => k.val < j.val), I i j) := by
            apply Finset.sum_le_sum
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact mul_le_mul_of_nonneg_left (hright_row i hi.1 hi.2) (hw i)
      _ = (2 * Rk - hlast) * ∑ j ∈ Finset.univ.filter (fun j : Fin n => k.val < j.val),
            ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => k.val < i.val ∧ i.val < n), w i * I i j := by
            conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.mul_sum]; ring
      _ ≤ (2 * Rk - hlast) * ∑ j ∈ Finset.univ.filter (fun j : Fin n => k.val < j.val), h j := by
            apply mul_le_mul_of_nonneg_left _ h2Rk_pos
            apply Finset.sum_le_sum
            intro j _
            rw [← hadj j]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun i _ _ => mul_nonneg (hw i) (hI i j))
      _ = (2 * Rk - hlast) * Rk := rfl
  have hmain : h k * (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => 0 < i.val ∧ i.val < n),
      w i * I i k) ≤ cap := by
    rw [hS_split, mul_add]
    exact add_le_add hsum_left hsum_right
  -- Split total ∑ i, w i * I i k into boundary {0, n} + interior {0 < i < n}:
  have hcol_split : h k = w ⟨0, by omega⟩ * I ⟨0, by omega⟩ k + w ⟨n, by omega⟩ * I ⟨n, by omega⟩ k +
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => 0 < i.val ∧ i.val < n), w i * I i k := by
    rw [← hadj k]
    have hdisj : Disjoint
        ({(⟨0, by omega⟩ : Fin (n + 1)), (⟨n, by omega⟩ : Fin (n + 1))} : Finset (Fin (n + 1)))
        (Finset.univ.filter (fun i : Fin (n + 1) => 0 < i.val ∧ i.val < n)) := by
      rw [Finset.disjoint_left]
      intro i hi hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · dsimp at hmem; omega
      · dsimp at hmem; omega
    have hunion : Finset.univ =
        ({(⟨0, by omega⟩ : Fin (n + 1)), (⟨n, by omega⟩ : Fin (n + 1))} : Finset (Fin (n + 1))) ∪
        (Finset.univ.filter (fun i : Fin (n + 1) => 0 < i.val ∧ i.val < n)) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter, true_and, true_iff]
      by_cases h0i : i.val = 0
      · left; left; exact Fin.ext h0i
      · by_cases hni : i.val = n
        · left; right; exact Fin.ext hni
        · right; omega
    have hne : (⟨0, by omega⟩ : Fin (n + 1)) ≠ ⟨n, by omega⟩ := by
      intro heq; have hval := congrArg Fin.val heq; dsimp at hval; omega
    conv_lhs => rw [hunion, Finset.sum_union hdisj, Finset.sum_pair hne]
  refine ⟨hmain, ?_, ?_⟩
  · rintro ⟨hI0, hIn⟩
    rw [hI0, hIn] at hcol_split
    have hkeq : h k = ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => 0 < i.val ∧ i.val < n),
        w i * I i k := by linarith
    have : h k ^ 2 = h k * (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => 0 < i.val ∧ i.val < n),
        w i * I i k) := by rw [← hkeq]; ring
    linarith
  · rintro ⟨hw0, hwn, hI0le, hInle⟩
    rw [hw0, hwn] at hcol_split
    have hh0_nn : 0 ≤ h0 / 2 := le_of_lt (half_pos (hh ⟨0, by omega⟩))
    have hhl_nn : 0 ≤ hlast / 2 := le_of_lt (half_pos (hh ⟨n - 1, by omega⟩))
    have hb0 : (h0 / 2) * I ⟨0, by omega⟩ k ≤ h0 / 2 := by
      calc (h0 / 2) * I ⟨0, by omega⟩ k ≤ (h0 / 2) * 1 := mul_le_mul_of_nonneg_left hI0le hh0_nn
        _ = h0 / 2 := by ring
    have hbn : (hlast / 2) * I ⟨n, by omega⟩ k ≤ hlast / 2 := by
      calc (hlast / 2) * I ⟨n, by omega⟩ k ≤ (hlast / 2) * 1 := mul_le_mul_of_nonneg_left hInle hhl_nn
        _ = hlast / 2 := by ring
    have hhk_pos : 0 ≤ h k := le_of_lt (hh k)
    have hmul_b : h k * ((h0 / 2) * I ⟨0, by omega⟩ k + (hlast / 2) * I ⟨n, by omega⟩ k) ≤
        h k * ((h0 + hlast) / 2) := by
      apply mul_le_mul_of_nonneg_left _ hhk_pos
      linarith
    have hsq : h k ^ 2 = h k * ((h0 / 2) * I ⟨0, by omega⟩ k + (hlast / 2) * I ⟨n, by omega⟩ k) +
        h k * (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => 0 < i.val ∧ i.val < n),
          w i * I i k) := by
      calc h k ^ 2 = h k * h k := by ring
        _ = _ := by rw [hcol_split]; ring
    linarith

/-- Exact 5-cell stretched mesh `[3, 1, 3, 1, 3]` for sharpness counterexample. -/
def nonnegTransferMeshH (j : Fin 5) : ℝ :=
  match j.val with | 0 => 3 | 1 => 1 | 2 => 3 | 3 => 1 | _ => 3

/-- Exact 6-node 2-1 SBP quadrature weights `[3/2, 2, 2, 2, 2, 3/2]` on `[3, 1, 3, 1, 3]`. -/
noncomputable def nonnegTransferMeshW (i : Fin 6) : ℝ :=
  match i.val with | 0 => 3 / 2 | 5 => 3 / 2 | _ => 2

/-- Exact 5 cell centers `[3/2, 7/2, 11/2, 15/2, 19/2]` on `[3, 1, 3, 1, 3]`. -/
noncomputable def nonnegTransferMeshXc (j : Fin 5) : ℝ :=
  match j.val with | 0 => 3 / 2 | 1 => 7 / 2 | 2 => 11 / 2 | 3 => 15 / 2 | _ => 19 / 2

/-- Exact 6 node coordinates `[0, 3, 4, 7, 8, 11]` on `[3, 1, 3, 1, 3]`. -/
def nonnegTransferMeshXn (i : Fin 6) : ℝ :=
  match i.val with | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 7 | 4 => 8 | _ => 11

/-- Explicit wider-stencil `6 x 5` nonnegative wall-local transfer witness `I` on `[3, 1, 3, 1, 3]`. -/
noncomputable def nonnegTransferWitness (i : Fin 6) (j : Fin 5) : ℝ :=
  match i.val, j.val with
  | 0, 0 => 1
  | 1, 0 => 5 / 8 | 1, 2 => 3 / 8
  | 2, 0 => 1 / 8 | 2, 1 => 1 / 2 | 2, 2 => 3 / 8
  | 3, 2 => 3 / 8 | 3, 3 => 1 / 2 | 3, 4 => 1 / 8
  | 4, 2 => 3 / 8 | 4, 4 => 5 / 8
  | 5, 4 => 1
  | _, _ => 0

/-- Sharpness Counterexample on `[3, 1, 3, 1, 3]`:
1. The explicit `6 x 5` wider-stencil matrix `nonnegTransferWitness` is entrywise nonnegative, wall-local
   (`row 0` supported on cell `0`, `row 5` supported on cell `4`), row-stochastic (`∑_j I_{ij} = 1`),
   mass-conservative (`∑_i w_i I_{ij} = h_j`), and affine-exact at every interior node `i ∈ {1..4}`.
2. On the EXACT SAME mesh `[3, 1, 3, 1, 3]`, NO nearest-neighbor transfer `Q : Fin 6 → Fin 5 → ℝ`
   (`Q i j = 0` unless cell `j` touches node `i`) can simultaneously satisfy row-stochasticity,
   weighted column mass conservation, and interior affine reproduction (contradiction at cell `2`).
3. Contrast with `[1, 1, 5, 1, 1]`, which violates even the general-`n` arbitrary-bandwidth bounds. -/
theorem wider_stencil_escapes_nearest_neighbor_on_31313 :
    (∀ i : Fin 6, ∀ j : Fin 5, 0 ≤ nonnegTransferWitness i j) ∧
    ((∀ j : Fin 5, j.val ≠ 0 → nonnegTransferWitness ⟨0, by omega⟩ j = 0) ∧
     (∀ j : Fin 5, j.val ≠ 4 → nonnegTransferWitness ⟨5, by omega⟩ j = 0)) ∧
    (∀ i : Fin 6, (∑ j : Fin 5, nonnegTransferWitness i j) = 1) ∧
    (∀ j : Fin 5, (∑ i : Fin 6, nonnegTransferMeshW i * nonnegTransferWitness i j) = nonnegTransferMeshH j) ∧
    (∀ i : Fin 6, 0 < i.val → i.val < 5 →
      (∑ j : Fin 5, nonnegTransferWitness i j * nonnegTransferMeshXc j) = nonnegTransferMeshXn i) ∧
    (¬ ∃ Q : Fin 6 → Fin 5 → ℝ,
      (∀ i : Fin 6, ∀ j : Fin 5, j.val ≠ i.val → j.val + 1 ≠ i.val → Q i j = 0) ∧
      (∀ i : Fin 6, (∑ j : Fin 5, Q i j) = 1) ∧
      (∀ j : Fin 5, (∑ i : Fin 6, nonnegTransferMeshW i * Q i j) = nonnegTransferMeshH j) ∧
      (∀ i : Fin 6, 0 < i.val → i.val < 5 →
        (∑ j : Fin 5, Q i j * nonnegTransferMeshXc j) = nonnegTransferMeshXn i)) ∧
    ((2 * (2 : ℝ) - 1) * 2 + (2 * 2 - 1) * 2 < 5 ^ 2 ∧
     5 * ((1 : ℝ) + 1) + 2 * ((2 * 2 - 1) * 2 + (2 * 2 - 1) * 2) < 2 * 5 ^ 2) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, by norm_num⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [nonnegTransferWitness] <;> norm_num
  · intro j hj; fin_cases j <;> simp_all [nonnegTransferWitness]
  · intro j hj; fin_cases j <;> simp_all [nonnegTransferWitness]
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_five, nonnegTransferWitness] <;> norm_num
  · intro j
    fin_cases j <;> simp [Fin.sum_univ_six, nonnegTransferMeshW, nonnegTransferMeshH, nonnegTransferWitness] <;> norm_num
  · intro i hlo hhi
    fin_cases i <;> simp_all [Fin.sum_univ_five, nonnegTransferMeshXc, nonnegTransferMeshXn, nonnegTransferWitness] <;> norm_num
  · rintro ⟨Q, hnn, hrow, hcol, haff⟩
    have hq20 : Q 2 0 = 0 := hnn 2 0 (by decide) (by decide)
    have hq23 : Q 2 3 = 0 := hnn 2 3 (by decide) (by decide)
    have hq24 : Q 2 4 = 0 := hnn 2 4 (by decide) (by decide)
    have hr2 := hrow 2; simp [Fin.sum_univ_five, hq20, hq23, hq24] at hr2
    have ha2 := haff 2 (by decide) (by decide)
    simp [Fin.sum_univ_five, nonnegTransferMeshXc, nonnegTransferMeshXn, hq20, hq23, hq24] at ha2
    have hQ22 : Q 2 2 = 1 / 4 := by linarith
    have hq30 : Q 3 0 = 0 := hnn 3 0 (by decide) (by decide)
    have hq31 : Q 3 1 = 0 := hnn 3 1 (by decide) (by decide)
    have hq34 : Q 3 4 = 0 := hnn 3 4 (by decide) (by decide)
    have hr3 := hrow 3; simp [Fin.sum_univ_five, hq30, hq31, hq34] at hr3
    have ha3 := haff 3 (by decide) (by decide)
    simp [Fin.sum_univ_five, nonnegTransferMeshXc, nonnegTransferMeshXn, hq30, hq31, hq34] at ha3
    have hQ32 : Q 3 2 = 1 / 4 := by linarith
    have hc2 := hcol 2
    have hq02 : Q 0 2 = 0 := hnn 0 2 (by decide) (by decide)
    have hq12 : Q 1 2 = 0 := hnn 1 2 (by decide) (by decide)
    have hq42 : Q 4 2 = 0 := hnn 4 2 (by decide) (by decide)
    have hq52 : Q 5 2 = 0 := hnn 5 2 (by decide) (by decide)
    simp [Fin.sum_univ_six, nonnegTransferMeshW, nonnegTransferMeshH, hq02, hq12, hq42, hq52, hQ22, hQ32] at hc2
    norm_num at hc2

/-! ## Section 2: & (2T Shock Trapping & Subcritical Breakdown) -/

/-- downstream embedded-sonic threshold: for monatomic `gamma = 5/3` shocks with
`u_+ = (s + 3) / (4 s)` and `J = (5 s + 3) / (5 s)`, the downstream sonic determinant is
`D(u_+, I_+) = u_+^2 - (8/3) * (u_+ (J - u_+) / 2) = u_+ * (19 - 15 s) / (20 s)`,
which is strictly positive if and only if `s < 19 / 15`. -/
theorem downstream_sonic_threshold_19_15 (s : ℝ) (hs : 0 < s) :
    let up : ℝ := (s + 3) / (4 * s)
    let J : ℝ := (5 * s + 3) / (5 * s)
    let Dplus : ℝ := up ^ 2 - (8 / 3) * (up * (J - up) / 2)
    (Dplus = up * (19 - 15 * s) / (20 * s)) ∧
    (0 < Dplus ↔ s < 19 / 15) := by
  have hsne : s ≠ 0 := ne_of_gt hs
  have hup_pos : 0 < (s + 3) / (4 * s) := by positivity
  have hid : ((s + 3) / (4 * s)) ^ 2 - (8 / 3) * (((s + 3) / (4 * s)) *
      ((5 * s + 3) / (5 * s) - (s + 3) / (4 * s)) / 2) =
      ((s + 3) / (4 * s)) * (19 - 15 * s) / (20 * s) := by
    field_simp [hsne]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hden : 0 < 20 * s := by linarith
  constructor
  · intro hpos
    have hnum : 0 < ((s + 3) / (4 * s)) * (19 - 15 * s) := (div_pos_iff_of_pos_right hden).mp hpos
    have h19 : 0 < 19 - 15 * s := pos_of_mul_pos_right hnum (le_of_lt hup_pos)
    linarith
  · intro hlt
    have h19 : 0 < 19 - 15 * s := by linarith
    exact div_pos (mul_pos hup_pos h19) hden

/-- canonical `s = 3/2, a = 1/2, A = 1` global exclusion gap and weak-material
transonic germ exact polynomial factorizations at `(u_*, T_*, Q_*, P_*) = (13/16, 13/64, -1/96, 0)`:
1. Canonical `s = 3/2` sonic quadratic completes to `(22/3) (u - 91/110)^2 + 4/275` with
   strict positive signed gap `4/275 - (7/10)^7 / 14 = 1905861 / 220000000 > 0`.
2. Weak-material transonic germ (`u = 13/16 - t, T = 13/64 + t z, Q = -1/96 + t k`) cancels `t`
   identically in `D = t * d1` and `N = t * n1` for all `(t, z, k) : ℝ^3`.
3. Rational comparison checks on the separately supplied downstream ODE exit bounds at `u = 3/4`
   (`7/32 < 39/160` and `-111/12000 + 1/200 < 0`; ODE integration tying a trajectory of the germ to
   those exit bounds is outside this algebraic factorization theorem). -/
theorem canonical_s32_gap_and_weak_germ_factorization (u t z k : ℝ) :
    let Ccan : ℝ := (1 / 4 : ℝ) ^ 2 / 2 - 2 * (u - 5 * (7 / 5) / 8) ^ 2 -
      (2 / 3) * (1 / 2) * 1 * (5 * (7 / 5) / 2 - 4 * u) * (7 * u - 4 * (7 / 5))
    let us : ℝ := 13 / 16 - t
    let T : ℝ := 13 / 64 + t * z
    let Q : ℝ := -1 / 96 + t * k
    let q : ℝ := 2 * (us - 1) * (us - 3 / 4)
    let S : ℝ := us * (7 / 5 - us)
    let D : ℝ := us ^ 2 - (5 / 3) * (S - T) - T
    let N : ℝ := us ^ 2 * (q - Q / 2) + (5 / 6) * T * (S - 2 * T)
    let d1 : ℝ := 8 * t / 3 + 2 * z / 3 - 2
    let n1 : ℝ := 715 / 3072 - 169 * k / 512 - 143 * z / 512 +
      t * (13 * k / 16 - 5 * z ^ 2 / 3 + 3 * z / 16 + 93 / 128 +
        t * (-k / 2 - 5 * z / 6 - 3 + 2 * t))
    (Ccan = (22 / 3) * (u - 91 / 110) ^ 2 + 4 / 275) ∧
    ((4 / 275 : ℝ) - (7 / 10 : ℝ) ^ 7 / 14 = 1905861 / 220000000) ∧
    (D = t * d1) ∧
    (N = t * n1) ∧
    ((7 / 32 : ℝ) < 39 / 160 ∧ (-111 / 12000 : ℝ) + 1 / 200 < 0) := by
  refine ⟨by ring, by norm_num, by ring, by ring, by norm_num⟩

/-- Five Algebraic Two-Slab Trapping Margins Extended to `1 < s <= 5/4, A <= 5/2`:
For EVERY `s ∈ (1, 5/4]`, `A <= 5/2`, and slab state `(u, I, T)` in `u ∈ [m - r, m + r]`
(`r = (33/64) d`) with `I >= 0`, `I + T = u (J - u)`, `u23 > 0` (`u23^3 = u^2`), `m23^3 = m^2`,
and upper ceiling `u23 * I <= (3/10) m^2 m23`, proves the five algebraic margins:
1. Ion pressure cap `I < (319/1000) * m^2`.
2. Uniform sonic positivity `D = u^2 - (5/3) I - T > 1/2000`.
3. Uniform electron-temperature positivity `T > 1/5`.
4. Left-face algebraic margin `(16/27) (r/m)^3 <= (1/20) (l/m)^2 (8/5 - l/m)`.
5. Left-face exchange-vs-drift margin `(2/3) A (11/20) (J/l - 1) (32/27) (r/l) r^2 < 2 r^2 - d^2 / 2`.
(Inferring the electron-fraction cap `<= 11/20` and inward left-face velocity sign additionally
requires the shock ODE model, lower ion-entropy floor `w >= e(1)`, and `a ∈ (0, 1], lambda > 0`.) -/
theorem two_slab_trapping_extended_to_five_fourths
    (s A u I T u23 m23 : ℝ)
    (hs1 : 1 < s) (hs54 : s ≤ 5 / 4)
    (hA52 : A ≤ 5 / 2)
    (hu23_pos : 0 < u23) (hu23_cube : u23 ^ 3 = u ^ 2)
    (hm23_cube : m23 ^ 3 = ((5 * s + 3) / (8 * s)) ^ 2)
    (hI_nn : 0 ≤ I)
    (hsum : I + T = u * ((5 * s + 3) / (5 * s) - u))
    (hu_lo : (5 * s + 3) / (8 * s) - (33 / 64) * (3 * (s - 1) / (4 * s)) ≤ u)
    (hu_hi : u ≤ (5 * s + 3) / (8 * s) + (33 / 64) * (3 * (s - 1) / (4 * s)))
    (hw_ceil : u23 * I ≤ (3 / 10) * ((5 * s + 3) / (8 * s)) ^ 2 * m23) :
    let J : ℝ := (5 * s + 3) / (5 * s)
    let m : ℝ := (5 * s + 3) / (8 * s)
    let d : ℝ := 3 * (s - 1) / (4 * s)
    let r : ℝ := (33 / 64) * d
    let l : ℝ := m - r
    (I < (319 / 1000) * m ^ 2) ∧
    ((1 / 2000 : ℝ) < u ^ 2 - (5 / 3) * I - T) ∧
    ((1 / 5 : ℝ) < T) ∧
    ((16 / 27 : ℝ) * (r / m) ^ 3 ≤ (1 / 20) * (l / m) ^ 2 * (8 / 5 - l / m)) ∧
    ((2 / 3 : ℝ) * A * (11 / 20) * (J / l - 1) * (32 / 27) * (r / l) * r ^ 2 <
      2 * r ^ 2 - d ^ 2 / 2) := by
  set J : ℝ := (5 * s + 3) / (5 * s)
  set m : ℝ := (5 * s + 3) / (8 * s)
  set d : ℝ := 3 * (s - 1) / (4 * s)
  set r : ℝ := (33 / 64) * d
  set l : ℝ := m - r
  set rho : ℝ := 33 / 64
  set rmax : ℝ := rho * (6 / 37)
  set Xlo : ℝ := 1 - rmax
  set Xhi : ℝ := 1 + rmax
  set Icap : ℝ := 319 / 1000
  have hspos : 0 < s := by linarith
  have h5s3 : 0 < 5 * s + 3 := by linarith
  have h8s : 0 < 8 * s := by linarith
  have hm_ge : (37 / 40 : ℝ) ≤ m := by
    dsimp [m]; rw [le_div_iff₀ h8s]; linarith
  have hm_pos : 0 < m := by linarith
  have hm_ne : m ≠ 0 := ne_of_gt hm_pos
  have hdm_eq : d / m = 6 * (s - 1) / (5 * s + 3) := by dsimp [d, m]; field_simp [ne_of_gt hspos, ne_of_gt h5s3]; ring
  have hdm_pos : 0 < d / m := by rw [hdm_eq]; exact div_pos (by linarith) h5s3
  have hdm_le : d / m ≤ 6 / 37 := by rw [hdm_eq, div_le_div_iff₀ h5s3 (by norm_num)]; linarith
  have hr_pos : 0 < r := by dsimp [r, d]; positivity
  have hrm_le : r / m ≤ rmax := by have h1 : r / m = rho * (d / m) := (by dsimp [r, rho]; ring); rw [h1]; dsimp [rmax, rho]; linarith
  have hrm_pos : 0 < r / m := div_pos hr_pos hm_pos
  set X : ℝ := u / m
  have hX_lo : Xlo ≤ X := by
    have h1 : m - r = m * (1 - r / m) := by field_simp [hm_ne]
    have h2 : 1 - r / m ≤ X := by dsimp [X]; rw [le_div_iff₀ hm_pos]; linarith only [hu_lo, h1]
    exact le_trans (sub_le_sub_left hrm_le 1) h2
  have hX_hi : X ≤ Xhi := by
    have h1 : X ≤ 1 + r / m := by dsimp [X]; rw [div_le_iff₀ hm_pos]; field_simp [hm_ne]; linarith only [hu_hi]
    exact le_trans h1 (add_le_add (le_refl 1) hrm_le)
  have hXlo_pos : 0 < Xlo := by dsimp [Xlo, rmax, rho]; norm_num
  have hX_pos : 0 < X := lt_of_lt_of_le hXlo_pos hX_lo
  have hu_pos : 0 < u := by have : u = X * m := (by dsimp [X]; field_simp [hm_ne]); rw [this]; exact mul_pos hX_pos hm_pos
  have hI_lt : I < Icap * m ^ 2 := by
    have hcube_le := pow_le_pow_left₀ (mul_nonneg (le_of_lt hu23_pos) hI_nn) hw_ceil 3
    have hlhs_eq : (u23 * I) ^ 3 = u ^ 2 * I ^ 3 := by calc (u23 * I) ^ 3 = u23 ^ 3 * I ^ 3 := by ring
      _ = u ^ 2 * I ^ 3 := by rw [hu23_cube]
    have hrhs_eq : ((3 / 10 : ℝ) * m ^ 2 * m23) ^ 3 = (3 / 10 : ℝ) ^ 3 * m ^ 8 := by
      calc ((3 / 10 : ℝ) * m ^ 2 * m23) ^ 3 = (3 / 10 : ℝ) ^ 3 * m ^ 6 * m23 ^ 3 := by ring
        _ = (3 / 10 : ℝ) ^ 3 * m ^ 6 * m ^ 2 := by rw [hm23_cube]
        _ = (3 / 10 : ℝ) ^ 3 * m ^ 8 := by ring
    have hu2_ge : Xlo ^ 2 * m ^ 2 ≤ u ^ 2 := by
      have h1 : Xlo * m ≤ u := by have := mul_le_mul_of_nonneg_right hX_lo (le_of_lt hm_pos); dsimp [X] at this; rwa [div_mul_cancel₀ _ hm_ne] at this
      have h2 := pow_le_pow_left₀ (mul_nonneg (le_of_lt hXlo_pos) (le_of_lt hm_pos)) h1 2
      have h3 : Xlo ^ 2 * m ^ 2 = (Xlo * m) ^ 2 := by ring
      linarith only [h2, h3]
    have hnum_lt : (3 / 10 : ℝ) ^ 3 < Icap ^ 3 * Xlo ^ 2 := by dsimp [Icap, Xlo, rmax, rho]; norm_num
    have hstrict : Xlo ^ 2 * m ^ 2 * I ^ 3 < Xlo ^ 2 * m ^ 2 * (Icap * m ^ 2) ^ 3 := by
      have h3 : Icap ^ 3 * Xlo ^ 2 * m ^ 8 = Xlo ^ 2 * m ^ 2 * (Icap * m ^ 2) ^ 3 := by ring
      calc Xlo ^ 2 * m ^ 2 * I ^ 3 ≤ u ^ 2 * I ^ 3 := mul_le_mul_of_nonneg_right hu2_ge (pow_nonneg hI_nn 3)
        _ = (u23 * I) ^ 3 := hlhs_eq.symm
        _ ≤ ((3 / 10 : ℝ) * m ^ 2 * m23) ^ 3 := hcube_le
        _ = (3 / 10 : ℝ) ^ 3 * m ^ 8 := hrhs_eq
        _ < Icap ^ 3 * Xlo ^ 2 * m ^ 8 := mul_lt_mul_of_pos_right hnum_lt (pow_pos hm_pos 8)
        _ = Xlo ^ 2 * m ^ 2 * (Icap * m ^ 2) ^ 3 := h3
    have hI3_lt := lt_of_mul_lt_mul_left hstrict (le_of_lt (by positivity : 0 < Xlo ^ 2 * m ^ 2))
    by_contra hge
    have hpow := pow_le_pow_left₀ (by dsimp [Icap]; positivity) (le_of_not_gt hge) 3
    linarith only [hI3_lt, hpow]
  have hJm : J = (8 / 5 : ℝ) * m := by dsimp [J, m]; field_simp [ne_of_gt hspos]
  have hu_eq : u = X * m := by dsimp [X]; field_simp [hm_ne]
  have hD_gt : (1 / 2000 : ℝ) < u ^ 2 - (5 / 3) * I - T := by
    have hD_rew : u ^ 2 - (5 / 3) * I - T = (2 * X ^ 2 - (8 / 5) * X) * m ^ 2 - (2 / 3) * I := by
      have hT : T = u * (J - u) - I := by linarith only [hsum]
      rw [hT, hJm, hu_eq]; ring
    have hquad_mono : 2 * Xlo ^ 2 - (8 / 5) * Xlo ≤ 2 * X ^ 2 - (8 / 5) * X := by
      have hdiff : (2 * X ^ 2 - (8 / 5) * X) - (2 * Xlo ^ 2 - (8 / 5) * Xlo) = (X - Xlo) * (2 * (X + Xlo) - 8 / 5) := by ring
      have hXlo_ge : (4 / 5 : ℝ) ≤ Xlo := by dsimp [Xlo, rmax, rho]; norm_num
      have hadd := add_le_add (le_trans hXlo_ge hX_lo) hXlo_ge
      have hprod := mul_nonneg (sub_nonneg.mpr hX_lo) (by linarith only [hadd] : 0 ≤ 2 * (X + Xlo) - 8 / 5)
      linarith only [hdiff, hprod]
    have hmargin : (1 / 2000 : ℝ) < (2 * Xlo ^ 2 - (8 / 5) * Xlo - (2 / 3) * Icap) * (37 / 40) ^ 2 := by dsimp [Xlo, rmax, rho, Icap]; norm_num
    have hbase_pos : 0 < 2 * Xlo ^ 2 - (8 / 5) * Xlo - (2 / 3) * Icap := by dsimp [Xlo, rmax, rho, Icap]; norm_num
    have hstep1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hm_ge 2) (le_of_lt hbase_pos)
    have hstep2 := mul_le_mul_of_nonneg_right hquad_mono (sq_nonneg m)
    have hstep3 : (2 / 3 : ℝ) * I < (2 / 3) * (Icap * m ^ 2) := mul_lt_mul_of_pos_left hI_lt (by norm_num)
    rw [hD_rew]
    calc (1 / 2000 : ℝ) < (2 * Xlo ^ 2 - (8 / 5) * Xlo - (2 / 3) * Icap) * (37 / 40) ^ 2 := hmargin
      _ ≤ (2 * Xlo ^ 2 - (8 / 5) * Xlo - (2 / 3) * Icap) * m ^ 2 := hstep1
      _ = (2 * Xlo ^ 2 - (8 / 5) * Xlo) * m ^ 2 - (2 / 3) * (Icap * m ^ 2) := by ring
      _ < (2 * X ^ 2 - (8 / 5) * X) * m ^ 2 - (2 / 3) * I :=
            lt_of_le_of_lt (sub_le_sub_right hstep2 _) (sub_lt_sub_left hstep3 _)
  -- 3. Uniform strict electron-temperature positivity T > 1/5.
  have hT_gt : (1 / 5 : ℝ) < T := by
    have hT_rew : T = (X * (8 / 5 - X)) * m ^ 2 - I := by
      have hT : T = u * (J - u) - I := by linarith only [hsum]
      rw [hT, hJm, hu_eq]; ring
    have hquad_mono : Xhi * (8 / 5 - Xhi) ≤ X * (8 / 5 - X) := by
      have hdiff : X * (8 / 5 - X) - Xhi * (8 / 5 - Xhi) =
          (Xhi - X) * (X + Xhi - 8 / 5) := by ring
      have hXlo_ge : (4 / 5 : ℝ) ≤ Xlo := by dsimp [Xlo, rmax, rho]; norm_num
      have hXhi_ge : (4 / 5 : ℝ) ≤ Xhi := by dsimp [Xhi, rmax, rho]; norm_num
      have hadd : (4 / 5 : ℝ) + 4 / 5 ≤ X + Xhi := add_le_add (le_trans hXlo_ge hX_lo) hXhi_ge
      have hpos2 : 0 ≤ X + Xhi - 8 / 5 := by linarith only [hadd]
      have hprod : 0 ≤ (Xhi - X) * (X + Xhi - 8 / 5) :=
        mul_nonneg (sub_nonneg.mpr hX_hi) hpos2
      linarith only [hdiff, hprod]
    have hmargin : (1 / 5 : ℝ) < (Xhi * (8 / 5 - Xhi) - Icap) * (37 / 40) ^ 2 := by
      dsimp [Xhi, rmax, rho, Icap]; norm_num
    have hbase_pos : 0 < Xhi * (8 / 5 - Xhi) - Icap := by
      dsimp [Xhi, rmax, rho, Icap]; norm_num
    have hm2_ge : (37 / 40 : ℝ) ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (by norm_num) hm_ge 2
    have hstep1 : (Xhi * (8 / 5 - Xhi) - Icap) * (37 / 40) ^ 2 ≤
        (Xhi * (8 / 5 - Xhi) - Icap) * m ^ 2 :=
      mul_le_mul_of_nonneg_left hm2_ge (le_of_lt hbase_pos)
    have hstep2 : Xhi * (8 / 5 - Xhi) * m ^ 2 ≤ X * (8 / 5 - X) * m ^ 2 :=
      mul_le_mul_of_nonneg_right hquad_mono (sq_nonneg m)
    rw [hT_rew]
    calc
      (1 / 5 : ℝ) < (Xhi * (8 / 5 - Xhi) - Icap) * (37 / 40) ^ 2 := hmargin
      _ ≤ (Xhi * (8 / 5 - Xhi) - Icap) * m ^ 2 := hstep1
      _ = Xhi * (8 / 5 - Xhi) * m ^ 2 - Icap * m ^ 2 := by ring
      _ < X * (8 / 5 - X) * m ^ 2 - I :=
            lt_of_le_of_lt (sub_le_sub_right hstep2 _) (sub_lt_sub_left hI_lt _)
  -- 4. Sharpened electron-fraction cap on l = m - r.
  have hlm_eq : l / m = 1 - r / m := by dsimp [l]; field_simp [hm_ne]
  have hlm_ge : Xlo ≤ l / m := by
    rw [hlm_eq]
    change 1 - rmax ≤ 1 - r / m
    linarith only [hrm_le]
  have hlm_le1 : l / m ≤ 1 := by rw [hlm_eq]; linarith only [hrm_pos]
  have hlm_pos : 0 < l / m := lt_of_lt_of_le hXlo_pos hlm_ge
  have hl_pos : 0 < l := by
    have : l = (l / m) * m := by field_simp [hm_ne]
    rw [this]; exact mul_pos hlm_pos hm_pos
  have hfrac_cap : (16 / 27 : ℝ) * (r / m) ^ 3 ≤ (1 / 20) * (l / m) ^ 2 * (8 / 5 - l / m) := by
    have h1 : (16 / 27 : ℝ) * (r / m) ^ 3 ≤ (16 / 27 : ℝ) * rmax ^ 3 := by
      have := pow_le_pow_left₀ (le_of_lt hrm_pos) hrm_le 3
      linarith only [this]
    have h2 : (16 / 27 : ℝ) * rmax ^ 3 ≤ (1 / 20) * Xlo ^ 2 * (8 / 5 - Xlo) := by
      dsimp [rmax, Xlo, rho]; norm_num
    have h3 : (1 / 20 : ℝ) * Xlo ^ 2 * (8 / 5 - Xlo) ≤ (1 / 20) * (l / m) ^ 2 * (8 / 5 - l / m) := by
      have hdiff : (l / m) ^ 2 * (8 / 5 - l / m) - Xlo ^ 2 * (8 / 5 - Xlo) =
          (l / m - Xlo) * ((8 / 5) * (l / m + Xlo) - ((l / m) ^ 2 + (l / m) * Xlo + Xlo ^ 2)) := by
        ring
      have hXlo_le1 : Xlo ≤ 1 := by dsimp [Xlo, rmax, rho]; norm_num
      have hXlo_ge45 : (4 / 5 : ℝ) ≤ Xlo := by dsimp [Xlo, rmax, rho]; norm_num
      have hfac : 0 ≤ (8 / 5) * (l / m + Xlo) - ((l / m) ^ 2 + (l / m) * Xlo + Xlo ^ 2) := by
        have hlm2 : (l / m) ^ 2 ≤ l / m := by nlinarith only [hlm_pos, hlm_le1]
        have hX2 : Xlo ^ 2 ≤ Xlo := by nlinarith only [hXlo_pos, hXlo_le1]
        have hprod : (l / m) * Xlo ≤ (3 / 5) * (l / m + Xlo) := by
          nlinarith only [hlm_ge, hlm_le1, hXlo_ge45, hXlo_le1]
        linarith only [hlm2, hX2, hprod]
      have hprod_nn : 0 ≤ (l / m - Xlo) *
          ((8 / 5) * (l / m + Xlo) - ((l / m) ^ 2 + (l / m) * Xlo + Xlo ^ 2)) :=
        mul_nonneg (by linarith only [hlm_ge]) hfac
      linarith only [hdiff, hprod_nn]
    linarith only [h1, h2, h3]
  -- 5. Strict inward left-face velocity sign across ALL A in (0, 5/2], a in (0, 1], lambda > 0.
  have hinward : (2 / 3 : ℝ) * A * (11 / 20) * (J / l - 1) * (32 / 27) * (r / l) * r ^ 2 <
      2 * r ^ 2 - d ^ 2 / 2 := by
    have hJl : J / l - 1 ≤ 8 / (5 * Xlo) - 1 := by
      have h1 : J / l = (8 / 5) / (l / m) := by
        rw [hJm]; field_simp [hm_ne, ne_of_gt hl_pos]
      rw [h1]
      have h2 : (8 / 5 : ℝ) / (l / m) ≤ 8 / (5 * Xlo) := by
        rw [div_le_div_iff₀ hlm_pos (by positivity)]
        linarith only [hlm_ge]
      linarith only [h2]
    have hJl_nn : 0 ≤ J / l - 1 := by
      have h1 : J / l = (8 / 5) / (l / m) := by
        rw [hJm]; field_simp [hm_ne, ne_of_gt hl_pos]
      rw [h1]
      have : 1 ≤ (8 / 5 : ℝ) / (l / m) := (one_le_div hlm_pos).mpr (by linarith only [hlm_le1])
      linarith only [this]
    have hrl : r / l ≤ rmax / Xlo := by
      have h1 : r / l = (r / m) / (l / m) := by field_simp [hm_ne, ne_of_gt hl_pos]
      rw [h1, div_le_div_iff₀ hlm_pos hXlo_pos]
      have hrmax_pos : 0 < rmax := by dsimp [rmax, rho]; norm_num
      have hstep1 : (r / m) * Xlo ≤ rmax * Xlo := mul_le_mul_of_nonneg_right hrm_le (le_of_lt hXlo_pos)
      have hstep2 : rmax * Xlo ≤ rmax * (l / m) := mul_le_mul_of_nonneg_left hlm_ge (le_of_lt hrmax_pos)
      linarith only [hstep1, hstep2]
    have hrl_nn : 0 ≤ r / l := div_nonneg (le_of_lt hr_pos) (le_of_lt hl_pos)
    have hq_rew : 2 * r ^ 2 - d ^ 2 / 2 = (2 - 1 / (2 * rho ^ 2)) * r ^ 2 := by
      dsimp [r, rho]; ring
    have hnum_strict : (5 / 3 : ℝ) * (11 / 20) * (8 / (5 * Xlo) - 1) * (32 / 27) * (rmax / Xlo) <
        2 - 1 / (2 * rho ^ 2) := by
      dsimp [Xlo, rmax, rho]; norm_num
    have hcoeff_le : (2 / 3 : ℝ) * A * (11 / 20) * (J / l - 1) * (32 / 27) * (r / l) ≤
        (5 / 3 : ℝ) * (11 / 20) * (8 / (5 * Xlo) - 1) * (32 / 27) * (rmax / Xlo) := by
      have hA_le : (2 / 3 : ℝ) * A * (11 / 20) ≤ (5 / 3 : ℝ) * (11 / 20) := by linarith only [hA52]
      have hprod1 : (2 / 3 : ℝ) * A * (11 / 20) * (J / l - 1) ≤
          (5 / 3 : ℝ) * (11 / 20) * (8 / (5 * Xlo) - 1) :=
        mul_le_mul hA_le hJl hJl_nn (by norm_num)
      have hprod2 : (2 / 3 : ℝ) * A * (11 / 20) * (J / l - 1) * (32 / 27) ≤
          (5 / 3 : ℝ) * (11 / 20) * (8 / (5 * Xlo) - 1) * (32 / 27) := by linarith only [hprod1]
      have h32_nn : 0 ≤ (5 / 3 : ℝ) * (11 / 20) * (8 / (5 * Xlo) - 1) * (32 / 27) := by
        dsimp [Xlo, rmax, rho]; norm_num
      exact mul_le_mul hprod2 hrl hrl_nn h32_nn
    rw [hq_rew]
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr_pos
    exact mul_lt_mul_of_pos_right (lt_of_le_of_lt hcoeff_le hnum_strict) hr2
  exact ⟨hI_lt, hD_gt, hT_gt, hfrac_cap, hinward⟩

/-- Interval-Wide Subcritical Two-Slab Breakdown on `[63/50, 19/15)` (covering the ENTIRE
`ExchangeVsSonicDisjointCertified` classifier interval `[63/50, s_0)` and beyond, for EVERY `A >= 1`
and EVERY admissible left slab face `0 < l <= u_+(s)`):
For EVERY `s ∈ [63/50, 19/15)`, EVERY `A >= 1`, and EVERY admissible left boundary `0 < l <= u_+(s)`
(`r = m - l >= d/2`, `q(l) >= 0`) with `l23^3 = l^2`, `m23^3 = m^2`, `up23^3 = u_+^2`, and
`e_up^3 = u_+^5 (J - u_+)^3 / 8`:
1. The shock is strictly subcritical (`D(u_+, I_+) > 0`).
2. Sonic positivity at `l` under `e(m) = (3/10) m^2 m23` forces `l > (9157/10000) m`, hence
   `0 <= q(l) = 2 (m - l)^2 - d^2 / 2 < 990527 / 8064000000`.
3. Simultaneously, `(s+3)^5 (5s-1)^3 > (1001/1000)^3 * 65536 * s^5` (positive Taylor expansion in
   `s - 63/50 >= 0`) gives `e_up > (1001/1000) e1`, so the adverse exchange floor strictly exceeds
   `53 / 404700 > 990527 / 8064000000 > q(l)` uniformly across ALL `s ∈ [63/50, 19/15)` and `A >= 1`. -/
theorem subcritical_two_slab_exchange_sonic_disjointness
    (s A l l23 m23 up23 eup : ℝ)
    (hs_lo : 63 / 50 ≤ s) (hs_hi : s < 19 / 15) (hA : 1 ≤ A)
    (hl_pos : 0 < l) (hl_le : l ≤ (s + 3) / (4 * s))
    (hl23_pos : 0 < l23) (hl23_cube : l23 ^ 3 = l ^ 2)
    (hm23_pos : 0 < m23) (hm23_cube : m23 ^ 3 = ((5 * s + 3) / (8 * s)) ^ 2)
    (hup23_pos : 0 < up23) (hup23_cube : up23 ^ 3 = ((s + 3) / (4 * s)) ^ 2)
    (heup_pos : 0 < eup)
    (heup_cube : eup ^ 3 = ((s + 3) / (4 * s)) ^ 5 * ((5 * s + 3) / (5 * s) - (s + 3) / (4 * s)) ^ 3 / 8)
    (hsonic_l : 0 < 2 * l ^ 2 - ((5 * s + 3) / (5 * s)) * l -
      (2 / 3) * ((3 / 10) * ((5 * s + 3) / (8 * s)) ^ 2 * m23 / l23)) :
    let d : ℝ := 3 * (s - 1) / (4 * s)
    let J : ℝ := (5 * s + 3) / (5 * s)
    let m : ℝ := (5 * s + 3) / (8 * s)
    let up : ℝ := (s + 3) / (4 * s)
    let e1 : ℝ := (J - 1) / 2
    (0 < up ^ 2 - (8 / 3) * (up * (J - up) / 2)) ∧
    ((9157 / 10000 : ℝ) * m < l) ∧
    (0 ≤ 2 * (m - l) ^ 2 - d ^ 2 / 2 ∧ 2 * (m - l) ^ 2 - d ^ 2 / 2 < 990527 / 8064000000) ∧
    (990527 / 8064000000 < (2 * A / 3) * (J / up - 1) * (eup - e1) / up23) ∧
    (2 * (m - l) ^ 2 - d ^ 2 / 2 < (2 * A / 3) * (J / up - 1) * (eup - e1) / up23) := by
  set m : ℝ := (5 * s + 3) / (8 * s); set up : ℝ := (s + 3) / (4 * s)
  set J : ℝ := (5 * s + 3) / (5 * s); set d : ℝ := 3 * (s - 1) / (4 * s)
  set X : ℝ := l / m
  have hs_pos : 0 < s := by linarith
  have hsne : s ≠ 0 := ne_of_gt hs_pos
  have hm_pos : 0 < m := by dsimp [m]; positivity
  have hm_ne : m ≠ 0 := ne_of_gt hm_pos
  have hd_pos : 0 < d := by dsimp [d]; exact div_pos (by linarith) (by positivity)
  have hmd : m - up = d / 2 := by dsimp [m, up, d]; field_simp [hsne]; ring
  have hl_hi : l < m := by linarith [hl_le, hmd, hd_pos]
  have hm_le : m ≤ 155 / 168 := by dsimp [m]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hd_ge : 13 / 84 ≤ d := by dsimp [d]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hup_le : up ≤ 71 / 84 := by dsimp [up]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hX_gt45 : (4 / 5 : ℝ) < X := by
    have hquad_pos : 0 < 2 * l ^ 2 - J * l := by
      rw [← sub_add_cancel (2 * l ^ 2 - J * l) ((2 / 3 : ℝ) * ((3 / 10) * m ^ 2 * m23 / l23))]
      exact add_pos hsonic_l (by positivity)
    have hfac : 2 * l ^ 2 - J * l = l * (2 * l - J) := by ring
    rw [hfac] at hquad_pos
    have h2l : J < 2 * l := sub_pos.mp (pos_of_mul_pos_right hquad_pos (le_of_lt hl_pos))
    have h45_eq : (4 / 5 : ℝ) * m = J / 2 := by dsimp [m, J]; field_simp [hsne]; ring
    change (4 / 5 : ℝ) < l / m; rw [lt_div_iff₀ hm_pos, h45_eq, div_lt_iff₀ (by norm_num), mul_comm]; exact h2l
  have hX_lt1 : X < 1 := by change l / m < 1; rw [div_lt_one hm_pos]; exact hl_hi
  have h10X_pos : 0 < 10 * X ^ 2 - 8 * X := by nlinarith only [hX_gt45]
  have hrew : (10 * X ^ 2 - 8 * X) * l23 > m23 := by
    have hmul : 0 < (2 * l ^ 2 - J * l) * l23 - (1 / 5) * m ^ 2 * m23 := by
      have h1 := mul_lt_mul_of_pos_right hsonic_l hl23_pos
      have h2 : (2 * l ^ 2 - J * l - (2 / 3) * ((3 / 10) * m ^ 2 * m23 / l23)) * l23 =
          (2 * l ^ 2 - J * l) * l23 - (1 / 5) * m ^ 2 * m23 := by field_simp [ne_of_gt hl23_pos]; ring
      linarith
    have h5 : (2 * l ^ 2 - J * l) * l23 = (1 / 5) * m ^ 2 * ((10 * X ^ 2 - 8 * X) * l23) := by
      have hJm : J = (8 / 5) * m := by dsimp [J, m]; field_simp [hsne]
      have hlX : l = X * m := by dsimp [X]; field_simp [hm_ne]
      rw [hJm, hlX]; ring
    rw [h5] at hmul; have hm2 : 0 < (1 / 5 : ℝ) * m ^ 2 := (by positivity); nlinarith only [hmul, hm2]
  have hcube_gt : 1 < X ^ 2 * (10 * X ^ 2 - 8 * X) ^ 3 := by
    have hpow := pow_lt_pow_left₀ hrew (le_of_lt hm23_pos) (by norm_num : 3 ≠ 0)
    have hR : ((10 * X ^ 2 - 8 * X) * l23) ^ 3 = (10 * X ^ 2 - 8 * X) ^ 3 * l ^ 2 := by
      calc ((10 * X ^ 2 - 8 * X) * l23) ^ 3 = (10 * X ^ 2 - 8 * X) ^ 3 * l23 ^ 3 := by ring
        _ = (10 * X ^ 2 - 8 * X) ^ 3 * l ^ 2 := by rw [hl23_cube]
    have hdiv : (10 * X ^ 2 - 8 * X) ^ 3 * l ^ 2 = m ^ 2 * (X ^ 2 * (10 * X ^ 2 - 8 * X) ^ 3) := by
      dsimp [X]; field_simp [hm_ne]
    have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm_pos
    nlinarith only [hpow, hR, hdiv, hm23_cube, hm2]
  have hl_gt : (9157 / 10000 : ℝ) * m < l := by
    by_contra hle
    have hX_le : X ≤ 9157 / 10000 := by
      change l / m ≤ 9157 / 10000; rw [div_le_iff₀ hm_pos]; linarith
    have h10_le : 10 * X ^ 2 - 8 * X ≤ 10 * (9157 / 10000 : ℝ) ^ 2 - 8 * (9157 / 10000) := by
      have hdiff : (10 * (9157 / 10000 : ℝ) ^ 2 - 8 * (9157 / 10000)) - (10 * X ^ 2 - 8 * X) =
          (9157 / 10000 - X) * (10 * (9157 / 10000 + X) - 8) := by ring
      nlinarith only [hdiff, hX_le, hX_gt45]
    have hprod_le := mul_le_mul (by nlinarith only [hX_le, hX_gt45] : X ^ 2 ≤ (9157 / 10000 : ℝ) ^ 2)
      (pow_le_pow_left₀ (le_of_lt h10X_pos) h10_le 3) (pow_nonneg (le_of_lt h10X_pos) 3) (by norm_num)
    have hnum : (9157 / 10000 : ℝ) ^ 2 * (10 * (9157 / 10000) ^ 2 - 8 * (9157 / 10000)) ^ 3 < 1 := by norm_num
    linarith only [hcube_gt, hprod_le, hnum]
  have hql_lt : 2 * (m - l) ^ 2 - d ^ 2 / 2 < 990527 / 8064000000 := by
    have hr_lt : m - l < (155 / 168 : ℝ) * (843 / 10000) := by nlinarith only [hl_gt, hm_le]
    have hr_pos : 0 < m - l := by linarith
    have hsq1 : (m - l) ^ 2 < ((155 / 168 : ℝ) * (843 / 10000)) ^ 2 := pow_lt_pow_left₀ hr_lt (le_of_lt hr_pos) (by norm_num)
    have hsq2 : (13 / 84 : ℝ) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by norm_num) hd_ge 2
    have hnum : 2 * ((155 / 168 : ℝ) * (843 / 10000)) ^ 2 - (13 / 84) ^ 2 / 2 = 990527 / 8064000000 := by norm_num
    linarith only [hsq1, hsq2, hnum]
  have heup_gt : (1001 / 1000 : ℝ) * ((J - 1) / 2) < eup := by
    set t : ℝ := s - 63 / 50
    have ht_nn : 0 ≤ t := by dsimp [t]; linarith
    have hpoly : (s + 3) ^ 5 * (5 * s - 1) ^ 3 - (1001 / 1000 : ℝ) ^ 3 * 65536 * s ^ 5 =
        565126073228899593 / 4882812500000000 + (19297251904275117 / 2441406250000) * t +
        (5048743853105811 / 97656250000) * t ^ 2 + (135848921138811 / 976562500) * t ^ 3 +
        (13957525309119 / 78125000) * t ^ 4 + (219069350247 / 1953125) * t ^ 5 +
        (157863 / 5) * t ^ 6 + 3060 * t ^ 7 + 125 * t ^ 8 := by dsimp [t]; ring
    have hpoly_pos : 0 < (s + 3) ^ 5 * (5 * s - 1) ^ 3 - (1001 / 1000 : ℝ) ^ 3 * 65536 * s ^ 5 := by
      rw [hpoly]; positivity
    have hdiff3 : eup ^ 3 - ((1001 / 1000 : ℝ) * ((J - 1) / 2)) ^ 3 =
        27 * ((s + 3) ^ 5 * (5 * s - 1) ^ 3 - (1001 / 1000 : ℝ) ^ 3 * 65536 * s ^ 5) / (65536000 * s ^ 8) := by
      rw [heup_cube]; dsimp [up, J]; field_simp [hsne]; ring
    have h3_lt : ((1001 / 1000 : ℝ) * ((J - 1) / 2)) ^ 3 < eup ^ 3 := by
      have : 0 < 27 * ((s + 3) ^ 5 * (5 * s - 1) ^ 3 - (1001 / 1000 : ℝ) ^ 3 * 65536 * s ^ 5) / (65536000 * s ^ 8) := by
        positivity
      linarith only [hdiff3, this]
    by_contra hle
    have hpow := pow_le_pow_left₀ (le_of_lt heup_pos) (le_of_not_gt hle) 3
    linarith only [hpow, h3_lt]
  have hup23_lt : up23 < 9 / 10 := by
    by_contra hge
    have hpow : (9 / 10 : ℝ) ^ 3 ≤ up23 ^ 3 := pow_le_pow_left₀ (by norm_num) (le_of_not_gt hge) 3
    have hup_sq : up ^ 2 ≤ (71 / 84 : ℝ) ^ 2 := pow_le_pow_left₀ (by dsimp [up]; positivity) hup_le 2
    have hnum : (71 / 84 : ℝ) ^ 2 < (9 / 10 : ℝ) ^ 3 := by norm_num
    linarith only [hpow, hup23_cube, hup_sq, hnum]
  have hexch_gt : 990527 / 8064000000 < (2 * A / 3) * (J / up - 1) * (eup - (J - 1) / 2) / up23 := by
    have hJup_eq : J / up - 1 = (15 * s - 3) / (5 * (s + 3)) := by
      dsimp [J, up]; field_simp [hsne, ne_of_gt (by linarith : 0 < s + 3)]; ring
    have hJup_ge : (53 / 71 : ℝ) ≤ J / up - 1 := by
      rw [hJup_eq, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have he1_eq : (J - 1) / 2 = 3 / (10 * s) := by dsimp [J]; field_simp [hsne]; ring
    have he1_gt : (9 / 38 : ℝ) < (J - 1) / 2 := by
      rw [he1_eq, div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
    have he_diff : (9 / 38000 : ℝ) < eup - (J - 1) / 2 := by linarith only [heup_gt, he1_gt]
    have hnum_gt : (2 / 3 : ℝ) * (53 / 71) * (9 / 38000) / (9 / 10) <
        (2 * A / 3) * (J / up - 1) * (eup - (J - 1) / 2) / up23 := by
      rw [div_lt_div_iff₀ (by norm_num) hup23_pos]
      have h1 : (2 / 3 : ℝ) * (53 / 71) ≤ (2 * A / 3) * (J / up - 1) := by nlinarith only [hA, hJup_ge]
      nlinarith only [h1, he_diff, hup23_lt]
    have hcan : (990527 / 8064000000 : ℝ) < (2 / 3) * (53 / 71) * (9 / 38000) / (9 / 10) := by norm_num
    linarith only [hnum_gt, hcan]
  have hql_nn : 0 ≤ 2 * (m - l) ^ 2 - d ^ 2 / 2 := by
    have hml_ge : d / 2 ≤ m - l := by rw [← hmd]; exact sub_le_sub_left hl_le m
    have hsq : (d / 2) ^ 2 ≤ (m - l) ^ 2 := pow_le_pow_left₀ (by linarith) hml_ge 2
    linarith only [hsq]
  have hsub := (downstream_sonic_threshold_19_15 s hs_pos).2.mpr hs_hi
  exact ⟨hsub, hl_gt, ⟨hql_nn, hql_lt⟩, hexch_gt, lt_trans hql_lt hexch_gt⟩

/-- Exact Flat-Ceiling Sonic Collapse Criteria (`D_flat <= 0 <-> g(s) <= 1` and
`D_flat < 0 <-> g(s) < 1`) on `(1, 19/15)` and Threshold Uniqueness/Bracket:
1. `g(s) = X_up(s)^2 (10 X_up(s)^2 - 8 X_up(s))^3` is strictly decreasing on `(1, 19/15)` with
   `g(63/50) > 1 > g(2523/2000) > g(631/500)`, so any root `s_0` of `g(s) = 1` in `(1, 19/15)` is
   unique and lies in `(63/50, 2523/2000)` (formal IVT existence is outside this algebraic module).
2. For EVERY subcritical `s ∈ (1, 19/15)` and `m23, up23 > 0` (`m23^3 = m^2, up23^3 = up^2`),
   strict sonic positivity fails (`D_flat <= 0`) IF AND ONLY IF `g(s) <= 1`, and `D_flat < 0`
   IF AND ONLY IF `g(s) < 1` (agreeing with the Rust strict `< 1` classifier on all rational
   inputs, since `8 X^5 (5 X - 4)^3 = 1` has no rational root in `(4/5, 1)`).
3. Corollary: every `s ∈ [2523/2000, 19/15)` (hence `[631/500, 19/15)`) satisfies `g(s) < 1`. -/
theorem flat_entropy_ceiling_sonic_collapse_at_101_80
    (s1 s2 s m23 up23 : ℝ)
    (hs1_lo : 1 < s1) (hs12 : s1 < s2) (hs2_hi : s2 < 19 / 15)
    (hs_lo : 1 < s) (hs_hi : s < 19 / 15)
    (hm23_pos : 0 < m23) (hm23_cube : m23 ^ 3 = ((5 * s + 3) / (8 * s)) ^ 2)
    (hup23_pos : 0 < up23) (hup23_cube : up23 ^ 3 = ((s + 3) / (4 * s)) ^ 2) :
    let Xup := fun x : ℝ => 2 * (x + 3) / (5 * x + 3)
    let g := fun x : ℝ => (Xup x) ^ 2 * (10 * (Xup x) ^ 2 - 8 * Xup x) ^ 3
    let up : ℝ := (s + 3) / (4 * s)
    let J : ℝ := (5 * s + 3) / (5 * s)
    let m : ℝ := (5 * s + 3) / (8 * s)
    (g s2 < g s1) ∧
    (1 < g (63 / 50) ∧ g (2523 / 2000) < 1 ∧ g (631 / 500) < 1) ∧
    (∀ a b : ℝ, 1 < a → a < 19 / 15 → 1 < b → b < 19 / 15 → g a = 1 → g b = 1 →
      a = b ∧ (63 / 50 : ℝ) < a ∧ a < 2523 / 2000) ∧
    (0 < up ^ 2 - (8 / 3) * (up * (J - up) / 2)) ∧
    ((2 * up ^ 2 - J * up - (2 / 3) * ((3 / 10) * m ^ 2 * m23 / up23) ≤ 0) ↔ g s ≤ 1) ∧
    ((2 * up ^ 2 - J * up - (2 / 3) * ((3 / 10) * m ^ 2 * m23 / up23) < 0) ↔ g s < 1) ∧
    (2523 / 2000 ≤ s → g s < 1) := by
  set Xup := fun x : ℝ => 2 * (x + 3) / (5 * x + 3)
  set g := fun x : ℝ => (Xup x) ^ 2 * (10 * (Xup x) ^ 2 - 8 * Xup x) ^ 3
  -- Helper: Xup is strictly decreasing and > 4/5 on (1, 19/15).
  have hXup_gt45 : ∀ x : ℝ, 1 < x → x < 19 / 15 → (4 / 5 : ℝ) < Xup x := by
    intro x hx1 hx19
    dsimp [Xup]; rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hXup_dec : ∀ a b : ℝ, 1 < a → a < b → b < 19 / 15 → Xup b < Xup a := by
    intro a b ha hab hb
    dsimp [Xup]; rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hg_mono : ∀ a b : ℝ, 1 < a → a < b → b < 19 / 15 → g b < g a := by
    intro a b ha hab hb
    have hXa := hXup_gt45 a ha (lt_trans hab hb)
    have hXb := hXup_gt45 b (lt_trans ha hab) hb
    have hXlt := hXup_dec a b ha hab hb
    have h10b_pos : 0 < 10 * (Xup b) ^ 2 - 8 * Xup b := by nlinarith
    have h10_lt : 10 * (Xup b) ^ 2 - 8 * Xup b < 10 * (Xup a) ^ 2 - 8 * Xup a := by
      have hdiff : (10 * (Xup a) ^ 2 - 8 * Xup a) - (10 * (Xup b) ^ 2 - 8 * Xup b) =
          (Xup a - Xup b) * (10 * (Xup a + Xup b) - 8) := by ring
      nlinarith
    have h2_lt : (Xup b) ^ 2 < (Xup a) ^ 2 := by nlinarith
    have h3_lt : (10 * (Xup b) ^ 2 - 8 * Xup b) ^ 3 < (10 * (Xup a) ^ 2 - 8 * Xup a) ^ 3 :=
      pow_lt_pow_left₀ h10_lt (le_of_lt h10b_pos) (by norm_num)
    dsimp [g]
    exact mul_lt_mul'' h2_lt h3_lt (sq_nonneg _) (pow_nonneg (le_of_lt h10b_pos) 3)
  have hg63 : (1 : ℝ) < g (63 / 50) := by dsimp [g, Xup]; norm_num
  have hg2523 : g (2523 / 2000) < 1 := by dsimp [g, Xup]; norm_num
  have hg631 : g (631 / 500) < 1 := by dsimp [g, Xup]; norm_num
  have huniq : ∀ a b : ℝ, 1 < a → a < 19 / 15 → 1 < b → b < 19 / 15 → g a = 1 → g b = 1 →
      a = b ∧ (63 / 50 : ℝ) < a ∧ a < 2523 / 2000 := by
    intro a b ha1 ha2 hb1 hb2 hga hgb
    have hab : a = b := by
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exfalso; have := hg_mono a b ha1 hlt hb2; linarith
      · exact heq
      · exfalso; have := hg_mono b a hb1 hgt ha2; linarith
    have hlo : (63 / 50 : ℝ) < a := by
      by_contra hle; rcases eq_or_lt_of_le (le_of_not_gt hle) with rfl | hlt
      · linarith
      · have := hg_mono a (63 / 50) ha1 hlt (by norm_num); linarith
    have hhi : a < 2523 / 2000 := by
      by_contra hge; rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hlt
      · linarith
      · have := hg_mono (2523 / 2000) a (by norm_num) hlt ha2; linarith
    exact ⟨hab, hlo, hhi⟩
  have hsub := (downstream_sonic_threshold_19_15 s (by linarith)).2.mpr hs_hi
  have hiff_both :
      ((2 * ((s + 3) / (4 * s)) ^ 2 - ((5 * s + 3) / (5 * s)) * ((s + 3) / (4 * s)) -
        (2 / 3) * ((3 / 10) * ((5 * s + 3) / (8 * s)) ^ 2 * m23 / up23) ≤ 0) ↔ g s ≤ 1) ∧
      ((2 * ((s + 3) / (4 * s)) ^ 2 - ((5 * s + 3) / (5 * s)) * ((s + 3) / (4 * s)) -
        (2 / 3) * ((3 / 10) * ((5 * s + 3) / (8 * s)) ^ 2 * m23 / up23) < 0) ↔ g s < 1) := by
    set up : ℝ := (s + 3) / (4 * s); set m : ℝ := (5 * s + 3) / (8 * s)
    have hs_pos : 0 < s := by linarith
    have h5s3 : 0 < 5 * s + 3 := by linarith
    have hm_pos : 0 < m := by dsimp [m]; positivity
    have hup_m : up / m = Xup s := by dsimp [up, m, Xup]; field_simp [ne_of_gt hs_pos, ne_of_gt h5s3]; ring
    have hX_gt := hXup_gt45 s hs_lo hs_hi
    have h10_pos : 0 < 10 * (Xup s) ^ 2 - 8 * Xup s := by nlinarith only [hX_gt]
    have hL : ((10 * (Xup s) ^ 2 - 8 * Xup s) * up23) ^ 3 = m ^ 2 * g s := by
      calc ((10 * (Xup s) ^ 2 - 8 * Xup s) * up23) ^ 3
          = (10 * (Xup s) ^ 2 - 8 * Xup s) ^ 3 * up23 ^ 3 := by ring
        _ = (10 * (Xup s) ^ 2 - 8 * Xup s) ^ 3 * up ^ 2 := by rw [hup23_cube]
        _ = m ^ 2 * ((up / m) ^ 2 * (10 * (Xup s) ^ 2 - 8 * Xup s) ^ 3) := by field_simp [ne_of_gt hm_pos]
        _ = m ^ 2 * g s := by rw [hup_m]
    have hfac : 2 * up ^ 2 - ((5 * s + 3) / (5 * s)) * up = (1 / 5) * m ^ 2 * (10 * (Xup s) ^ 2 - 8 * Xup s) := by
      dsimp [up, m, Xup]; field_simp [ne_of_gt hs_pos, ne_of_gt h5s3]; ring
    have hcoeff : (2 / 3 : ℝ) * ((3 / 10) * m ^ 2 * m23 / up23) = (1 / 5) * m ^ 2 * m23 / up23 := by ring
    have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm_pos
    have h5m2 : 0 < (1 / 5 : ℝ) * m ^ 2 := by positivity
    constructor
    · constructor
      · intro hle; rw [hfac, hcoeff] at hle
        have hstep := (le_div_iff₀ hup23_pos).mp (by linarith only [hle] : (1 / 5 : ℝ) * m ^ 2 * (10 * (Xup s) ^ 2 - 8 * Xup s) ≤ (1 / 5) * m ^ 2 * m23 / up23)
        have hlin_le : (10 * (Xup s) ^ 2 - 8 * Xup s) * up23 ≤ m23 :=
          le_of_mul_le_mul_left (by linarith only [hstep] : ((1 / 5 : ℝ) * m ^ 2) * ((10 * (Xup s) ^ 2 - 8 * Xup s) * up23) ≤ ((1 / 5 : ℝ) * m ^ 2) * m23) h5m2
        have hcube_le := pow_le_pow_left₀ (mul_nonneg (le_of_lt h10_pos) (le_of_lt hup23_pos)) hlin_le 3
        rw [hL, hm23_cube] at hcube_le
        exact le_of_mul_le_mul_left (by linarith only [hcube_le] : m ^ 2 * g s ≤ m ^ 2 * 1) hm2
      · intro hgs_le
        have hcube_le : ((10 * (Xup s) ^ 2 - 8 * Xup s) * up23) ^ 3 ≤ m23 ^ 3 := by
          rw [hL, hm23_cube]; have := mul_le_mul_of_nonneg_left hgs_le (le_of_lt hm2); linarith only [this]
        have hlin_le : (10 * (Xup s) ^ 2 - 8 * Xup s) * up23 ≤ m23 := by
          by_contra hgt; have := pow_lt_pow_left₀ (lt_of_not_ge hgt) (le_of_lt hm23_pos) (by norm_num : 3 ≠ 0); linarith only [this, hcube_le]
        rw [hfac, hcoeff]
        have hmul := mul_le_mul_of_nonneg_left hlin_le (le_of_lt h5m2)
        have hdiv := (le_div_iff₀ hup23_pos).mpr (by linarith only [hmul] : (1 / 5 : ℝ) * m ^ 2 * (10 * (Xup s) ^ 2 - 8 * Xup s) * up23 ≤ (1 / 5) * m ^ 2 * m23)
        linarith only [hdiv]
    · constructor
      · intro hneg; rw [hfac, hcoeff] at hneg
        have hstep := (lt_div_iff₀ hup23_pos).mp (by linarith only [hneg] : (1 / 5 : ℝ) * m ^ 2 * (10 * (Xup s) ^ 2 - 8 * Xup s) < (1 / 5) * m ^ 2 * m23 / up23)
        have hlin_lt : (10 * (Xup s) ^ 2 - 8 * Xup s) * up23 < m23 :=
          lt_of_mul_lt_mul_left (by linarith only [hstep] : ((1 / 5 : ℝ) * m ^ 2) * ((10 * (Xup s) ^ 2 - 8 * Xup s) * up23) < ((1 / 5 : ℝ) * m ^ 2) * m23) (le_of_lt h5m2)
        have hcube_lt := pow_lt_pow_left₀ hlin_lt (mul_nonneg (le_of_lt h10_pos) (le_of_lt hup23_pos)) (by norm_num : 3 ≠ 0)
        rw [hL, hm23_cube] at hcube_lt
        exact lt_of_mul_lt_mul_left (by linarith only [hcube_lt] : m ^ 2 * g s < m ^ 2 * 1) (le_of_lt hm2)
      · intro hgs_lt
        have hcube_lt : ((10 * (Xup s) ^ 2 - 8 * Xup s) * up23) ^ 3 < m23 ^ 3 := by
          rw [hL, hm23_cube]; have := mul_lt_mul_of_pos_left hgs_lt hm2; linarith only [this]
        have hlin_lt : (10 * (Xup s) ^ 2 - 8 * Xup s) * up23 < m23 := by
          by_contra hge; have := pow_le_pow_left₀ (le_of_lt hm23_pos) (le_of_not_gt hge) 3; linarith only [this, hcube_lt]
        rw [hfac, hcoeff]
        have hmul := mul_lt_mul_of_pos_left hlin_lt h5m2
        have hdiv := (lt_div_iff₀ hup23_pos).mpr (by linarith only [hmul] : (1 / 5 : ℝ) * m ^ 2 * (10 * (Xup s) ^ 2 - 8 * Xup s) * up23 < (1 / 5) * m ^ 2 * m23)
        linarith only [hdiv]
  have hcor : 2523 / 2000 ≤ s → g s < 1 := by
    intro hge; rcases eq_or_lt_of_le hge with rfl | hgt
    · exact hg2523
    · exact lt_trans (hg_mono (2523 / 2000) s (by norm_num) hgt hs_hi) hg2523
  exact ⟨hg_mono s1 s2 hs1_lo hs12 hs2_hi, ⟨hg63, hg2523, hg631⟩, huniq, hsub, hiff_both.1, hiff_both.2, hcor⟩

/-! ## Section 3: & (Extremal Solenoidal Splines) -/

/-- elementary degree-free bulk lower bound:
1. For EVERY `W > 1`, `(65 / 48) * W^3 / (W - 1) >= 585 / 64`, with equality iff `W = 3/2`.
2. For EVERY `W >= 2`, `(65 / 48) * W^3 / (W - 1) >= 65 / 6 > 10011 / 1000` (used to exclude
   `W >= 2` in the fixed-`B5> 10.01` obstruction). -/
theorem elementary_bulk_floor_585_64 (W : ℝ) (hW : 1 < W) :
    ((585 / 64 : ℝ) ≤ (65 / 48) * W ^ 3 / (W - 1)) ∧
    (((65 / 48 : ℝ) * W ^ 3 / (W - 1) = 585 / 64) ↔ W = 3 / 2) ∧
    (2 ≤ W → (10011 / 1000 : ℝ) < (65 / 48) * W ^ 3 / (W - 1)) := by
  have hWm1 : 0 < W - 1 := by linarith
  have hfac : 4 * W ^ 3 - 27 * (W - 1) = (2 * W - 3) ^ 2 * (W + 3) := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hWm1]
    have hnn : 0 ≤ (2 * W - 3) ^ 2 * (W + 3) := by positivity
    linarith
  · rw [div_eq_iff (ne_of_gt hWm1)]
    constructor
    · intro heq
      have h0 : (2 * W - 3) ^ 2 * (W + 3) = 0 := by linarith
      have hW3 : W + 3 ≠ 0 := by linarith
      have hsq0 : (2 * W - 3) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_right hW3
      have hlin : 2 * W - 3 = 0 := sq_eq_zero_iff.mp hsq0
      linarith
    · intro h32
      rw [h32]
      norm_num
  · intro hW2
    have hgt : (65 / 6 : ℝ) ≤ (65 / 48) * W ^ 3 / (W - 1) := by
      rw [le_div_iff₀ hWm1]
      have hfac2 : W ^ 3 - 8 * (W - 1) = (W - 2) * (W ^ 2 + 2 * W - 4) := by ring
      have hq : 0 ≤ W ^ 2 + 2 * W - 4 := by nlinarith
      have hnn : 0 ≤ (W - 2) * (W ^ 2 + 2 * W - 4) := mul_nonneg (by linarith) hq
      linarith
    linarith

/-- Exact polynomial evaluation `∑_k c_k t^k` on a monomial coefficient list `c : List ℝ`. -/
noncomputable def polyEval : List ℝ → ℝ → ℝ
  | [], _ => 0
  | a :: cs, t => a + t * polyEval cs t

/-- Exact formal derivative of a monomial coefficient list `c : List ℝ`, shifting `k * c_k`. -/
noncomputable def polyDerivAux (k : ℕ) : List ℝ → List ℝ
  | [] => []
  | a :: cs => ((k : ℝ) * a) :: polyDerivAux (k + 1) cs

/-- Exact formal polynomial derivative `p'`. -/
noncomputable def polyDeriv : List ℝ → List ℝ
  | [] => []
  | _ :: cs => polyDerivAux 1 cs

/-- Polynomial multiplication on monomial coefficient lists. -/
noncomputable def polyMul : List ℝ → List ℝ → List ℝ
  | [], _ => []
  | a :: cs, q =>
    let scaled := q.map (fun b => a * b)
    let rest := 0 :: polyMul cs q
    let rec addLists : List ℝ → List ℝ → List ℝ
      | [], ys => ys
      | xs, [] => xs
      | x :: xs, y :: ys => (x + y) :: addLists xs ys
    addLists scaled rest

/-- Polynomial addition on monomial coefficient lists. -/
noncomputable def polyAdd : List ℝ → List ℝ → List ℝ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

/-- Entering nodal basis polynomial `phi_3(t) = (-t^5 + 5/2 t^4 - 3/2 t^3) - t^3 (t - 1)^3 Q(t)`
for a general width-4 `C^2` quadratic bulk nodal spline of degree `<= 10`, where
`Q(t) = e0 + e1 (2t - 1) + e2 (2t - 1)^2 + e3 (2t - 1)^3 + e4 (2t - 1)^4`. -/
noncomputable def bulkPhi3Poly (e0 e1 e2 e3 e4 : ℝ) : List ℝ :=
  let s := [-1, 2]
  let s2 := polyMul s s
  let s3 := polyMul s2 s
  let s4 := polyMul s3 s
  let Q := polyAdd [e0] (polyAdd (s.map (e1 * ·))
    (polyAdd (s2.map (e2 * ·)) (polyAdd (s3.map (e3 * ·)) (s4.map (e4 * ·)))))
  let bub := [0, 0, 0, -1, 3, -3, 1] -- t^3 (t - 1)^3
  let base := [0, 0, 0, -3 / 2, 5 / 2, -1] -- B5 bulk phi_3
  polyAdd base ((polyMul bub Q).map (fun x => -x))

/-- Entering nodal basis polynomial `phi_3^wall(t) = (-t + 6 t^3 - 8 t^4 + 3 t^5)/4 - t (t - 1)^3 P(t)`
for a width-4 `C^2` quadratic wall spline with `P(t) = p0 + p1 t + p2 t^2`. -/
noncomputable def wallPhi3Poly (p0 p1 p2 : ℝ) : List ℝ :=
  let base := [0, -1 / 4, 0, 6 / 4, -8 / 4, 3 / 4]
  let fac := [0, -1, 3, -3, 1] -- t (t - 1)^3
  polyAdd base ((polyMul fac [p0, p1, p2]).map (fun x => -x))

/-- dyadic `C^3` repair bubble `b(t) = t^3 (1 - 64 t)^4` as an exact coefficient list. -/
noncomputable def repairBubblePoly : List ℝ :=
  [0, 0, 0, 1, -256, 24576, -1048576, 16777216]

/-- third-jet `C^2`-flux seam conditions and dyadic `C^3` repair bubble jets, proved
directly on the explicit polynomials `bulkPhi3Poly`, `wallPhi3Poly`, and `repairBubblePoly` via
exact formal differentiation `polyDeriv`:
1. Bulk `phi_3'''(0) = 6 (e0 - e1 + e2 - e3 + e4) - 9` and `phi_3'''(1) = -6 (e0 + e1 + e2 + e3 + e4) - 9`;
   for `B9Dyadic` (`e0=e2=e4=0, e1=1, e3=5/4`), `phi_3'''(0) = -45/2`; simultaneous vanishing at
   both endpoints `0` and `1` forces `e1 + e3 = -3/2` and `e0 + e2 + e4 = 0`.
2. Wall `phi_3^wall'''(1) = 6 (1 - (p0 + p1 + p2))`, vanishing iff `P(1) = 1` (and equaling `9/2`
   for `P(t) = t/4` vs `0` for `P(t) = t/4 + 3 t^2 / 4`).
3. Repair bubble `b(t) = t^3 (1 - 64 t)^4` evaluates to `(0, 0, 0, 6)` at `t = 0` and `(0, 0, 0, 0)`
   at `t = 1/64` across derivatives `k = 0, 1, 2, 3`. -/
theorem third_jet_c2_flux_conditions_and_repair_bubble (e0 e1 e2 e3 e4 p0 p1 p2 t : ℝ) :
    let bp := bulkPhi3Poly e0 e1 e2 e3 e4
    let bp3 := polyDeriv (polyDeriv (polyDeriv bp))
    let wp := wallPhi3Poly p0 p1 p2
    let wp3 := polyDeriv (polyDeriv (polyDeriv wp))
    let rb := repairBubblePoly
    let rb1 := polyDeriv rb
    let rb2 := polyDeriv rb1
    let rb3 := polyDeriv rb2
    -- 1. Bulk C^2-flux (C^3-nodal) seam equations directly from polyDeriv^3:
    (polyEval bp3 0 = 6 * e0 - 6 * e1 + 6 * e2 - 6 * e3 + 6 * e4 - 9 ∧
     polyEval bp3 1 = -6 * e0 - 6 * e1 - 6 * e2 - 6 * e3 - 6 * e4 - 9 ∧
     (polyEval bp3 0 = 0 ∧ polyEval bp3 1 = 0 ↔ e1 + e3 = -3 / 2 ∧ e0 + e2 + e4 = 0) ∧
     polyEval (polyDeriv (polyDeriv (polyDeriv (bulkPhi3Poly 0 1 0 (5 / 4) 0)))) 0 = -45 / 2) ∧
    -- 2. Wall inner-seam (t = 1) C^2-flux condition directly from polyDeriv^3:
    (polyEval wp3 1 = 6 * (1 - (p0 + p1 + p2)) ∧
     (polyEval wp3 1 = 0 ↔ p0 + p1 + p2 = 1)) ∧
    -- 3. Repair bubble polynomial identity and all 4 endpoint jets at t = 0 and t = 1/64:
    (polyEval rb t = t ^ 3 * (1 - 64 * t) ^ 4 ∧
     polyEval rb 0 = 0 ∧ polyEval rb1 0 = 0 ∧ polyEval rb2 0 = 0 ∧ polyEval rb3 0 = 6 ∧
     polyEval rb (1 / 64) = 0 ∧ polyEval rb1 (1 / 64) = 0 ∧
     polyEval rb2 (1 / 64) = 0 ∧ polyEval rb3 (1 / 64) = 0) := by
  have hb0 : polyEval (polyDeriv (polyDeriv (polyDeriv (bulkPhi3Poly e0 e1 e2 e3 e4)))) 0 =
      6 * e0 - 6 * e1 + 6 * e2 - 6 * e3 + 6 * e4 - 9 := by
    simp [bulkPhi3Poly, polyAdd, polyMul, polyMul.addLists, polyDeriv, polyDerivAux, polyEval]; ring
  have hb1 : polyEval (polyDeriv (polyDeriv (polyDeriv (bulkPhi3Poly e0 e1 e2 e3 e4)))) 1 =
      -6 * e0 - 6 * e1 - 6 * e2 - 6 * e3 - 6 * e4 - 9 := by
    simp [bulkPhi3Poly, polyAdd, polyMul, polyMul.addLists, polyDeriv, polyDerivAux, polyEval]; ring
  have hw1 : polyEval (polyDeriv (polyDeriv (polyDeriv (wallPhi3Poly p0 p1 p2)))) 1 =
      6 * (1 - (p0 + p1 + p2)) := by
    simp [wallPhi3Poly, polyAdd, polyMul, polyMul.addLists, polyDeriv, polyDerivAux, polyEval]; ring
  refine ⟨⟨hb0, hb1, ?_, ?_⟩, ⟨hw1, ?_⟩, ?_⟩
  · rw [hb0, hb1]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · simp [bulkPhi3Poly, polyAdd, polyMul, polyMul.addLists, polyDeriv, polyDerivAux, polyEval]; norm_num
  · rw [hw1]; constructor <;> intro h <;> linarith
  · refine ⟨by simp [repairBubblePoly, polyEval]; ring, by simp [repairBubblePoly, polyEval],
      by simp [repairBubblePoly, polyDeriv, polyDerivAux, polyEval],
      by simp [repairBubblePoly, polyDeriv, polyDerivAux, polyEval],
      by simp [repairBubblePoly, polyDeriv, polyDerivAux, polyEval]; norm_num,
      by simp [repairBubblePoly, polyEval]; norm_num,
      by simp [repairBubblePoly, polyDeriv, polyDerivAux, polyEval]; norm_num,
      by simp [repairBubblePoly, polyDeriv, polyDerivAux, polyEval]; norm_num,
      by simp [repairBubblePoly, polyDeriv, polyDerivAux, polyEval]; norm_num⟩

/-- Complete width-4 `C^2` quadratic wall nodal basis `phi_j^wall(t) = B5_wall_j(t) + c_j t (t - 1)^3 P(t)`
(`j : Fin 4`, `c = (1, -3, 3, -1)`, `P(t) = p0 + p1 t + p2 t^2`). -/
noncomputable def wallPhiPoly (j : Fin 4) (p0 p1 p2 : ℝ) : List ℝ :=
  let fac := [0, -1, 3, -3, 1] -- t (t - 1)^3
  let pert := polyMul fac [p0, p1, p2]
  match j.val with
  | 0 => polyAdd [1, -5 / 4, 2 / 4, -6 / 4, 8 / 4, -3 / 4] pert
  | 1 => polyAdd [0, 5 / 4, -4 / 4, 18 / 4, -24 / 4, 9 / 4] (pert.map (fun x => -3 * x))
  | 2 => polyAdd [0, 1 / 4, 2 / 4, -18 / 4, 24 / 4, -9 / 4] (pert.map (fun x => 3 * x))
  | _ => wallPhi3Poly p0 p1 p2

/-- Tangential histopolation basis `psi_k^wall(t)` (`k : Fin 3`) derived directly from `wallPhiPoly`
via `psi_0 = -phi_0'`, `psi_1 = phi_2' + phi_3'`, `psi_2 = phi_3'`. -/
noncomputable def wallPsiPoly (k : Fin 3) (p0 p1 p2 : ℝ) : List ℝ :=
  match k.val with
  | 0 => (polyDeriv (wallPhiPoly 0 p0 p1 p2)).map (fun x => -x)
  | 1 => polyAdd (polyDeriv (wallPhiPoly 2 p0 p1 p2)) (polyDeriv (wallPhiPoly 3 p0 p1 p2))
  | _ => polyDeriv (wallPhiPoly 3 p0 p1 p2)

/-- Universal Wall-Jet Minimax Optimality Theorem (derived directly from the width-4 `C^2`
quadratic wall mask `wallPhiPoly` and its histopolation basis `wallPsiPoly`):
For EVERY quadratic wall perturbation `P(t) = p0 + p1 t + p2 t^2` (setting `q0 = 6 p0 - 2 p1`):
1. `wallPhiPoly` reproduces `1, t, t^2` identically and satisfies exact histopolation
   `phi_0' = -psi_0`, `phi_1' = psi_0 - psi_1`, `phi_2' = psi_1 - psi_2`, `phi_3' = psi_2`.
2. Evaluating `wallPsiPoly` and `polyDeriv (wallPsiPoly)` at `t = 0` derives the six wall-jet
   formulas `psi_w(0) = (5/4 + p0, -2 p0, -1/4 + p0)` and `psi'_w(0) = (-1 - q0, 1 + 2 q0, -q0)`
   independently of `p2`.
3. Universal invariant stencil `U = (1, 0, -1)` yields `(v, v') = (3/2, -1)` identically.
4. Complementary stencils `A = (-1, 1, 1)` and `B = (1, 1, -1)` obey `|v_A| + |v_B| >= 3` and
   `|v'_A| + |v'_B| >= 2`; `||psi_w(0)||_1 >= 3/2` and `||psi'_w(0)||_1 >= 1`, with
   `||psi'_w(0)||_1 = 1 ↔ q0 = -1/2 ↔ v'_Alt = 0`.
5. Simultaneous unique minimax (`|v_A| = |v_B| ∧ ||psi'_w(0)||_1 = 1`) holds IF AND ONLY IF
   the minimizing jet is `(P(0), P'(0)) = (p0, p1) = (0, 1/4)`, i.e. `P(t) = t/4 + p2 * t^2` for
   arbitrary `p2` (including both the quintic wall `P(t) = t/4` and the `C^2`-flux wall
   `P(t) = t/4 + 3 t^2 / 4`). -/
theorem wall_jet_minimax_optimality (p0 p1 p2 t : ℝ) :
    let q0 : ℝ := 6 * p0 - 2 * p1
    let psi0_0 : ℝ := polyEval (wallPsiPoly 0 p0 p1 p2) 0
    let psi0_1 : ℝ := polyEval (wallPsiPoly 1 p0 p1 p2) 0
    let psi0_2 : ℝ := polyEval (wallPsiPoly 2 p0 p1 p2) 0
    let dpsi0_0 : ℝ := polyEval (polyDeriv (wallPsiPoly 0 p0 p1 p2)) 0
    let dpsi0_1 : ℝ := polyEval (polyDeriv (wallPsiPoly 1 p0 p1 p2)) 0
    let dpsi0_2 : ℝ := polyEval (polyDeriv (wallPsiPoly 2 p0 p1 p2)) 0
    let vA : ℝ := -psi0_0 + psi0_1 + psi0_2
    let vB : ℝ := psi0_0 + psi0_1 - psi0_2
    let dvA : ℝ := -dpsi0_0 + dpsi0_1 + dpsi0_2
    let dvB : ℝ := dpsi0_0 + dpsi0_1 - dpsi0_2
    let dvAlt : ℝ := -dpsi0_0 + dpsi0_1 - dpsi0_2
    let l1_psi : ℝ := |psi0_0| + |psi0_1| + |psi0_2|
    let l1_dpsi : ℝ := |dpsi0_0| + |dpsi0_1| + |dpsi0_2|
    -- 0. Exact wall mask quadratic reproduction & histopolation identities for all t:
    ((polyEval (wallPhiPoly 0 p0 p1 p2) t + polyEval (wallPhiPoly 1 p0 p1 p2) t +
      polyEval (wallPhiPoly 2 p0 p1 p2) t + polyEval (wallPhiPoly 3 p0 p1 p2) t = 1) ∧
     (polyEval (wallPhiPoly 1 p0 p1 p2) t + 2 * polyEval (wallPhiPoly 2 p0 p1 p2) t +
      3 * polyEval (wallPhiPoly 3 p0 p1 p2) t = t) ∧
     (polyEval (wallPhiPoly 1 p0 p1 p2) t + 4 * polyEval (wallPhiPoly 2 p0 p1 p2) t +
      9 * polyEval (wallPhiPoly 3 p0 p1 p2) t = t ^ 2) ∧
     (polyEval (polyDeriv (wallPhiPoly 1 p0 p1 p2)) t =
      polyEval (wallPsiPoly 0 p0 p1 p2) t - polyEval (wallPsiPoly 1 p0 p1 p2) t) ∧
     (polyEval (polyDeriv (wallPhiPoly 2 p0 p1 p2)) t =
      polyEval (wallPsiPoly 1 p0 p1 p2) t - polyEval (wallPsiPoly 2 p0 p1 p2) t)) ∧
    -- 1. Derived six wall-jet formulas at t = 0:
    (psi0_0 = 5 / 4 + p0 ∧ psi0_1 = -2 * p0 ∧ psi0_2 = -1 / 4 + p0 ∧
     dpsi0_0 = -1 - q0 ∧ dpsi0_1 = 1 + 2 * q0 ∧ dpsi0_2 = -q0) ∧
    -- 2. Universal invariant stencil U = (1, 0, -1):
    (psi0_0 - psi0_2 = 3 / 2 ∧ dpsi0_0 - dpsi0_2 = -1) ∧
    -- 3. Complementary pair lower bounds:
    (3 ≤ |vA| + |vB| ∧ 2 ≤ |dvA| + |dvB|) ∧
    -- 4. L^1 jet lower bounds & unique L^1-derivative minimum iff q0 = -1/2 iff v'_Alt = 0:
    (3 / 2 ≤ l1_psi ∧ 1 ≤ l1_dpsi) ∧
    (l1_dpsi = 1 ↔ q0 = -1 / 2) ∧
    (dvAlt = 0 ↔ q0 = -1 / 2) ∧
    -- 5. Unique simultaneous minimax optimum is (p0, p1) = (0, 1/4):
    ((|vA| = |vB| ∧ l1_dpsi = 1) ↔ (p0 = 0 ∧ p1 = 1 / 4)) := by
  have hjet0 : polyEval (wallPsiPoly 0 p0 p1 p2) 0 = 5 / 4 + p0 := by
    simp [wallPsiPoly, wallPhiPoly, polyAdd, polyMul, polyMul.addLists, polyDeriv, polyDerivAux, polyEval]; ring
  have hjet1 : polyEval (wallPsiPoly 1 p0 p1 p2) 0 = -2 * p0 := by
    simp [wallPsiPoly, wallPhiPoly, wallPhi3Poly, polyAdd, polyMul, polyMul.addLists, polyDeriv, polyDerivAux, polyEval]; ring
  have hjet2 : polyEval (wallPsiPoly 2 p0 p1 p2) 0 = -1 / 4 + p0 := by
    simp [wallPsiPoly, wallPhiPoly, wallPhi3Poly, polyAdd, polyMul, polyMul.addLists, polyDeriv, polyDerivAux, polyEval]
  have hdjet0 : polyEval (polyDeriv (wallPsiPoly 0 p0 p1 p2)) 0 = -1 - (6 * p0 - 2 * p1) := by
    simp [wallPsiPoly, wallPhiPoly, polyAdd, polyMul, polyMul.addLists, polyDeriv, polyDerivAux, polyEval]; ring
  have hdjet1 : polyEval (polyDeriv (wallPsiPoly 1 p0 p1 p2)) 0 = 1 + 2 * (6 * p0 - 2 * p1) := by
    simp [wallPsiPoly, wallPhiPoly, wallPhi3Poly, polyAdd, polyMul, polyMul.addLists, polyDeriv, polyDerivAux, polyEval]; ring
  have hdjet2 : polyEval (polyDeriv (wallPsiPoly 2 p0 p1 p2)) 0 = -(6 * p0 - 2 * p1) := by
    simp [wallPsiPoly, wallPhiPoly, wallPhi3Poly, polyAdd, polyMul, polyMul.addLists, polyDeriv, polyDerivAux, polyEval]; ring
  have hrepro :
      (polyEval (wallPhiPoly 0 p0 p1 p2) t + polyEval (wallPhiPoly 1 p0 p1 p2) t +
       polyEval (wallPhiPoly 2 p0 p1 p2) t + polyEval (wallPhiPoly 3 p0 p1 p2) t = 1) ∧
      (polyEval (wallPhiPoly 1 p0 p1 p2) t + 2 * polyEval (wallPhiPoly 2 p0 p1 p2) t +
       3 * polyEval (wallPhiPoly 3 p0 p1 p2) t = t) ∧
      (polyEval (wallPhiPoly 1 p0 p1 p2) t + 4 * polyEval (wallPhiPoly 2 p0 p1 p2) t +
       9 * polyEval (wallPhiPoly 3 p0 p1 p2) t = t ^ 2) ∧
      (polyEval (polyDeriv (wallPhiPoly 1 p0 p1 p2)) t =
       polyEval (wallPsiPoly 0 p0 p1 p2) t - polyEval (wallPsiPoly 1 p0 p1 p2) t) ∧
      (polyEval (polyDeriv (wallPhiPoly 2 p0 p1 p2)) t =
       polyEval (wallPsiPoly 1 p0 p1 p2) t - polyEval (wallPsiPoly 2 p0 p1 p2) t) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp [wallPsiPoly, wallPhiPoly, wallPhi3Poly, polyAdd, polyMul, polyMul.addLists,
        polyDeriv, polyDerivAux, polyEval]; ring)
  refine ⟨hrepro, ⟨hjet0, hjet1, hjet2, hdjet0, hdjet1, hdjet2⟩, ?_⟩
  rw [hjet0, hjet1, hjet2, hdjet0, hdjet1, hdjet2]
  clear hrepro hjet0 hjet1 hjet2 hdjet0 hdjet1 hdjet2
  have hvA : -((5 / 4 : ℝ) + p0) + -2 * p0 + (-1 / 4 + p0) = -(3 / 2 + 2 * p0) := by ring
  have hvB : ((5 / 4 : ℝ) + p0) + -2 * p0 - (-1 / 4 + p0) = 3 / 2 - 2 * p0 := by ring
  have hdvA : -(-1 - (6 * p0 - 2 * p1)) + (1 + 2 * (6 * p0 - 2 * p1)) + -(6 * p0 - 2 * p1) =
      2 + 2 * (6 * p0 - 2 * p1) := by ring
  have hdvB : (-1 - (6 * p0 - 2 * p1)) + (1 + 2 * (6 * p0 - 2 * p1)) - -(6 * p0 - 2 * p1) =
      2 * (6 * p0 - 2 * p1) := by ring
  have hdvAlt : -(-1 - (6 * p0 - 2 * p1)) + (1 + 2 * (6 * p0 - 2 * p1)) - -(6 * p0 - 2 * p1) =
      2 + 4 * (6 * p0 - 2 * p1) := by ring
  have hl1_dpsi_ge : ∀ q : ℝ, 1 ≤ |-1 - q| + |1 + 2 * q| + |-q| := by
    intro q
    rcases le_total (-1 : ℝ) q with h1 | h1 <;>
    rcases le_total (-1 / 2 : ℝ) q with h2 | h2 <;>
    rcases le_total (0 : ℝ) q with h3 | h3
    · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
    · linarith
    · linarith
    · linarith
    · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
  have hl1_dpsi_eq : ∀ q : ℝ, (|-1 - q| + |1 + 2 * q| + |-q| = 1) ↔ q = -1 / 2 := by
    intro q
    constructor
    · intro heq
      rcases le_total (-1 : ℝ) q with h1 | h1 <;>
      rcases le_total (-1 / 2 : ℝ) q with h2 | h2 <;>
      rcases le_total (0 : ℝ) q with h3 | h3
      · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)] at heq; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at heq; linarith
      · linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)] at heq; linarith
      · linarith
      · linarith
      · linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)] at heq; linarith
    · intro hq
      rw [hq]; norm_num
  refine ⟨⟨by ring, by ring⟩, ⟨?_, ?_⟩, ⟨?_, hl1_dpsi_ge _⟩, hl1_dpsi_eq _, ?_, ?_⟩
  · rw [hvA, hvB]
    have h1 := neg_le_abs (-(3 / 2 + 2 * p0))
    have h2 := le_abs_self (3 / 2 - 2 * p0)
    linarith
  · rw [hdvA, hdvB]
    have h1 := le_abs_self (2 + 2 * (6 * p0 - 2 * p1))
    have h2 := neg_le_abs (2 * (6 * p0 - 2 * p1))
    linarith
  · have h1 := le_abs_self (5 / 4 + p0)
    have h2 := neg_le_abs (-1 / 4 + p0)
    have h3 := abs_nonneg (-2 * p0)
    linarith
  · rw [hdvAlt]
    constructor <;> intro h <;> linarith
  · rw [hvA, hvB, hl1_dpsi_eq]
    constructor
    · rintro ⟨hab, hq⟩
      have hp0 : p0 = 0 := by
        rcases le_total (-3 / 4 : ℝ) p0 with ha | ha <;>
        rcases le_total (3 / 4 : ℝ) p0 with hb | hb
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hab; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)] at hab; linarith
        · linarith
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hab; linarith
      exact ⟨hp0, by linarith⟩
    · rintro ⟨hp0, hp1⟩
      rw [hp0, hp1]
      norm_num

/-- Alternating tangential histopolation edge sum `w(y) = psi_0(y) - psi_1(y) + psi_2(y) =
2 (psi_0(y) + psi_2(y)) - 1` computed directly from `bulkPhi3Poly` (with reflection symmetry
`phi_0(y) = phi_3(1 - y)`, so `psi_0(y) = -phi_0'(y) = phi_3'(1 - y)` and `psi_2(y) = phi_3'(y)`). -/
noncomputable def bulkAltEdge (e0 e1 e2 e3 e4 y : ℝ) : ℝ :=
  let dphi3 := polyDeriv (bulkPhi3Poly e0 e1 e2 e3 e4)
  2 * (polyEval dphi3 (1 - y) + polyEval dphi3 y) - 1

/-- Exact derivative `w'(y)` of `bulkAltEdge` computed directly from `polyDeriv^2 (bulkPhi3Poly)`. -/
noncomputable def bulkAltEdgeDeriv (e0 e1 e2 e3 e4 y : ℝ) : ℝ :=
  let d2phi3 := polyDeriv (polyDeriv (bulkPhi3Poly e0 e1 e2 e3 e4))
  2 * (-polyEval d2phi3 (1 - y) + polyEval d2phi3 y)

/-- Closed-form alternating-face Jacobian row-sum expression at `(t, y, z)` for `bulkPhi3Poly`:
`|(1 - 2 t) w(y) w(z)| + (1 + t - t^2) (|w'(y) w(z)| + |w(y) w'(z)|)`.
(Linking this closed-form expression to a 3D solenoidal face-assignment realization on a mesh is
outside this scalar algebraic module.) -/
noncomputable def bulkConductingJacRow (e0 e1 e2 e3 e4 t y z : ℝ) : ℝ :=
  let wy := bulkAltEdge e0 e1 e2 e3 e4 y
  let wz := bulkAltEdge e0 e1 e2 e3 e4 z
  let dwy := bulkAltEdgeDeriv e0 e1 e2 e3 e4 y
  let dwz := bulkAltEdgeDeriv e0 e1 e2 e3 e4 z
  |(1 - 2 * t) * wy * wz| + (1 + t - t ^ 2) * (|dwy * wz| + |wy * dwz|)

/-- Exact coefficient-list representation of EVERY degree-`<= 10` polynomial `[c0, ..., c10]`
matching `B5`'s `C^2` endpoint jets `(0, 0, 0)` at `t = 0` and `(0, 1/2, 1)` at `t = 1` as an
exact member `bulkPhi3Poly e0 e1 e2 e3 e4` (as a `List ℝ` equality, transporting all formal
derivatives and seam hypotheses). -/
lemma deg10_bulkPhi3_coeff_representation (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : ℝ)
    (p : List ℝ) (hp : p = [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10])
    (h0 : polyEval p 0 = 0) (h0' : polyEval (polyDeriv p) 0 = 0)
    (h0'' : polyEval (polyDeriv (polyDeriv p)) 0 = 0)
    (h1 : polyEval p 1 = 0) (h1' : polyEval (polyDeriv p) 1 = 1 / 2)
    (h1'' : polyEval (polyDeriv (polyDeriv p)) 1 = 1) :
    ∃ e0 e1 e2 e3 e4 : ℝ, p = bulkPhi3Poly e0 e1 e2 e3 e4 := by
  subst hp
  simp [polyDeriv, polyDerivAux, polyEval] at h0 h0' h0'' h1 h1' h1''
  have hc0 : c0 = 0 := by linarith
  have hc1 : c1 = 0 := by linarith
  have hc2 : c2 = 0 := by linarith
  subst hc0 hc1 hc2
  set a3 := c3 + 3 / 2; set a4 := c4 - 5 / 2; set a5 := c5 + 1
  have hc8 : c8 = -(21 * a3 + 15 * a4 + 10 * a5 + 6 * c6 + 3 * c7) := by dsimp [a3, a4, a5]; linarith
  have hc9 : c9 = 35 * a3 + 24 * a4 + 15 * a5 + 8 * c6 + 3 * c7 := by dsimp [a3, a4, a5]; linarith
  have hc10 : c10 = -(15 * a3 + 10 * a4 + 6 * a5 + 3 * c6 + c7) := by dsimp [a3, a4, a5]; linarith
  subst hc8 hc9 hc10
  set b0 := a3; set b1 := a4 + 3 * a3; set b2 := a5 + 3 * a4 + 6 * a3
  set b3 := c6 + 3 * a5 + 6 * a4 + 10 * a3; set b4 := c7 + 3 * c6 + 6 * a5 + 10 * a4 + 15 * a3
  refine ⟨b0 + b1 / 2 + b2 / 4 + b3 / 8 + b4 / 16, b1 / 2 + b2 / 2 + 3 * b3 / 8 + b4 / 4,
    b2 / 4 + 3 * b3 / 8 + 3 * b4 / 8, b3 / 8 + b4 / 4, b4 / 16, ?_⟩
  simp only [bulkPhi3Poly, polyAdd, polyMul, polyMul.addLists, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨by ring, by ring, by ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp [b0, b1, b2, b3, b4, a3, a4, a5]; ring)

/-- Quadratic-reproducing left nodal basis `phi_0(y) = (-y + y^2)/2 - phi_3(y)` uniquely
determined from any entering basis `p = phi_3` matching `B5_3` (since `B5_0 + B5_3 = (-y + y^2)/2`
and quadratic-annihilating perturbations satisfy `delta_0 + delta_3 = 0`). -/
noncomputable def bulkMaskPhi0 (p : List ℝ) : List ℝ :=
  polyAdd [0, -1 / 2, 1 / 2] (p.map (fun x => -x))

/-- Obstruction for the Parameterized Degree-`<= 10C^2`-Flux Family `bulkPhi3Poly`
evaluated on the reflected alternating-edge expression `bulkConductingJacRow` (which coincides
with the quadratic-reproducing mask's alternating edge under reflection symmetry, proved in
`deg10_coeff_list_obstruction` below). -/
theorem single_piece_c2_flux_deg10_obstruction
    (e0 e1 e2 e3 e4 : ℝ)
    (hseam0 : polyEval (polyDeriv (polyDeriv (polyDeriv (bulkPhi3Poly e0 e1 e2 e3 e4)))) 0 = 0)
    (hseam1 : polyEval (polyDeriv (polyDeriv (polyDeriv (bulkPhi3Poly e0 e1 e2 e3 e4)))) 1 = 0) :
    (e1 + e3 = -3 / 2) ∧
    ((342 / 25 : ℝ) <
      max (bulkConductingJacRow e0 e1 e2 e3 e4 (1 / 2) (1 / 4) (1 / 2))
        (max (bulkConductingJacRow e0 e1 e2 e3 e4 (1 / 2) (1 / 4) (1 / 4))
             (bulkConductingJacRow e0 e1 e2 e3 e4 (1 / 2) (3 / 16) (1 / 4)))) := by
  have hseams := (third_jet_c2_flux_conditions_and_repair_bubble e0 e1 e2 e3 e4 0 0 0 0).1.2.2.1.mp ⟨hseam0, hseam1⟩
  have he3 : e3 = -3 / 2 - e1 := by linarith [hseams.1]
  have hw12 : bulkAltEdge e0 e1 e2 e3 e4 (1 / 2) = e1 / 8 - 7 / 4 := by
    rw [he3]; simp [bulkAltEdge, bulkPhi3Poly, polyAdd, polyMul, polyMul.addLists, polyDeriv, polyDerivAux, polyEval]; ring
  have hw14 : bulkAltEdge e0 e1 e2 e3 e4 (1 / 4) = -(135 * e1 / 2048 + 4497 / 4096) := by
    rw [he3]; simp [bulkAltEdge, bulkPhi3Poly, polyAdd, polyMul, polyMul.addLists, polyDeriv, polyDerivAux, polyEval]; ring
  have hdw14 : bulkAltEdgeDeriv e0 e1 e2 e3 e4 (1 / 4) = -(331 / 64 - 27 * e1 / 64) := by
    rw [he3]; simp [bulkAltEdgeDeriv, bulkPhi3Poly, polyAdd, polyMul, polyMul.addLists, polyDeriv, polyDerivAux, polyEval]; ring
  have hw316 : bulkAltEdge e0 e1 e2 e3 e4 (3 / 16) = -(9550359 * e1 / 134217728 + 202624773 / 268435456) := by
    rw [he3]; simp [bulkAltEdge, bulkPhi3Poly, polyAdd, polyMul, polyMul.addLists, polyDeriv, polyDerivAux, polyEval]; ring
  have hdw316 : bulkAltEdgeDeriv e0 e1 e2 e3 e4 (3 / 16) = -(250965 * e1 / 1048576 + 11838895 / 2097152) := by
    rw [he3]; simp [bulkAltEdgeDeriv, bulkPhi3Poly, polyAdd, polyMul, polyMul.addLists, polyDeriv, polyDerivAux, polyEval]; ring
  set w12 : ℝ := 7 / 4 - e1 / 8; set w14 : ℝ := 135 * e1 / 2048 + 4497 / 4096
  set dw14 : ℝ := 331 / 64 - 27 * e1 / 64; set w316 : ℝ := 9550359 * e1 / 134217728 + 202624773 / 268435456
  set dw316 : ℝ := 250965 * e1 / 1048576 + 11838895 / 2097152
  have hJ1_ge : (5 / 4 : ℝ) * |dw14 * w12| ≤ bulkConductingJacRow e0 e1 e2 e3 e4 (1 / 2) (1 / 4) (1 / 2) := by
    dsimp [bulkConductingJacRow]; rw [hw12, hdw14]
    have hnn1 := abs_nonneg ((1 - 2 * (1 / 2 : ℝ)) * bulkAltEdge e0 e1 e2 e3 e4 (1 / 4) * (e1 / 8 - 7 / 4))
    have hnn2 := abs_nonneg (bulkAltEdge e0 e1 e2 e3 e4 (1 / 4) * bulkAltEdgeDeriv e0 e1 e2 e3 e4 (1 / 2))
    have heq : -(331 / 64 - 27 * e1 / 64) * (e1 / 8 - 7 / 4) = dw14 * w12 := by dsimp [dw14, w12]; ring
    rw [heq]; nlinarith
  have hJ2_eq : (5 / 2 : ℝ) * |w14 * dw14| = bulkConductingJacRow e0 e1 e2 e3 e4 (1 / 2) (1 / 4) (1 / 4) := by
    dsimp [bulkConductingJacRow]; rw [hw14, hdw14]
    have h0 : (1 - 2 * (1 / 2 : ℝ)) * -(135 * e1 / 2048 + 4497 / 4096) * -(135 * e1 / 2048 + 4497 / 4096) = 0 := by ring
    have h1 : -(331 / 64 - 27 * e1 / 64) * -(135 * e1 / 2048 + 4497 / 4096) = w14 * dw14 := by dsimp [w14, dw14]; ring
    have h2 : -(135 * e1 / 2048 + 4497 / 4096) * -(331 / 64 - 27 * e1 / 64) = w14 * dw14 := by dsimp [w14, dw14]; ring
    rw [h0, abs_zero, zero_add, h1, h2]; ring
  have hJ3_eq : (5 / 4 : ℝ) * (|dw316 * w14| + |w316 * dw14|) = bulkConductingJacRow e0 e1 e2 e3 e4 (1 / 2) (3 / 16) (1 / 4) := by
    dsimp [bulkConductingJacRow]; rw [hw316, hdw316, hw14, hdw14]
    have h0 : (1 - 2 * (1 / 2 : ℝ)) * -(9550359 * e1 / 134217728 + 202624773 / 268435456) * -(135 * e1 / 2048 + 4497 / 4096) = 0 := by ring
    have h1 : -(250965 * e1 / 1048576 + 11838895 / 2097152) * -(135 * e1 / 2048 + 4497 / 4096) = dw316 * w14 := by dsimp [dw316, w14]; ring
    have h2 : -(9550359 * e1 / 134217728 + 202624773 / 268435456) * -(331 / 64 - 27 * e1 / 64) = w316 * dw14 := by dsimp [w316, dw14]; ring
    rw [h0, abs_zero, zero_add, h1, h2]; ring
  refine ⟨hseams.1, ?_⟩
  by_cases h1 : e1 ≤ -2
  · have hF4 : (342 / 25 : ℝ) < (5 / 4) * |dw14 * w12| := by
      rw [abs_of_pos (mul_pos (by dsimp [dw14]; linarith) (by dsimp [w12]; linarith))]; dsimp [dw14, w12]; nlinarith
    exact lt_of_lt_of_le (lt_of_lt_of_le hF4 hJ1_ge) (le_max_left _ _)
  · have h1' : -2 < e1 := lt_of_not_ge h1
    by_cases h2 : e1 ≤ 13 / 10
    · have hF1 : (342 / 25 : ℝ) < (5 / 2) * |w14 * dw14| := by
        rw [abs_of_pos (mul_pos (by dsimp [w14]; linarith) (by dsimp [dw14]; linarith))]; dsimp [w14, dw14]
        have hconc : 0 ≤ (e1 + 2) * (13 / 10 - e1) := mul_nonneg (by linarith) (by linarith); nlinarith
      rw [hJ2_eq] at hF1; exact lt_of_lt_of_le hF1 (le_trans (le_max_left _ _) (le_max_right _ _))
    · have h2' : 13 / 10 < e1 := lt_of_not_ge h2
      by_cases h3 : e1 ≤ 12
      · have hP1 : (342 / 25 : ℝ) < (5 / 4) * (|dw316 * w14| + |w316 * dw14|) := by
          rw [abs_of_pos (mul_pos (by dsimp [dw316]; linarith) (by dsimp [w14]; linarith)),
              abs_of_pos (mul_pos (by dsimp [w316]; linarith) (by dsimp [dw14]; linarith))]
          dsimp [w14, dw14, w316, dw316]
          have hconc : 0 ≤ (e1 - 13 / 10) * (12 - e1) := mul_nonneg (by linarith) (by linarith); nlinarith
        rw [hJ3_eq] at hP1; exact lt_of_lt_of_le hP1 (le_trans (le_max_right _ _) (le_max_right _ _))
      · have h3' : 12 < e1 := lt_of_not_ge h3
        have hP1 : (342 / 25 : ℝ) < (5 / 4) * (|dw316 * w14| + |w316 * dw14|) := by
          have hnn := abs_nonneg (w316 * dw14)
          have ha : (342 / 25 : ℝ) < (5 / 4) * |dw316 * w14| := by
            rw [abs_of_pos (mul_pos (by dsimp [dw316]; linarith) (by dsimp [w14]; linarith))]; dsimp [dw316, w14]; nlinarith
          linarith
        rw [hJ3_eq] at hP1; exact lt_of_lt_of_le hP1 (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Corollary for Arbitrary Reflection-Symmetric Degree-`<= 10` Coefficient Lists:
EVERY 11-entry coefficient list `p = [c0, ..., c10]` matching `B5`'s `C^2` endpoint jets at `0`
and `1`, obeying reflection symmetry `phi_0(y) = p(1 - y)` (`bulkMaskPhi0 p`), and satisfying
`p'''(0) = p'''(1) = 0` equals `bulkPhi3Poly 0 e1 0 e3 0` (`e0 = e2 = e4 = 0`, `e1 + e3 = -3/2`),
identifies the quadratic-reproducing mask's alternating edge `2 (-phi_0' + p') - 1` (and its
derivative) with `bulkAltEdge` / `bulkAltEdgeDeriv` for all `y : ℝ`, and obeys
`bulkConductingJacRow > 342/25`. -/
theorem deg10_coeff_list_obstruction (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : ℝ)
    (p : List ℝ) (hp : p = [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10])
    (h0 : polyEval p 0 = 0) (h0' : polyEval (polyDeriv p) 0 = 0)
    (h0'' : polyEval (polyDeriv (polyDeriv p)) 0 = 0)
    (h1 : polyEval p 1 = 0) (h1' : polyEval (polyDeriv p) 1 = 1 / 2)
    (h1'' : polyEval (polyDeriv (polyDeriv p)) 1 = 1)
    (hsym : ∀ y : ℝ, polyEval (bulkMaskPhi0 p) y = polyEval p (1 - y))
    (hseam0 : polyEval (polyDeriv (polyDeriv (polyDeriv p))) 0 = 0)
    (hseam1 : polyEval (polyDeriv (polyDeriv (polyDeriv p))) 1 = 0) :
    ∃ e0 e1 e2 e3 e4 : ℝ, p = bulkPhi3Poly e0 e1 e2 e3 e4 ∧
      (e0 = 0 ∧ e2 = 0 ∧ e4 = 0 ∧ e1 + e3 = -3 / 2) ∧
      (∀ y : ℝ, 2 * (-polyEval (polyDeriv (bulkMaskPhi0 p)) y + polyEval (polyDeriv p) y) - 1 =
          bulkAltEdge e0 e1 e2 e3 e4 y ∧
        2 * (-polyEval (polyDeriv (polyDeriv (bulkMaskPhi0 p))) y +
            polyEval (polyDeriv (polyDeriv p)) y) =
          bulkAltEdgeDeriv e0 e1 e2 e3 e4 y) ∧
      (342 / 25 : ℝ) <
        max (bulkConductingJacRow e0 e1 e2 e3 e4 (1 / 2) (1 / 4) (1 / 2))
          (max (bulkConductingJacRow e0 e1 e2 e3 e4 (1 / 2) (1 / 4) (1 / 4))
               (bulkConductingJacRow e0 e1 e2 e3 e4 (1 / 2) (3 / 16) (1 / 4))) := by
  rcases deg10_bulkPhi3_coeff_representation c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 p hp h0 h0' h0'' h1 h1' h1''
    with ⟨e0, e1, e2, e3, e4, hpeq⟩
  rw [hpeq] at hsym hseam0 hseam1
  have hs12 := hsym (1 / 2); have hs14 := hsym (1 / 4); have hs18 := hsym (1 / 8)
  simp [bulkMaskPhi0, bulkPhi3Poly, polyAdd, polyMul, polyMul.addLists, polyEval] at hs12 hs14 hs18
  have he0 : e0 = 0 := by linarith
  have he2 : e2 = 0 := by linarith
  have he4 : e4 = 0 := by linarith
  have hobs := single_piece_c2_flux_deg10_obstruction e0 e1 e2 e3 e4 hseam0 hseam1
  refine ⟨e0, e1, e2, e3, e4, hpeq, ⟨he0, he2, he4, hobs.1⟩, ?_, hobs.2⟩
  intro y; rw [hpeq, he0, he2, he4]
  constructor
  · simp [bulkMaskPhi0, bulkAltEdge, bulkPhi3Poly, polyAdd, polyMul, polyMul.addLists, polyDeriv, polyDerivAux, polyEval]; ring
  · simp [bulkMaskPhi0, bulkAltEdgeDeriv, bulkPhi3Poly, polyAdd, polyMul, polyMul.addLists, polyDeriv, polyDerivAux, polyEval]; ring

/-- Corollary (Uniqueness and Closed-Form Obstruction for Reflection-Symmetric
Degree-`<= 8` `bulkPhi3Poly` Masks):
For EVERY `bulkPhi3Poly e0 e1 e2 0 0` with antisymmetric perturbation `p(1 - t) = -p(t)` around
`B5` and seam equations `phi_3'''(0) = phi_3'''(1) = 0`:
1. Reflection symmetry forces `e0 = 0` and `e2 = 0`, and the seam equations uniquely force `e1 = -3/2`.
2. The closed-form expression `bulkConductingJacRow` at `(1/4, 5/16, 3/8)` strictly exceeds `37/2 = 18.5`. -/
theorem unique_deg8_c2_flux_bulk_obstruction
    (e0 e1 e2 : ℝ)
    (hsym : ∀ t : ℝ,
      (polyEval (bulkPhi3Poly e0 e1 e2 0 0) (1 - t) -
        CollocatedSbpAndTwoTempFrontiers.b5_bulk_phi 3 (1 - t)) =
      -(polyEval (bulkPhi3Poly e0 e1 e2 0 0) t -
        CollocatedSbpAndTwoTempFrontiers.b5_bulk_phi 3 t))
    (hseam0 : polyEval (polyDeriv (polyDeriv (polyDeriv (bulkPhi3Poly e0 e1 e2 0 0)))) 0 = 0)
    (hseam1 : polyEval (polyDeriv (polyDeriv (polyDeriv (bulkPhi3Poly e0 e1 e2 0 0)))) 1 = 0) :
    (e0 = 0 ∧ e1 = -3 / 2 ∧ e2 = 0) ∧
    ((37 / 2 : ℝ) < bulkConductingJacRow e0 e1 e2 0 0 (1 / 4) (5 / 16) (3 / 8)) := by
  have hmid := hsym (1 / 2); have hqtr := hsym (1 / 4)
  simp [bulkPhi3Poly, CollocatedSbpAndTwoTempFrontiers.b5_bulk_phi, polyAdd, polyMul, polyMul.addLists, polyEval] at hmid hqtr
  have he0 : e0 = 0 := by linarith
  have he2 : e2 = 0 := by linarith
  have hseams := (third_jet_c2_flux_conditions_and_repair_bubble e0 e1 e2 0 0 0 0 0 0).1.2.2.1.mp ⟨hseam0, hseam1⟩
  have he1 : e1 = -3 / 2 := by linarith [hseams.1]
  refine ⟨⟨he0, he1, he2⟩, ?_⟩
  rw [he0, he1, he2]
  have hw516 : bulkAltEdge 0 (-3 / 2) 0 0 0 (5 / 16) = -5683315 / 4194304 := by
    simp [bulkAltEdge, bulkPhi3Poly, polyAdd, polyMul, polyMul.addLists, polyDeriv, polyDerivAux, polyEval]; norm_num
  have hdw516 : bulkAltEdgeDeriv 0 (-3 / 2) 0 0 0 (5 / 16) = -712269 / 131072 := by
    simp [bulkAltEdgeDeriv, bulkPhi3Poly, polyAdd, polyMul, polyMul.addLists, polyDeriv, polyDerivAux, polyEval]; norm_num
  have hw38 : bulkAltEdge 0 (-3 / 2) 0 0 0 (3 / 8) = -108795 / 65536 := by
    simp [bulkAltEdge, bulkPhi3Poly, polyAdd, polyMul, polyMul.addLists, polyDeriv, polyDerivAux, polyEval]; norm_num
  have hdw38 : bulkAltEdgeDeriv 0 (-3 / 2) 0 0 0 (3 / 8) = -17183 / 4096 := by
    simp [bulkAltEdgeDeriv, bulkPhi3Poly, polyAdd, polyMul, polyMul.addLists, polyDeriv, polyDerivAux, polyEval]; norm_num
  dsimp [bulkConductingJacRow]; rw [hw516, hdw516, hw38, hdw38]; norm_num

end HybridSbpShockSplineFrontiers
end Mhd
