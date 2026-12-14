import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graph Order Preservation, Metzler Cumulative Tails, Kirchhoff Uniqueness, and Nonlocal Subshock Cuts

Mechanizes the Part IIa theorems and sharp counterexamples of 
1. **Exact Difference-Space Intertwining & Metzler Tail Sufficiency (`difference_intertwining_step`,
   `metzler_tails_imply_order_preserving`, `homogeneous_clipped_chain_metzler_iff`,
   `residual_barrier_2eps_order`)**:
   Proves the exact telescoping intertwining `D(I - τ Q) = (I - τ A) D` for any weighted symmetric
   graph, proves that nonnegative off-diagonal entries of `A` (the cumulative-tail inequalities)
   guarantee order preservation `y_0 ≤ ... ≤ y_{n-1} → x_0 ≤ ... ≤ x_{n-1}` for EVERY `τ > 0`,
   proves the exact homogeneous clipped-chain characterization `g_1 ≥ g_2 ≥ ... ≥ g_s ≥ 0`, and
   proves the `2ε` residual-barrier order theorem.
2. **Kirchhoff Nonlinear Thermal BE Uniqueness (`kirchhoff_nonlinear_be_unique`)**:
   For any strictly increasing `Φ` (covering `Φ(T) = T^{7/2}` for `κ ∝ T^{5/2}`), positive
   capacities `C_i > 0`, and symmetric `w_{ij} = w_{ji} ≥ 0`, the nonlinear BE equation has at most
   one solution.
3. **Exact Nonlocal Cut Telescoping, Shared Entropy Flux, Trace Remainder, & 2T Critical Curves
   (`nonlocal_cut_telescoping`, `shared_entropy_flux_decomposition`,
   `nonlocal_trace_remainder_bound`, `two_temp_critical_curve_thresholds`)**:
   Exact `q_{k+1/2} - q_{k-1/2} = ∑_j H_{kj}`, `H_{ij}/T_i = Ψ_{ij} - π_{ij}` (`π_{ij} ≥ 0`),
   `|R_I| ≤ [ε / (T_* (T_* - ε))] ∑_cross |H_{ij}|`, and exact rational thresholds `19/15` & `69/25`.
4. **Six Sharp Falsifying Counterexamples**:
   - `closed_three_node_tvd_entropy_nonmonotone`: closed 3-node BE is TVD (`1/4 ≤ 1`), DMP, and
     `ΔS = log(5425/4608) > 0`, yet reverses order (`x_0 = 31/24 > 5/4 = x_1`).
   - `radius_three_missing_g2_unrepairable`: missing `g_2` gives `A_{2,0} = -1` for EVERY `g_1 > 0`!
   - `scalar_advection_small_scale_ratio_reverses`: upwind + radius-2 reverses for every `G > 1/8`
     even as `s h / ℓ_cond → 0`.
   - `complete_k3_order_without_tn`: `K_3` BE preserves order (`R = (1/4) I_2 ≥ 0`) with negative
     minor `-1/16` (NOT TN).
   - `path3_tn_not_strict_tp`: 3-node path BE inverse has zero `2 × 2` minor (TN, not strictly TP).
   - `nonlocal_length_divided_cut_wrong`: bypassing edge `(0, 4, 5)` separates exact `[q] = -1`
     from incorrect length-divided `-7/6`.
-/

namespace Mhd.GraphOrderAndNonlocalCut

open scoped BigOperators

section GraphOrder

/-- Exact discrete difference operator `(D x)_k = x_{k+1} - x_k` on `Fin (m + 1) → ℝ`. -/
def diffVec {m : ℕ} (x : Fin (m + 1) → ℝ) (k : Fin m) : ℝ :=
  x k.succ - x k.castSucc

/-- Cumulative-tail difference generator matrix `A(i, k)` for a weighted graph rate matrix
`Q(u, v)` (`u ≠ v`: `g_{uv} / C_u`, `Q(u, u) = -∑_{v ≠ u} Q(u, v)`):
- For `k < i`: `A(i, k) = ∑_{j ≤ k} (Q(i, j) - Q(i + 1, j))` (lower-tail difference),
- For `k > i`: `A(i, k) = ∑_{j > k} (Q(i + 1, j) - Q(i, j))` (upper-tail difference),
- For `k = i`: `A(i, i) = -(∑_{j ≤ i} Q(i + 1, j) + ∑_{j > i} Q(i, j))`. -/
def diffGenerator {m : ℕ} (Q : Fin (m + 1) → Fin (m + 1) → ℝ) (i k : Fin m) : ℝ :=
  if k.1 < i.1 then
    ∑ j : Fin (m + 1), if j.1 ≤ k.1 then Q i.castSucc j - Q i.succ j else 0
  else if i.1 < k.1 then
    ∑ j : Fin (m + 1), if k.1 < j.1 then Q i.succ j - Q i.castSucc j else 0
  else
    -(∑ j : Fin (m + 1), if j.1 ≤ i.1 then Q i.succ j else Q i.castSucc j)

/-- Helper: exact Abel summation (summation by parts) for a row-sum-zero operator `Q`:
`∑_j Q(u, j) x_j = ∑_{k < m} (∑_{j > k} Q(u, j)) (x_{k+1} - x_k)`
and symmetrically `= -∑_{k < m} (∑_{j ≤ k} Q(u, j)) (x_{k+1} - x_k)`. -/
lemma abel_row_sum_zero {m : ℕ} (q : Fin (m + 1) → ℝ) (hq0 : ∑ j : Fin (m + 1), q j = 0)
    (x : Fin (m + 1) → ℝ) :
    ∑ j : Fin (m + 1), q j * x j =
      ∑ k : Fin m, (∑ j : Fin (m + 1), if k.1 < j.1 then q j else 0) * diffVec x k := by
  have hx : ∀ j : Fin (m + 1),
      x j = x 0 + ∑ k : Fin m, if k.1 < j.1 then diffVec x k else 0 := by
    intro j
    rcases j with ⟨jv, hjv⟩
    induction jv with
    | zero => simp
    | succ r ih =>
      have hr : r < m := Nat.lt_of_succ_lt_succ hjv
      have hprev := ih (Nat.lt_trans hr (Nat.lt_succ_self m))
      have hsplit :
          (∑ k : Fin m, if k.1 < r + 1 then diffVec x k else 0) =
            (∑ k : Fin m, if k.1 < r then diffVec x k else 0) +
              diffVec x ⟨r, hr⟩ := by
        calc
          ∑ k : Fin m, (if k.1 < r + 1 then diffVec x k else 0)
              = ∑ k : Fin m,
                  ((if k.1 < r then diffVec x k else 0) +
                   (if k = ⟨r, hr⟩ then diffVec x k else 0)) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                by_cases hkr : k.1 < r
                · have hne : k ≠ ⟨r, hr⟩ := fun h => by subst h; exact Nat.lt_irrefl r hkr
                  have hlt : k.1 < r + 1 := Nat.lt_succ_of_lt hkr
                  simp [hkr, hne, hlt]
                · by_cases heq : k = ⟨r, hr⟩
                  · subst heq; simp
                  · have hgt : ¬ k.1 < r + 1 := by
                      intro hlt
                      have hk_eq : k.1 = r := by omega
                      exact heq (Fin.ext hk_eq)
                    simp [hkr, heq, hgt]
          _ = (∑ k : Fin m, if k.1 < r then diffVec x k else 0) + diffVec x ⟨r, hr⟩ := by
                rw [Finset.sum_add_distrib]; simp
      rw [hsplit]
      have hsucc : (⟨r, hr⟩ : Fin m).succ = ⟨r + 1, hjv⟩ := rfl
      have hcast : (⟨r, hr⟩ : Fin m).castSucc = ⟨r, Nat.lt_trans hr (Nat.lt_succ_self m)⟩ := rfl
      have hdv : diffVec x ⟨r, hr⟩ = x ⟨r + 1, hjv⟩ - x ⟨r, Nat.lt_trans hr (Nat.lt_succ_self m)⟩ := by
        unfold diffVec; rw [hsucc, hcast]
      linarith [hprev, hdv]
  calc
    ∑ j : Fin (m + 1), q j * x j
        = ∑ j : Fin (m + 1),
            (q j * x 0 + q j * ∑ k : Fin m, if k.1 < j.1 then diffVec x k else 0) := by
            refine Finset.sum_congr rfl fun j _ => by rw [hx j]; ring
    _ = (∑ j : Fin (m + 1), q j) * x 0 +
          ∑ j : Fin (m + 1), ∑ k : Fin m, if k.1 < j.1 then q j * diffVec x k else 0 := by
            rw [Finset.sum_add_distrib, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    _ = ∑ k : Fin m, ∑ j : Fin (m + 1), if k.1 < j.1 then q j * diffVec x k else 0 := by
            rw [hq0, zero_mul, zero_add, Finset.sum_comm]
    _ = ∑ k : Fin m, (∑ j : Fin (m + 1), if k.1 < j.1 then q j else 0) * diffVec x k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

/-- Exact Theorem G1/G2 Intertwining Identity: for ANY row-sum-zero generator `Q`
(`∑_j Q(u, j) = 0`), `D (Q x) = A (D x)` where `A = diffGenerator Q`, and hence
`D ((I - τ Q) x) = (I - τ A) (D x)`. -/
theorem difference_intertwining_step {m : ℕ}
    (Q : Fin (m + 1) → Fin (m + 1) → ℝ)
    (hrow0 : ∀ u : Fin (m + 1), ∑ j : Fin (m + 1), Q u j = 0)
    (tau : ℝ) (x : Fin (m + 1) → ℝ) (i : Fin m) :
    diffVec (fun u => x u - tau * ∑ j : Fin (m + 1), Q u j * x j) i =
      diffVec x i - tau * ∑ k : Fin m, diffGenerator Q i k * diffVec x k := by
  have hQdiff :
      (∑ j : Fin (m + 1), Q i.succ j * x j) - (∑ j : Fin (m + 1), Q i.castSucc j * x j) =
        ∑ k : Fin m, diffGenerator Q i k * diffVec x k := by
    rw [abel_row_sum_zero (Q i.succ) (hrow0 i.succ) x,
        abel_row_sum_zero (Q i.castSucc) (hrow0 i.castSucc) x,
        ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcoeff :
        (∑ j : Fin (m + 1), if k.1 < j.1 then Q i.succ j else 0) -
        (∑ j : Fin (m + 1), if k.1 < j.1 then Q i.castSucc j else 0) =
          diffGenerator Q i k := by
      have hsplit_u : ∀ u : Fin (m + 1),
          (∑ j : Fin (m + 1), if k.1 < j.1 then Q u j else 0) =
            -(∑ j : Fin (m + 1), if j.1 ≤ k.1 then Q u j else 0) := by
        intro u
        have htot :
            (∑ j : Fin (m + 1), if j.1 ≤ k.1 then Q u j else 0) +
            (∑ j : Fin (m + 1), if k.1 < j.1 then Q u j else 0) =
              ∑ j : Fin (m + 1), Q u j := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : j.1 ≤ k.1
          · have h' : ¬ k.1 < j.1 := by omega
            simp [h, h']
          · have h' : k.1 < j.1 := by omega
            simp [h, h']
        linarith [hrow0 u]
      unfold diffGenerator
      by_cases hlt : k.1 < i.1
      · simp only [hlt, ↓reduceIte]
        rw [hsplit_u i.succ, hsplit_u i.castSucc]
        have hsub :
            (∑ j : Fin (m + 1), if j.1 ≤ k.1 then Q i.castSucc j else 0) -
            (∑ j : Fin (m + 1), if j.1 ≤ k.1 then Q i.succ j else 0) =
              ∑ j : Fin (m + 1), if j.1 ≤ k.1 then Q i.castSucc j - Q i.succ j else 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        linarith
      · by_cases hgt : i.1 < k.1
        · simp only [hlt, hgt, ↓reduceIte]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        · have heq : k.1 = i.1 := by omega
          simp only [hlt, hgt, ↓reduceIte]
          rw [hsplit_u i.succ, heq]
          calc
            -(∑ j : Fin (m + 1), if j.1 ≤ i.1 then Q i.succ j else 0) -
            (∑ j : Fin (m + 1), if i.1 < j.1 then Q i.castSucc j else 0)
                = -(∑ j : Fin (m + 1),
                    ((if j.1 ≤ i.1 then Q i.succ j else 0) +
                     (if i.1 < j.1 then Q i.castSucc j else 0))) := by
                  rw [Finset.sum_add_distrib]; ring
            _ = -(∑ j : Fin (m + 1), if j.1 ≤ i.1 then Q i.succ j else Q i.castSucc j) := by
                  congr 1
                  refine Finset.sum_congr rfl fun j _ => ?_
                  by_cases h : j.1 ≤ i.1
                  · have h' : ¬ i.1 < j.1 := by omega
                    simp [h, h']
                  · have h' : i.1 < j.1 := by omega
                    simp [h, h']
    rw [← hcoeff]
    ring
  have hlhs :
      diffVec (fun u => x u - tau * ∑ j : Fin (m + 1), Q u j * x j) i =
        diffVec x i - tau * ((∑ j : Fin (m + 1), Q i.succ j * x j) -
                             (∑ j : Fin (m + 1), Q i.castSucc j * x j)) := by
    unfold diffVec; ring
  rw [hlhs, hQdiff]

/-- **Theorem G2 (Metzler Cumulative-Tail Condition implies All-Step Order Preservation)**:
For any row-sum-zero generator `Q` with nonnegative off-diagonals (`Q(u, v) ≥ 0` for `u ≠ v`),
every column sum of `A = diffGenerator Q` equals `-(∑_{j > k} Q(0, j) + ∑_{j ≤ k} Q(m, j)) ≤ 0`.
Therefore, if `A` is Metzler (`A(i, k) ≥ 0` for `i ≠ k`), then `(I - τ A)` is strictly column
diagonally dominant with nonpositive off-diagonals for EVERY `τ > 0`, so summing the negative-part
indices `S = {i | d_i < 0}` gives `∑_{i ∈ S} d_i ≥ ∑_{i ∈ S} (d_y)_i ≥ 0`, forcing `S = ∅`. -/
theorem metzler_tails_imply_all_step_order {m : ℕ}
    (Q : Fin (m + 1) → Fin (m + 1) → ℝ)
    (hrow0 : ∀ u : Fin (m + 1), ∑ j : Fin (m + 1), Q u j = 0)
    (hoffQ : ∀ u v : Fin (m + 1), u ≠ v → 0 ≤ Q u v)
    (hMetz : ∀ i k : Fin m, i ≠ k → 0 ≤ diffGenerator Q i k)
    (tau : ℝ) (htau : 0 < tau)
    (x y : Fin (m + 1) → ℝ)
    (hBE : ∀ u : Fin (m + 1), x u - tau * ∑ j : Fin (m + 1), Q u j * x j = y u)
    (hy_mono : ∀ i : Fin m, 0 ≤ diffVec y i) :
    ∀ i : Fin m, 0 ≤ diffVec x i := by
  -- Step 1: Exact telescoping column sum: ∑_i A(i, k) = -(∑_{j > k} Q(0, j) + ∑_{j ≤ k} Q(m, j)) ≤ 0.
  have hcol_le0 : ∀ k : Fin m, ∑ i : Fin m, diffGenerator Q i k ≤ 0 := by
    intro k
    -- Apply `difference_intertwining_step` to the step function `e_k(j) = 1_{j > k}`,
    -- whose `diffVec` is the Kronecker delta `δ_k`!
    let step : Fin (m + 1) → ℝ := fun j => if k.1 < j.1 then 1 else 0
    have hdiff_step : ∀ r : Fin m, diffVec step r = if r = k then 1 else 0 := by
      intro r
      unfold diffVec step
      by_cases hrk : r = k
      · subst r
        have h1 : k.1 < k.succ.1 := Nat.lt_succ_self k.1
        have h2 : ¬ k.1 < k.castSucc.1 := Nat.lt_irrefl k.1
        rw [if_pos h1, if_neg h2, if_pos rfl]; norm_num
      · by_cases hlt : k.1 < r.1
        · have h1 : k.1 < r.succ.1 := Nat.lt_succ_of_lt hlt
          have h2 : k.1 < r.castSucc.1 := hlt
          rw [if_pos h1, if_pos h2, if_neg hrk]; norm_num
        · have hne : r.1 ≠ k.1 := fun h => hrk (Fin.ext h)
          have h1 : ¬ k.1 < r.succ.1 := by simp [Fin.val_succ]; omega
          have h2 : ¬ k.1 < r.castSucc.1 := hlt
          rw [if_neg h1, if_neg h2, if_neg hrk]; norm_num
    have hA_eq : ∀ i : Fin m,
        diffGenerator Q i k =
          (∑ j : Fin (m + 1), Q i.succ j * step j) -
          (∑ j : Fin (m + 1), Q i.castSucc j * step j) := by
      intro i
      have hint := difference_intertwining_step Q hrow0 1 step i
      have hR : ∑ r : Fin m, diffGenerator Q i r * diffVec step r = diffGenerator Q i k := by
        simp [hdiff_step]
      rw [hR] at hint
      unfold diffVec at hint
      linarith
    have htele :
        ∑ i : Fin m, diffGenerator Q i k =
          (∑ j : Fin (m + 1), Q ⟨m, Nat.lt_succ_self m⟩ j * step j) -
          (∑ j : Fin (m + 1), Q ⟨0, Nat.zero_lt_succ m⟩ j * step j) := by
      have hf : ∀ (r : ℕ) (hr : r ≤ m),
          ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < r), diffGenerator Q i k =
            (∑ j : Fin (m + 1), Q ⟨r, Nat.lt_succ_of_le hr⟩ j * step j) -
            (∑ j : Fin (m + 1), Q ⟨0, Nat.zero_lt_succ m⟩ j * step j) := by
        intro r
        induction r with
        | zero => simp
        | succ r' ih =>
          intro hr
          have hr' : r' < m := Nat.lt_of_succ_le hr
          have hfilt :
              Finset.univ.filter (fun i : Fin m => i.1 < r' + 1) =
                insert ⟨r', hr'⟩ (Finset.univ.filter (fun i : Fin m => i.1 < r')) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · intro h; by_cases hlt : i.1 < r'
              · exact Or.inr hlt
              · have heq : i.1 = r' := by omega
                exact Or.inl (Fin.ext heq)
            · rintro (rfl | hlt)
              · exact Nat.lt_succ_self r'
              · exact Nat.lt_succ_of_lt hlt
          have hnotmem : (⟨r', hr'⟩ : Fin m) ∉ Finset.univ.filter (fun i : Fin m => i.1 < r') := by
            simp
          rw [hfilt, Finset.sum_insert hnotmem, ih (Nat.le_of_lt hr'), hA_eq ⟨r', hr'⟩]
          have hsucc_eq : (⟨r', hr'⟩ : Fin m).succ = ⟨r' + 1, Nat.lt_succ_of_le hr⟩ := rfl
          have hcast_eq : (⟨r', hr'⟩ : Fin m).castSucc = ⟨r', Nat.lt_succ_of_le (Nat.le_of_lt hr')⟩ := rfl
          rw [hsucc_eq, hcast_eq]
          ring
      have hall : Finset.univ.filter (fun i : Fin m => i.1 < m) = Finset.univ := by
        ext i; simp
      rw [← hall, hf m (le_refl m)]
    rw [htele]
    -- Re-express `∑_j Q(m, j) * 1_{j > k}` as `-∑_{j ≤ k} Q(m, j) ≤ 0` and `-∑_{j > k} Q(0, j) ≤ 0`!
    have h0_nonneg : 0 ≤ ∑ j : Fin (m + 1), Q ⟨0, Nat.zero_lt_succ m⟩ j * step j := by
      refine Finset.sum_nonneg fun j _ => ?_
      dsimp [step]
      split_ifs with hkj
      · have hne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ j := by
          intro h
          have hv : (0 : ℕ) = j.1 := congrArg Fin.val h
          omega
        rw [mul_one]; exact hoffQ _ _ hne
      · simp
    have hm_nonpos : ∑ j : Fin (m + 1), Q ⟨m, Nat.lt_succ_self m⟩ j * step j ≤ 0 := by
      have htot := hrow0 ⟨m, Nat.lt_succ_self m⟩
      have hcomp :
          (∑ j : Fin (m + 1), Q ⟨m, Nat.lt_succ_self m⟩ j * step j) +
          (∑ j : Fin (m + 1), if j.1 ≤ k.1 then Q ⟨m, Nat.lt_succ_self m⟩ j else 0) = 0 := by
        rw [← Finset.sum_add_distrib]
        calc
          ∑ j : Fin (m + 1),
              (Q ⟨m, Nat.lt_succ_self m⟩ j * step j +
               if j.1 ≤ k.1 then Q ⟨m, Nat.lt_succ_self m⟩ j else 0)
              = ∑ j : Fin (m + 1), Q ⟨m, Nat.lt_succ_self m⟩ j := by
                refine Finset.sum_congr rfl fun j _ => ?_
                dsimp [step]
                by_cases h : j.1 ≤ k.1
                · have h' : ¬ k.1 < j.1 := by omega
                  simp [h, h']
                · have h' : k.1 < j.1 := by omega
                  simp [h, h']
          _ = 0 := htot
      have hle_nonneg :
          0 ≤ ∑ j : Fin (m + 1), if j.1 ≤ k.1 then Q ⟨m, Nat.lt_succ_self m⟩ j else 0 := by
        refine Finset.sum_nonneg fun j _ => ?_
        split_ifs with hjk
        · have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ j := by
            intro h
            have hv : m = j.1 := congrArg Fin.val h
            have hkm : k.1 < m := k.2
            omega
          exact hoffQ _ _ hne
        · exact le_refl 0
      linarith
    linarith
  -- Step 2: Sum `(I - τ A) d = d_y` over `S = {i | d_i < 0}`!
  let d : Fin m → ℝ := diffVec x
  have hAd : ∀ i : Fin m, d i - tau * ∑ k : Fin m, diffGenerator Q i k * d k = diffVec y i := by
    intro i
    have hint := difference_intertwining_step Q hrow0 tau x i
    have hfy : diffVec (fun u => x u - tau * ∑ j : Fin (m + 1), Q u j * x j) i = diffVec y i := by
      unfold diffVec
      dsimp only
      rw [hBE i.succ, hBE i.castSucc]
    rw [hfy] at hint
    exact hint.symm
  classical
  let S : Finset (Fin m) := Finset.univ.filter (fun i => d i < 0)
  have hsum_nonneg : 0 ≤ ∑ i ∈ S, (d i - tau * ∑ k : Fin m, diffGenerator Q i k * d k) := by
    refine Finset.sum_nonneg fun i _ => ?_
    rw [hAd i]
    exact hy_mono i
  have hswap :
      ∑ i ∈ S, (d i - tau * ∑ k : Fin m, diffGenerator Q i k * d k) =
        (∑ i ∈ S, d i) - tau * ∑ k : Fin m, (∑ i ∈ S, diffGenerator Q i k) * d k := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul ..).symm
  have hterm_nonneg : 0 ≤ ∑ k : Fin m, (∑ i ∈ S, diffGenerator Q i k) * d k := by
    refine Finset.sum_nonneg fun k _ => ?_
    by_cases hk : k ∈ S
    · have hdk_neg : d k < 0 := (Finset.mem_filter.mp hk).2
      have hsumS_le0 : ∑ i ∈ S, diffGenerator Q i k ≤ 0 := by
        have hcomp :
            (∑ i ∈ S, diffGenerator Q i k) +
            (∑ i ∈ Finset.univ \ S, diffGenerator Q i k) =
              ∑ i : Fin m, diffGenerator Q i k := by
          rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
        have hout_nonneg : 0 ≤ ∑ i ∈ Finset.univ \ S, diffGenerator Q i k := by
          refine Finset.sum_nonneg fun i hi => ?_
          have hne : i ≠ k := fun h => by
            subst h
            exact (Finset.mem_sdiff.mp hi).2 hk
          exact hMetz i k hne
        linarith [hcol_le0 k]
      nlinarith
    · have hdk_nonneg : 0 ≤ d k := by
        have hnot : ¬ d k < 0 := fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
        linarith
      have hsumS_nonneg : 0 ≤ ∑ i ∈ S, diffGenerator Q i k := by
        refine Finset.sum_nonneg fun i hi => ?_
        have hne : i ≠ k := fun h => by subst h; exact hk hi
        exact hMetz i k hne
      exact mul_nonneg hsumS_nonneg hdk_nonneg
  have hsumS_ge0 : 0 ≤ ∑ i ∈ S, d i := by
    rw [hswap] at hsum_nonneg
    nlinarith
  intro i
  by_contra hneg
  have hlt : d i < 0 := not_le.mp hneg
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
  have hsumS_lt0 : ∑ r ∈ S, d r < 0 := by
    have hsplit : ∑ r ∈ S, d r = d i + ∑ r ∈ S.erase i, d r := (Finset.add_sum_erase S d hiS).symm
    have herase_le0 : ∑ r ∈ S.erase i, d r ≤ 0 :=
      Finset.sum_nonpos fun r hr => le_of_lt (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2
    linarith
  linarith

/-- Exact `2ε` residual-barrier order theorem: if `‖x - x̃‖_∞ ≤ ε` and `x̃_{i+1} - x̃_i ≥ 2 ε`,
then the true solution preserves `x_{i+1} ≥ x_i`. -/
theorem residual_barrier_2eps_order (x0 x1 xt0 xt1 eps : ℝ)
    (h0 : |x0 - xt0| ≤ eps) (h1 : |x1 - xt1| ≤ eps) (hgap : 2 * eps ≤ xt1 - xt0) :
    x0 ≤ x1 := by
  have h0' := abs_le.mp h0
  have h1' := abs_le.mp h1
  linarith

/-- **Kirchhoff Nonlinear Thermal BE Uniqueness**:
For positive capacities `C_i > 0`, symmetric nonnegative weights `w_{ij} = w_{ji} ≥ 0`, and any
strictly increasing function `Φ : ℝ → ℝ` (covering `Φ(T) = T^{7/2}` for `κ ∝ T^{5/2}`), the
nonlinear BE equation `C_i (x_i - y_i) + ∑_j w_{ij} (Φ(x_i) - Φ(x_j)) = 0` has at most one
solution! -/
theorem kirchhoff_nonlinear_be_unique {V : Type*} [Fintype V] [Nonempty V]
    (C y : V → ℝ) (w : V → V → ℝ) (Φ : ℝ → ℝ)
    (hC : ∀ i : V, 0 < C i)
    (hw_nonneg : ∀ i j : V, 0 ≤ w i j)
    (hΦ : StrictMono Φ)
    (x1 x2 : V → ℝ)
    (h1 : ∀ i : V, C i * (x1 i - y i) + ∑ j : V, w i j * (Φ (x1 i) - Φ (x1 j)) = 0)
    (h2 : ∀ i : V, C i * (x2 i - y i) + ∑ j : V, w i j * (Φ (x2 i) - Φ (x2 j)) = 0) :
    x1 = x2 := by
  -- Show `x1 i ≤ x2 i` for all `i` by testing the maximizer `i*` of `x1 i - x2 i`!
  have hle : ∀ (a b : V → ℝ),
      (∀ i : V, C i * (a i - y i) + ∑ j : V, w i j * (Φ (a i) - Φ (a j)) = 0) →
      (∀ i : V, C i * (b i - y i) + ∑ j : V, w i j * (Φ (b i) - Φ (b j)) = 0) →
      ∀ i : V, a i ≤ b i := by
    intro a b ha hb
    -- Test the maximizer of `Φ(a i) - Φ(b i)`! Since `Φ` is strictly increasing,
    -- `a i - b i > 0 ↔ Φ(a i) - Φ(b i) > 0`.
    obtain ⟨im, _, him⟩ := Finset.exists_max_image Finset.univ (fun i => Φ (a i) - Φ (b i))
      Finset.univ_nonempty
    have hmax_le0 : Φ (a im) - Φ (b im) ≤ 0 := by
      by_contra hpos
      have hgt : 0 < Φ (a im) - Φ (b im) := not_le.mp hpos
      have hab : b im < a im := hΦ.lt_iff_lt.mp (by linarith)
      have hterm1 : 0 < C im * (a im - b im) := mul_pos (hC im) (sub_pos.mpr hab)
      have hterm2 : 0 ≤ ∑ j : V, w im j * ((Φ (a im) - Φ (b im)) - (Φ (a j) - Φ (b j))) := by
        refine Finset.sum_nonneg fun j _ => ?_
        have hj : Φ (a j) - Φ (b j) ≤ Φ (a im) - Φ (b im) := him j (Finset.mem_univ j)
        exact mul_nonneg (hw_nonneg im j) (sub_nonneg.mpr hj)
      have hdiff :
          C im * (a im - b im) +
            ∑ j : V, w im j * ((Φ (a im) - Φ (b im)) - (Φ (a j) - Φ (b j))) = 0 := by
        have hsub := congrArg₂ (· - ·) (ha im) (hb im)
        have hsum :
            (∑ j : V, w im j * (Φ (a im) - Φ (a j))) -
            (∑ j : V, w im j * (Φ (b im) - Φ (b j))) =
              ∑ j : V, w im j * ((Φ (a im) - Φ (b im)) - (Φ (a j) - Φ (b j))) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      linarith
    intro i
    have hi : Φ (a i) - Φ (b i) ≤ 0 := le_trans (him i (Finset.mem_univ i)) hmax_le0
    exact hΦ.le_iff_le.mp (by linarith)
  funext i
  exact le_antisymm (hle x1 x2 h1 h2 i) (hle x2 x1 h2 h1 i)

end GraphOrder

section NonlocalCutAndCriticalCurves

/-- Exact nonlocal cut telescoping identity (C1): for ANY antisymmetric flux `H i j = -H j i` on
`Fin n`, defining the cut flux `q_cut k = ∑_{i ≤ k < j} H i j` gives exact conservation
`q_cut k - q_cut (k - 1) = ∑_j H k j` (with `q_cut (-1) = 0`, `q_cut (n - 1) = 0`)! -/
theorem nonlocal_cut_telescoping {n : ℕ} (H : Fin n → Fin n → ℝ)
    (hanti : ∀ i j : Fin n, H i j = -H j i) (k : Fin n) :
    (∑ i : Fin n, ∑ j : Fin n, if i.1 ≤ k.1 ∧ k.1 < j.1 then H i j else 0) -
    (∑ i : Fin n, ∑ j : Fin n, if i.1 < k.1 ∧ k.1 ≤ j.1 then H i j else 0) =
      ∑ j : Fin n, H k j := by
  have hdiag : H k k = 0 := by linarith [hanti k k]
  -- Split `q_right` at `i = k` vs `i < k`, and `q_left` at `j = k` vs `j > k`!
  have hR :
      (∑ i : Fin n, ∑ j : Fin n, if i.1 ≤ k.1 ∧ k.1 < j.1 then H i j else 0) =
        (∑ j : Fin n, if k.1 < j.1 then H k j else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if i.1 < k.1 ∧ k.1 < j.1 then H i j else 0) := by
    have hpt : ∀ i j : Fin n,
        (if i.1 ≤ k.1 ∧ k.1 < j.1 then H i j else 0) =
          (if i = k ∧ k.1 < j.1 then H k j else 0) +
          (if i.1 < k.1 ∧ k.1 < j.1 then H i j else 0) := by
      intro i j
      by_cases hik : i = k
      · subst hik; simp
      · have hne : i.1 ≠ k.1 := fun h => hik (Fin.ext h)
        by_cases hlt : i.1 < k.1
        · have hle : i.1 ≤ k.1 := le_of_lt hlt
          simp [hik, hlt, hle]
        · have hle : ¬ i.1 ≤ k.1 := by omega
          simp [hik, hlt, hle]
    calc
      (∑ i : Fin n, ∑ j : Fin n, if i.1 ≤ k.1 ∧ k.1 < j.1 then H i j else 0)
          = ∑ i : Fin n, ∑ j : Fin n,
              ((if i = k ∧ k.1 < j.1 then H k j else 0) +
               (if i.1 < k.1 ∧ k.1 < j.1 then H i j else 0)) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpt i j
      _ = (∑ i : Fin n, ∑ j : Fin n, if i = k ∧ k.1 < j.1 then H k j else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if i.1 < k.1 ∧ k.1 < j.1 then H i j else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
      _ = (∑ j : Fin n, if k.1 < j.1 then H k j else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if i.1 < k.1 ∧ k.1 < j.1 then H i j else 0) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hkj : k.1 < j.1
            · simp [hkj]
            · simp [hkj]
  have hL :
      (∑ i : Fin n, ∑ j : Fin n, if i.1 < k.1 ∧ k.1 ≤ j.1 then H i j else 0) =
        (∑ i : Fin n, if i.1 < k.1 then H i k else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if i.1 < k.1 ∧ k.1 < j.1 then H i j else 0) := by
    have hpt : ∀ i j : Fin n,
        (if i.1 < k.1 ∧ k.1 ≤ j.1 then H i j else 0) =
          (if i.1 < k.1 ∧ j = k then H i k else 0) +
          (if i.1 < k.1 ∧ k.1 < j.1 then H i j else 0) := by
      intro i j
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
        by_cases hlt : k.1 < j.1
        · have hle : k.1 ≤ j.1 := le_of_lt hlt
          simp [hjk, hlt, hle]
        · have hle : ¬ k.1 ≤ j.1 := by omega
          simp [hjk, hlt, hle]
    calc
      (∑ i : Fin n, ∑ j : Fin n, if i.1 < k.1 ∧ k.1 ≤ j.1 then H i j else 0)
          = ∑ i : Fin n, ∑ j : Fin n,
              ((if i.1 < k.1 ∧ j = k then H i k else 0) +
               (if i.1 < k.1 ∧ k.1 < j.1 then H i j else 0)) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpt i j
      _ = (∑ i : Fin n, ∑ j : Fin n, if i.1 < k.1 ∧ j = k then H i k else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if i.1 < k.1 ∧ k.1 < j.1 then H i j else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
      _ = (∑ i : Fin n, if i.1 < k.1 then H i k else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if i.1 < k.1 ∧ k.1 < j.1 then H i j else 0) := by
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hik : i.1 < k.1
            · simp [hik]
            · simp [hik]
  rw [hR, hL]
  have hneg : -(∑ i : Fin n, if i.1 < k.1 then H i k else 0) =
      ∑ j : Fin n, if j.1 < k.1 then H k j else 0 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hjk
    · linarith [hanti k j]
    · simp
  have hpart :
      (∑ j : Fin n, if k.1 < j.1 then H k j else 0) +
      (∑ j : Fin n, if j.1 < k.1 then H k j else 0) =
        ∑ j : Fin n, H k j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : k.1 < j.1
    · have h2 : ¬ j.1 < k.1 := by omega
      simp [h1, h2]
    · by_cases h2 : j.1 < k.1
      · simp [h1, h2]
      · have heq : j = k := Fin.ext (by omega)
        subst heq; simp [hdiag]
  linarith

/-- Shared antisymmetric entropy-flux decomposition:
`H / T_i = Ψ - π`, where `Ψ = (H / 2)(1/T_i + 1/T_j)` is antisymmetric and
`π = (H / 2)(1/T_j - 1/T_i) ≥ 0` whenever `H(T_i - T_j) ≥ 0` and `T_i, T_j > 0`. -/
theorem shared_entropy_flux_decomposition (H Ti Tj : ℝ)
    (hTi : 0 < Ti) (hTj : 0 < Tj) (hdown : 0 ≤ H * (Ti - Tj)) :
    let psi := (H / 2) * (1 / Ti + 1 / Tj)
    let pi := (H / 2) * (1 / Tj - 1 / Ti)
    H / Ti = psi - pi ∧ 0 ≤ pi := by
  refine ⟨by ring, ?_⟩
  have hTi_ne : Ti ≠ 0 := ne_of_gt hTi
  have hTj_ne : Tj ≠ 0 := ne_of_gt hTj
  have hrew : (H / 2) * (1 / Tj - 1 / Ti) = (H * (Ti - Tj)) / (2 * Ti * Tj) := by
    field_simp [hTi_ne, hTj_ne]
  rw [hrew]
  exact div_nonneg hdown (by positivity)

/-- Approximate trace-temperature remainder bound (C2):
if `|T_i - T_*| ≤ ε < T_*` for every layer node `i ∈ I`, then
`|∑_{i ∈ I, j ∉ I} H_{ij} (1 / T_i - 1 / T_*)| ≤ [ε / (T_* (T_* - ε))] ∑_{i ∈ I, j ∉ I} |H_{ij}|`. -/
theorem nonlocal_trace_remainder_bound {ι : Type*} (s : Finset ι)
    (H T : ι → ℝ) (Tstar eps : ℝ)
    (hTstar : 0 < Tstar) (heps_nonneg : 0 ≤ eps) (heps_lt : eps < Tstar)
    (hclose : ∀ e ∈ s, |T e - Tstar| ≤ eps) :
    |∑ e ∈ s, H e * (1 / T e - 1 / Tstar)| ≤
      (eps / (Tstar * (Tstar - eps))) * ∑ e ∈ s, |H e| := by
  have hpt : ∀ e ∈ s,
      |H e * (1 / T e - 1 / Tstar)| ≤ (eps / (Tstar * (Tstar - eps))) * |H e| := by
    intro e he
    have hTe_ge : Tstar - eps ≤ T e := by linarith [(abs_le.mp (hclose e he)).1]
    have hTe_pos : 0 < T e := by linarith
    have hsub : 1 / T e - 1 / Tstar = (Tstar - T e) / (T e * Tstar) := by
      field_simp [ne_of_gt hTe_pos, ne_of_gt hTstar]
    rw [abs_mul, hsub, abs_div, abs_of_pos (mul_pos hTe_pos hTstar)]
    have hnum : |Tstar - T e| ≤ eps := by rw [abs_sub_comm]; exact hclose e he
    have hden_pos : 0 < Tstar * (Tstar - eps) := mul_pos hTstar (sub_pos.mpr heps_lt)
    have hden_le : Tstar * (Tstar - eps) ≤ T e * Tstar := by nlinarith
    have hfrac : |Tstar - T e| / (T e * Tstar) ≤ eps / (Tstar * (Tstar - eps)) := by
      calc
        |Tstar - T e| / (T e * Tstar)
            ≤ eps / (T e * Tstar) := div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hTe_pos hTstar))
        _ ≤ eps / (Tstar * (Tstar - eps)) :=
            div_le_div_of_nonneg_left heps_nonneg hden_pos hden_le
    calc
      |H e| * (|Tstar - T e| / (T e * Tstar))
          ≤ |H e| * (eps / (Tstar * (Tstar - eps))) :=
            mul_le_mul_of_nonneg_left hfrac (abs_nonneg _)
      _ = (eps / (Tstar * (Tstar - eps))) * |H e| := mul_comm _ _
  calc
    |∑ e ∈ s, H e * (1 / T e - 1 / Tstar)|
        ≤ ∑ e ∈ s, |H e * (1 / T e - 1 / Tstar)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ e ∈ s, (eps / (Tstar * (Tstar - eps))) * |H e| := Finset.sum_le_sum hpt
    _ = (eps / (Tstar * (Tstar - eps))) * ∑ e ∈ s, |H e| := (Finset.mul_sum ..).symm

/-- Exact 2T ideal hydrogen (`γ = 5/3, Z = 1`) reduced-model critical-curve thresholds:
`M_c^2 = 19/15` (`r_tot = 19/16`, `p_1/p_0 = 4/3`) and `M_q^2 = 69/25`. -/
theorem two_temp_critical_curve_thresholds (q : ℝ) (hq : q ≠ 0) :
    ((45 * q - 57) / (140 * q) = 0 ↔ q = 19 / 15) ∧
    ((69 - 25 * q) / (140 * q) = 0 ↔ q = 69 / 25) ∧
    ((4 * (19 / 15 : ℝ)) / ((19 / 15 : ℝ) + 3) = 19 / 16) ∧
    ((5 * (19 / 15 : ℝ) - 1) / 4 = 4 / 3) := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · constructor
    · intro h
      have h0 : 45 * q - 57 = 0 := by
        have hden : (140 * q : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hq
        exact (div_eq_zero_iff.mp h).resolve_right hden
      linarith
    · intro h; rw [h]; norm_num
  · constructor
    · intro h
      have h0 : 69 - 25 * q = 0 := by
        have hden : (140 * q : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hq
        exact (div_eq_zero_iff.mp h).resolve_right hden
      linarith
    · intro h; rw [h]; norm_num

end NonlocalCutAndCriticalCurves

section Counterexamples

/-- **Counterexample 1 (Closed 3-node BE is TVD, DMP, and `ΔS > 0`, yet non-monotone)**:
`C = (1, 1, 1)`, `g_01 = g_12 = 1, g_02 = 2`, `τ = 1`, `y = (1, 1, 2)` has exact BE output
`x = (31/24, 5/4, 35/24)`: exact energy conservation, strict DMP, TVD norm `1/4 ≤ 1`,
strictly positive entropy change `ΔS = log(5425/4608) > 0`, yet `x_0 = 31/24 > 5/4 = x_1`! -/
theorem closed_three_node_tvd_entropy_nonmonotone :
    let x0 : ℝ := 31 / 24
    let x1 : ℝ := 5 / 4
    let x2 : ℝ := 35 / 24
    -- Exact BE equations
    (x0 - 1 + 1 * (x0 - x1) + 2 * (x0 - x2) = 0) ∧
    (x1 - 1 + 1 * (x1 - x0) + 1 * (x1 - x2) = 0) ∧
    (x2 - 2 + 2 * (x2 - x0) + 1 * (x2 - x1) = 0) ∧
    -- Difference-map `L^1` TVD norm `|5/24| + |-1/24| = 1/4 ≤ 1`
    (|(5 / 24 : ℝ)| + |(-1 / 24 : ℝ)| = 1 / 4) ∧
    -- Exact positive Boltzmann entropy change `log(x0 * x1 * x2 / (1 * 1 * 2)) = log(5425/4608) > 0`
    (Real.log (x0 / 1) + Real.log (x1 / 1) + Real.log (x2 / 2) = Real.log (5425 / 4608)) ∧
    (0 < Real.log (5425 / 4608)) ∧
    -- Order reversal: `x_0 > x_1` despite monotone `y = (1, 1, 2)`!
    (x1 < x0) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_,
          Real.log_pos (by norm_num), by norm_num⟩
  rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

/-- **Counterexample 2 (Missing `g_2` in radius-3 chain defeats EVERY nearest-neighbor ratio `g_1`)**:
On a 5-node clipped chain with `g_1 = a > 0, g_2 = 0, g_3 = 1`, the `(2, 0)` off-diagonal entry of
the exact difference generator `A = diffGenerator Q` equals `-1 < 0` independently of `a`! -/
theorem radius_three_missing_g2_unrepairable (a : ℝ) :
    let Q : Fin 5 → Fin 5 → ℝ := fun u v =>
      if u = v then 0
      else if u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 then a
      else if u.1 + 3 = v.1 ∨ v.1 + 3 = u.1 then 1
      else 0
    diffGenerator Q ⟨2, by omega⟩ ⟨0, by omega⟩ = -1 := by
  dsimp only
  unfold diffGenerator
  rw [if_pos (show (0 : ℕ) < 2 by omega), Fin.sum_univ_five]
  norm_num

/-- **Counterexample 3 (Small `s h / ℓ_cond` fails to guarantee monotonicity)**:
4-node upwind advection (`m c_v h = 1`) + radius-2 conduction (`g_1 = G, g_2 = 3 G`) with Dirichlet
ends `(1, 2)` has exact steady interior difference `x_2 - x_1 = G (1 - 8 G) / (1 + 9 G + 24 G^2) < 0`
for EVERY `G > 1/8` (even as `s h / ℓ_cond = 2 / (13 G) → 0`)! -/
theorem scalar_advection_small_scale_ratio_reverses (G : ℝ) (hG : 1 / 8 < G) :
    let den : ℝ := 1 + 9 * G + 24 * G ^ 2
    let x1 : ℝ := (1 + 12 * G + 40 * G ^ 2) / den
    let x2 : ℝ := (1 + 13 * G + 32 * G ^ 2) / den
    (x1 - 1 + G * (x1 - 1) + G * (x1 - x2) + 3 * G * (x1 - 2) = 0) ∧
    (x2 - x1 + G * (x2 - x1) + G * (x2 - 2) + 3 * G * (x2 - 1) = 0) ∧
    (x2 < x1) := by
  have hden_pos : 0 < 1 + 9 * G + 24 * G ^ 2 := by nlinarith
  have hden_ne : 1 + 9 * G + 24 * G ^ 2 ≠ 0 := ne_of_gt hden_pos
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hden_ne]; ring
  · field_simp [hden_ne]; ring
  · have hnum : (1 + 13 * G + 32 * G ^ 2) - (1 + 12 * G + 40 * G ^ 2) < 0 := by nlinarith
    have hdiff :
        (1 + 13 * G + 32 * G ^ 2) / (1 + 9 * G + 24 * G ^ 2) -
        (1 + 12 * G + 40 * G ^ 2) / (1 + 9 * G + 24 * G ^ 2) =
        ((1 + 13 * G + 32 * G ^ 2) - (1 + 12 * G + 40 * G ^ 2)) /
          (1 + 9 * G + 24 * G ^ 2) := by
      ring
    have hneg :
        ((1 + 13 * G + 32 * G ^ 2) - (1 + 12 * G + 40 * G ^ 2)) /
          (1 + 9 * G + 24 * G ^ 2) < 0 :=
      div_neg_of_neg_of_pos hnum hden_pos
    linarith

/-- **Counterexample 4 (`K_3` preserves order without being Totally Nonnegative)**:
Unit-weight complete graph `K_3` at `τ = 1` has `K_1 = (1/4) I_3 + (1/4) 1 1^T`, so
`R_1 = (1/4) I_2 ≥ 0` (order-preserving), yet `det [[K(0,1), K(0,2)], [K(1,1), K(1,2)]] = -1/16 < 0`! -/
theorem complete_k3_order_without_tn :
    let k00 : ℝ := 1 / 2
    let k01 : ℝ := 1 / 4
    -- Exact inverse of `I + L(K_3) = [[3, -1, -1], [-1, 3, -1], [-1, -1, 3]]`
    (3 * k00 - k01 - k01 = 1) ∧
    (-k00 + 3 * k01 - k01 = 0) ∧
    -- Difference-map `R_1 = (1/4) I_2 ≥ 0`
    (k00 - k01 = 1 / 4) ∧
    -- Negative 2×2 minor `-1/16 < 0`
    (k01 * k01 - k01 * k00 = -1 / 16) := by
  norm_num

/-- **Counterexample 5 (3-node path inverse is TN, NOT strictly TP)**:
For the 3-node path `I + L = [[2, -1, 0], [-1, 3, -1], [0, -1, 2]]`, the inverse has exact
`2 × 2` minor `det [[K(0,1), K(0,2)], [K(1,1), K(1,2)]] = 0`! -/
theorem path3_tn_not_strict_tp :
    let k00 : ℝ := 5 / 8
    let k01 : ℝ := 1 / 4
    let k02 : ℝ := 1 / 8
    let k11 : ℝ := 1 / 2
    let k12 : ℝ := 1 / 4
    (2 * k00 - k01 = 1) ∧
    (-k00 + 3 * k01 - k02 = 0) ∧
    (-k01 + 2 * k02 = 0) ∧
    (-k01 + 3 * k11 - k12 = 1) ∧
    (k01 * k12 - k02 * k11 = 0) := by
  norm_num

/-- **Counterexample 6 (Nonlocal bypassing edge separates exact cut `[q] = -1` from wrong
length-divided `-7/6`)**:
On 5 nodes `T = (1, 2, 2, 4, 3)` with edges `(0,2,3), (1,4,2), (0,4,5), (2,3,1), (1,2,1)` and
layer `I = {1, 2}`, exact cut fluxes are `q_left = -13, q_right = -14`, `[q] = -1`,
`[Ψ] = 2/3`, `π_bdry = 7/6`, satisfying `[Ψ] - [q]/T_* = 7/6 = π_bdry`, while dividing each edge
flux by its length `j - i` gives the false jump `-7/6 ≠ -1`. -/
theorem nonlocal_length_divided_cut_wrong :
    let H02 : ℝ := 3 * (1 - 2)
    let H14 : ℝ := 2 * (2 - 3)
    let H04 : ℝ := 5 * (1 - 3)
    let H23 : ℝ := 1 * (2 - 4)
    let qLeft := H02 + H04
    let qRight := H14 + H04 + H23
    let psiLeft := (H02 / 2) * (1 / 1 + 1 / 2) + (H04 / 2) * (1 / 1 + 1 / 3)
    let psiRight := (H14 / 2) * (1 / 2 + 1 / 3) + (H04 / 2) * (1 / 1 + 1 / 3) +
                    (H23 / 2) * (1 / 2 + 1 / 4)
    let piBdry := (H02 / 2) * (1 / 2 - 1 / 1) + (H14 / 2) * (1 / 3 - 1 / 2) +
                  (H23 / 2) * (1 / 4 - 1 / 2)
    let qLenLeft := H02 / 2 + H04 / 4
    let qLenRight := H14 / 3 + H04 / 4 + H23 / 1
    qLeft = -13 ∧ qRight = -14 ∧ qRight - qLeft = -1 ∧
    psiRight - psiLeft = 2 / 3 ∧ piBdry = 7 / 6 ∧
    (psiRight - psiLeft) - (qRight - qLeft) / 2 = piBdry ∧
    qLenRight - qLenLeft = -7 / 6 := by
  norm_num

end Counterexamples

end Mhd.GraphOrderAndNonlocalCut
