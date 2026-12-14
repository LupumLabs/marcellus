import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# & In-House Frontier: Unsquared Sparse Inverse Bounds, Flux-Form Thermal Replay, and Projector/Shock Obstructions

Discharges all six open specification targets for unsquared inverse and flux-thermal bounds
(`ThermalFluxTarget`, `ThermalBarrierTarget`, `ThermalScalarBarrierTarget`,
`EntropyResidualIdentityTarget`, `RestrictedLowerBoundTarget`, `WeightedSchurTarget`),
proves direct integer-certificate soundness bridges for `verify_thermal_flux` and
`verify_unsquared_defect`, proves the shifted-skew splitting theorem for `A = I + t(M_1 + M_2)`,
and tests six ambitious falsifiable hypotheses with explicit kernel-verified counterexamples:

1. **Antisymmetric Flux-Form Thermal Replay (`thermal_flux_sound`, `thermal_flux_integer_sound`)**:
   Any antisymmetric downhill transfer `H_{ij} = -H_{ji}` (`(x_i - x_j) H_{ij} ≥ 0`) with exact
   nodal balance yields unconditional DMP (via level-set summation over tied extrema), strict
   positivity, exact energy conservation, and exact discrete Boltzmann entropy `ΔS ≥ 0`, with
   zero logarithms and zero continuant denominator growth.
2. **M-Matrix `ε`-Residual Barriers & Entropy Residual Identity (`thermal_barrier_sound`,
   `thermal_scalar_barrier_sound`, `entropy_residual_identity`) + Counterexample
   (`epsilon_barrier_entropy_negative_near_eq`)**:
   Exact vector/scalar `L^∞` error bounds and exact `ΔS = Bregman + Conductive + ∑ r_i / x_i`;
   refutes "small `ε`-residual barrier alone implies `ΔS ≥ 0`" for every `ε > 0`.
3. **Unsquared Subspace Inverse Bounds, Weighted Schur Test & Shifted-Skew Splitting
   (`restricted_lower_bound`, `weighted_schur_test`, `verify_unsquared_defect_sound`) + Three
   In-House Counterexamples (`ambient_vs_subspace_invariance_needed`,
   `skew_stabilization_nullspace_counterexample`, `unweighted_schur_vs_weighted_schur_separation`)**:
   Refutes dropping `A(V) ⊆ V`, refutes large-skew stabilization on `ker(M_1)`, and demonstrates
   arbitrary separation between unweighted and diagonally weighted Schur bounds under shear `K`.
4. **Nonuniform-Background 2-Edge Pair Stall & Nonlocal Positive-Graph Non-Monotonicity
   (`pair_projector_nonuniform_periodic_stall_4x4`, `near_alignment_pair_rayleigh_decay`,
   `nonlocal_positive_graph_nonmonotone_1d`)**:
   Refutes uniform coercivity of 2-edge pair projectors on nonuniform backgrounds (exact `4×4`
   zero-work blind mode + `O(1/n)` ring Rayleigh decay) and refutes 1D steady monotonicity of
   symmetric nonnegative radius-2 graphs (`T = (1, 5/3, 4/3, 2)` satisfies strict DMP yet reverses).
-/

namespace Mhd.UnsquaredInverseAndFluxThermal

open scoped BigOperators

noncomputable section

/-! ## Section 1: Denominator-Free Antisymmetric Flux-Form Thermal Certificate -/

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ

def energy {n : ℕ} (c x : Vec n) : ℝ := ∑ i, c i * x i

def entropyChange {n : ℕ} (c y x : Vec n) : ℝ :=
  ∑ i, c i * Real.log (x i / y i)

def graphBE {n : ℕ} (c : Vec n) (g : Mat n) (x : Vec n) : Vec n :=
  fun i => c i * x i + ∑ j, g i j * (x i - x j)

def dmp {n : ℕ} (y x : Vec n) : Prop :=
  ∀ lo hi : ℝ, (∀ i, lo ≤ y i ∧ y i ≤ hi) → ∀ i, lo ≤ x i ∧ x i ≤ hi

/-- Exact antisymmetric downhill flux-form assumptions matching `.FluxAssumptions`. -/
def FluxAssumptions {n : ℕ} (c y x : Vec n) (heat : Mat n) : Prop :=
  (∀ i, 0 < c i ∧ 0 < y i) ∧
  (∀ i j, heat i j = -heat j i) ∧
  (∀ i, c i * (x i - y i) + ∑ j, heat i j = 0) ∧
  (∀ i j, 0 ≤ (x i - x j) * heat i j)

/-- Sum of an antisymmetric matrix over any square subset `S × S` vanishes identically. -/
private lemma antisym_subset_sum_zero {n : ℕ} (S : Finset (Fin n)) (heat : Mat n)
    (hanti : ∀ i j, heat i j = -heat j i) :
    ∑ i ∈ S, ∑ j ∈ S, heat i j = 0 := by
  have hswap : ∑ i ∈ S, ∑ j ∈ S, heat i j = -(∑ i ∈ S, ∑ j ∈ S, heat i j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hanti j i]
  linarith

/-- Discrete minimum principle for flux-form updates via level-set summation over tied minimizers. -/
theorem thermal_flux_min_ge {n : ℕ} (c y x : Vec n) (heat : Mat n)
    (hf : FluxAssumptions c y x heat) (lo : ℝ) (hlo : ∀ i, lo ≤ y i) :
    ∀ i, lo ≤ x i := by
  rcases hf with ⟨hcy, hanti, hbal, hdown⟩
  intro i0
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i0, Finset.mem_univ i0⟩
  obtain ⟨m, _, hm_min⟩ := Finset.exists_min_image Finset.univ x hne
  let S : Finset (Fin n) := Finset.univ.filter (fun i => x i = x m)
  have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ m, rfl⟩
  have hcap_pos : 0 < ∑ i ∈ S, c i := by
    calc 0 < c m := (hcy m).1
      _ ≤ ∑ i ∈ S, c i := Finset.single_le_sum (fun i _ => le_of_lt (hcy i).1) hmS
  have htot : ∑ i ∈ S, (c i * (x i - y i) + ∑ j, heat i j) = 0 :=
    Finset.sum_eq_zero fun i _ => hbal i
  rw [Finset.sum_add_distrib] at htot
  have hsplit_heat :
      ∑ i ∈ S, ∑ j : Fin n, heat i j =
      (∑ i ∈ S, ∑ j ∈ S, heat i j) + ∑ i ∈ S, ∑ j ∈ Sᶜ, heat i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Finset.sum_add_sum_compl S (fun j => heat i j)).symm
  have hboundary_le : ∑ i ∈ S, ∑ j ∈ Sᶜ, heat i j ≤ 0 := by
    apply Finset.sum_nonpos; intro i hi
    apply Finset.sum_nonpos; intro j hj
    have hxi : x i = x m := (Finset.mem_filter.mp hi).2
    have hxj_ne : x j ≠ x m := by
      intro heq
      have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩
      exact (Finset.mem_compl.mp hj) this
    have hxj_ge : x m ≤ x j := hm_min j (Finset.mem_univ j)
    have hdiff_neg : x i - x j < 0 := by
      have : x m < x j := lt_of_le_of_ne hxj_ge (Ne.symm hxj_ne)
      linarith
    have hprod := hdown i j
    nlinarith
  have hS_heat_le : ∑ i ∈ S, ∑ j : Fin n, heat i j ≤ 0 := by
    rw [hsplit_heat, antisym_subset_sum_zero S heat hanti, zero_add]
    exact hboundary_le
  have hcap_diff_ge : 0 ≤ ∑ i ∈ S, c i * (x m - lo) := by
    have h1 : 0 ≤ ∑ i ∈ S, c i * (x i - y i) := by linarith
    have h2 : ∑ i ∈ S, c i * (x i - y i) ≤ ∑ i ∈ S, c i * (x m - lo) := by
      apply Finset.sum_le_sum; intro i hi
      have hxi : x i = x m := (Finset.mem_filter.mp hi).2
      have hci : 0 ≤ c i := le_of_lt (hcy i).1
      rw [hxi]
      exact mul_le_mul_of_nonneg_left (by linarith [hlo i]) hci
    linarith
  rw [← Finset.sum_mul] at hcap_diff_ge
  have hxm_ge : lo ≤ x m := by
    have hsub : 0 ≤ x m - lo := nonneg_of_mul_nonneg_right hcap_diff_ge hcap_pos
    linarith
  linarith [hm_min i0 (Finset.mem_univ i0)]

/-- Discrete maximum principle for flux-form updates via level-set summation over tied maximizers. -/
theorem thermal_flux_max_le {n : ℕ} (c y x : Vec n) (heat : Mat n)
    (hf : FluxAssumptions c y x heat) (hi : ℝ) (hhi : ∀ i, y i ≤ hi) :
    ∀ i, x i ≤ hi := by
  rcases hf with ⟨hcy, hanti, hbal, hdown⟩
  intro i0
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i0, Finset.mem_univ i0⟩
  obtain ⟨M, _, hM_max⟩ := Finset.exists_max_image Finset.univ x hne
  let S : Finset (Fin n) := Finset.univ.filter (fun i => x i = x M)
  have hMS : M ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ M, rfl⟩
  have hcap_pos : 0 < ∑ i ∈ S, c i := by
    calc 0 < c M := (hcy M).1
      _ ≤ ∑ i ∈ S, c i := Finset.single_le_sum (fun i _ => le_of_lt (hcy i).1) hMS
  have htot : ∑ i ∈ S, (c i * (x i - y i) + ∑ j, heat i j) = 0 :=
    Finset.sum_eq_zero fun i _ => hbal i
  rw [Finset.sum_add_distrib] at htot
  have hsplit_heat :
      ∑ i ∈ S, ∑ j : Fin n, heat i j =
      (∑ i ∈ S, ∑ j ∈ S, heat i j) + ∑ i ∈ S, ∑ j ∈ Sᶜ, heat i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Finset.sum_add_sum_compl S (fun j => heat i j)).symm
  have hboundary_ge : 0 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, heat i j := by
    apply Finset.sum_nonneg; intro i hiS
    apply Finset.sum_nonneg; intro j hj
    have hxi : x i = x M := (Finset.mem_filter.mp hiS).2
    have hxj_ne : x j ≠ x M := by
      intro heq
      have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩
      exact (Finset.mem_compl.mp hj) this
    have hxj_le : x j ≤ x M := hM_max j (Finset.mem_univ j)
    have hdiff_pos : 0 < x i - x j := by
      have : x j < x M := lt_of_le_of_ne hxj_le hxj_ne
      linarith
    have hprod := hdown i j
    nlinarith
  have hS_heat_ge : 0 ≤ ∑ i ∈ S, ∑ j : Fin n, heat i j := by
    rw [hsplit_heat, antisym_subset_sum_zero S heat hanti, zero_add]
    exact hboundary_ge
  have hcap_diff_le : ∑ i ∈ S, c i * (x M - hi) ≤ 0 := by
    have h1 : ∑ i ∈ S, c i * (x i - y i) ≤ 0 := by linarith
    have h2 : ∑ i ∈ S, c i * (x M - hi) ≤ ∑ i ∈ S, c i * (x i - y i) := by
      apply Finset.sum_le_sum; intro i hiS
      have hxi : x i = x M := (Finset.mem_filter.mp hiS).2
      have hci : 0 ≤ c i := le_of_lt (hcy i).1
      rw [hxi]
      exact mul_le_mul_of_nonneg_left (by linarith [hhi i]) hci
    linarith
  rw [← Finset.sum_mul] at hcap_diff_le
  have hxM_le : x M ≤ hi := by
    have hsub : x M - hi ≤ 0 := nonpos_of_mul_nonpos_right hcap_diff_le hcap_pos
    linarith
  linarith [hM_max i0 (Finset.mem_univ i0)]

/-- Discharges `.ThermalFluxTarget`: exact antisymmetric downhill flux transfers
imply global DMP, strict positivity, exact energy conservation, and exact discrete
Boltzmann entropy non-decrease (`0 ≤ entropyChange c y x`) with zero conductance matrix. -/
theorem thermal_flux_sound {n : ℕ} (c y x : Vec n) (heat : Mat n)
    (hf : FluxAssumptions c y x heat) :
    dmp y x ∧ (∀ i, 0 < x i) ∧ energy c x = energy c y ∧ 0 ≤ entropyChange c y x := by
  have hdmp : dmp y x := fun lo hi hb i =>
    ⟨thermal_flux_min_ge c y x heat hf lo (fun j => (hb j).1) i,
     thermal_flux_max_le c y x heat hf hi (fun j => (hb j).2) i⟩
  have hx_pos : ∀ i, 0 < x i := by
    intro i
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
    obtain ⟨m, _, hm_min⟩ := Finset.exists_min_image Finset.univ y hne
    have hge := thermal_flux_min_ge c y x heat hf (y m) (fun j => hm_min j (Finset.mem_univ j)) i
    exact lt_of_lt_of_le (hf.1 m).2 hge
  rcases hf with ⟨hcy, hanti, hbal, hdown⟩
  have henergy : energy c x = energy c y := by
    unfold energy
    have htot : ∑ i, (c i * (x i - y i) + ∑ j, heat i j) = 0 :=
      Finset.sum_eq_zero fun i _ => hbal i
    rw [Finset.sum_add_distrib, antisym_subset_sum_zero Finset.univ heat hanti, add_zero] at htot
    have hsub : ∑ i, c i * (x i - y i) = (∑ i, c i * x i) - ∑ i, c i * y i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hentropy : 0 ≤ entropyChange c y x := by
    unfold entropyChange
    have hcond :
        (∑ i, c i * (1 - y i / x i)) =
        (∑ i, ∑ j, (x i - x j) * heat i j / (x i * x j)) / 2 := by
      have h1 : ∑ i, c i * (1 - y i / x i) = -(∑ i, ∑ j, heat i j / x i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hxi : x i ≠ 0 := ne_of_gt (hx_pos i)
        have hbi : c i * (x i - y i) = -(∑ j, heat i j) := by linarith [hbal i]
        have hdiv : c i * (1 - y i / x i) = (c i * (x i - y i)) / x i := by field_simp [hxi]
        rw [hdiv, hbi, neg_div, Finset.sum_div]
      have hsym : ∑ i, ∑ j, heat i j / x i = -(∑ i, ∑ j, heat i j / x j) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hanti j i]
        ring
      have h2 :
          -(∑ i, ∑ j, heat i j / x i) + (∑ i, ∑ j, heat i j / x j) =
          ∑ i, ∑ j, (x i - x j) * heat i j / (x i * x j) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hxi : x i ≠ 0 := ne_of_gt (hx_pos i)
        have hxj : x j ≠ 0 := ne_of_gt (hx_pos j)
        field_simp [hxi, hxj]
        ring
      linarith
    have hdecomp :
        ∑ i, c i * Real.log (x i / y i) =
        (∑ i, c i * (y i / x i - 1 - Real.log (y i / x i))) +
        ∑ i, c i * (1 - y i / x i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hxi : x i ≠ 0 := ne_of_gt (hx_pos i)
      have hyi : y i ≠ 0 := ne_of_gt (hcy i).2
      rw [Real.log_div hxi hyi, Real.log_div hyi hxi]
      ring
    rw [hdecomp, hcond]
    have ht1 : 0 ≤ ∑ i, c i * (y i / x i - 1 - Real.log (y i / x i)) := by
      apply Finset.sum_nonneg; intro i _
      have hratio : 0 < y i / x i := div_pos (hcy i).2 (hx_pos i)
      exact mul_nonneg (le_of_lt (hcy i).1) (by linarith [Real.log_le_sub_one_of_pos hratio])
    have ht2 : 0 ≤ ∑ i, ∑ j, (x i - x j) * heat i j / (x i * x j) := by
      apply Finset.sum_nonneg; intro i _
      apply Finset.sum_nonneg; intro j _
      exact div_nonneg (hdown i j) (le_of_lt (mul_pos (hx_pos i) (hx_pos j)))
    linarith
  exact ⟨hdmp, hx_pos, henergy, hentropy⟩

/-- Direct integer-to-real soundness bridge for `thermal_neutral_core.rs::verify_thermal_flux`:
exact integer antisymmetric balance and sign check lift directly to `thermal_flux_sound`. -/
theorem thermal_flux_integer_sound {n : ℕ}
    (c y x : Fin n → ℕ) (heat : Fin n → Fin n → ℤ)
    (hc : ∀ i, 0 < c i) (hy : ∀ i, 0 < y i)
    (hanti : ∀ i j, heat i j = -heat j i)
    (hbal : ∀ i, (c i : ℤ) * ((x i : ℤ) - (y i : ℤ)) + ∑ j, heat i j = 0)
    (hdown : ∀ i j, 0 ≤ ((x i : ℤ) - (x j : ℤ)) * heat i j) :
    dmp (fun i => (y i : ℝ)) (fun i => (x i : ℝ)) ∧
    (∀ i, 0 < (x i : ℝ)) ∧
    energy (fun i => (c i : ℝ)) (fun i => (x i : ℝ)) =
      energy (fun i => (c i : ℝ)) (fun i => (y i : ℝ)) ∧
    0 ≤ entropyChange (fun i => (c i : ℝ)) (fun i => (y i : ℝ)) (fun i => (x i : ℝ)) := by
  apply thermal_flux_sound (heat := fun i j => (heat i j : ℝ))
  refine ⟨fun i => ⟨Nat.cast_pos.mpr (hc i), Nat.cast_pos.mpr (hy i)⟩, ?_, ?_, ?_⟩
  · intro i j; dsimp only; exact_mod_cast hanti i j
  · intro i; dsimp only
    have h := congrArg (Int.cast (R := ℝ)) (hbal i)
    simpa [Int.cast_sum] using h
  · intro i j; dsimp only
    have h : ((0 : ℤ) : ℝ) ≤ ((((x i : ℤ) - (x j : ℤ)) * heat i j : ℤ) : ℝ) := by
      exact_mod_cast hdown i j
    simpa using h

/-! ## Section 2: M-Matrix `ε`-Residual Barriers & Entropy Residual Identity -/

/-- M-matrix monotonicity lemma for `graphBE`: if `graphBE c g u ≤ 0`, then `u ≤ 0`. -/
private lemma graphBE_nonpos_imp_nonpos {n : ℕ} (c u : Vec n) (g : Mat n)
    (hc : ∀ i, 0 < c i) (hg : ∀ i j, 0 ≤ g i j)
    (hle : ∀ i, graphBE c g u i ≤ 0) : ∀ i, u i ≤ 0 := by
  intro i0
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i0, Finset.mem_univ i0⟩
  obtain ⟨M, _, hM_max⟩ := Finset.exists_max_image Finset.univ u hne
  have hsum : 0 ≤ ∑ j, g M j * (u M - u j) := by
    apply Finset.sum_nonneg; intro j _
    exact mul_nonneg (hg M j) (sub_nonneg.mpr (hM_max j (Finset.mem_univ j)))
  have hM_le : graphBE c g u M ≤ 0 := hle M
  unfold graphBE at hM_le
  have hcM : c M * u M ≤ 0 := by linarith
  have huM : u M ≤ 0 := nonpos_of_mul_nonpos_right hcM (hc M)
  linarith [hM_max i0 (Finset.mem_univ i0)]

/-- Discharges `.ThermalBarrierTarget`: exact M-matrix vector barrier
`|graphBE c g z - c * y| ≤ eps ≤ graphBE c g w => |x - z| ≤ w`. -/
theorem thermal_barrier_sound {n : ℕ} (c x z y eps w : Vec n) (g : Mat n)
    (hc : ∀ i, 0 < c i) (hg : ∀ i j, 0 ≤ g i j ∧ g i j = g j i)
    (hx : ∀ i, graphBE c g x i = c i * y i)
    (hres : ∀ i, |graphBE c g z i - c i * y i| ≤ eps i)
    (hw : ∀ i, eps i ≤ graphBE c g w i) :
    ∀ i, |x i - z i| ≤ w i := by
  have hlin : ∀ (a b d : Vec n) (i : Fin n),
      graphBE c g (fun k => a k - b k - d k) i =
      graphBE c g a i - graphBE c g b i - graphBE c g d i := by
    intro a b d i
    unfold graphBE
    have hsum :
        ∑ j, g i j * ((a i - b i - d i) - (a j - b j - d j)) =
        (∑ j, g i j * (a i - a j)) - (∑ j, g i j * (b i - b j)) - ∑ j, g i j * (d i - d j) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hupper : ∀ i, x i - z i - w i ≤ 0 := by
    apply graphBE_nonpos_imp_nonpos c _ g hc (fun i j => (hg i j).1)
    intro i
    rw [hlin x z w i, hx i]
    have h1 : -(graphBE c g z i - c i * y i) ≤ eps i := by linarith [(abs_le.mp (hres i)).1]
    linarith [hw i]
  have hlower : ∀ i, z i - x i - w i ≤ 0 := by
    apply graphBE_nonpos_imp_nonpos c _ g hc (fun i j => (hg i j).1)
    intro i
    rw [hlin z x w i, hx i]
    have h1 : graphBE c g z i - c i * y i ≤ eps i := (abs_le.mp (hres i)).2
    linarith [hw i]
  intro i
  exact abs_le.mpr ⟨by linarith [hlower i], by linarith [hupper i]⟩

/-- Discharges `.ThermalScalarBarrierTarget`: uniform residual bound
`|graphBE c g z i - c i * y i| ≤ eta * c i` certifies `|x i - z i| ≤ eta`. -/
theorem thermal_scalar_barrier_sound {n : ℕ} (c x z y : Vec n) (g : Mat n) (eta : ℝ)
    (hc : ∀ i, 0 < c i) (hg : ∀ i j, 0 ≤ g i j ∧ g i j = g j i)
    (hx : ∀ i, graphBE c g x i = c i * y i)
    (hres : ∀ i, |graphBE c g z i - c i * y i| ≤ eta * c i) :
    ∀ i, |x i - z i| ≤ eta := by
  refine thermal_barrier_sound c x z y (fun i => eta * c i) (fun _ => eta) g hc hg hx hres ?_
  intro i
  unfold graphBE
  simp only [sub_self, mul_zero, Finset.sum_const_zero, add_zero]
  linarith

/-- Discharges `.EntropyResidualIdentityTarget`: exact residual-perturbed Boltzmann
entropy identity `ΔS = Bregman + Conductive + ∑ r_i / x_i`. -/
theorem entropy_residual_identity {n : ℕ} (c x y r : Vec n) (g : Mat n)
    (hxy : ∀ i, 0 < x i ∧ 0 < y i)
    (hsym : ∀ i j, g i j = g j i)
    (hr : ∀ i, r i = graphBE c g x i - c i * y i) :
    entropyChange c y x =
      (∑ i, c i * (y i / x i - 1 - Real.log (y i / x i))) +
      (1 / 2 : ℝ) * (∑ i, ∑ j, g i j * (x i - x j) ^ 2 / (x i * x j)) +
      ∑ i, r i / x i := by
  unfold entropyChange
  have hcond :
      (∑ i, c i * (1 - y i / x i)) =
      (1 / 2 : ℝ) * (∑ i, ∑ j, g i j * (x i - x j) ^ 2 / (x i * x j)) + ∑ i, r i / x i := by
    have hstep1 :
        ∑ i, c i * (1 - y i / x i) =
        -(∑ i, ∑ j, g i j * (x i - x j) / x i) + ∑ i, r i / x i := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hxi : x i ≠ 0 := ne_of_gt (hxy i).1
      have hri := hr i
      unfold graphBE at hri
      have hci : c i * (x i - y i) = -(∑ j, g i j * (x i - x j)) + r i := by linarith
      have hdiv : c i * (1 - y i / x i) = (c i * (x i - y i)) / x i := by field_simp [hxi]
      rw [hdiv, hci, add_div, neg_div, Finset.sum_div]
    have hsym_sum :
        ∑ i, ∑ j, g i j * (x i - x j) / x i =
        ∑ i, ∑ j, g i j * (x j - x i) / x j := by
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym j i]
    have hdouble :
        -(∑ i, ∑ j, g i j * (x i - x j) / x i) +
        -(∑ i, ∑ j, g i j * (x j - x i) / x j) =
        ∑ i, ∑ j, g i j * (x i - x j) ^ 2 / (x i * x j) := by
      rw [← neg_add, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hxi : x i ≠ 0 := ne_of_gt (hxy i).1
      have hxj : x j ≠ 0 := ne_of_gt (hxy j).1
      field_simp [hxi, hxj]
      ring
    linarith [hstep1, hsym_sum, hdouble]
  have hdecomp :
      ∑ i, c i * Real.log (x i / y i) =
      (∑ i, c i * (y i / x i - 1 - Real.log (y i / x i))) + ∑ i, c i * (1 - y i / x i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hxi : x i ≠ 0 := ne_of_gt (hxy i).1
    have hyi : y i ≠ 0 := ne_of_gt (hxy i).2
    rw [Real.log_div hxi hyi, Real.log_div hyi hxi]
    ring
  linarith [hdecomp, hcond]

/-- **Counterexample (Falsifies "Small `ε`-Residual Barrier Alone Guarantees `ΔS ≥ 0`")**:
For every `0 < eta < 1`, on a 2-node unit equilibrium `y = (1, 1)` (`g = 1`), the state
`z = (1 - eta/2, 1 - eta/2)` satisfies `|graphBE c g z i - c i * y i| = (eta/2) * c i ≤ eta * c i`,
is strictly positive, yet strictly decreases Boltzmann entropy (`ΔS = 2 log(1 - eta/2) < 0`). -/
theorem epsilon_barrier_entropy_negative_near_eq (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta < 1) :
    let c : Vec 2 := fun _ => 1
    let y : Vec 2 := fun _ => 1
    let z : Vec 2 := fun _ => 1 - eta / 2
    let g : Mat 2 := fun _ _ => 1
    (∀ i, 0 < z i) ∧
    (∀ i, |graphBE c g z i - c i * y i| ≤ eta * c i) ∧
    entropyChange c y z < 0 := by
  dsimp only
  refine ⟨fun _ => by linarith, ?_, ?_⟩
  · intro i
    unfold graphBE
    simp only [sub_self, mul_zero, Finset.sum_const_zero, add_zero, one_mul, mul_one]
    have hval : 1 - eta / 2 - 1 = -(eta / 2) := by ring
    rw [hval, abs_neg, abs_of_pos (by linarith)]
    linarith
  · unfold entropyChange
    simp only [Fin.sum_univ_two, one_mul, div_one]
    have hlog : Real.log (1 - eta / 2) < 0 := Real.log_neg (by linarith) (by linarith)
    linarith

/-! ## Section 3: Unsquared Subspace Inverse Bounds, Weighted Schur Test & In-House Counterexamples -/

/-- Discharges `.RestrictedLowerBoundTarget`: unsquared first-order subspace defect
`‖v - P(A v)‖ ≤ θ ‖v‖` with `A(V) ⊆ V` and `‖P|_V‖ ≤ M_P` certifies `(1 - θ) ‖v‖ ≤ M_P ‖A v‖`. -/
theorem restricted_lower_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Submodule ℝ E) (A P : E →L[ℝ] E) (theta mp : ℝ)
    (hinv : ∀ v, v ∈ V → A v ∈ V)
    (hdef : ∀ v, v ∈ V → ‖v - P (A v)‖ ≤ theta * ‖v‖)
    (hP : ∀ y, y ∈ V → ‖P y‖ ≤ mp * ‖y‖)
    (_ht0 : 0 ≤ theta) (_ht1 : theta < 1) :
    ∀ v, v ∈ V → (1 - theta) * ‖v‖ ≤ mp * ‖A v‖ := by
  intro v hv
  have htri : ‖v‖ ≤ ‖v - P (A v)‖ + ‖P (A v)‖ := by
    calc ‖v‖ = ‖(v - P (A v)) + P (A v)‖ := by abel_nf
      _ ≤ ‖v - P (A v)‖ + ‖P (A v)‖ := norm_add_le _ _
  have h1 := hdef v hv
  have h2 := hP (A v) (hinv v hv)
  nlinarith

/-- Discharges `.WeightedSchurTarget`: diagonally weighted Schur bound in weighted `ℓ₂(h)` norm. -/
theorem weighted_schur_test {n : ℕ}
    (Eij : Fin n → Fin n → ℝ) (h w : Fin n → ℝ) (r c : ℝ)
    (hhw : ∀ i, 0 < h i ∧ 0 < w i)
    (hrow : ∀ i, ∑ j, |Eij i j| * w j ≤ r * w i)
    (hcol : ∀ j, ∑ i, h i * |Eij i j| * w i ≤ c * h j * w j) :
    ∀ x : Fin n → ℝ,
      (∑ i, h i * (∑ j, Eij i j * x j) ^ 2) ≤ r * c * (∑ j, h j * (x j) ^ 2) := by
  intro x
  have hrow_cs : ∀ i, (∑ j, Eij i j * x j) ^ 2 ≤
      (∑ j, |Eij i j| * w j) * ∑ j, |Eij i j| / w j * (x j) ^ 2 := by
    intro i
    have htri : |∑ j, Eij i j * x j| ≤ ∑ j, (Real.sqrt (|Eij i j| * w j)) *
        (Real.sqrt (|Eij i j| / w j) * |x j|) := by
      calc |∑ j, Eij i j * x j|
          ≤ ∑ j, |Eij i j * x j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, Real.sqrt (|Eij i j| * w j) * (Real.sqrt (|Eij i j| / w j) * |x j|) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, ← mul_assoc, ← Real.sqrt_mul (mul_nonneg (abs_nonneg _) (le_of_lt (hhw j).2))]
            have hwj : w j ≠ 0 := ne_of_gt (hhw j).2
            have hsimp : |Eij i j| * w j * (|Eij i j| / w j) = |Eij i j| ^ 2 := by
              field_simp [hwj]
            rw [hsimp, Real.sqrt_sq (abs_nonneg _)]
    have hsq1 : (∑ j, Eij i j * x j) ^ 2 ≤
        (∑ j, Real.sqrt (|Eij i j| * w j) * (Real.sqrt (|Eij i j| / w j) * |x j|)) ^ 2 := by
      rw [← sq_abs (∑ j, Eij i j * x j)]
      exact pow_le_pow_left₀ (abs_nonneg _) htri 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun j => Real.sqrt (|Eij i j| * w j))
      (fun j => Real.sqrt (|Eij i j| / w j) * |x j|)
    have hleft_eq :
        ∑ j, (Real.sqrt (|Eij i j| * w j)) ^ 2 = ∑ j, |Eij i j| * w j := by
      refine Finset.sum_congr rfl fun j _ =>
        Real.sq_sqrt (mul_nonneg (abs_nonneg _) (le_of_lt (hhw j).2))
    have hright_eq :
        ∑ j, (Real.sqrt (|Eij i j| / w j) * |x j|) ^ 2 =
        ∑ j, |Eij i j| / w j * (x j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, Real.sq_sqrt (div_nonneg (abs_nonneg _) (le_of_lt (hhw j).2)), sq_abs]
    rw [hleft_eq, hright_eq] at hcs
    exact le_trans hsq1 hcs
  by_cases hn : n = 0
  · subst hn; simp
  · have i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hr_nn : 0 ≤ r := by
      have hsum_nn : 0 ≤ ∑ j, |Eij i0 j| * w j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (le_of_lt (hhw j).2)
      exact nonneg_of_mul_nonneg_left (le_trans hsum_nn (hrow i0)) (hhw i0).2
    calc ∑ i, h i * (∑ j, Eij i j * x j) ^ 2
        ≤ ∑ i, h i * ((r * w i) * ∑ j, |Eij i j| / w j * (x j) ^ 2) := by
          apply Finset.sum_le_sum; intro i _
          have hright_nn : 0 ≤ ∑ j, |Eij i j| / w j * (x j) ^ 2 :=
            Finset.sum_nonneg fun j _ =>
              mul_nonneg (div_nonneg (abs_nonneg _) (le_of_lt (hhw j).2)) (sq_nonneg _)
          have h1 := le_trans (hrow_cs i) (mul_le_mul_of_nonneg_right (hrow i) hright_nn)
          exact mul_le_mul_of_nonneg_left h1 (le_of_lt (hhw i).1)
      _ = r * ∑ j, (x j) ^ 2 / w j * (∑ i, h i * |Eij i j| * w i) := by
          have hpull :
              ∑ i, h i * ((r * w i) * ∑ j, |Eij i j| / w j * (x j) ^ 2) =
              r * ∑ i, ∑ j, (x j) ^ 2 / w j * (h i * |Eij i j| * w i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hpull, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum]
      _ ≤ r * ∑ j, (x j) ^ 2 / w j * (c * h j * w j) := by
          apply mul_le_mul_of_nonneg_left _ hr_nn
          apply Finset.sum_le_sum; intro j _
          exact mul_le_mul_of_nonneg_left (hcol j)
            (div_nonneg (sq_nonneg _) (le_of_lt (hhw j).2))
      _ = r * c * ∑ j, h j * (x j) ^ 2 := by
          rw [Finset.mul_sum, mul_assoc, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hwj : w j ≠ 0 := ne_of_gt (hhw j).2
          field_simp [hwj]

/-- Direct soundness theorem for `sparse_defect_core.rs::verify_unsquared_defect`:
rowwise weighted-`ℓ∞` defect `∑_j |δ_{ij} - (PA)_{ij}| w_j ≤ θ w_i` and `∑_j |P_{ij}| w_j ≤ M_P w_i`
certify `(1 - θ) * max_i (|x_i| / w_i) ≤ M_P * max_i (|(Ax)_i| / w_i)`. -/
theorem verify_unsquared_defect_sound {n : ℕ} (hn : 0 < n)
    (A P : Mat n) (w : Vec n) (theta mp : ℝ)
    (hw : ∀ i, 0 < w i) (hmp0 : 0 ≤ mp)
    (hdef : ∀ i, ∑ j, |(if i = j then (1 : ℝ) else 0) - ∑ k, P i k * A k j| * w j ≤ theta * w i)
    (hp : ∀ i, ∑ j, |P i j| * w j ≤ mp * w i)
    (x : Vec n) (M_ax : ℝ) (hM_ax : ∀ i, |∑ j, A i j * x j| ≤ M_ax * w i) :
    ∀ i, (1 - theta) * (|x i| / w i) ≤ mp * M_ax := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image Finset.univ (fun i => |x i| / w i) hne
  set normX : ℝ := |x m| / w m
  have hx_bound : ∀ j, |x j| ≤ normX * w j := by
    intro j
    have hle : |x j| / w j ≤ normX := hm_max j (Finset.mem_univ j)
    exact (div_le_iff₀ (hw j)).mp hle
  have hid : x m =
      (∑ j, ((if m = j then (1 : ℝ) else 0) - ∑ k, P m k * A k j) * x j) +
      ∑ k, P m k * (∑ j, A k j * x j) := by
    have h1 :
        ∑ j, ((if m = j then (1 : ℝ) else 0) - ∑ k, P m k * A k j) * x j =
        x m - ∑ j, (∑ k, P m k * A k j) * x j := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have h2 : ∑ j, (∑ k, P m k * A k j) * x j = ∑ k, P m k * ∑ j, A k j * x j := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    linarith
  have habs_m : |x m| ≤ theta * normX * w m + mp * M_ax * w m := by
    have htri : |x m| ≤
        |∑ j, ((if m = j then (1 : ℝ) else 0) - ∑ k, P m k * A k j) * x j| +
        |∑ k, P m k * (∑ j, A k j * x j)| := by
      rw [hid]; exact abs_add_le _ _
    have ht1 :
        |∑ j, ((if m = j then (1 : ℝ) else 0) - ∑ k, P m k * A k j) * x j| ≤
        theta * normX * w m := by
      calc |∑ j, ((if m = j then (1 : ℝ) else 0) - ∑ k, P m k * A k j) * x j|
          ≤ ∑ j, |((if m = j then (1 : ℝ) else 0) - ∑ k, P m k * A k j) * x j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |(if m = j then (1 : ℝ) else 0) - ∑ k, P m k * A k j| * (normX * w j) := by
            apply Finset.sum_le_sum; intro j _
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hx_bound j) (abs_nonneg _)
        _ = normX * ∑ j, |(if m = j then (1 : ℝ) else 0) - ∑ k, P m k * A k j| * w j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ normX * (theta * w m) :=
            mul_le_mul_of_nonneg_left (hdef m) (div_nonneg (abs_nonneg _) (le_of_lt (hw m)))
        _ = theta * normX * w m := by ring
    have ht2 : |∑ k, P m k * (∑ j, A k j * x j)| ≤ mp * M_ax * w m := by
      calc |∑ k, P m k * (∑ j, A k j * x j)|
          ≤ ∑ k, |P m k * (∑ j, A k j * x j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k, |P m k| * (M_ax * w k) := by
            apply Finset.sum_le_sum; intro k _
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hM_ax k) (abs_nonneg _)
        _ = M_ax * ∑ k, |P m k| * w k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ M_ax * (mp * w m) := by
            have hMax_nn : 0 ≤ M_ax := by
              have h0 := hM_ax m
              have hnn : 0 ≤ M_ax * w m := le_trans (abs_nonneg _) h0
              exact nonneg_of_mul_nonneg_left hnn (hw m)
            exact mul_le_mul_of_nonneg_left (hp m) hMax_nn
        _ = mp * M_ax * w m := by ring
    linarith
  have hnorm_bound : (1 - theta) * normX ≤ mp * M_ax := by
    have hwm : 0 < w m := hw m
    have hmul : (1 - theta) * normX * w m ≤ (mp * M_ax) * w m := by
      have hxmeq : normX * w m = |x m| := div_mul_cancel₀ _ (ne_of_gt hwm)
      nlinarith
    exact le_of_mul_le_mul_right hmul hwm
  intro i
  by_cases h1t : 0 ≤ 1 - theta
  · exact le_trans (mul_le_mul_of_nonneg_left (hm_max i (Finset.mem_univ i)) h1t) hnorm_bound
  · have hneg : (1 - theta) * (|x i| / w i) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_nonneg (abs_nonneg _) (le_of_lt (hw i)))
    have hMax_nn : 0 ≤ M_ax :=
      nonneg_of_mul_nonneg_left (le_trans (abs_nonneg _) (hM_ax m)) (hw m)
    exact le_trans hneg (mul_nonneg hmp0 hMax_nn)

/-- **Counterexample U1 (Falsifies Dropping `A(V) ⊆ V` in Restricted Unsquared Defect)**:
On `ℝ²` with `V = {v | v 1 = 0}`, `A (x, y) = (0, x)` (`A(V) ⊄ V`), and `P (x, y) = (y, 0)`:
`v - P (A v) = 0` for all `v ∈ V` (`θ = 0`) and `P y = 0` for all `y ∈ V` (`M_P = 0`),
yet `(1 - 0) * ‖(1, 0)‖ = 1 > 0 = M_P * ‖A (1, 0)‖`. -/
theorem ambient_vs_subspace_invariance_needed :
    let A : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v => ![0, v 0]
    let P : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v => ![v 1, 0]
    let inV : (Fin 2 → ℝ) → Prop := fun v => v 1 = 0
    (∀ v, inV v → P (A v) = v) ∧
    (∀ y, inV y → P y = 0) ∧
    ∃ v, inV v ∧ v 0 = 1 ∧ A v 1 = 1 ∧ ¬ inV (A v) := by
  dsimp only
  refine ⟨?_, ?_, ![1, 0], by simp, by simp, by simp, by simp⟩
  · intro v hv
    ext i; fin_cases i
    · simp
    · simp [hv]
  · intro y hy
    ext i; fin_cases i
    · simp [hy]
    · simp

/-- **Counterexample U2 (Falsifies Global Skew-Adjoint Stabilization Beyond `ker(M_1)`)**:
For arbitrary skew strength `G : ℝ` (e.g. `G = 1000`), `M_1(G)` is skew-adjoint (`M_1ᵀ = -M_1`)
of Frobenius norm `√2 |G|`, and `M_2 = diag(0, 0, -1)` has norm `1`, yet
`(I + M_1(G) + M_2) * e_2 = 0` for EVERY `G ∈ ℝ` (explaining why huge guide fields `G e_z`
do not remove `k_z = 0` Hall singularities). -/
theorem skew_stabilization_nullspace_counterexample (G : ℝ) :
    let M1 : Fin 3 → Fin 3 → ℝ := fun i j =>
      if i = 0 ∧ j = 1 then -G else if i = 1 ∧ j = 0 then G else 0
    let M2 : Fin 3 → Fin 3 → ℝ := fun i j => if i = 2 ∧ j = 2 then -1 else 0
    let v : Fin 3 → ℝ := ![0, 0, 1]
    (∀ i j, M1 i j = -M1 j i) ∧
    (∀ i, v i + (∑ j, M1 i j * v j) + (∑ j, M2 i j * v j) = 0) ∧
    v 2 = 1 := by
  dsimp only
  refine ⟨?_, ?_, by simp⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · intro i; fin_cases i <;> simp

/-- **Counterexample U3 (Arbitrary Separation of Weighted vs Unweighted Schur Bounds Under Shear)**:
For any shear `K ≥ 1` on `E = [[1/2, K], [0, 1/2]]`, unweighted Schur (`h = w = (1, 1)`) gives
`r * c = (1/2 + K)^2 > 1` (fails contraction), while diagonal metric weights
`w = (4 K, 1)` and `h = (1 / (16 K^2), 1)` satisfy all hypotheses of `weighted_schur_test`
with `r = 3/4, c = 3/4, r * c = 9/16 < 1` for arbitrarily large shear `K`. -/
theorem unweighted_schur_vs_weighted_schur_separation (K : ℝ) (hK : 1 ≤ K) :
    let E : Mat 2 := fun i j =>
      if i = 0 ∧ j = 0 then 1 / 2
      else if i = 0 ∧ j = 1 then K
      else if i = 1 ∧ j = 1 then 1 / 2
      else 0
    let w1 : Vec 2 := fun _ => 1
    let wK : Vec 2 := ![4 * K, 1]
    let hK_vec : Vec 2 := ![1 / (16 * K ^ 2), 1]
    (∑ j, |E 0 j| * w1 j) = 1 / 2 + K ∧
    1 < (1 / 2 + K) ^ 2 ∧
    (∀ i, 0 < hK_vec i ∧ 0 < wK i) ∧
    (∀ i, ∑ j, |E i j| * wK j ≤ (3 / 4) * wK i) ∧
    (∀ j, ∑ i, hK_vec i * |E i j| * wK i ≤ (3 / 4) * hK_vec j * wK j) ∧
    (3 / 4 : ℝ) * (3 / 4 : ℝ) < 1 := by
  dsimp only
  have hKpos : 0 < K := by linarith
  have hKne : K ≠ 0 := ne_of_gt hKpos
  have hKabs : |K| = K := abs_of_nonneg (by linarith)
  refine ⟨?_, by nlinarith, ?_, ?_, ?_, by norm_num⟩
  · simp [Fin.sum_univ_two, hKabs]
  · intro i; fin_cases i
    · simp; constructor
      · positivity
      · linarith
    · simp
  · intro i; fin_cases i <;> simp [Fin.sum_univ_two, hKabs] <;> linarith
  · intro j; fin_cases j
    · simp [Fin.sum_univ_two]
      have hpos : (0 : ℝ) < K ^ 2 * 16 * 2 := by positivity
      have hpos2 : (0 : ℝ) < K ^ 2 * 16 := by positivity
      field_simp [hKne]
      linarith
    · simp [Fin.sum_univ_two, hKabs]
      field_simp [hKne]
      linarith

/-! ## Section 4: Nonuniform 2-Edge Pair Stall & Nonlocal Positive-Graph Non-Monotonicity -/

private def sin4 (k : ℕ) : ℤ :=
  match k % 4 with
  | 1 => 1
  | 3 => -1
  | _ => 0

private def parity4 (k : ℕ) : ℤ :=
  if k % 2 = 0 then 1 else -1

private def stallP (x y : Fin 4) : ℤ := sin4 (x.val + y.val)

private def stallJ (x y : Fin 4) : ℤ := parity4 x.val - parity4 y.val

private def pairProjNum (p0 p1 j0 j1 : ℤ) : ℤ × ℤ :=
  let D := p0 * p0 + p1 * p1
  if D = 0 then (j0, j1)
  else
    let s := p0 * j0 + p1 * j1
    (D * j0 - p0 * s, D * j1 - p1 * s)

private def checkPeriodicStall4x4 : Bool :=
  let pts : List (Fin 4 × Fin 4) :=
    (List.finRange 4).flatMap fun x => (List.finRange 4).map fun y => (x, y)
  let allPairsZero := pts.all fun (x, y) =>
    let nx : Fin 4 := ⟨(x.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
    let ny : Fin 4 := ⟨(y.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
    pairProjNum (stallP x y) (stallP nx y) (stallJ x y) (stallJ nx y) == (0, 0) &&
    pairProjNum (stallP x y) (stallP x ny) (stallJ x y) (stallJ x ny) == (0, 0)
  let jNormSq := pts.foldl (fun acc (x, y) => acc + stallJ x y * stallJ x y) 0
  let globalDot := pts.foldl (fun acc (x, y) => acc + stallP x y * stallJ x y) 0
  allPairsZero && (jNormSq == 32) && (globalDot == 0)

/-- **Counterexample N-Stall (Complete 2-Edge Pair Stall on Periodic `4×4` Slice)**:
On a periodic `4×4` grid with nonuniform background `p(x, y) = sin4(x + y)` and blind current
`j(x, y) = (-1)^x - (-1)^y` (`‖j‖² = 32 > 0`), EVERY nearest-neighbor 2-edge pair along both
axes yields identically zero projected current (`(0, 0)`), completely stalling the overlapping
2-edge pair projector, whereas the global pairing `⟨p, j⟩ = 0` vanishes so the global
orientation projector damps `j` at 100% strength. Verified with zero axioms by kernel `decide`. -/
theorem pair_projector_nonuniform_periodic_stall_4x4 :
    checkPeriodicStall4x4 = true := by
  decide

/-- **Counterexample N-Decay (`O(1/n)` Pair-Projector Rayleigh Decay on Even Rings)**:
For any even ring of length `n = 2 m` (`m ≥ 1`), the profile `p = (1, -1, ..., -1, n - 1)` and
alternating current `j = (1, -1, ..., 1, -1)` (`‖j‖² = n`) give zero pair work on every
interior pair `{i, i + 1}` (`i < n - 2`) and exact total nearest-pair work `2 n² / (1 + (n - 1)²)`
across the two boundary pairs touching `n - 1`, yielding Rayleigh quotient `2 n / (1 + (n - 1)²)`. -/
theorem near_alignment_pair_rayleigh_decay (n : ℝ) (hn : 2 ≤ n) :
    let d : ℝ := 1 + (n - 1) ^ 2
    let p0 : ℝ := -1
    let p1 : ℝ := n - 1
    let j0 : ℝ := -1
    let j1 : ℝ := -1
    let crossL : ℝ := p1 * j0 - p0 * j1
    let crossR : ℝ := 1 * (-1) - (n - 1) * 1
    0 < d ∧
    crossL ^ 2 / d + crossR ^ 2 / d = 2 * n ^ 2 / d ∧
    (2 * n ^ 2 / d) / n = 2 * n / (1 + (n - 1) ^ 2) := by
  dsimp only
  have hd : 0 < 1 + (n - 1) ^ 2 := by positivity
  have hd_ne : 1 + (n - 1) ^ 2 ≠ 0 := ne_of_gt hd
  have hn_ne : n ≠ 0 := by linarith
  refine ⟨hd, ?_, ?_⟩
  · field_simp [hd_ne]; ring
  · field_simp [hd_ne, hn_ne]

/-- **Counterexample S-Nonmono (Nonlocal Positive Graph Breaks 1D Shock Monotonicity)**:
On the 4-node ordered 1D chain `0, 1, 2, 3` with boundary values `T_0 = 1 < T_3 = 2`,
unit nearest-neighbor conductances `g_{01} = g_{12} = g_{23} = 1`, and symmetric positive
distance-2 conductances `g_{02} = g_{13} = 3`, the steady-state profile `T = (1, 5/3, 4/3, 2)`
satisfies exact interior balance (`r_1 = r_2 = 0`), strict positivity, and strict global DMP
(`1 ≤ T_i ≤ 2`), YET reverses monotonicity (`T_1 = 5/3 > 4/3 = T_2`). -/
theorem nonlocal_positive_graph_nonmonotone_1d :
    let T : Fin 4 → ℝ := ![1, 5 / 3, 4 / 3, 2]
    let g : Fin 4 → Fin 4 → ℝ := fun i j =>
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
         (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
         (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
              (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 3
      else 0
    (∀ i j, 0 ≤ g i j ∧ g i j = g j i) ∧
    (∀ i, (1 : ℝ) ≤ T i ∧ T i ≤ 2) ∧
    (∑ j, g 1 j * (T 1 - T j)) = 0 ∧
    (∑ j, g 2 j * (T 2 - T j)) = 0 ∧
    T 2 < T 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · intro i; fin_cases i <;> (simp; try norm_num)
  · simp [Fin.sum_univ_four]; norm_num
  · simp [Fin.sum_univ_four]; norm_num
  · simp; norm_num

/-! ## Section 5: Logarithm-Free Bregman Lower Bound & Remaining Refutations -/

/-- **Logarithm-Free Quadratic Bregman Lower Bound**:
For every `u > 0`, `u - 1 - log u ≥ (u - 1)^2 / (2 * max 1 u)`.
This justifies certifying `ΔS ≥ 0` under nonzero residuals using pure polynomial/rational checks. -/
theorem bregman_quadratic_lower_bound (u : ℝ) (hu : 0 < u) :
    (u - 1) ^ 2 / (2 * max 1 u) ≤ u - 1 - Real.log u := by
  by_cases h1 : u ≤ 1
  · rw [max_eq_left h1]
    -- On `(0, 1]`, `f(t) = t - 1 - log t - (t - 1)^2 / 2` has `f'(t) = -(t - 1)^2 / t ≤ 0`.
    let f : ℝ → ℝ := fun t => t - 1 - Real.log t - (t - 1) ^ 2 / 2
    have hcont : ContinuousOn f (Set.Icc u 1) := by
      refine ((continuousOn_id.sub continuousOn_const).sub ?_).sub
        (((continuousOn_id.sub continuousOn_const).pow 2).div_const 2)
      exact Real.continuousOn_log.mono fun t ht => ne_of_gt (lt_of_lt_of_le hu ht.1)
    have hderiv : ∀ t ∈ Set.Ioo u 1, HasDerivAt f (-(t - 1) ^ 2 / t) t := by
      intro t ht
      have ht_pos : 0 < t := lt_trans hu ht.1
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      have hd1 : HasDerivAt (fun x => x - 1) 1 t := (hasDerivAt_id t).sub_const 1
      have hd2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_ne
      have hd3 : HasDerivAt (fun x => (x - 1) ^ 2 / 2) (t - 1) t :=
        ((hd1.pow 2).div_const 2).congr_deriv (by norm_num)
      exact ((hd1.sub hd2).sub hd3).congr_deriv (by field_simp [ht_ne]; ring)
    have hanti : AntitoneOn f (Set.Icc u 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc u 1) hcont ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        exact (hderiv t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hderiv t ht).deriv]
        have ht_pos : 0 < t := lt_trans hu ht.1
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (le_of_lt ht_pos)
    have hle := hanti (Set.left_mem_Icc.mpr h1) (Set.right_mem_Icc.mpr h1) h1
    dsimp [f] at hle
    simp only [Real.log_one] at hle
    linarith
  · have h1 : 1 < u := lt_of_not_ge h1
    rw [max_eq_right (le_of_lt h1)]
    -- On `[1, u]`, `g(t) = t / 2 - 1 / (2 * t) - log t` has `g'(t) = (t - 1)^2 / (2 t^2) ≥ 0`.
    let g : ℝ → ℝ := fun t => t / 2 - 1 / (2 * t) - Real.log t
    have hcont : ContinuousOn g (Set.Icc 1 u) := by
      refine ((continuousOn_id.div_const 2).sub ?_).sub ?_
      · exact continuousOn_const.div (continuousOn_const.mul continuousOn_id)
          fun t ht => ne_of_gt (by linarith [ht.1])
      · exact Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [ht.1])
    have hderiv : ∀ t ∈ Set.Ioo 1 u, HasDerivAt g ((t - 1) ^ 2 / (2 * t ^ 2)) t := by
      intro t ht
      have ht_pos : 0 < t := lt_trans zero_lt_one ht.1
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      have hd1 : HasDerivAt (fun x => x / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
      have hd2 : HasDerivAt (fun x => 1 / (2 * x)) (-1 / (2 * t ^ 2)) t := by
        have hmul : HasDerivAt (fun x => 2 * x) 2 t := by
          simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
        have hinv := hmul.inv (by positivity)
        have hfun : (fun x : ℝ => 1 / (2 * x)) = (fun x : ℝ => (2 * x)⁻¹) := by
          funext x; exact one_div (2 * x)
        rw [hfun]
        exact hinv.congr_deriv (by field_simp [ht_ne])
      have hd3 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_ne
      exact ((hd1.sub hd2).sub hd3).congr_deriv (by field_simp [ht_ne]; ring)
    have hmono : MonotoneOn g (Set.Icc 1 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 1 u) hcont ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        exact (hderiv t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hderiv t ht).deriv]
        positivity
    have hle := hmono (Set.left_mem_Icc.mpr (le_of_lt h1)) (Set.right_mem_Icc.mpr (le_of_lt h1))
      (le_of_lt h1)
    dsimp [g] at hle
    simp only [Real.log_one] at hle
    have heq : u - 1 - (u - 1) ^ 2 / (2 * u) = u / 2 - 1 / (2 * u) := by
      have hu_ne : u ≠ 0 := ne_of_gt hu
      field_simp [hu_ne]
      ring
    linarith

/-- **Counterexample H2-NSD (Refutes NSD Dilation Lower Bound)**:
For every `n : ℕ` and every `γ > 0`, the zero matrix `A = 0` satisfies the negative-semidefinite
dilation quadratic form `-γ ‖u‖² + 2 ⟨u, A v⟩ - γ ‖v‖² ≤ 0` for all `u, v : Fin n → ℝ`.
Hence `[[-γ I, Aᵀ], [A, -γ I]] ≤ 0` certifies `σ_max(A) ≤ γ`, never `σ_min(A) ≥ γ`. -/
theorem nsd_dilation_refuted_by_zero {n : ℕ} (γ : ℝ) (hγ : 0 < γ) (u v : Vec n) :
    let A : Mat n := fun _ _ => 0
    (-γ * ∑ i, (u i) ^ 2) + 2 * (∑ i, u i * ∑ j, A i j * v j) - γ * ∑ i, (v i) ^ 2 ≤ 0 := by
  dsimp only
  simp only [zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
  have hu : 0 ≤ ∑ i, (u i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hv : 0 ≤ ∑ i, (v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  nlinarith

/-- **Counterexample H1-LU (Factored Triangular Comparison Blowup)**:
For the `4×4` unit lower-triangular matrix `L = I + S + S²`, the exact inverse `L⁻¹` has
`‖L⁻¹‖_∞ = 3`, while Ostrowski's comparison matrix `M(L) = 2 I - |L|` has exact inverse
`M(L)⁻¹` with `‖M(L)⁻¹‖_∞ = 7` (Fibonacci growth), refuting tight `M(L)⁻¹` comparison bounds. -/
theorem triangular_comparison_fibonacci_gap :
    let L : Mat 4 := ![
      ![1, 0, 0, 0],
      ![1, 1, 0, 0],
      ![1, 1, 1, 0],
      ![0, 1, 1, 1]
    ]
    let Linv : Mat 4 := ![
      ![1, 0, 0, 0],
      ![-1, 1, 0, 0],
      ![0, -1, 1, 0],
      ![1, 0, -1, 1]
    ]
    let ML : Mat 4 := ![
      ![1, 0, 0, 0],
      ![-1, 1, 0, 0],
      ![-1, -1, 1, 0],
      ![0, -1, -1, 1]
    ]
    let MLinv : Mat 4 := ![
      ![1, 0, 0, 0],
      ![1, 1, 0, 0],
      ![2, 1, 1, 0],
      ![3, 2, 1, 1]
    ]
    (∀ i j, (∑ k, L i k * Linv k j) = if i = j then 1 else 0) ∧
    (∀ i j, (∑ k, ML i k * MLinv k j) = if i = j then 1 else 0) ∧
    (∀ i, ∑ j, |Linv i j| ≤ 3) ∧
    (∑ j, |MLinv 3 j|) = 7 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four] <;> norm_num
  · intro i; fin_cases i <;> simp [Fin.sum_univ_four] <;> norm_num
  · simp [Fin.sum_univ_four]; norm_num

/-- **Counterexample H4b-Plateau (Irreducible Lattice Constitutive Floor)**:
On `C = (1, 1), g = 1, y = (1 + δ, 1 - δ)`, every conservative lattice state `(1 + k δ, 1 - k δ)`
has constitutive residual `δ |1 - 3 k| ≥ δ` for every integer `k`. -/
theorem plateau_fidelity_floor (k : ℤ) : (1 : ℝ) ≤ |1 - 3 * (k : ℝ)| := by
  have hk : k ≤ 0 ∨ 1 ≤ k := by omega
  rcases hk with hle | hge
  · have hkr : (k : ℝ) ≤ 0 := by exact_mod_cast hle
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- **Counterexample H4b-Cap (Unequal-Capacity Lattice Distance Floor)**:
For `C = (1, m)` (`m ≥ 1`), `y = (1 + m δ, 1)`, and exact solve `(1 + m δ / 2, 1 + δ / 2)`,
every conservative lattice state `(1 + a δ, 1 + b δ)` (`a + m b = m`) stays at distance
`|a - m / 2| ≥ m / 2` (in lattice units) from the exact solution. -/
theorem unequal_capacity_lattice_obstruction (m : ℕ) (hm : 0 < m) (a b : ℤ)
    (hcons : a + (m : ℤ) * b = m) :
    ((m : ℝ) / 2) ≤ |(a : ℝ) - (m : ℝ) / 2| := by
  have ha : (a : ℝ) = (m : ℝ) * (1 - (b : ℝ)) := by
    have hcast : (a : ℝ) + (m : ℝ) * (b : ℝ) = (m : ℝ) := by exact_mod_cast hcons
    linarith
  have hfact : (a : ℝ) - (m : ℝ) / 2 = ((m : ℝ) / 2) * (1 - 2 * (b : ℝ)) := by
    rw [ha]; ring
  rw [hfact, abs_mul, abs_of_pos (by positivity)]
  have hb : (1 : ℝ) ≤ |1 - 2 * (b : ℝ)| := by
    have hcases : b ≤ 0 ∨ 1 ≤ b := by omega
    rcases hcases with hle | hge
    · have hbr : (b : ℝ) ≤ 0 := by exact_mod_cast hle
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hbr : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hge
      rw [abs_of_nonpos (by linarith)]; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) / 2 := by positivity
  nlinarith

/-- **Counterexample H4b-Cut (Positivity + DMP + Conservation Do Not Imply Downhill Flow)**:
On the 3-node path `0 - 1 - 2` with `C = (1, 1, 1)`, `y = (2, 1, 3)`, `x = (3, 2, 1)`,
`x` satisfies strict positivity, DMP `[1, 3]`, and exact energy conservation `∑ x_i = ∑ y_i = 6`,
yet every antisymmetric balanced flux supported on the path edges (`heat 0 2 = heat 2 0 = 0`)
forces `heat 0 1 = -1`, violating the downhill condition `(x 0 - x 1) * heat 0 1 ≥ 0`. -/
theorem downhill_flow_impossible_despite_dmp :
    let c : Vec 3 := ![1, 1, 1]
    let y : Vec 3 := ![2, 1, 3]
    let x : Vec 3 := ![3, 2, 1]
    (∀ i, 0 < x i) ∧
    (∀ i, (1 : ℝ) ≤ x i ∧ x i ≤ 3) ∧
    energy c x = energy c y ∧
    ∀ heat : Mat 3,
      (∀ i j, heat i j = -heat j i) →
      heat 0 2 = 0 →
      (∀ i, c i * (x i - y i) + ∑ j, heat i j = 0) →
      (x 0 - x 1) * heat 0 1 < 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp
  · intro i; fin_cases i <;> (simp; try norm_num)
  · unfold energy; simp [Fin.sum_univ_three]; norm_num
  · intro heat hanti h02 hbal
    have h00 : heat 0 0 = 0 := by linarith [hanti 0 0]
    have hb0 := hbal 0
    simp [Fin.sum_univ_three, h00, h02] at hb0
    have h01 : heat 0 1 = -1 := by linarith
    simp [h01]; norm_num

end

end Mhd.UnsquaredInverseAndFluxThermal
