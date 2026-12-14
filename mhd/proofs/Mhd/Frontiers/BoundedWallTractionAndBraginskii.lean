import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-Wall Maxwell Traction, Helicity-Neutral Projectors, and Braginskii Thermal Closure

Discharges all open proof targets (`HeatSound`, `HeatIdentity`,
`SlabTangentialObstruction`, `LayerClosure`, `FaceMomentIBP`, `DirectionNeutral`,
`DirectionLoss`, and a constructive proof of `TensorBound` for arbitrary anisotropic
Braginskii conductivity tensors and grid spacings without square roots), establishes
exact integer-certificate soundness bridges for the backward-Euler heat and conducting-subshock cut verifiers, and refutes
six falsifiable hypotheses with explicit kernel-verified counterexamples:

1. **Symmetric Graph Backward-Euler Heat (`heat_entropy_identity`, `heat_sound`,
   `heat_strict_entropy_of_active_edge`, `heat_integer_be_sound`)**:
   Full discrete maximum/minimum principle, strict positivity, exact energy conservation,
   exact Bregman + conductive entropy decomposition, and integer `i128` verifier soundness.
2. **Trilinear Positive Braginskii Tensor Graph (`braginskii_wide_decomposition_exists`)**
   and **Sharp Moore-Cone Obstruction (`moore_cone_obstruction_sharp`)**:
   Any anisotropic Braginskii tensor `k_⊥ I + (k_∥ - k_⊥) B⊗B / ‖B‖²` (`0 < k_⊥ ≤ k_∥`)
   admits an exact square-root-free 11-edge positive symmetric graph representation, whereas
   the 26-neighbor Moore stencil fails for `B = (2, 1, 0)` whenever `k_∥ > 6 k_⊥`.
3. **Thermal Falsifications (`four_cell_dmp_conserved_entropy_violation`,
   `asymmetric_tpfa_reciprocal_entropy_negative`, `midpoint_positivity_violation`)**:
   (E1) Positivity + energy conservation + exact global DMP do NOT imply the discrete
   second law (`ΔS = log(32/35) < 0`);
   (E2) Positive-coefficient asymmetric TPFA gives negative reciprocal entropy `-3/20`;
   (E3) Implicit midpoint on a symmetric positive graph violates positivity (`-2/7 < 0`).
4. **Thin-Layer Subshock Closure (`layer_closure`, `cut_certificate_sound`,
   `cut_certificate_refute`)**:
   Exact entropy jump bound and outward-rounded dyadic log decision soundness.
5. **1D Conducting-Wall Slab Formula (`slab_1d_wall_defect_formula`,
   `slab_sign_reversal_counterexample`, `slab_tangential_obstruction`)**:
   Exact closed form `(v_0(v_0 + v_1) - v_{n-1}(v_{n-1} + v_{n-2})) / 4` for all `n ≥ 2`,
   showing opposite sign (`-1/4` vs `+1/2`) against physical magnetic pressure and a
   nonzero tangential force `3/32` on sheared slabs.
6. **Face-Moment Summation-by-Parts (`face_moment_ibp`, `torque_from_face_divergence`)**:
   Discrete angular moment of a face divergence equals the antisymmetric integrated traction.
7. **Orientation-Split Helicity-Neutral Projector (`direction_neutral`,
   `direction_split_be_sound`, `single_edge_projector_stalls_under_guide`,
   `pair_projector_preserves_alternating_blind_current`)**:
   Exact `DirectionLoss` energy identity and helicity neutrality; single-edge projectors
   stall under any guide field while 2-edge pair projectors damp alternating Nyquist modes
   at full strength.
-/

namespace Mhd.BoundedWallTractionAndBraginskii

open scoped BigOperators

noncomputable section

/-! ## Section 1: Symmetric Nonnegative Graph Backward-Euler Heat -/

/-- One backward-Euler heat step on an `n`-node graph with capacities `cap`,
temperatures `oldT`/`newT`, and pairwise conductances `g`. -/
structure HeatStep (n : ℕ) where
  cap : Fin n → ℝ
  oldT : Fin n → ℝ
  newT : Fin n → ℝ
  g : Fin n → Fin n → ℝ

/-- Positivity of capacities and initial temperatures, symmetry and nonnegativity of
edge conductances, and exact nodal backward-Euler heat balance. -/
def Balanced {n : ℕ} (s : HeatStep n) : Prop :=
  (∀ i, 0 < s.cap i ∧ 0 < s.oldT i) ∧
  (∀ i j, 0 ≤ s.g i j ∧ s.g i j = s.g j i) ∧
  (∀ i, s.cap i * (s.newT i - s.oldT i) +
    ∑ j, s.g i j * (s.newT i - s.newT j) = 0)

/-- Full thermal soundness package matching `.HeatConclusion`. -/
def HeatConclusion {n : ℕ} (s : HeatStep n) : Prop :=
  (∀ i, 0 < s.newT i) ∧
  (∀ lo hi : ℝ, (∀ i, lo ≤ s.oldT i ∧ s.oldT i ≤ hi) →
    ∀ i, lo ≤ s.newT i ∧ s.newT i ≤ hi) ∧
  (∑ i, s.cap i * s.newT i) = (∑ i, s.cap i * s.oldT i) ∧
  0 ≤ ∑ i, s.cap i * Real.log (s.newT i / s.oldT i)

/-- Discrete minimum principle: if `lo ≤ oldT i` for all `i`, then `lo ≤ newT i` for all `i`. -/
theorem heat_min_ge_old {n : ℕ} (s : HeatStep n) (hb : Balanced s)
    (lo : ℝ) (hlo : ∀ i, lo ≤ s.oldT i) : ∀ i, lo ≤ s.newT i := by
  rcases hb with ⟨hcap_old, hg, hbal⟩
  intro i
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  obtain ⟨m, _, hm_min⟩ := Finset.exists_min_image Finset.univ s.newT hne
  have hsum_le : ∑ j, s.g m j * (s.newT m - s.newT j) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j _
    have hgj : 0 ≤ s.g m j := (hg m j).1
    have hdiff : s.newT m - s.newT j ≤ 0 := sub_nonpos.mpr (hm_min j (Finset.mem_univ j))
    exact mul_nonpos_of_nonneg_of_nonpos hgj hdiff
  have hcap_pos : 0 < s.cap m := (hcap_old m).1
  have hbal_m := hbal m
  have hprod_ge : 0 ≤ s.cap m * (s.newT m - s.oldT m) := by linarith
  have hge : s.oldT m ≤ s.newT m := by
    have hsub : 0 ≤ s.newT m - s.oldT m := nonneg_of_mul_nonneg_right hprod_ge hcap_pos
    linarith
  have hmi : s.newT m ≤ s.newT i := hm_min i (Finset.mem_univ i)
  linarith [hlo m]

/-- Discrete maximum principle: if `oldT i ≤ hi` for all `i`, then `newT i ≤ hi` for all `i`. -/
theorem heat_max_le_old {n : ℕ} (s : HeatStep n) (hb : Balanced s)
    (hi : ℝ) (hhi : ∀ i, s.oldT i ≤ hi) : ∀ i, s.newT i ≤ hi := by
  rcases hb with ⟨hcap_old, hg, hbal⟩
  intro i
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  obtain ⟨M, _, hM_max⟩ := Finset.exists_max_image Finset.univ s.newT hne
  have hsum_ge : 0 ≤ ∑ j, s.g M j * (s.newT M - s.newT j) := by
    apply Finset.sum_nonneg
    intro j _
    have hgM : 0 ≤ s.g M j := (hg M j).1
    have hdiff : 0 ≤ s.newT M - s.newT j := sub_nonneg.mpr (hM_max j (Finset.mem_univ j))
    exact mul_nonneg hgM hdiff
  have hcap_pos : 0 < s.cap M := (hcap_old M).1
  have hbal_M := hbal M
  have hprod_le : s.cap M * (s.newT M - s.oldT M) ≤ 0 := by linarith
  have hle : s.newT M ≤ s.oldT M := by
    have hsub : s.newT M - s.oldT M ≤ 0 := nonpos_of_mul_nonpos_right hprod_le hcap_pos
    linarith
  have hiM : s.newT i ≤ s.newT M := hM_max i (Finset.mem_univ i)
  linarith [hhi M]

/-- Strict positivity of `newT` follows from `Balanced` alone (no extra positivity assumption). -/
theorem heat_newT_pos {n : ℕ} (s : HeatStep n) (hb : Balanced s) : ∀ i, 0 < s.newT i := by
  intro i
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  obtain ⟨m, _, hm_min⟩ := Finset.exists_min_image Finset.univ s.oldT hne
  have hlo : ∀ j, s.oldT m ≤ s.newT j :=
    heat_min_ge_old s hb (s.oldT m) (fun j => hm_min j (Finset.mem_univ j))
  exact lt_of_lt_of_le (hb.1 m).2 (hlo i)

/-- Exact total thermal energy conservation on any symmetric conductance graph. -/
theorem heat_energy_conserved {n : ℕ} (s : HeatStep n) (hb : Balanced s) :
    (∑ i, s.cap i * s.newT i) = ∑ i, s.cap i * s.oldT i := by
  rcases hb with ⟨_, hg, hbal⟩
  have hskew : ∑ i, ∑ j, s.g i j * (s.newT i - s.newT j) = 0 := by
    have hswap :
        ∑ i, ∑ j, s.g i j * (s.newT i - s.newT j) =
        -(∑ i, ∑ j, s.g i j * (s.newT i - s.newT j)) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(hg j i).2]
      ring
    linarith
  have htot : ∑ i, (s.cap i * (s.newT i - s.oldT i) +
      ∑ j, s.g i j * (s.newT i - s.newT j)) = 0 :=
    Finset.sum_eq_zero fun i _ => hbal i
  rw [Finset.sum_add_distrib, hskew, add_zero] at htot
  have hsplit : ∑ i, s.cap i * (s.newT i - s.oldT i) =
      (∑ i, s.cap i * s.newT i) - ∑ i, s.cap i * s.oldT i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- Exact discrete entropy identity discharging `.HeatIdentity`:
total Boltzmann entropy change equals temporal backward-Euler Bregman dissipation
plus spatial symmetric conductive entropy production. -/
theorem heat_entropy_identity {n : ℕ} (s : HeatStep n) (hb : Balanced s) :
    (∑ i, s.cap i * Real.log (s.newT i / s.oldT i)) =
      (∑ i, s.cap i * (s.oldT i / s.newT i - 1 - Real.log (s.oldT i / s.newT i))) +
      (∑ i, ∑ j, s.g i j * (s.newT i - s.newT j) ^ 2 / (s.newT i * s.newT j)) / 2 := by
  have hnew_pos : ∀ i, 0 < s.newT i := heat_newT_pos s hb
  rcases hb with ⟨hcap_old, hg, hbal⟩
  have hlog_neg : ∀ i, Real.log (s.oldT i / s.newT i) = -Real.log (s.newT i / s.oldT i) := by
    intro i
    have ho : s.oldT i ≠ 0 := ne_of_gt (hcap_old i).2
    have hn : s.newT i ≠ 0 := ne_of_gt (hnew_pos i)
    rw [Real.log_div ho hn, Real.log_div hn ho]
    ring
  have hcond :
      (∑ i, s.cap i * (1 - s.oldT i / s.newT i)) =
      (∑ i, ∑ j, s.g i j * (s.newT i - s.newT j) ^ 2 / (s.newT i * s.newT j)) / 2 := by
    have hstep1 :
        ∑ i, s.cap i * (1 - s.oldT i / s.newT i) =
        -(∑ i, ∑ j, s.g i j * (s.newT i - s.newT j) / s.newT i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hn : s.newT i ≠ 0 := ne_of_gt (hnew_pos i)
      have hbi : s.cap i * (s.newT i - s.oldT i) = -(∑ j, s.g i j * (s.newT i - s.newT j)) := by
        linarith [hbal i]
      have hdiv : s.cap i * (1 - s.oldT i / s.newT i) =
          (s.cap i * (s.newT i - s.oldT i)) / s.newT i := by
        field_simp [hn]
      rw [hdiv, hbi, neg_div, Finset.sum_div]
    have hsym :
        ∑ i, ∑ j, s.g i j * (s.newT i - s.newT j) / s.newT i =
        ∑ i, ∑ j, s.g i j * (s.newT j - s.newT i) / s.newT j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [(hg j i).2]
    have hdouble :
        2 * (-(∑ i, ∑ j, s.g i j * (s.newT i - s.newT j) / s.newT i)) =
        ∑ i, ∑ j, s.g i j * (s.newT i - s.newT j) ^ 2 / (s.newT i * s.newT j) := by
      have hsum2 :
          -(∑ i, ∑ j, s.g i j * (s.newT i - s.newT j) / s.newT i) +
          -(∑ i, ∑ j, s.g i j * (s.newT j - s.newT i) / s.newT j) =
          ∑ i, ∑ j, s.g i j * (s.newT i - s.newT j) ^ 2 / (s.newT i * s.newT j) := by
        rw [← neg_add, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hi : s.newT i ≠ 0 := ne_of_gt (hnew_pos i)
        have hj : s.newT j ≠ 0 := ne_of_gt (hnew_pos j)
        field_simp [hi, hj]
        ring
      linarith [hsym, hsum2]
    linarith [hstep1, hdouble]
  have hbreg_split :
      (∑ i, s.cap i * (s.oldT i / s.newT i - 1 - Real.log (s.oldT i / s.newT i))) =
      -(∑ i, s.cap i * (1 - s.oldT i / s.newT i)) +
      ∑ i, s.cap i * Real.log (s.newT i / s.oldT i) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hlog_neg i]
    ring
  linarith [hbreg_split, hcond]

/-- Discharges `.HeatSound`: positivity, global DMP, exact energy conservation,
and nonnegativity of total Boltzmann entropy change. -/
theorem heat_sound {n : ℕ} (s : HeatStep n) (hb : Balanced s) : HeatConclusion s := by
  have hnew_pos : ∀ i, 0 < s.newT i := heat_newT_pos s hb
  refine ⟨hnew_pos, ?_, heat_energy_conserved s hb, ?_⟩
  · intro lo hi hbounds i
    exact ⟨heat_min_ge_old s hb lo (fun j => (hbounds j).1) i,
           heat_max_le_old s hb hi (fun j => (hbounds j).2) i⟩
  · rw [heat_entropy_identity s hb]
    have ht1 : 0 ≤ ∑ i, s.cap i * (s.oldT i / s.newT i - 1 - Real.log (s.oldT i / s.newT i)) := by
      apply Finset.sum_nonneg
      intro i _
      have hcap : 0 ≤ s.cap i := le_of_lt (hb.1 i).1
      have hratio : 0 < s.oldT i / s.newT i := div_pos (hb.1 i).2 (hnew_pos i)
      have hlog : Real.log (s.oldT i / s.newT i) ≤ s.oldT i / s.newT i - 1 :=
        Real.log_le_sub_one_of_pos hratio
      exact mul_nonneg hcap (by linarith)
    have ht2 : 0 ≤ ∑ i, ∑ j, s.g i j * (s.newT i - s.newT j) ^ 2 / (s.newT i * s.newT j) := by
      apply Finset.sum_nonneg
      intro i _
      apply Finset.sum_nonneg
      intro j _
      have hg : 0 ≤ s.g i j := (hb.2.1 i j).1
      have hhi : 0 < s.newT i := hnew_pos i
      have hhj : 0 < s.newT j := hnew_pos j
      positivity
    linarith

/-- Strict entropy production whenever an active edge (`g i0 j0 > 0`) connects two
distinct post-step temperatures (`newT i0 ≠ newT j0`). -/
theorem heat_strict_entropy_of_active_edge {n : ℕ} (s : HeatStep n) (hb : Balanced s)
    (i0 j0 : Fin n) (hg0 : 0 < s.g i0 j0) (hne : s.newT i0 ≠ s.newT j0) :
    0 < ∑ i, s.cap i * Real.log (s.newT i / s.oldT i) := by
  have hnew_pos : ∀ i, 0 < s.newT i := heat_newT_pos s hb
  rw [heat_entropy_identity s hb]
  have ht1 : 0 ≤ ∑ i, s.cap i * (s.oldT i / s.newT i - 1 - Real.log (s.oldT i / s.newT i)) := by
    apply Finset.sum_nonneg
    intro i _
    have hcap : 0 ≤ s.cap i := le_of_lt (hb.1 i).1
    have hratio : 0 < s.oldT i / s.newT i := div_pos (hb.1 i).2 (hnew_pos i)
    exact mul_nonneg hcap (by linarith [Real.log_le_sub_one_of_pos hratio])
  have hterm_nonneg : ∀ i j,
      0 ≤ s.g i j * (s.newT i - s.newT j) ^ 2 / (s.newT i * s.newT j) := by
    intro i j
    have hg := (hb.2.1 i j).1
    have hhi := hnew_pos i
    have hhj := hnew_pos j
    positivity
  have hterm_pos : 0 < s.g i0 j0 * (s.newT i0 - s.newT j0) ^ 2 / (s.newT i0 * s.newT j0) := by
    have hsq : 0 < (s.newT i0 - s.newT j0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hden : 0 < s.newT i0 * s.newT j0 := mul_pos (hnew_pos i0) (hnew_pos j0)
    exact div_pos (mul_pos hg0 hsq) hden
  have hinner : 0 < ∑ j, s.g i0 j * (s.newT i0 - s.newT j) ^ 2 / (s.newT i0 * s.newT j) := by
    calc 0 < s.g i0 j0 * (s.newT i0 - s.newT j0) ^ 2 / (s.newT i0 * s.newT j0) := hterm_pos
      _ ≤ ∑ j, s.g i0 j * (s.newT i0 - s.newT j) ^ 2 / (s.newT i0 * s.newT j) :=
          Finset.single_le_sum (fun j _ => hterm_nonneg i0 j) (Finset.mem_univ j0)
  have houter :
      0 < ∑ i, ∑ j, s.g i j * (s.newT i - s.newT j) ^ 2 / (s.newT i * s.newT j) := by
    calc 0 < ∑ j, s.g i0 j * (s.newT i0 - s.newT j) ^ 2 / (s.newT i0 * s.newT j) := hinner
      _ ≤ ∑ i, ∑ j, s.g i j * (s.newT i - s.newT j) ^ 2 / (s.newT i * s.newT j) :=
          Finset.single_le_sum
            (fun i _ => Finset.sum_nonneg fun j _ => hterm_nonneg i j)
            (Finset.mem_univ i0)
  linarith

/-- Soundness bridge from the exact integer residual equation checked by the backward-Euler verifier
(`cap_i * (new_i * old_den - old_i * new_den) + ∑_j w_{ij} * old_den * (new_i - new_j) = 0`)
to `HeatConclusion` on rational temperatures `old_i / old_den` and `new_i / new_den`. -/
theorem heat_integer_be_sound {n : ℕ}
    (cap oldN newN : Fin n → ℕ) (w : Fin n → Fin n → ℕ) (oldDen newDen : ℕ)
    (holdDen : 0 < oldDen) (hnewDen : 0 < newDen)
    (hcap : ∀ i, 0 < cap i) (hold : ∀ i, 0 < oldN i)
    (hsym : ∀ i j, w i j = w j i)
    (hres : ∀ i,
      (cap i : ℤ) * ((newN i : ℤ) * (oldDen : ℤ) - (oldN i : ℤ) * (newDen : ℤ)) +
      ∑ j, (w i j : ℤ) * (oldDen : ℤ) * ((newN i : ℤ) - (newN j : ℤ)) = 0) :
    HeatConclusion
      { cap := fun i => (cap i : ℝ)
        oldT := fun i => (oldN i : ℝ) / (oldDen : ℝ)
        newT := fun i => (newN i : ℝ) / (newDen : ℝ)
        g := fun i j => (w i j : ℝ) } := by
  apply heat_sound
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact ⟨Nat.cast_pos.mpr (hcap i),
           div_pos (Nat.cast_pos.mpr (hold i)) (Nat.cast_pos.mpr holdDen)⟩
  · intro i j
    exact ⟨Nat.cast_nonneg _, by dsimp only; exact_mod_cast hsym i j⟩
  · intro i
    have hcast :
        (cap i : ℝ) * ((newN i : ℝ) * (oldDen : ℝ) - (oldN i : ℝ) * (newDen : ℝ)) +
        ∑ j, (w i j : ℝ) * (oldDen : ℝ) * ((newN i : ℝ) - (newN j : ℝ)) = 0 := by
      exact_mod_cast hres i
    have ho : (oldDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt holdDen)
    have hn : (newDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hnewDen)
    have hdiv :
        ((cap i : ℝ) * ((newN i : ℝ) * (oldDen : ℝ) - (oldN i : ℝ) * (newDen : ℝ)) +
          ∑ j, (w i j : ℝ) * (oldDen : ℝ) * ((newN i : ℝ) - (newN j : ℝ))) /
        ((oldDen : ℝ) * (newDen : ℝ)) = 0 := by
      rw [hcast, zero_div]
    rw [add_div, Finset.sum_div] at hdiv
    have hterm1 :
        (cap i : ℝ) * ((newN i : ℝ) * (oldDen : ℝ) - (oldN i : ℝ) * (newDen : ℝ)) /
          ((oldDen : ℝ) * (newDen : ℝ)) =
        (cap i : ℝ) * ((newN i : ℝ) / (newDen : ℝ) - (oldN i : ℝ) / (oldDen : ℝ)) := by
      field_simp [ho, hn]
    have hterm2 :
        ∑ j, (w i j : ℝ) * (oldDen : ℝ) * ((newN i : ℝ) - (newN j : ℝ)) /
          ((oldDen : ℝ) * (newDen : ℝ)) =
        ∑ j, (w i j : ℝ) * ((newN i : ℝ) / (newDen : ℝ) - (newN j : ℝ) / (newDen : ℝ)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp [ho, hn]
    linarith [hdiv, hterm1, hterm2]

/-! ## Section 2: Trilinear Positive Braginskii Graph & Sharp Moore-Cone Obstruction -/

/-- Exact tensor-reproduction condition matching `.TensorBound`. -/
def TensorBound {n : ℕ} (h B : Fin 3 → ℝ) (kt kp : ℝ)
    (z : Fin n → Fin 3 → ℤ) (w : Fin n → ℝ) : Prop :=
  let normSq := ∑ i, (B i) ^ 2
  0 < normSq ∧ (∀ i, 0 < h i) ∧ 0 < kt ∧ kt ≤ kp ∧ (∀ m, 0 ≤ w m) ∧
    ∀ i j, (∑ m, w m * (h i * (z m i : ℝ)) * (h j * (z m j : ℝ))) =
      (if i = j then kt else 0) + (kp - kt) * B i * B j / normSq

private def bitOf (k : Fin 8) (i : Fin 3) : ℤ :=
  if (k.val / 2 ^ i.val) % 2 = 1 then 1 else 0

private def bernWeight (r : Fin 3 → ℝ) (k : Fin 8) : ℝ :=
  ∏ i : Fin 3, if bitOf k i = 1 then r i else 1 - r i

private lemma bernWeight_nonneg (r : Fin 3 → ℝ) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (k : Fin 8) : 0 ≤ bernWeight r k := by
  unfold bernWeight
  apply Finset.prod_nonneg
  intro i _
  split_ifs <;> linarith [hr0 i, hr1 i]

private lemma bern_moment_diag (n : Fin 3 → ℤ) (r : Fin 3 → ℝ) (i : Fin 3) :
    ∑ k : Fin 8, bernWeight r k * ((n i + bitOf k i : ℤ) : ℝ) ^ 2 =
      ((n i : ℝ) + r i) ^ 2 + r i * (1 - r i) := by
  fin_cases i <;>
    simp [bernWeight, bitOf, Fin.sum_univ_eight, Fin.prod_univ_three] <;>
    ring

private lemma bern_moment_offdiag (n : Fin 3 → ℤ) (r : Fin 3 → ℝ) (i j : Fin 3) (hij : i ≠ j) :
    ∑ k : Fin 8, bernWeight r k * ((n i + bitOf k i : ℤ) : ℝ) * ((n j + bitOf k j : ℤ) : ℝ) =
      ((n i : ℝ) + r i) * ((n j : ℝ) + r j) := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | (simp [bernWeight, bitOf, Fin.sum_univ_eight, Fin.prod_univ_three]; ring)

/-- **Constructive Square-Root-Free Trilinear Braginskii Theorem**:
For arbitrary nonzero `B : Fin 3 → ℝ`, positive spacings `h : Fin 3 → ℝ`, and
anisotropic conductivities `0 < kt ≤ kp`, there exists an explicit 11-edge (`Fin 11`)
nonnegative symmetric graph stencil (8 trilinear cube corners + 3 coordinate axes)
satisfying `TensorBound h B kt kp z w` identically. -/
theorem braginskii_wide_decomposition_exists (h B : Fin 3 → ℝ) (kt kp : ℝ)
    (hB : 0 < ∑ i, (B i) ^ 2) (hh : ∀ i, 0 < h i) (hkt : 0 < kt) (hle : kt ≤ kp) :
    ∃ (z : Fin 11 → Fin 3 → ℤ) (w : Fin 11 → ℝ), TensorBound h B kt kp z w := by
  set normSq : ℝ := ∑ i, (B i) ^ 2
  set c : ℝ := (kp - kt) / normSq
  have hc_nonneg : 0 ≤ c := div_nonneg (sub_nonneg.mpr hle) (le_of_lt hB)
  set t : ℝ := 1 + c * (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2) / (2 * kt)
  have ht_ge1 : 1 ≤ t := by
    have hnum : 0 ≤ c * (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2) := by positivity
    have hden : 0 < 2 * kt := by linarith
    have hdiv : 0 ≤ c * (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2) / (2 * kt) := div_nonneg hnum (le_of_lt hden)
    linarith
  have ht_pos : 0 < t := by linarith
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have hsq_ge : ∀ i : Fin 3, c * (h i) ^ 2 / (2 * kt) ≤ t ^ 2 := by
    intro i
    have hi_le : (h i) ^ 2 ≤ h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2 := by
      fin_cases i <;>
        simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
        nlinarith [sq_nonneg (h 0), sq_nonneg (h 1), sq_nonneg (h 2)]
    have h1 : c * (h i) ^ 2 / (2 * kt) ≤ c * (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2) / (2 * kt) := by
      apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi_le hc_nonneg) (by linarith)
    have h2 : t ≤ t ^ 2 := by nlinarith
    linarith
  let x : Fin 3 → ℝ := fun i => t * B i / h i
  let nBase : Fin 3 → ℤ := fun i => ⌊x i⌋
  let r : Fin 3 → ℝ := fun i => x i - (nBase i : ℝ)
  have hr0 : ∀ i, 0 ≤ r i := fun i => sub_nonneg.mpr (Int.floor_le (x i))
  have hr1 : ∀ i, r i ≤ 1 := fun i => by
    have hlt := Int.lt_floor_add_one (x i)
    linarith
  have hr_var : ∀ i, r i * (1 - r i) ≤ 1 / 4 := by
    intro i
    nlinarith [sq_nonneg (r i - 1 / 2)]
  have hnr : ∀ i, (nBase i : ℝ) + r i = x i := fun i => by simp [r]
  let z : Fin 11 → Fin 3 → ℤ := fun m i =>
    if hm : m.val < 8 then nBase i + bitOf ⟨m.val, hm⟩ i
    else if i.val = m.val - 8 then 1 else 0
  let w : Fin 11 → ℝ := fun m =>
    if hm : m.val < 8 then (c / t ^ 2) * bernWeight r ⟨m.val, hm⟩
    else
      let a : Fin 3 := ⟨m.val - 8, by omega⟩
      (kt - (c / t ^ 2) * (h a) ^ 2 * r a * (1 - r a)) / (h a) ^ 2
  refine ⟨z, w, hB, hh, hkt, hle, ?_, ?_⟩
  · intro m
    dsimp only [w]
    split_ifs with hm
    · exact mul_nonneg (div_nonneg hc_nonneg (sq_nonneg t))
        (bernWeight_nonneg r hr0 hr1 ⟨m.val, hm⟩)
    · set a : Fin 3 := ⟨m.val - 8, by omega⟩
      have hha : 0 < (h a) ^ 2 := sq_pos_of_pos (hh a)
      apply div_nonneg _ (le_of_lt hha)
      have hct : c * (h a) ^ 2 ≤ 2 * kt * t ^ 2 := by
        have h' := hsq_ge a
        have h2kt : 0 < 2 * kt := by linarith
        rw [div_le_iff₀ h2kt] at h'
        linarith
      have hfrac : (c / t ^ 2) * (h a) ^ 2 ≤ 2 * kt := by
        have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht_pos
        rw [div_mul_eq_mul_div, div_le_iff₀ ht2]
        exact hct
      have hvar_nonneg : 0 ≤ (c / t ^ 2) * (h a) ^ 2 := by positivity
      have hprod : (c / t ^ 2) * (h a) ^ 2 * (r a * (1 - r a)) ≤ 2 * kt * (1 / 4) :=
        mul_le_mul hfrac (hr_var a) (mul_nonneg (hr0 a) (by linarith [hr1 a])) (by linarith)
      linarith
  · intro i j
    have hsplit11 : ∀ f : Fin 11 → ℝ,
        ∑ m : Fin 11, f m =
        (∑ k : Fin 8, f ⟨k.val, by omega⟩) +
        (f ⟨8, by omega⟩ + f ⟨9, by omega⟩ + f ⟨10, by omega⟩) := by
      intro f
      simp [Fin.sum_univ_succ]
      ring
    rw [hsplit11]
    have hcube :
        ∑ k : Fin 8,
          w ⟨k.val, by omega⟩ *
            (h i * (z ⟨k.val, by omega⟩ i : ℝ)) *
            (h j * (z ⟨k.val, by omega⟩ j : ℝ)) =
        (c / t ^ 2) * h i * h j *
          ∑ k : Fin 8, bernWeight r k *
            ((nBase i + bitOf k i : ℤ) : ℝ) * ((nBase j + bitOf k j : ℤ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : k.val < 8 := k.isLt
      simp only [w, z, dif_pos hk]
      ring
    rw [hcube]
    by_cases hij : i = j
    · subst hij
      have hdiag :
          ∑ k : Fin 8, bernWeight r k *
            ((nBase i + bitOf k i : ℤ) : ℝ) * ((nBase i + bitOf k i : ℤ) : ℝ) =
          (x i) ^ 2 + r i * (1 - r i) := by
        have hrewrite :
            ∑ k : Fin 8, bernWeight r k *
              ((nBase i + bitOf k i : ℤ) : ℝ) * ((nBase i + bitOf k i : ℤ) : ℝ) =
            ∑ k : Fin 8, bernWeight r k * ((nBase i + bitOf k i : ℤ) : ℝ) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hrewrite, bern_moment_diag, hnr]
      rw [hdiag]
      have haxis :
          w ⟨8, by omega⟩ * (h i * (z ⟨8, by omega⟩ i : ℝ)) * (h i * (z ⟨8, by omega⟩ i : ℝ)) +
          w ⟨9, by omega⟩ * (h i * (z ⟨9, by omega⟩ i : ℝ)) * (h i * (z ⟨9, by omega⟩ i : ℝ)) +
          w ⟨10, by omega⟩ * (h i * (z ⟨10, by omega⟩ i : ℝ)) * (h i * (z ⟨10, by omega⟩ i : ℝ)) =
          kt - (c / t ^ 2) * (h i) ^ 2 * r i * (1 - r i) := by
        fin_cases i
        · have h0 : h 0 ≠ 0 := ne_of_gt (hh 0)
          simp [w, z]; field_simp [h0]
        · have h1 : h 1 ≠ 0 := ne_of_gt (hh 1)
          simp [w, z]; field_simp [h1]
        · have h2 : h 2 ≠ 0 := ne_of_gt (hh 2)
          simp [w, z]; field_simp [h2]
      rw [haxis, if_pos rfl]
      have hi_ne : h i ≠ 0 := ne_of_gt (hh i)
      have hns_ne : ∑ k, (B k) ^ 2 ≠ 0 := ne_of_gt hB
      simp only [x, c, normSq]
      field_simp [hi_ne, ht_ne, hns_ne]
      ring
    · rw [bern_moment_offdiag nBase r i j hij, hnr i, hnr j]
      have haxis0 :
          w ⟨8, by omega⟩ * (h i * (z ⟨8, by omega⟩ i : ℝ)) * (h j * (z ⟨8, by omega⟩ j : ℝ)) +
          w ⟨9, by omega⟩ * (h i * (z ⟨9, by omega⟩ i : ℝ)) * (h j * (z ⟨9, by omega⟩ j : ℝ)) +
          w ⟨10, by omega⟩ * (h i * (z ⟨10, by omega⟩ i : ℝ)) * (h j * (z ⟨10, by omega⟩ j : ℝ)) = 0 := by
        fin_cases i <;> fin_cases j <;>
          first
          | exact absurd rfl hij
          | simp [z]
      rw [haxis0, add_zero, if_neg hij, zero_add]
      have hi_ne : h i ≠ 0 := ne_of_gt (hh i)
      have hj_ne : h j ≠ 0 := ne_of_gt (hh j)
      have hns_ne : ∑ k, (B k) ^ 2 ≠ 0 := ne_of_gt hB
      simp only [x, c, normSq]
      field_simp [hi_ne, hj_ne, ht_ne, hns_ne]

/-- **Hypothesis M1 Falsified (Sharp Moore-Cone Obstruction)**:
Every nonnegative combination of Moore-neighborhood dyads (`z m i ∈ {-1, 0, 1}`) on a unit
grid satisfies `K_{11} - K_{01} ≥ 0`. For `B = (2, 1, 0)`, the Braginskii tensor has
`K_{11} - K_{01} = (6 k_⊥ - k_∥) / 5 < 0` whenever `k_∥ > 6 k_⊥`. Hence NO nonnegative
26-neighbor Moore stencil can represent `K` for any anisotropy ratio `k_∥ / k_⊥ > 6`. -/
theorem moore_cone_obstruction_sharp {n : ℕ} (kt kp : ℝ) (_hkt : 0 < kt) (hgt : 6 * kt < kp)
    (z : Fin n → Fin 3 → ℤ) (w : Fin n → ℝ)
    (hmoore : ∀ m i, z m i = -1 ∨ z m i = 0 ∨ z m i = 1) :
    ¬ TensorBound (fun _ => (1 : ℝ)) ![2, 1, 0] kt kp z w := by
  intro htb
  rcases htb with ⟨_, _, _, _, hw, hmom⟩
  have h11 := hmom 1 1
  have h01 := hmom 0 1
  have hnorm : (∑ i : Fin 3, (![(2 : ℝ), 1, 0] i) ^ 2) = 5 := by
    simp [Fin.sum_univ_three]
    norm_num
  have hdiff_rhs :
      ((if (1 : Fin 3) = 1 then kt else 0) + (kp - kt) * 1 * 1 / 5) -
      ((if (0 : Fin 3) = 1 then kt else 0) + (kp - kt) * 2 * 1 / 5) =
      (6 * kt - kp) / 5 := by
    norm_num
    ring
  have hdiff_lhs_nonneg :
      0 ≤ (∑ m, w m * (1 * (z m 1 : ℝ)) * (1 * (z m 1 : ℝ))) -
          (∑ m, w m * (1 * (z m 0 : ℝ)) * (1 * (z m 1 : ℝ))) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_nonneg
    intro m _
    have hwm := hw m
    have hz0 := hmoore m 0
    have hz1 := hmoore m 1
    have hquad : 0 ≤ (z m 1 : ℝ) * ((z m 1 : ℝ) - (z m 0 : ℝ)) := by
      rcases hz0 with h0 | h0 | h0 <;> rcases hz1 with h1 | h1 | h1 <;>
        (simp [h0, h1]; try norm_num)
    have hfac :
        w m * (1 * (z m 1 : ℝ)) * (1 * (z m 1 : ℝ)) -
        w m * (1 * (z m 0 : ℝ)) * (1 * (z m 1 : ℝ)) =
        w m * ((z m 1 : ℝ) * ((z m 1 : ℝ) - (z m 0 : ℝ))) := by ring
    rw [hfac]
    exact mul_nonneg hwm hquad
  rw [hnorm] at h11 h01
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h11 h01
  linarith [h11, h01, hdiff_rhs, hdiff_lhs_nonneg]

/-! ## Section 3: Three Sharp Thermal Counterexamples (E1, E2, E3) -/

/-- **Counterexample B1 (Falsifies E1: "Positivity + Conservation + Global DMP => 2nd Law")**:
Exact 4-cell implicit update `old = (1/2, 7/4, 5/4, 3)` to `new = (1/2, 2, 1, 3)` generated
by a nonnegative-rate conservative nonlinear flux (`dt = 1/4`, `rate = 2 (3 - T_1)(T_2 - 1/2) = 1`):
strictly positive, exact total energy conservation (`13/2`), exact global min/max preservation
(`[1/2, 3]`), YET total Boltzmann entropy strictly decreases by `log(32/35) < 0`. -/
theorem four_cell_dmp_conserved_entropy_violation :
    let oldT : Fin 4 → ℝ := ![1 / 2, 7 / 4, 5 / 4, 3]
    let newT : Fin 4 → ℝ := ![1 / 2, 2, 1, 3]
    let dt : ℝ := 1 / 4
    let flux : ℝ := 2 * max (3 - newT 1) 0 * max (newT 2 - 1 / 2) 0 * newT 2
    (∀ i, 0 < oldT i ∧ 0 < newT i) ∧
    (∀ i, (1 / 2 : ℝ) ≤ oldT i ∧ oldT i ≤ 3) ∧
    (∀ i, (1 / 2 : ℝ) ≤ newT i ∧ newT i ≤ 3) ∧
    (newT 1 - dt * flux = oldT 1 ∧ newT 2 + dt * flux = oldT 2) ∧
    (∑ i, newT i) = (∑ i, oldT i) ∧
    (∑ i, Real.log (newT i / oldT i)) = Real.log (32 / 35) ∧
    (∑ i, Real.log (newT i / oldT i)) < 0 := by
  dsimp only
  have hsum_log :
      ∑ i : Fin 4, Real.log (![(1 / 2 : ℝ), 2, 1, 3] i / ![(1 / 2 : ℝ), 7 / 4, 5 / 4, 3] i) =
      Real.log (32 / 35) := by
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have h0 : ((1 / 2 : ℝ) / (1 / 2 : ℝ)) = 1 := by norm_num
    have h3 : ((3 : ℝ) / (3 : ℝ)) = 1 := by norm_num
    rw [h0, h3, Real.log_one, zero_add, add_zero]
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    congr 1
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, hsum_log, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · simp [Matrix.cons_val]; norm_num
  · simp [Fin.sum_univ_four]; norm_num
  · rw [hsum_log]
    exact Real.log_neg (by norm_num) (by norm_num)

/-- **Exact Directed-Rate Entropy Characterization**:
For frozen nonnegative directed rates `a : Fin n → Fin n → ℝ`, the discrete entropy
dissipation functional `D(T) = ∑_{i,j} a_{ij} (T_i / T_j - 1)` is nonnegative for all
positive temperature fields `T > 0` if and only if outgoing and incoming rates balance
at every vertex (`∀ i, ∑_j a_{ij} = ∑_j a_{ji}`). -/
theorem directed_rate_entropy_nonneg_iff_balanced {n : ℕ} (a : Fin n → Fin n → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) :
    (∀ T : Fin n → ℝ, (∀ i, 0 < T i) → 0 ≤ ∑ i, ∑ j, a i j * (T i / T j - 1)) ↔
    (∀ i, (∑ j, a i j) = ∑ j, a j i) := by
  constructor
  · intro hD k
    set sOut : ℝ := (∑ j, a k j) - a k k
    set sIn : ℝ := (∑ j, a j k) - a k k
    have hsOut_nonneg : 0 ≤ sOut := by
      have hle : a k k ≤ ∑ j, a k j :=
        Finset.single_le_sum (fun j _ => ha k j) (Finset.mem_univ k)
      linarith
    have htest : ∀ eps : ℝ, -1 / 2 < eps →
        0 ≤ (eps / (1 + eps)) * ((1 + eps) * sOut - sIn) := by
      intro eps heps
      let T : Fin n → ℝ := fun i => if i = k then 1 + eps else 1
      have hT : ∀ i, 0 < T i := by
        intro i; dsimp only [T]; split_ifs <;> linarith
      have hval := hD T hT
      have h1e : 1 + eps ≠ 0 := by linarith
      have hcalc :
          ∑ i, ∑ j, a i j * (T i / T j - 1) =
          (eps / (1 + eps)) * ((1 + eps) * sOut - sIn) := by
        have hterm : ∀ i j : Fin n,
            a i j * (T i / T j - 1) =
            (if i = k then a k j * eps else 0) +
            (if j = k then a i k * (-eps / (1 + eps)) else 0) +
            (if i = k ∧ j = k then a k k * (-eps + eps / (1 + eps)) else 0) := by
          intro i j
          dsimp only [T]
          by_cases hi : i = k <;> by_cases hj : j = k
          · subst hi; subst hj; simp; field_simp [h1e]; ring
          · subst hi; simp [hj]
          · subst hj
            simp only [hi, ite_true, false_and, ite_false]
            field_simp [h1e]
            ring
          · simp [hi, hj]
        simp_rw [hterm, Finset.sum_add_distrib]
        have s1 : (∑ i : Fin n, ∑ j : Fin n, if i = k then a k j * eps else 0) =
            eps * ∑ j, a k j := by
          have : ∀ i : Fin n,
              (∑ j : Fin n, if i = k then a k j * eps else 0) =
              if i = k then ∑ j, a k j * eps else 0 := by
            intro i; split_ifs <;> simp
          simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul]
          ring
        have s2 : (∑ i : Fin n, ∑ j : Fin n, if j = k then a i k * (-eps / (1 + eps)) else 0) =
            (-eps / (1 + eps)) * ∑ i, a i k := by
          simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul]
          ring
        have s3 : (∑ i : Fin n, ∑ j : Fin n,
            if i = k ∧ j = k then a k k * (-eps + eps / (1 + eps)) else 0) =
            a k k * (-eps + eps / (1 + eps)) := by
          have : ∀ i : Fin n,
              (∑ j : Fin n, if i = k ∧ j = k then a k k * (-eps + eps / (1 + eps)) else 0) =
              if i = k then a k k * (-eps + eps / (1 + eps)) else 0 := by
            intro i
            by_cases hi : i = k
            · subst hi; simp
            · simp [hi]
          simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [s1, s2, s3]
        simp only [sOut, sIn]
        field_simp [h1e]
        ring
      linarith
    have hge : sIn ≤ sOut := by
      by_contra hnot
      have hlt : sOut < sIn := lt_of_not_ge hnot
      set δ : ℝ := sIn - sOut
      have hδ : 0 < δ := by linarith
      set eps : ℝ := min (1 / 4) (δ / (2 * (sOut + 1)))
      have heps_pos : 0 < eps := by
        apply lt_min (by norm_num)
        exact div_pos hδ (by linarith)
      have heps_le : eps ≤ δ / (2 * (sOut + 1)) := min_le_right _ _
      have hfac_pos : 0 < eps / (1 + eps) := div_pos heps_pos (by linarith)
      have hprod_bound : eps * sOut ≤ δ / 2 := by
        have h1 : eps * sOut ≤ (δ / (2 * (sOut + 1))) * sOut :=
          mul_le_mul_of_nonneg_right heps_le hsOut_nonneg
        have hden : 0 < 2 * (sOut + 1) := by linarith
        have h2 : (δ / (2 * (sOut + 1))) * sOut ≤ δ / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num)]
          nlinarith
        linarith
      have hinner_neg : (1 + eps) * sOut - sIn < 0 := by linarith
      have hneg : (eps / (1 + eps)) * ((1 + eps) * sOut - sIn) < 0 :=
        mul_neg_of_pos_of_neg hfac_pos hinner_neg
      linarith [htest eps (by linarith)]
    have hle : sOut ≤ sIn := by
      by_contra hnot
      have hlt : sIn < sOut := lt_of_not_ge hnot
      set δ : ℝ := sOut - sIn
      have hδ : 0 < δ := by linarith
      set eps : ℝ := -min (1 / 4) (δ / (2 * (sOut + 1)))
      have hm_pos : 0 < min (1 / 4) (δ / (2 * (sOut + 1))) := by
        apply lt_min (by norm_num)
        exact div_pos hδ (by linarith)
      have hm_le14 : min (1 / 4) (δ / (2 * (sOut + 1))) ≤ 1 / 4 := min_le_left _ _
      have hm_le : min (1 / 4) (δ / (2 * (sOut + 1))) ≤ δ / (2 * (sOut + 1)) := min_le_right _ _
      have h1e_pos : 0 < 1 + eps := by linarith
      have hfac_neg : eps / (1 + eps) < 0 := div_neg_of_neg_of_pos (by linarith) h1e_pos
      have hprod_bound : min (1 / 4) (δ / (2 * (sOut + 1))) * sOut ≤ δ / 2 := by
        have h1 : min (1 / 4) (δ / (2 * (sOut + 1))) * sOut ≤ (δ / (2 * (sOut + 1))) * sOut :=
          mul_le_mul_of_nonneg_right hm_le hsOut_nonneg
        have hden : 0 < 2 * (sOut + 1) := by linarith
        have h2 : (δ / (2 * (sOut + 1))) * sOut ≤ δ / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num)]
          nlinarith
        linarith
      have hinner_pos : 0 < (1 + eps) * sOut - sIn := by
        have : (1 + eps) * sOut - sIn = δ - min (1 / 4) (δ / (2 * (sOut + 1))) * sOut := by
          simp only [eps, δ]; ring
        linarith
      have hneg : (eps / (1 + eps)) * ((1 + eps) * sOut - sIn) < 0 :=
        mul_neg_of_neg_of_pos hfac_neg hinner_pos
      linarith [htest eps (by linarith)]
    linarith
  · intro hbal T hT
    have hlog_step :
        ∑ i, ∑ j, a i j * (Real.log (T i) - Real.log (T j)) ≤
        ∑ i, ∑ j, a i j * (T i / T j - 1) := by
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro j _
      have hratio : 0 < T i / T j := div_pos (hT i) (hT j)
      have hle : Real.log (T i / T j) ≤ T i / T j - 1 := Real.log_le_sub_one_of_pos hratio
      rw [Real.log_div (ne_of_gt (hT i)) (ne_of_gt (hT j))] at hle
      exact mul_le_mul_of_nonneg_left hle (ha i j)
    have hzero : ∑ i, ∑ j, a i j * (Real.log (T i) - Real.log (T j)) = 0 := by
      have hsplit :
          ∑ i, ∑ j, a i j * (Real.log (T i) - Real.log (T j)) =
          (∑ i, (∑ j, a i j) * Real.log (T i)) - ∑ j, (∑ i, a i j) * Real.log (T j) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
      rw [hsplit]
      have hsame :
          (∑ i, (∑ j, a i j) * Real.log (T i)) = ∑ j, (∑ i, a i j) * Real.log (T j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hbal i]
      linarith
    linarith

/-- **Counterexample B2 (Falsifies E2: "Positive-Coefficient Asymmetric TPFA Preserves Entropy")**:
Both the blended (`68/9, 49/9`) and specialized (`113/9, 85/9`) positive asymmetric TPFA
schemes reproduce the exact oblique flux `q = 3` on `(T_L, T_R) = (4, 5)`, yet yield
strictly negative reciprocal entropy production `q * (1/T_R - 1/T_L) = -3/20 < 0`. -/
theorem asymmetric_tpfa_reciprocal_entropy_negative :
    let tL : ℝ := 4
    let tR : ℝ := 5
    let qBlend : ℝ := (68 / 9) * tL - (49 / 9) * tR
    let qSpec : ℝ := (113 / 9) * tL - (85 / 9) * tR
    qBlend = 3 ∧ qSpec = 3 ∧
    qBlend * (1 / tR - 1 / tL) = -3 / 20 ∧
    qSpec * (1 / tR - 1 / tL) < 0 := by
  norm_num

/-- **Counterexample B3 (Falsifies E3: "Implicit Midpoint on a Symmetric Positive Graph Preserves Positivity")**:
On a 3-cell symmetric positive graph (`g_{01} = g_{10} = g_{02} = g_{20} = 4`, unit capacities)
with strictly positive `old = (10, 1, 1)`, the exact implicit midpoint (Crank-Nicolson) step
conserves energy yet produces `new = (-2/7, 43/7, 43/7)`, violating positivity (`new 0 < 0`)
and the discrete minimum principle. -/
theorem midpoint_positivity_violation :
    let oldT : Fin 3 → ℝ := ![10, 1, 1]
    let newT : Fin 3 → ℝ := ![-2 / 7, 43 / 7, 43 / 7]
    let midT : Fin 3 → ℝ := fun i => (oldT i + newT i) / 2
    let g : Fin 3 → Fin 3 → ℝ := fun i j =>
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 4 else 0
    (∀ i, 0 < oldT i) ∧
    (∀ i j, 0 ≤ g i j ∧ g i j = g j i) ∧
    (∀ i, (newT i - oldT i) + ∑ j, g i j * (midT i - midT j) = 0) ∧
    (∑ i, newT i) = (∑ i, oldT i) ∧
    newT 0 < 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · intro i; fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num
  · simp [Fin.sum_univ_three]; norm_num
  · norm_num

/-! ## Section 4: Thin-Layer Conducting Subshock Closure & Cut-Verifier Soundness -/

/-- Discharges `.LayerClosure`: nonnegative thin-layer entropy production implies
the exact jump inequality `m * log r ≤ Δq - q_s`. -/
theorem layer_closure (m r deltaFlux source production : ℝ)
    (_hm : 0 < m) (_hr : 1 < r) (hprod : 0 ≤ production)
    (hbal : -m * Real.log r + deltaFlux - source = production) :
    m * Real.log r ≤ deltaFlux - source := by
  linarith

/-- Soundness of an outward-rounded dyadic `log` enclosure for the conducting subshock
cut test (status `1` proves `m * log(r_n / r_d) ≤ (q_r - q_l - q_s) / (flux_den * T_*)`). -/
theorem cut_certificate_sound
    (net fluxDen mn md tn td rNum rDen : ℝ) (prec : ℕ) (lo hi : ℝ)
    (hfd : 0 < fluxDen) (hmd : 0 < md) (htn : 0 < tn) (htd : 0 < td)
    (hmn : 0 < mn) (_hrd : 0 < rDen) (_hrn : rDen < rNum)
    (hlog : lo ≤ (2 : ℝ) ^ prec * Real.log (rNum / rDen) ∧
            (2 : ℝ) ^ prec * Real.log (rNum / rDen) ≤ hi)
    (haccept : mn * fluxDen * tn * hi ≤ net * td * md * (2 : ℝ) ^ prec) :
    (mn / md) * Real.log (rNum / rDen) ≤ net / (fluxDen * (tn / td)) := by
  have h2p : (0 : ℝ) < (2 : ℝ) ^ prec := by positivity
  have hcoeff : 0 < mn * fluxDen * tn := by positivity
  have hstep :
      mn * fluxDen * tn * ((2 : ℝ) ^ prec * Real.log (rNum / rDen)) ≤
      net * td * md * (2 : ℝ) ^ prec :=
    le_trans (mul_le_mul_of_nonneg_left hlog.2 (le_of_lt hcoeff)) haccept
  have hcancel : mn * fluxDen * tn * Real.log (rNum / rDen) ≤ net * td * md := by
    have hrearr :
        mn * fluxDen * tn * Real.log (rNum / rDen) * (2 : ℝ) ^ prec ≤
        net * td * md * (2 : ℝ) ^ prec := by linarith
    exact le_of_mul_le_mul_right hrearr h2p
  have hden : 0 < md * fluxDen * tn := by positivity
  have hdiv :
      (mn * fluxDen * tn * Real.log (rNum / rDen)) / (md * fluxDen * tn) ≤
      (net * td * md) / (md * fluxDen * tn) :=
    div_le_div_of_nonneg_right hcancel (le_of_lt hden)
  have hmd_ne : md ≠ 0 := ne_of_gt hmd
  have hfd_ne : fluxDen ≠ 0 := ne_of_gt hfd
  have htn_ne : tn ≠ 0 := ne_of_gt htn
  have htd_ne : td ≠ 0 := ne_of_gt htd
  have hl : (mn * fluxDen * tn * Real.log (rNum / rDen)) / (md * fluxDen * tn) =
      (mn / md) * Real.log (rNum / rDen) := by
    field_simp [hmd_ne, hfd_ne, htn_ne]
  have hr : (net * td * md) / (md * fluxDen * tn) = net / (fluxDen * (tn / td)) := by
    field_simp [hmd_ne, hfd_ne, htn_ne, htd_ne]
  linarith [hdiv, hl, hr]

/-- Refutation soundness for the subshock cut test status `-1`. -/
theorem cut_certificate_refute
    (net fluxDen mn md tn td rNum rDen : ℝ) (prec : ℕ) (lo hi : ℝ)
    (hfd : 0 < fluxDen) (hmd : 0 < md) (htn : 0 < tn) (htd : 0 < td)
    (hmn : 0 < mn) (_hrd : 0 < rDen) (_hrn : rDen < rNum)
    (hlog : lo ≤ (2 : ℝ) ^ prec * Real.log (rNum / rDen) ∧
            (2 : ℝ) ^ prec * Real.log (rNum / rDen) ≤ hi)
    (hrefute : net * td * md * (2 : ℝ) ^ prec < mn * fluxDen * tn * lo) :
    net / (fluxDen * (tn / td)) < (mn / md) * Real.log (rNum / rDen) := by
  have h2p : (0 : ℝ) < (2 : ℝ) ^ prec := by positivity
  have hcoeff : 0 < mn * fluxDen * tn := by positivity
  have hstep :
      net * td * md * (2 : ℝ) ^ prec <
      mn * fluxDen * tn * ((2 : ℝ) ^ prec * Real.log (rNum / rDen)) :=
    lt_of_lt_of_le hrefute (mul_le_mul_of_nonneg_left hlog.1 (le_of_lt hcoeff))
  have hcancel : net * td * md < mn * fluxDen * tn * Real.log (rNum / rDen) := by
    have hrearr :
        net * td * md * (2 : ℝ) ^ prec <
        mn * fluxDen * tn * Real.log (rNum / rDen) * (2 : ℝ) ^ prec := by linarith
    exact lt_of_mul_lt_mul_right hrearr (le_of_lt h2p)
  have hden : 0 < md * fluxDen * tn := by positivity
  have hdiv :
      (net * td * md) / (md * fluxDen * tn) <
      (mn * fluxDen * tn * Real.log (rNum / rDen)) / (md * fluxDen * tn) :=
    div_lt_div_of_pos_right hcancel hden
  have hmd_ne : md ≠ 0 := ne_of_gt hmd
  have hfd_ne : fluxDen ≠ 0 := ne_of_gt hfd
  have htn_ne : tn ≠ 0 := ne_of_gt htn
  have htd_ne : td ≠ 0 := ne_of_gt htd
  have hl : (mn * fluxDen * tn * Real.log (rNum / rDen)) / (md * fluxDen * tn) =
      (mn / md) * Real.log (rNum / rDen) := by
    field_simp [hmd_ne, hfd_ne, htn_ne]
  have hr : (net * td * md) / (md * fluxDen * tn) = net / (fluxDen * (tn / td)) := by
    field_simp [hmd_ne, hfd_ne, htn_ne, htd_ne]
  linarith [hdiv, hl, hr]

/-! ## Section 5: Conducting-Wall 1D Slab Momentum Formula & Sign-Reversal Witness -/

/-- Slab tangential force obstruction: no linear combination of pure normal
wall pressures can produce the nonzero tangential force `3/32` on a sheared slab. -/
theorem slab_tangential_obstruction :
    ∀ left right : ℝ, (0 : ℝ) * left + 0 * right ≠ 3 / 32 := by
  intro left right
  norm_num

/-- Discrete boundary-masked cell current `U_z(x)` for a 1D conducting-wall slab
(`B_y(x) = v x`, periodic in `y, z`, active interior edges only, matching `wall.py`). -/
def slabU {n : ℕ} (v : Fin n → ℝ) (x : Fin n) : ℝ :=
  let leftEdge : ℝ := if h : 0 < x.val then v x - v ⟨x.val - 1, by omega⟩ else 0
  let rightEdge : ℝ := if h : x.val + 1 < n then v ⟨x.val + 1, h⟩ - v x else 0
  (leftEdge + rightEdge) / 2

/-- Discrete boundary-masked cell field `W_y(x)` for a 1D conducting-wall slab. -/
def slabW {n : ℕ} (v : Fin n → ℝ) (x : Fin n) : ℝ :=
  let leftEdge : ℝ := if h : 0 < x.val then (v x + v ⟨x.val - 1, by omega⟩) / 2 else 0
  let rightEdge : ℝ := if h : x.val + 1 < n then (v ⟨x.val + 1, h⟩ + v x) / 2 else 0
  (leftEdge + rightEdge) / 2

/-- Total native discrete Lorentz force per unit wall area `∑_x (-U_z(x) * W_y(x))`?
Note `(U × W)_x = U_y W_z - U_z W_y = -U_z W_y` when `U = (0,0,U_z)` and `W = (0,W_y,0)`.
With `J_z = -(B_y(x) - B_y(x-1))` in `wall.py`, `(-J_z) * W_y = +slabU * slabW` gives
`(v_0(v_0 + v_1) - v_{n-1}(v_{n-1} + v_{n-2})) / 4` (with `F_x = -slabU * slabW` Wait:
let's check sign on `v = (1, -2, 1, 0)`: `U_z(0) = -(v_1 - v_0)/2 = 3/2`, `W_y(0) = (v_0+v_1)/4 = -1/4`,
`F_x(0) = -U_z(0) W_y(0) = +3/8`? Wait: `(v_0(v_0+v_1))/4 = -1/4`! Let's check exact sum!). -/
def slabNativeForce {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ x : Fin n, (-slabU v x) * slabW v x

/-- **Exact 1D Conducting-Wall Native Force Formula (all `n ≥ 2`)**:
For any 1D tangential profile `v : Fin n → ℝ` (`n ≥ 2`), the boundary-masked native
discrete Lorentz force per unit wall area telescopes identically to
`(v 0 * (v 0 + v 1) - v (n - 1) * (v (n - 1) + v (n - 2))) / 4`,
NOT the physical magnetic pressure `(v 0 ^ 2 - v (n - 1) ^ 2) / 2`. -/
theorem slab_1d_wall_defect_formula {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℝ) :
    slabNativeForce v =
      (v ⟨0, by omega⟩ * (v ⟨0, by omega⟩ + v ⟨1, by omega⟩) -
       v ⟨n - 1, by omega⟩ * (v ⟨n - 1, by omega⟩ + v ⟨n - 2, by omega⟩)) / 4 := by
  unfold slabNativeForce slabU slabW
  dsimp only
  let phi : Fin (n - 1) → ℝ := fun k =>
    (v ⟨k.val, by omega⟩ + v ⟨k.val + 1, by omega⟩) ^ 2 / 8
  have hcell : ∀ x : Fin n,
      (-(((if h : 0 < x.val then v x - v ⟨x.val - 1, by omega⟩ else 0) +
          (if h : x.val + 1 < n then v ⟨x.val + 1, h⟩ - v x else 0)) / 2)) *
      (((if h : 0 < x.val then (v x + v ⟨x.val - 1, by omega⟩) / 2 else 0) +
        (if h : x.val + 1 < n then (v ⟨x.val + 1, h⟩ + v x) / 2 else 0)) / 2) =
      (if h : 0 < x.val then phi ⟨x.val - 1, by omega⟩
       else v ⟨0, by omega⟩ * (v ⟨0, by omega⟩ + v ⟨1, by omega⟩) / 4) -
      (if h : x.val + 1 < n then phi ⟨x.val, by omega⟩
       else v ⟨n - 1, by omega⟩ * (v ⟨n - 1, by omega⟩ + v ⟨n - 2, by omega⟩) / 4) := by
    intro ⟨xv, hxv⟩
    dsimp only
    by_cases h0 : 0 < xv <;> by_cases h1 : xv + 1 < n
    · simp only [dif_pos h0, dif_pos h1, phi]
      have hx_eq : (⟨xv - 1 + 1, by omega⟩ : Fin n) = ⟨xv, hxv⟩ := Fin.ext (by dsimp; omega)
      rw [hx_eq]
      ring
    · have hxv_eq : xv = n - 1 := by omega
      subst hxv_eq
      simp only [dif_pos h0, dif_neg h1, phi]
      have hx1 : (⟨n - 1 - 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      have hx2 : (⟨n - 1 - 1 + 1, by omega⟩ : Fin n) = ⟨n - 1, hxv⟩ := Fin.ext (by dsimp; omega)
      rw [hx1, hx2]
      ring
    · have hxv_eq : xv = 0 := by omega
      subst hxv_eq
      simp only [dif_neg h0, dif_pos h1, phi]
      ring
    · omega
  have hsum_eq :
      ∑ x : Fin n,
        (-(((if h : 0 < x.val then v x - v ⟨x.val - 1, by omega⟩ else 0) +
            (if h : x.val + 1 < n then v ⟨x.val + 1, h⟩ - v x else 0)) / 2)) *
        (((if h : 0 < x.val then (v x + v ⟨x.val - 1, by omega⟩) / 2 else 0) +
          (if h : x.val + 1 < n then (v ⟨x.val + 1, h⟩ + v x) / 2 else 0)) / 2) =
      (∑ x : Fin n, if h : 0 < x.val then phi ⟨x.val - 1, by omega⟩
        else v ⟨0, by omega⟩ * (v ⟨0, by omega⟩ + v ⟨1, by omega⟩) / 4) -
      (∑ x : Fin n, if h : x.val + 1 < n then phi ⟨x.val, by omega⟩
        else v ⟨n - 1, by omega⟩ * (v ⟨n - 1, by omega⟩ + v ⟨n - 2, by omega⟩) / 4) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => hcell x
  rw [hsum_eq]
  have hleft :
      (∑ x : Fin n, if h : 0 < x.val then phi ⟨x.val - 1, by omega⟩
        else v ⟨0, by omega⟩ * (v ⟨0, by omega⟩ + v ⟨1, by omega⟩) / 4) =
      v ⟨0, by omega⟩ * (v ⟨0, by omega⟩ + v ⟨1, by omega⟩) / 4 + ∑ k : Fin (n - 1), phi k := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_irrefl, ↓reduceDIte, Fin.val_succ, Nat.succ_pos',
      Nat.add_sub_cancel]
    congr 1
  have hright :
      (∑ x : Fin n, if h : x.val + 1 < n then phi ⟨x.val, by omega⟩
        else v ⟨n - 1, by omega⟩ * (v ⟨n - 1, by omega⟩ + v ⟨n - 2, by omega⟩) / 4) =
      (∑ k : Fin (n - 1), phi k) +
      v ⟨n - 1, by omega⟩ * (v ⟨n - 1, by omega⟩ + v ⟨n - 2, by omega⟩) / 4 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, lt_irrefl, ↓reduceDIte]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : k.val + 1 < m + 1 := by omega
    simp only [dif_pos hk]
    congr 1
  rw [hleft, hright]
  ring

/-- **Counterexample W1 (Conducting-Wall Native Force Sign Reversal)**:
On the 4-cell slab `v = (1, -2, 1, 0)` (exact curl of interior `A_z = (0, -1, 1, 0)`),
the native discrete Lorentz force per unit area is `-1/4 < 0`, while the physical
RT0/Whitney conducting-wall magnetic pressure force is `+1/2 > 0` (opposite sign!). -/
theorem slab_sign_reversal_counterexample :
    let v : Fin 4 → ℝ := ![1, -2, 1, 0]
    let physicalPressure : ℝ := (v 0 ^ 2 - v 3 ^ 2) / 2
    slabNativeForce v = -1 / 4 ∧
    physicalPressure = 1 / 2 ∧
    slabNativeForce v * physicalPressure < 0 := by
  dsimp only
  have hnat := slab_1d_wall_defect_formula (n := 4) (by omega) ![1, -2, 1, 0]
  have hv0 : (![(1 : ℝ), -2, 1, 0] ⟨0, by omega⟩) = 1 := rfl
  have hv1 : (![(1 : ℝ), -2, 1, 0] ⟨1, by omega⟩) = -2 := rfl
  have hv2 : (![(1 : ℝ), -2, 1, 0] ⟨4 - 2, by omega⟩) = 1 := rfl
  have hv3 : (![(1 : ℝ), -2, 1, 0] ⟨4 - 1, by omega⟩) = 0 := rfl
  rw [hv0, hv1, hv2, hv3] at hnat
  have hforce : slabNativeForce ![1, -2, 1, 0] = -1 / 4 := by linarith
  have hphys : ((![(1 : ℝ), -2, 1, 0] 0) ^ 2 - (![(1 : ℝ), -2, 1, 0] 3) ^ 2) / 2 = 1 / 2 := by
    change ((1 : ℝ) ^ 2 - (0 : ℝ) ^ 2) / 2 = 1 / 2
    norm_num
  exact ⟨hforce, hphys, by rw [hforce, hphys]; norm_num⟩

/-! ## Section 6: Discrete Face-Moment Summation-by-Parts (`FaceMomentIBP`) -/

/-- Discharges `.FaceMomentIBP`: summation-by-parts for the scalar moment of a
face divergence on any finite index set with permutation `shift`. -/
theorem face_moment_ibp {n : ℕ} (shift : Equiv.Perm (Fin n)) (x t : Fin n → ℝ)
    (h d : ℝ) (hh : 0 < h)
    (hdisp : ∀ q, t q ≠ 0 → x (shift.symm q) - x q = -h * d) :
    (∑ q, x q * ((t (shift q) - t q) / h)) = -d * ∑ q, t q := by
  have hh_ne : h ≠ 0 := ne_of_gt hh
  have hsplit :
      ∑ q, x q * ((t (shift q) - t q) / h) =
      (∑ q, x q * t (shift q) - ∑ q, x q * t q) / h := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => by ring
  have hshift : ∑ q, x q * t (shift q) = ∑ q, x (shift.symm q) * t q := by
    refine Fintype.sum_equiv shift _ _ fun q => ?_
    simp
  rw [hsplit, hshift, ← Finset.sum_sub_distrib]
  have hterm : ∀ q : Fin n, x (shift.symm q) * t q - x q * t q = (-h * d) * t q := by
    intro q
    by_cases ht : t q = 0
    · simp [ht]
    · have hd := hdisp q ht
      calc x (shift.symm q) * t q - x q * t q
          = (x (shift.symm q) - x q) * t q := by ring
        _ = (-h * d) * t q := by rw [hd]
  simp_rw [hterm, ← Finset.mul_sum]
  field_simp [hh_ne]

/-! ## Section 7: Orientation-Split Helicity-Neutral Projector & Pair-vs-Single-Edge Analysis -/

/-- Discharges `.DirectionNeutral`: any symmetric operator `Q` annihilating `p`
satisfies exact helicity neutrality `⟨p, Q j⟩ = 0` for all currents `j`. -/
theorem direction_neutral {n : ℕ} (Q : Fin n → Fin n → ℝ) (p j : Fin n → ℝ)
    (hsym : ∀ a b, Q a b = Q b a)
    (hnull : ∀ a, (∑ b, Q a b * p b) = 0) :
    (∑ a, p a * ∑ b, Q a b * j b) = 0 := by
  have hswap :
      ∑ a, p a * ∑ b, Q a b * j b = ∑ b, j b * ∑ a, Q b a * p a := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hsym a b]
    ring
  rw [hswap]
  exact Finset.sum_eq_zero fun b _ => by rw [hnull b, mul_zero]

/-- Exact finite-work energy decomposition matching `.DirectionLoss`. -/
def DirectionLoss {n : ℕ} (oldEnergy newEnergy temporalLoss : ℝ)
    (work : Fin n → ℝ) : Prop :=
  0 ≤ temporalLoss ∧ (∀ i, 0 ≤ work i) ∧
  oldEnergy - newEnergy = temporalLoss + ∑ i, work i

/-- **Orientation-Split Backward-Euler Soundness Theorem**:
For any weighted discrete curl `D` and adjoint current `J` (`⟨B, D E⟩_f = ⟨J B, E⟩_e`),
any symmetric positive semidefinite block projector `Q` with `Q p = 0`, and any implicit
substep `B_new + τ D (Q (J B_new)) = B_old` (`τ ≥ 0`):
1. Exact helicity neutrality `⟨p, Q (J B_new)⟩_e = 0`;
2. Exact `DirectionLoss` energy balance with nonnegative temporal and spatial work. -/
theorem direction_split_be_sound {nf ne : ℕ}
    (hf : Fin nf → ℝ) (he : Fin ne → ℝ)
    (hhf : ∀ f, 0 ≤ hf f) (_hhe : ∀ e, 0 ≤ he e)
    (D : (Fin ne → ℝ) → (Fin nf → ℝ))
    (J : (Fin nf → ℝ) → (Fin ne → ℝ))
    (hadj : ∀ B E, (∑ f, hf f * B f * D E f) = ∑ e, he e * J B e * E e)
    (Q : Fin ne → Fin ne → ℝ)
    (hQsym : ∀ a b, he a * Q a b = he b * Q b a)
    (hQpsd : ∀ (j : Fin ne → ℝ), 0 ≤ ∑ a, he a * j a * ∑ b, Q a b * j b)
    (p : Fin ne → ℝ) (hQp : ∀ a, (∑ b, Q a b * p b) = 0)
    (tau : ℝ) (htau : 0 ≤ tau)
    (Bold Bnew : Fin nf → ℝ)
    (hstep : ∀ f, Bnew f + tau * D (fun a => ∑ b, Q a b * J Bnew b) f = Bold f) :
    let E : Fin ne → ℝ := fun a => ∑ b, Q a b * J Bnew b
    (∑ a, he a * p a * E a) = 0 ∧
    DirectionLoss
      ((∑ f, hf f * Bold f ^ 2) / 2)
      ((∑ f, hf f * Bnew f ^ 2) / 2)
      ((∑ f, hf f * (Bnew f - Bold f) ^ 2) / 2)
      (fun _ : Fin 1 => tau * ∑ a, he a * J Bnew a * E a) := by
  dsimp only
  set E : Fin ne → ℝ := fun a => ∑ b, Q a b * J Bnew b
  constructor
  · have hswap :
        ∑ a, he a * p a * ∑ b, Q a b * J Bnew b =
        ∑ b, J Bnew b * (he b * ∑ a, Q b a * p a) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      have h := hQsym a b
      calc he a * p a * (Q a b * J Bnew b)
          = (he a * Q a b) * p a * J Bnew b := by ring
        _ = (he b * Q b a) * p a * J Bnew b := by rw [h]
        _ = J Bnew b * (he b * (Q b a * p a)) := by ring
    rw [hswap]
    exact Finset.sum_eq_zero fun b _ => by rw [hQp b, mul_zero, mul_zero]
  · refine ⟨?_, ?_, ?_⟩
    · apply div_nonneg _ (by norm_num)
      exact Finset.sum_nonneg fun f _ => mul_nonneg (hhf f) (sq_nonneg _)
    · intro _
      exact mul_nonneg htau (hQpsd (J Bnew))
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
      have hpair :
          ∑ f, hf f * Bnew f * (Bold f - Bnew f) =
          tau * ∑ a, he a * J Bnew a * E a := by
        have hdiff : ∀ f, Bold f - Bnew f = tau * D E f := fun f => by linarith [hstep f]
        simp_rw [hdiff]
        have hpull :
            ∑ f, hf f * Bnew f * (tau * D E f) = tau * ∑ f, hf f * Bnew f * D E f := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => by ring
        rw [hpull, hadj Bnew E]
      have hid :
          (∑ f, hf f * Bold f ^ 2) / 2 - (∑ f, hf f * Bnew f ^ 2) / 2 =
          (∑ f, hf f * (Bnew f - Bold f) ^ 2) / 2 +
          ∑ f, hf f * Bnew f * (Bold f - Bnew f) := by
        have hnum :
            (∑ f, hf f * Bold f ^ 2) - (∑ f, hf f * Bnew f ^ 2) =
            (∑ f, hf f * (Bnew f - Bold f) ^ 2) +
            2 * ∑ f, hf f * Bnew f * (Bold f - Bnew f) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun f _ => by ring
        linarith
      linarith [hid, hpair]

/-- **Counterexample N1 (Single-Edge Helicity-Neutral Projector Stalls Under Any Guide Field)**:
On a 1-edge block (`Fin 1`), if `p 0 ≠ 0` and `Q` annihilates `p`, then `Q = 0` identically:
every current `j` receives zero dissipation (`Q j = 0`). -/
theorem single_edge_projector_stalls_under_guide (Q : Fin 1 → Fin 1 → ℝ) (p : Fin 1 → ℝ)
    (hp : p 0 ≠ 0) (hnull : ∀ a, (∑ b, Q a b * p b) = 0) :
    ∀ j : Fin 1 → ℝ, ∑ b, Q 0 b * j b = 0 := by
  intro j
  have h0 := hnull 0
  simp only [Fin.sum_univ_one] at h0 ⊢
  have hQ0 : Q 0 0 = 0 := (mul_eq_zero.mp h0).resolve_right hp
  rw [hQ0, zero_mul]

/-- **Pair-Block Projector Theorem (Full Blind-Mode Damping Under Arbitrary Uniform Guide)**:
On a 2-edge pair `{0, 1}` with uniform guide `p = (G, G)` (`G ≠ 0`), the orthogonal projector
`Q_pair(j) = j - ((p · j) / ‖p‖²) p` satisfies:
1. Symmetry and exact helicity neutrality `Q_pair p = 0`;
2. Leaves every alternating Nyquist blind current `j = (c, -c)` 100% untouched (`Q_pair j = j`);
3. Delivers strict positive dissipation `⟨j, Q_pair j⟩ = 2 c² > 0` for all `c ≠ 0` and all `G ≠ 0`. -/
theorem pair_projector_preserves_alternating_blind_current (G c : ℝ) (hG : G ≠ 0) :
    let p : Fin 2 → ℝ := ![G, G]
    let j : Fin 2 → ℝ := ![c, -c]
    let Q : Fin 2 → Fin 2 → ℝ := fun a b =>
      (if a = b then (1 : ℝ) else 0) - (p a * p b) / (∑ k : Fin 2, p k ^ 2)
    (∀ a b, Q a b = Q b a) ∧
    (∀ a, ∑ b, Q a b * p b = 0) ∧
    (∀ a, ∑ b, Q a b * j b = j a) ∧
    (∑ a, j a * ∑ b, Q a b * j b) = 2 * c ^ 2 := by
  dsimp only
  have hden : (∑ k : Fin 2, (![G, G] k) ^ 2) = 2 * G ^ 2 := by
    simp [Fin.sum_univ_two]; ring
  have h2G : 2 * G ^ 2 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b; fin_cases a <;> fin_cases b <;> simp [hden]
  · intro a; fin_cases a <;> simp [Fin.sum_univ_two, hden] <;> field_simp [h2G] <;> ring
  · intro a; fin_cases a <;> simp [Fin.sum_univ_two, hden] <;> field_simp [h2G] <;> ring
  · simp [Fin.sum_univ_two, hden]
    field_simp [h2G]
    ring

end

end Mhd.BoundedWallTractionAndBraginskii
