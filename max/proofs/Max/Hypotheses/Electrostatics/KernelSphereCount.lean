import Max.Hypotheses.Electrostatics.KernelSphereEnergy
import Max.Hypotheses.Electrostatics.KernelSphereWord
import Max.Hypotheses.Electrostatics.KernelSupport

/-! # Radius-uniform counts for finite represented rules

The squared projection kernel controls the outer density. Complex rotation
words then control the reflected moments of every joint witness.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

open MeasureTheory Module SphereEnergy

set_option autoImplicit false
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {j m n q L : ℕ} {f g : V → ℝ}

private theorem orth_lt (hf : HarmonicLayer n f) (hg : HarmonicLayer m g) (lt : n < m) :
    Band.pair f g = 0 := by
  cases m with
  | zero => omega
  | succ m =>
    rw [Band.pair_comm]
    exact (show Band.Layer m g from hg).2 f (mono (by omega) hf.mem)

private theorem bounded_norm (dim : finrank ℝ V = 3) (hf : f ∈ space V n)
    (bound : ∀ z, ‖z‖ = 1 → 0 ≤ f z ∧ f z ≤ 1) : ‖restrict hf‖ ≤ 1 := by
  obtain ⟨_, _, p, _, unit, _, _, w, pos, mass, rule⟩ :=
    exists_area_quadrature (Rotation.basis dim) 0 (n+n)
  apply le_of_sq_le_sq _ zero_le_one
  rw [← real_inner_self_eq_norm_sq, inner_restrict, Band.pair, one_pow]
  change (⨍ x, (f*f) x.val ∂(volume : Measure V).toSphere) ≤ 1
  rw [← rule _ (mul_mem hf hf), ← mass]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨lo, hi⟩ := bound _ (unit i)
  exact mul_le_of_le_one_right (pos i).le (mul_le_one₀ hi lo hi)

/-- Transpose the multiplier before using Cauchy-Schwarz. The two products
may have different ambient degrees, but the area pairings agree. -/
private theorem pair_product (dim : finrank ℝ V = 3) {d : ℕ} {F Q : V → ℝ}
    (hF : F ∈ space V d) (hQ : Q ∈ space V d)
    (bQ : ∀ z, ‖z‖ = 1 → 0 ≤ Q z ∧ Q z ≤ 1)
    (u : restrictions V L) (h : F*Q ∈ space V L) :
    |inner ℝ u (restrict h)| ≤ ‖product (restrict hF) u‖ := by
  have eq : inner ℝ u (restrict h) =
      inner ℝ (product (restrict hF) u) (up (Nat.le_add_right d L) (restrict hQ)) := by
    obtain ⟨_, a, ha, rfl⟩ := u
    change Band.pair a (F*Q) = Band.pair (F*a) Q
    simp only [Band.pair, Pi.mul_apply, mul_assoc, mul_left_comm]
  rw [eq]
  apply (abs_real_inner_le_norm _ _).trans
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact bounded_norm dim (mono (Nat.le_add_right d L) hQ) bQ

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : κ → UnitNode V} {y : ι → UnitNode V} {w : κ → ℝ} {v : ι → ℝ}
  {T : (V → ℝ) →ₗ[ℝ] (V → ℝ)} {t : ℝ}

/-- Derive both estimates required by the count reduction from the rule.
No positive lower bound on t is needed. -/
theorem sphere_estimates (dim : finrank ℝ V = 3)
    (rad : Radial T (Real.exp (-t)) m) (layers : Multipliers T (Real.exp (-t)) (2*m))
    (rule : Rule x y w v T (2*m)) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (scale : 2^17*q ≤ m) : LayerEstimates x y w m q t := by
  intro F hF Q hQ bF bQ zF _ g hg sum
  let L := m/2
  have hL : 4*q ≤ L := by unfold L; omega
  obtain ⟨h, hh, low, rep, small⟩ :=
    sphere_energy dim rad layers rule hw hv (L := L) (by unfold L; omega) hF bF zF
  let mem (i : Fin (4*q+1)) : g i ∈ space V L := mono (by omega) (hg i).mem
  let G (i : Fin (4*q+1)) := restrict (mem i)
  have hp : F*Q ∈ space V L := mono (by omega) (mul_mem hF hQ)
  have total : ∑ i, G i = restrict hp := by
    apply Subtype.ext
    funext z
    rw [Submodule.coe_sum, Finset.sum_apply]
    change ∑ i, g i z.val = (F*Q) z.val
    rw [← Finset.sum_apply, sum]
  have eq : (fun i => evaluate x w (g i)) = fun i => inner ℝ (restrict hh) (G i) :=
    funext fun i => (rep _ (mem i)).symm
  rw [eq]
  rw [← norm_restrict hh] at low
  constructor
  · apply pairing_energy _ low
    · rw [total]
      apply bounded_norm dim hp
      intro z hz
      exact ⟨mul_nonneg (bF z hz).1 (bQ z hz).1,
        mul_le_one₀ (bF z hz).2 (bQ z hz).1 (bQ z hz).2⟩
    · intro i j ne
      change Band.pair (g i) (g j) = 0
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact orth_lt (hg i) (hg j) lt
      · rw [Band.pair_comm]; exact orth_lt (hg j) (hg i) gt
  intro k hk budget
  have pos : 0 < t * (L : ℝ) := lt_of_lt_of_le (by positivity) budget
  have ht := pos_of_mul_pos_left pos (Nat.cast_nonneg _)
  have hpos : 0 < L := by exact_mod_cast pos_of_mul_pos_right pos ht.le
  let A (i : Fin 4) := (generator dim L i).toLinearMap
  apply power_bound (X := A) (L := L) (fun i => generator_eigen dim (hg i) (mem i)) ht
  intro l hl
  rw [total]
  apply (pair_product dim hF hQ bQ _ hp).trans
  rw [← norm_restrict (mul_mem hF hh)] at small
  have estimate := weighted_word dim ht (show q+q+3 ≤ 3*L by omega)
    (restrict hF) (restrict hh) (fun z => bF _ z.property) low small l (by omega)
  rw [hl] at estimate
  exact estimate

variable {r : ℝ}

/-- Count distinct active inner directions and the independent outer
evaluations at the smaller degree. The constant is uniform over 0 < r ≤ 1. -/
theorem sphere_rank_bound_at_cutoff (dim : finrank ℝ V = 3) (rad : Radial T r m)
    (layers : Multipliers T r (2*m)) (rule : Rule x y w v T (2*m))
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (mass : 0 < ∑ i, v i) :
    (m/2^17+1)^2 < 2 * (sampleRank (fun i : Band.support x w => i.val) (m/2^17) +
      (Band.support y v).card) := by
  obtain ⟨ne, a, b, ha, hb, merged⟩ := rule.active hw hv mass
  have eq : r = Real.exp (-(-Real.log r)) := by rw [neg_neg, Real.exp_log rad.radius.1]
  rw [eq] at rad layers
  have est := sphere_estimates dim rad layers merged (fun i => (ha i).le)
    (fun i => (hb i).le) (Nat.mul_div_le m (2^17))
  simpa only [Fintype.card_coe] using
    rank_bound_at_cutoff dim merged (fun i => (ha i).le) rad est

theorem sphere_rank_bound (dim : finrank ℝ V = 3) (rad : Radial T r m)
    (layers : Multipliers T r (2*m)) (rule : Rule x y w v T (2*m))
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (mass : 0 < ∑ i, v i) :
    (m+1)^2 < 2^35 * (sampleRank (fun i : Band.support x w => i.val) (m/2^17) +
      (Band.support y v).card) :=
  scale_rank_bound (sphere_rank_bound_at_cutoff dim rad layers rule hw hv mass)

/-- A low-degree annihilator on the active outer support forces quadratic
inner support. Its coefficients need no normalization. -/
theorem sphere_kernel_bound (dim : finrank ℝ V = 3) (rad : Radial T r m)
    (layers : Multipliers T r (2*m)) (rule : Rule x y w v T (2*m))
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (mass : 0 < ∑ i, v i)
    {p : V → ℝ} (hp : p ∈ space V j) (active : ¬ ∀ z, ‖z‖ = 1 → p z = 0)
    (zero : ∀ z ∈ Band.support x w, p z.val = 0) (low : 8*j ≤ m/2^17) :
    (m/2^17+1)^2 < 4*(Band.support y v).card := by
  obtain ⟨ne, a, b, ha, hb, merged⟩ := rule.active hw hv mass
  have eq : r = Real.exp (-(-Real.log r)) := by rw [neg_neg, Real.exp_log rad.radius.1]
  rw [eq] at rad layers
  have est := sphere_estimates dim rad layers merged (fun i => (ha i).le)
    (fun i => (hb i).le) (Nat.mul_div_le m (2^17))
  simpa only [Fintype.card_coe] using kernel_bound dim merged (fun i => (ha i).le)
    rad est hp active (fun i => zero _ i.property) low

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
