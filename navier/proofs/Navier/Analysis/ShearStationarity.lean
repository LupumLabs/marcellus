import Navier.Analysis.ShearNonlinear
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Constructing a stationary input by iterating the full adjoint

Work on a complete subset of the real energy sphere. The upper endpoint
estimate between trial paths and a lower estimate along each update
suffice for convergence. No continuity of the adjoint map, compactness of
the sphere or analytic extension in amplitude is needed.

For the shear problem the objective is real amplitude divided by ε,
the vector is the initial full adjoint, and the quadratic cost is εQ.
A weighted Fourier bound on the adjoint correction gives invariance
of the search set and a multiplier floor. The PDE still has to supply
the trial paths, their testing estimates and the correction bound.
-/

namespace Navier.Shear.Nonlinear

open Real Set Filter NormedSpace
open scoped InnerProductSpace Topology

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {D : Set H} {f : H → ℝ} {G : H → H} {m q : ℝ} {x y : H}

/-- The normalization uses the ambient vector, even if the search set
consists of regular inputs in a proper subspace. -/
structure RadialSearch (D : Set H) (f : H → ℝ) (G : H → H) (m q : ℝ) : Prop where
  complete : IsComplete D
  unit : ∀ x ∈ D, ‖x‖ = 1
  invariant : MapsTo (fun x => normalize (G x)) D D
  floor : ∀ x ∈ D, m ≤ ‖G x‖
  cost : 0 ≤ q
  margin : 2 * q < m
  upper : ∀ x ∈ D, ∀ y ∈ D,
    f y - f x ≤ ⟪G x, y - x⟫_ℝ + q * ‖y - x‖ ^ 2
  lower : ∀ x ∈ D, ⟪G x, normalize (G x) - x⟫_ℝ - q * ‖normalize (G x) - x‖ ^ 2 ≤
    f (normalize (G x)) - f x

namespace RadialSearch

variable (r : RadialSearch D f G m q)
include r

/-- Every change in direction pays for itself in objective value. -/
theorem gain (hx : x ∈ D) :
    (‖G x‖ / 2 - q) * ‖normalize (G x) - x‖ ^ 2 ≤ f (normalize (G x)) - f x := by
  have e := radial_deficit (r.unit _ (r.invariant hx)) x 1 ‖G x‖
  rw [one_smul, one_smul, norm_smul_normalize, r.unit x hx, norm_sub_rev,
    ← neg_sub (normalize (G x)), inner_neg_right] at e
  linarith only [e, r.lower x hx]

/-- A residual measured against any candidate multiplier controls all
competing values. This allows an approximate forward and backward solve
with a certified error in the full energy norm. -/
theorem residual (hx : x ∈ D) (hy : y ∈ D) (a : ℝ) :
    f y - f x + (a / 2 - q) * ‖y - x‖ ^ 2 ≤ ‖G x - a • x‖ * ‖y - x‖ := by
  have e := radial_deficit (r.unit x hx) y 1 a
  rw [one_smul, one_smul, r.unit y hy] at e
  have b := real_inner_le_norm (G x - a • x) (y - x)
  rw [inner_sub_left] at b
  linarith only [e, b, r.upper x hx y hy]

private theorem normalized (hx : x ∈ D) (hy : y ∈ D) :
    f y - f x + (‖G x‖ / 2 - q) * ‖y - x‖ ^ 2 ≤
      ‖G x‖ * ‖normalize (G x) - x‖ * ‖y - x‖ := by
  have e : G x - ‖G x‖ • x = ‖G x‖ • (normalize (G x) - x) := by
    rw [smul_sub, norm_smul_normalize]
  simpa only [e, norm_smul, Real.norm_eq_abs, abs_norm] using r.residual hx hy ‖G x‖

private theorem ratio (hx : x ∈ D) :
    (m / 2 - q) * ‖G x‖ ≤ m * (‖G x‖ / 2 - q) := by
  linarith only [mul_le_mul_of_nonneg_left (r.floor x hx) r.cost]

/-- One computable step controls the distance to *every* better point. -/
theorem distance (hx : x ∈ D) (hy : y ∈ D) (better : f x ≤ f y) :
    (m / 2 - q) * ‖y - x‖ ≤ m * ‖normalize (G x) - x‖ := by
  have hm : 0 < m := by linarith [r.cost, r.margin]
  have hc : 0 < m / 2 - q := by linarith [r.margin]
  by_cases h : y = x
  · rw [h, sub_self, norm_zero, mul_zero]
    positivity
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have ha : 0 < ‖G x‖ / 2 - q := by linarith [r.floor x hx, r.margin]
  apply le_of_mul_le_mul_right _ ha
  apply le_of_mul_le_mul_right _ hd
  linarith only [mul_le_mul_of_nonneg_right (r.ratio hx)
    (mul_nonneg (norm_nonneg (normalize (G x) - x)) hd.le),
    mul_le_mul_of_nonneg_left (r.normalized hx hy) hc.le, mul_le_mul_of_nonneg_left better hc.le]

/-- The remaining objective gap contracts by at least the fraction
`((m - 2*q) / m)^2` per step. No upper bound on the multipliers is assumed. -/
theorem progress (hx : x ∈ D) (hy : y ∈ D) :
    (m - 2 * q) ^ 2 * (f y - f x) ≤ m ^ 2 * (f (normalize (G x)) - f x) := by
  have hc : 0 < m / 2 - q := by linarith [r.margin]
  have ha : 0 < ‖G x‖ / 2 - q := by linarith [r.floor x hx, r.margin]
  have b := mul_le_mul_of_nonneg_right (r.ratio hx)
    (mul_nonneg (norm_nonneg (normalize (G x) - x)) (norm_nonneg (y - x)))
  linarith only [mul_le_mul_of_nonneg_left (r.gain hx) (sq_nonneg m),
    mul_le_mul_of_nonneg_left (r.normalized hx hy) (sq_nonneg (m - 2 * q)),
    mul_le_mul_of_nonneg_left b hc.le,
    mul_nonneg ha.le (sq_nonneg ((m - 2 * q) * ‖y - x‖ - m * ‖normalize (G x) - x‖))]

private theorem bounded (hx : x ∈ D) : BddAbove (f '' D) := by
  refine ⟨f x + ‖G x‖ * 2 + q * 2 ^ 2, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have d : ‖y - x‖ ≤ 2 := by
    simpa only [r.unit y hy, r.unit x hx, one_add_one_eq_two] using norm_sub_le y x
  linarith only [r.upper x hx y hy, real_inner_le_norm (G x) (y - x),
    mul_le_mul_of_nonneg_left d (norm_nonneg (G x)),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) d 2) r.cost]

/-- The entire orbit converges from any seed. Upper comparison at the
limit rules out a downward jump. No continuity of the update is used. -/
theorem converges (hx : x ∈ D) :
    ∃ h ∈ D, Tendsto (fun n : ℕ => (fun z => normalize (G z))^[n] x) atTop (𝓝 h) ∧
      IsGreatest (f '' D) (f h) ∧ G h = ‖G h‖ • h ∧ m ≤ ‖G h‖ := by
  let u : ℕ → H := fun n => (fun z => normalize (G z))^[n] x
  have mem (n : ℕ) : u n ∈ D := r.invariant.iterate n hx
  have step (n : ℕ) : u (n + 1) = normalize (G (u n)) := Function.iterate_succ_apply' _ _ _
  have hc : 0 < m / 2 - q := by linarith [r.margin]
  have hm : 0 < m := by linarith [r.cost, r.margin]
  have gain (n : ℕ) : (m / 2 - q) * ‖normalize (G (u n)) - u n‖ ^ 2 ≤
      f (u (n + 1)) - f (u n) := by
    rw [step]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith [r.floor _ (mem n)]) (sq_nonneg _))
      (r.gain (mem n))
  have mono : Monotone (fun n => f (u n)) := monotone_nat_of_le_succ fun n =>
    sub_nonneg.mp (le_trans (by positivity) (gain n))
  have bdd : BddAbove (range fun n => f (u n)) := (r.bounded hx).mono (by
    rintro _ ⟨n, rfl⟩
    exact ⟨u n, mem n, rfl⟩)
  have conv := tendsto_atTop_ciSup mono bdd
  have delta : Tendsto (fun n => f (u (n + 1)) - f (u n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using (conv.comp (tendsto_add_atTop_nat 1)).sub conv
  have near : ∀ δ > 0, ∃ N, ∀ y ∈ D, f (u N) ≤ f y → dist y (u N) < δ := by
    intro δ hδ
    obtain ⟨N, hN⟩ := (delta.eventually (gt_mem_nhds
      (show 0 < (m / 2 - q) * ((m / 2 - q) * δ / m) ^ 2 by positivity))).exists
    have small := lt_of_mul_lt_mul_left ((gain N).trans_lt hN) hc.le
    have d := (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp small
    refine ⟨N, fun y hy better => ?_⟩
    rw [dist_eq_norm]
    apply lt_of_mul_lt_mul_left _ hc.le
    exact (r.distance (mem N) hy better).trans_lt
      (by rw [mul_comm m]; exact (lt_div_iff₀ hm).mp d)
  have cauchy : CauchySeq u := by
    refine Metric.cauchySeq_iff'.mpr fun δ hδ => ?_
    obtain ⟨N, hN⟩ := near δ hδ
    exact ⟨N, fun n hn => hN _ (mem n) (mono hn)⟩
  obtain ⟨h, hh, lim⟩ := r.complete (map u atTop) cauchy
    (le_principal_iff.mpr (show ∀ᶠ n in atTop, u n ∈ D from Eventually.of_forall mem))
  change Tendsto u atTop (𝓝 h) at lim
  have top : (⨆ n, f (u n)) ≤ f h := by
    have diff := lim.sub (tendsto_const_nhds (x := h))
    have bound := le_of_tendsto_of_tendsto (conv.sub_const (f h))
      (((tendsto_const_nhds (x := G h)).inner (𝕜 := ℝ) diff).add
        ((diff.norm.pow 2).const_mul q)) (Eventually.of_forall fun n => r.upper _ hh _ (mem n))
    simpa using bound
  have win : IsGreatest (f '' D) (f h) := by
    refine ⟨⟨h, hh, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    by_contra! better
    have eq : y = h := by
      apply tendsto_nhds_unique _ lim
      refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
      obtain ⟨N, hN⟩ := near (δ / 2) (by positivity)
      have dy := hN y hy (((le_ciSup bdd N).trans top).trans better.le)
      filter_upwards [eventually_ge_atTop N] with n hn
      have dn := hN _ (mem n) (mono hn)
      linarith only [dist_triangle_right (u n) y (u N), dy, dn]
    exact better.ne (congrArg f eq.symm)
  have fixed : normalize (G h) = h := by
    have up := win.2 (mem_image_of_mem f (r.invariant hh))
    by_contra ne
    have d := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
    have a : 0 < ‖G h‖ / 2 - q := by linarith [r.floor h hh]
    exact (not_le_of_gt (by positivity)) ((r.gain hh).trans (sub_nonpos.mpr up))
  exact ⟨h, hh, lim, win,
    by simpa only [fixed] using (norm_smul_normalize (G h)).symm, r.floor h hh⟩

/-- A trial multiplier need not be the norm of the computed adjoint.
At an exact stationary input the right hand side vanishes, giving
uniqueness among all positive radial solutions in the search set. -/
theorem error (hx : x ∈ D) (hy : y ∈ D) (radial : G y = ‖G y‖ • y) (a : ℝ) :
    ((a + ‖G y‖) / 2 - 2 * q) * ‖y - x‖ ≤ ‖G x - a • x‖ := by
  by_cases h : y = x
  · rw [h, sub_self, norm_zero, mul_zero]
    exact norm_nonneg _
  have d := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have b := r.residual hy hx ‖G y‖
  rw [sub_eq_zero.mpr radial, norm_zero, norm_sub_rev] at b
  apply le_of_mul_le_mul_right _ d
  linarith only [b, r.residual hx hy a]

/-- Every starting point in the search set has the same limit. -/
theorem unique (hx : x ∈ D) (hy : y ∈ D)
    (rx : G x = ‖G x‖ • x) (ry : G y = ‖G y‖ • y) : x = y := by
  have b := r.error hx hy ry ‖G x‖
  rw [sub_eq_zero.mpr rx, norm_zero] at b
  by_contra ne
  have d := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ne))
  have c : 0 < (‖G x‖ + ‖G y‖) / 2 - 2 * q := by
    linarith only [r.margin, r.floor x hx, r.floor y hy]
  exact (not_le_of_gt (mul_pos c d)) b

/-- At the shear constants `q ≤ 0.003`, `m ≥ 0.12`, the distance to the
stationary input contracts even though no pairwise Lipschitz bound on
the update is assumed. -/
theorem rate (hx : x ∈ D) (hy : y ∈ D) (radial : G y = ‖G y‖ • y) (small : 40 * q ≤ m) :
    15 * ‖normalize (G x) - y‖ ≤ 4 * ‖x - y‖ := by
  let z := normalize (G x)
  have hz : z ∈ D := r.invariant hx
  have pair (w : H) (hw : w ∈ D) :
      ⟪G x, w - z⟫_ℝ = -(‖G x‖ / 2) * ‖z - w‖ ^ 2 := by
    have h := radial_deficit (r.unit z hz) w 1 ‖G x‖
    rw [one_smul, one_smul, r.unit w hw, norm_sub_rev,
      show ‖G x‖ • z = G x from norm_smul_normalize _] at h
    linarith only [h]
  have up := r.upper x hx y hy
  rw [← sub_sub_sub_cancel_right y x z, inner_sub_right, pair y hy, pair x hx,
    sub_sub_sub_cancel_right, norm_sub_rev y x] at up
  have lo := r.residual hy hz ‖G y‖
  rw [sub_eq_zero.mpr radial, norm_zero] at lo
  have tri : ‖z - x‖ ≤ ‖z - y‖ + ‖x - y‖ := by
    rw [norm_sub_rev x y]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have estimate : (m - q) * ‖z - y‖ ^ 2 ≤
      q * (‖x - y‖ ^ 2 + (‖z - y‖ + ‖x - y‖) ^ 2) := by
    have gain : (‖G x‖ / 2 - q) * ‖z - x‖ ^ 2 ≤ f z - f x := r.gain hx
    linarith only [up, lo, gain, mul_le_mul_of_nonneg_right (r.floor x hx) (sq_nonneg ‖z - y‖),
      mul_le_mul_of_nonneg_right (r.floor y hy) (sq_nonneg ‖z - y‖),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) tri 2) r.cost]
  have hm : 0 < m := by linarith [r.margin, r.cost]
  change 15 * ‖z - y‖ ≤ 4 * ‖x - y‖
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  apply le_of_mul_le_mul_left _ hm
  linarith only [estimate, mul_le_mul_of_nonneg_right small
    (show 0 ≤ ‖z - y‖ ^ 2 + ‖x - y‖ ^ 2 + (‖z - y‖ + ‖x - y‖) ^ 2 by positivity),
    mul_nonneg hm.le (sq_nonneg (4 * ‖z - y‖ - ‖x - y‖)),
    mul_nonneg hm.le (sq_nonneg ‖x - y‖)]

end RadialSearch

/-- Sharp failure of existence at equality. A constant objective with
inward adjoint on the full real unit sphere gives a two-cycle. Even the
absolute endpoint bound holds with equality. -/
theorem inward_cycle :
    ∃ D : Set ℝ, D.Nonempty ∧ IsComplete D ∧ (∀ x ∈ D, ‖x‖ = 1) ∧
      MapsTo (fun x : ℝ => NormedSpace.normalize (-x)) D D ∧
      (∀ x ∈ D, ‖-x‖ = 2 * (1 / 2 : ℝ) ∧ NormedSpace.normalize (-x) ≠ x) ∧
      ∀ x ∈ D, ∀ y ∈ D, |(0 - 0) - ⟪-x, y - x⟫_ℝ| = 1 / 2 * ‖y - x‖ ^ 2 := by
  refine ⟨{x : ℝ | ‖x‖ = 1}, ⟨1, norm_one⟩,
    (isClosed_eq continuous_norm continuous_const).isComplete, fun _ hx => hx, ?_, ?_, ?_⟩
  · intro x hx
    exact norm_normalize (neg_ne_zero.mpr (norm_ne_zero_iff.mp (show ‖x‖ ≠ 0 by
      rw [show ‖x‖ = 1 from hx]; norm_num)))
  · intro x hx
    change ‖x‖ = 1 at hx
    have h : ‖-x‖ = 1 := by rw [norm_neg, hx]
    rw [normalize_eq_self_of_norm_eq_one h, h]
    refine ⟨by norm_num, fun e => ?_⟩
    have : x = 0 := by linarith
    simp [this] at hx
  · intro x hx y hy
    have e := radial_deficit (show ‖x‖ = 1 from hx) y 1 (-1)
    rw [one_smul, one_smul, neg_one_smul, show ‖y‖ = 1 from hy] at e
    rw [sub_self, zero_sub, abs_neg, e, abs_of_nonneg (by norm_num; positivity)]
    ring

section Weighted

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The coefficients include the weights, for example
`(1 + |k|) • û(k)`. The closed subspace can encode streamwise independence.
Constants refer to the real construction at amplitude 12. -/
structure WeightedSeed (H ι V : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  space : Submodule ℝ H
  closed : IsClosed (space : Set H)
  coeff : ι → H →L[ℝ] V
  /-- A consequence of Parseval and weights at least one. -/
  energy : ∀ x ∈ space, ∀ c : ℝ,
    (∀ s : Finset ι, ∑ i ∈ s, ‖coeff i x‖ ^ 2 ≤ c) → ‖x‖ ^ 2 ≤ c
  seed : H
  member : seed ∈ space
  unit : ‖seed‖ = 1
  size : ∀ s : Finset ι, ∑ i ∈ s, ‖coeff i seed‖ ≤ 10

namespace WeightedSeed

variable (b : WeightedSeed H ι V)

/-- A radius-one neighborhood in the weighted sum norm, intersected
with the unit energy sphere. -/
def cap : Set H := {x | x ∈ b.space ∧ ‖x‖ = 1 ∧
  ∀ s : Finset ι, ∑ i ∈ s, ‖b.coeff i (x - b.seed)‖ ≤ 1}

theorem start : b.seed ∈ b.cap := ⟨b.member, b.unit, by simp⟩

/-- The regularity condition survives strong convergence in energy.
Only continuity of individual coefficients is needed. -/
theorem complete [CompleteSpace H] : IsComplete b.cap := by
  apply IsClosed.isComplete
  refine b.closed.inter ((isClosed_eq continuous_norm continuous_const).inter ?_)
  change IsClosed {x | ∀ s : Finset ι, ∑ i ∈ s, ‖b.coeff i (x - b.seed)‖ ≤ 1}
  simp only [setOf_forall]
  exact isClosed_iInter fun s => isClosed_le (by fun_prop) continuous_const

/-- Finite partial sums give genuine weighted summability, including at
the limit of the energy iteration. -/
theorem summable (hx : x ∈ b.cap) :
    Summable (fun i => ‖b.coeff i x‖) ∧ ∑' i, ‖b.coeff i x‖ ≤ 11 := by
  have bound (s : Finset ι) : ∑ i ∈ s, ‖b.coeff i x‖ ≤ 11 := by
    have e : ∑ i ∈ s, ‖b.coeff i x‖ ≤
        ∑ i ∈ s, (‖b.coeff i (x - b.seed)‖ + ‖b.coeff i b.seed‖) := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [← map_add, sub_add_cancel] using
        norm_add_le (b.coeff i (x - b.seed)) (b.coeff i b.seed)
    rw [Finset.sum_add_distrib] at e
    linarith only [e, b.size s, hx.2.2 s]
  have h := summable_of_sum_le (f := fun i => ‖b.coeff i x‖) (fun _ => norm_nonneg _) bound
  exact ⟨h, h.tsum_le_of_sum_le bound⟩

/-- Real normalization requires just a weighted correction bound at the
trial point. It needs no estimate for the difference of two adjoints. -/
theorem update {a ε : ℝ} {p : H} (hε : ε ≤ 1 / 10^9) (ha : 1 / 8 ≤ a)
    (hp : p ∈ b.space)
    (smooth : ∀ s : Finset ι, ∑ i ∈ s, ‖b.coeff i (p - a • b.seed)‖ ≤ 4125000 * ε) :
    normalize p ∈ b.cap ∧ 3 / 25 ≤ ‖p‖ := by
  have energy : ‖p - a • b.seed‖ ≤ 4125000 * ε := by
    apply (sq_le_sq₀ (norm_nonneg _) (by simpa using smooth ∅)).mp
    refine b.energy _ (b.space.sub_mem hp (b.space.smul_mem _ b.member)) _ fun s => ?_
    exact (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)).trans
      (pow_le_pow_left₀ (by positivity) (smooth s) 2)
  have err := (abs_norm_sub_norm_le p (a • b.seed)).trans energy
  rw [norm_smul, b.unit, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < a)] at err
  have floor : 3 / 25 ≤ ‖p‖ := by linarith [(abs_le.mp err).1]
  have pos : 0 < ‖p‖ := by linarith
  refine ⟨⟨b.space.smul_mem _ hp, norm_normalize (norm_pos_iff.mp pos), ?_⟩, floor⟩
  intro s
  apply le_of_mul_le_mul_left _ pos
  have e : ‖p‖ • (normalize p - b.seed) =
      (p - a • b.seed) + (a - ‖p‖) • b.seed := by
    rw [smul_sub, norm_smul_normalize, sub_smul, sub_add_sub_cancel]
  have bound : ‖p‖ * ∑ i ∈ s, ‖b.coeff i (normalize p - b.seed)‖ ≤
      ∑ i ∈ s, (‖b.coeff i (p - a • b.seed)‖ +
        |‖p‖ - a| * ‖b.coeff i b.seed‖) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    nth_rw 1 [← Real.norm_of_nonneg pos.le]
    rw [← norm_smul, ← map_smul, e, map_add, map_smul,
      ← abs_sub_comm a, ← Real.norm_eq_abs, ← norm_smul]
    exact norm_add_le _ _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at bound
  linarith only [bound, smooth s, mul_le_mul_of_nonneg_left (b.size s) (abs_nonneg (‖p‖ - a)),
    err, floor, hε]

end WeightedSeed
end Weighted

variable {S : Set (ℝ → H)} {C : H → ℂ} {W ψ : H → ℝ → H} {ε t : ℝ}

/-- A trial family only needs regular forward and backward paths for
inputs in the search set. Competitors still range over the full class. -/
structure TrialFamily (D : Set H) (S : Set (ℝ → H)) (C : H → ℂ) (ε t : ℝ)
    (W ψ : H → ℝ → H) : Prop where
  witness : ∀ x ∈ D, W x ∈ S
  initial : ∀ x ∈ D, W x 0 = ε • x
  terminal : ∀ x ∈ D, ∀ z, ⟪ψ x t, z⟫_ℝ = (C z).re
  align : ∀ v ∈ S, ∃ u ∈ S, ‖C (v t)‖ = (C (u t)).re
  ball : ∀ v ∈ S, ∃ k : H, v 0 = ε • k ∧ ‖k‖ ≤ 1
  compare : ∀ x ∈ D, ∀ v ∈ S,
    AdjointComparison v (W x) (ψ x) t (fun _ => 250) (fun s => Real.exp (11 * s))

namespace TrialFamily

/-- Conversion to unit inputs divides the physical stress by one
power of ε, leaving the small cost `3000000 * ε`. -/
theorem search (r : TrialFamily D S C ε t W ψ)
    (hε : ε ∈ Ioc (0 : ℝ) (1 / 10^9)) (ht : t ∈ Icc (0 : ℝ) 1)
    (complete : IsComplete D) (unit : ∀ x ∈ D, ‖x‖ = 1)
    (update : ∀ x ∈ D, normalize (ψ x 0) ∈ D ∧ 3 / 25 ≤ ‖ψ x 0‖) :
    RadialSearch D (fun x => (C (W x t)).re / ε) (fun x => ψ x 0) (3 / 25) (3000000 * ε) := by
  have pos := hε.1
  have stress (x : H) (hx : x ∈ D) (y : H) (hy : y ∈ D) :
      |(C (W y t)).re / ε - (C (W x t)).re / ε - ⟪ψ x 0, y - x⟫_ℝ| ≤
        3000000 * ε * ‖y - x‖ ^ 2 := by
    have e := (r.compare x hx _ (r.witness y hy)).uniform_abs ht
    rw [inner_sub_right, r.terminal x hx, r.terminal x hx, r.initial y hy, r.initial x hx,
      ← smul_sub, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at e
    apply le_of_mul_le_mul_left _ pos
    nth_rw 1 [← abs_of_pos pos]
    rw [← abs_mul, mul_sub, mul_sub, mul_div_cancel₀ _ pos.ne',
      mul_div_cancel₀ _ pos.ne']
    linarith only [e]
  refine ⟨complete, unit, fun x hx => (update x hx).1, fun x hx => (update x hx).2,
    by positivity, by linarith [hε.2], ?_, ?_⟩
  · exact fun x hx y hy => sub_le_iff_le_add'.mp (abs_le.mp (stress x hx y hy)).2
  · intro x hx
    linarith only [(abs_le.mp (stress x hx _ (update x hx).1)).1]

/-- Full-space radiality of the limit makes the existing global
calibration applicable without projecting any competitor. -/
theorem stationary (r : TrialFamily D S C ε t W ψ) (hx : x ∈ D)
    (s : RadialSearch D f (fun z => ψ z 0) m q) (hm : 1 / 16 ≤ m) :
    ∃ h ∈ D,
      Tendsto (fun n : ℕ => (fun z => normalize (ψ z 0))^[n] x) atTop (𝓝 h) ∧
      ψ h 0 = ‖ψ h 0‖ • h ∧ m ≤ ‖ψ h 0‖ ∧ Stationary S C ε t (W h) (ψ h) := by
  obtain ⟨h, hh, lim, _, radial, floor⟩ := s.converges hx
  refine ⟨h, hh, lim, radial, floor, r.witness h hh, r.terminal h hh, ?_,
    ⟨h, ‖ψ h 0‖, r.initial h hh, s.unit h hh, radial, hm.trans floor⟩,
    r.ball, r.compare h hh⟩
  intro v hv
  obtain ⟨u, hu, align⟩ := r.align v hv
  exact ⟨u, hu, by rw [r.terminal h hh, align]⟩

/-- It suffices to verify the backward correction separately at each
regular input. No Lipschitz estimate between distinct solves is assumed. -/
theorem weighted [CompleteSpace H] {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b : WeightedSeed H ι V} {a : ℝ} (r : TrialFamily b.cap S C ε t W ψ)
    (hε : ε ∈ Ioc (0 : ℝ) (1 / 10^9)) (ht : t ∈ Icc (0 : ℝ) 1) (ha : 1 / 8 ≤ a)
    (correction : ∀ x ∈ b.cap, ψ x 0 ∈ b.space ∧
      ∀ s : Finset ι, ∑ i ∈ s, ‖b.coeff i (ψ x 0 - a • b.seed)‖ ≤ 4125000 * ε) :
    ∃ h ∈ b.cap,
      Tendsto (fun n : ℕ => (fun z => normalize (ψ z 0))^[n] b.seed) atTop (𝓝 h) ∧
      ψ h 0 = ‖ψ h 0‖ • h ∧ 3 / 25 ≤ ‖ψ h 0‖ ∧
      Stationary S C ε t (W h) (ψ h) :=
  r.stationary b.start (r.search hε ht b.complete (fun _ hx => hx.2.1)
    (fun x hx => b.update hε.2 ha (correction x hx).1 (correction x hx).2)) (by norm_num)

end TrialFamily
end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.RadialSearch.gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.RadialSearch.gain

/-- info: 'Navier.Shear.Nonlinear.RadialSearch.residual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.RadialSearch.residual

/-- info: 'Navier.Shear.Nonlinear.RadialSearch.distance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.RadialSearch.distance

/-- info: 'Navier.Shear.Nonlinear.RadialSearch.progress' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.RadialSearch.progress

/-- info: 'Navier.Shear.Nonlinear.RadialSearch.converges' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.RadialSearch.converges

/-- info: 'Navier.Shear.Nonlinear.RadialSearch.error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.RadialSearch.error

/-- info: 'Navier.Shear.Nonlinear.RadialSearch.unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.RadialSearch.unique

/-- info: 'Navier.Shear.Nonlinear.RadialSearch.rate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.RadialSearch.rate

/-- info: 'Navier.Shear.Nonlinear.inward_cycle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.inward_cycle

/-- info: 'Navier.Shear.Nonlinear.WeightedSeed.complete' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.WeightedSeed.complete

/-- info: 'Navier.Shear.Nonlinear.WeightedSeed.summable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.WeightedSeed.summable

/-- info: 'Navier.Shear.Nonlinear.WeightedSeed.update' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.WeightedSeed.update

/-- info: 'Navier.Shear.Nonlinear.TrialFamily.search' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.TrialFamily.search

/-- info: 'Navier.Shear.Nonlinear.TrialFamily.stationary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.TrialFamily.stationary

/-- info: 'Navier.Shear.Nonlinear.TrialFamily.weighted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.TrialFamily.weighted
