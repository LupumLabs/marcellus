import Max.Hypotheses.PolyMax.Conditioned.Network.Paths
import Max.Hypotheses.PolyMax.Discrete.Dilation
import Max.Hypotheses.PolyMax.Field

/-! # Stable small-field neighborhoods for cancelling charges

A large individual strength forces the scale up uniformly on compact
sets away from the sites. If the total field stays fixed, a whole
network of paths enters the small-field region. Joint openness allows
subsequent perturbations of both the sites and the strengths.
-/

namespace Max.Hypotheses.PolyMax.Conditioned

open Electrostatics Filter Topology Set
set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {τ : ℝ}

/-- Changing both length and charge units preserves the relative threshold. -/
theorem smallField_smul {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {q : Fin n → ℝ} {y : Space} (hy : y ∈ smallField p q τ) :
    a • y ∈ smallField (a • p) (b • q) τ := by
  have near : (Finset.univ.inf' Finset.univ_nonempty fun i => dist (a • y) ((a • p) i)) =
      a * (Finset.univ.inf' Finset.univ_nonempty fun i => dist y (p i)) := by
    simp only [Pi.smul_apply, dist_smul₀, Real.norm_of_nonneg ha.le]
    exact (map_finset_inf' (OrderIso.mulLeft₀ _ ha) Finset.univ_nonempty
      (fun i => dist y (p i))).symm
  have w (i) : weight (a • p) (b • q) (a • y) i = b / a ^ 3 * weight p q y i := by
    simp only [weight, Pi.smul_apply, smul_eq_mul, dist_smul₀, Real.norm_of_nonneg ha.le,
      mul_pow, div_eq_mul_inv, mul_inv]
    ring
  have sc : scale (a • p) (b • q) (a • y) = b / a ^ 2 * scale p q y := by
    simp only [scale, near, w, abs_mul, abs_of_pos (show 0 < b / a ^ 3 by positivity),
      ← Finset.mul_sum]
    field_simp
  refine ⟨fun i => (smul_right_injective Space ha.ne').ne (hy.1 i), ?_⟩
  rw [field_dilate p q y ha, norm_smul, Real.norm_of_nonneg (by positivity), sc,
    mul_left_comm τ]
  exact mul_lt_mul_of_pos_left hy.2 (by positivity)

private abbrev Data (n : ℕ) := ((Fin n → Space) × (Fin n → ℝ)) × Space

omit [NeZero n] in
private theorem joint_weight {z : Data n} (off : ∀ i, z.2 ≠ z.1.1 i) (i : Fin n) :
    ContinuousAt (fun w : Data n => weight w.1.1 w.1.2 w.2 i) z := by
  have hp : Continuous fun w : Data n => w.1.1 i := by fun_prop
  have hq : Continuous fun w : Data n => w.1.2 i := by fun_prop
  exact hq.continuousAt.div ((continuousAt_snd.dist hp.continuousAt).pow 3)
    (pow_ne_zero _ (dist_ne_zero.mpr (off i)))

omit [NeZero n] in
private theorem joint_field {z : Data n} (off : ∀ i, z.2 ≠ z.1.1 i) :
    ContinuousAt (fun w : Data n => field w.1.1 w.1.2 w.2) z := by
  refine tendsto_finsetSum
    (f := fun (i : Fin n) (w : Data n) => weight w.1.1 w.1.2 w.2 i • (w.2 - w.1.1 i))
    (x := 𝓝 z) (a := fun i => weight z.1.1 z.1.2 z.2 i • (z.2 - z.1.1 i)) Finset.univ ?_
  intro i _
  have hp : Continuous fun w : Data n => w.1.1 i := by fun_prop
  exact ((joint_weight (z := z) off i).smul (continuousAt_snd.sub hp.continuousAt)).tendsto

private theorem joint_scale {z : Data n} (off : ∀ i, z.2 ≠ z.1.1 i) :
    ContinuousAt (fun w : Data n => scale w.1.1 w.1.2 w.2) z := by
  have mass : ContinuousAt (fun w : Data n => ∑ i, |weight w.1.1 w.1.2 w.2 i|) z :=
    tendsto_finsetSum (f := fun (i : Fin n) (w : Data n) => |weight w.1.1 w.1.2 w.2 i|)
      (x := 𝓝 z) (a := fun i => |weight z.1.1 z.1.2 z.2 i|) Finset.univ
      fun i _ => (joint_weight (z := z) off i).abs.tendsto
  exact (ContinuousAt.finset_inf'_apply (f := fun i (w : Data n) => dist w.2 (w.1.1 i))
    Finset.univ_nonempty fun i _ => by fun_prop).mul mass

/-- Membership is open jointly in the sites, strengths and observation point. -/
theorem isOpen_smallField (n : ℕ) [NeZero n] (τ : ℝ) :
    IsOpen {z : ((Fin n → Space) × (Fin n → ℝ)) × Space |
      z.2 ∈ smallField z.1.1 z.1.2 τ} := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have off : ∀ᶠ w : Data n in 𝓝 z, ∀ i, w.2 ≠ w.1.1 i := by
    apply eventually_all.mpr
    intro i
    have hp : Continuous fun w : Data n => w.1.1 i := by fun_prop
    exact (continuousAt_snd.ne_iff_eventually_ne hp.continuousAt).mp (hz.1 i)
  have lt : ∀ᶠ w : Data n in 𝓝 z, ‖field w.1.1 w.1.2 w.2‖ < τ * scale w.1.1 w.1.2 w.2 :=
    (joint_field (z := z) hz.1).norm.eventually_lt
      ((continuousAt_const (y := τ)).mul (joint_scale (z := z) hz.1)) hz.2
  exact off.and lt

/-- Thicken a compact preconnected subset once, retaining it under perturbations. -/
theorem smallField_neighborhood {q : Fin n → ℝ} {K : Set Space}
    (compact : IsCompact K) (con : IsPreconnected K) (sub : K ⊆ smallField p q τ) :
    ∃ U : Set Space, IsOpen U ∧ IsPreconnected U ∧ K ⊆ U ∧
      ∀ᶠ z in 𝓝 (p,q), U ⊆ smallField z.1 z.2 τ := by
  obtain ⟨V,W,hV,hW,base,hK,rect⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (p,q))) compact (isOpen_smallField n τ)
      (by rintro ⟨z,y⟩ ⟨rfl : z = (p,q),hy⟩; exact sub hy)
  rcases K.eq_empty_or_nonempty with e | ⟨y,hy⟩
  · exact ⟨∅,isOpen_empty,isPreconnected_empty,e ▸ Subset.rfl,
      Eventually.of_forall fun _ => empty_subset _⟩
  refine ⟨connectedComponentIn W y, hW.connectedComponentIn,
    isPreconnected_connectedComponentIn, con.subset_connectedComponentIn hy hK, ?_⟩
  filter_upwards [hV.mem_nhds (base (mem_singleton _))] with z hz u hu
  exact rect (a := (z,u)) ⟨hz,connectedComponentIn_subset _ _ hu⟩

variable {q : ℝ → Fin n → ℝ}

/-- One growing strength controls the relative field on a compact set.
The other strengths may depend arbitrarily on the parameter. -/
theorem compact_smallField {K : Set Space} (compact : IsCompact K)
    (off : ∀ y ∈ K, ∀ i, y ≠ p i) (fixed : ∀ t, field p (q t) = field p (q 0))
    (dominant : ∃ j, ∀ t : ℝ, q t j = t) (pos : 0 < τ) :
    ∀ᶠ t in atTop, K ⊆ smallField p (q t) τ := by
  obtain ⟨j,hj⟩ := dominant
  let d (y : Space) := Finset.univ.inf' Finset.univ_nonempty (fun i => dist y (p i))
  have dp (y) (hy : y ∈ K) : 0 < d y := by
    simp only [d, Finset.lt_inf'_iff]
    exact fun i _ => dist_pos.mpr (off y hy i)
  let ratio (y : Space) := ‖field p (q 0) y‖ * dist y (p j) ^ 3 / (τ * d y)
  have cont : ContinuousOn ratio K := by
    intro y hy
    have hd : ContinuousAt d y :=
      ContinuousAt.finset_inf'_apply (f := fun i y => dist y (p i))
        Finset.univ_nonempty fun _ _ => continuousAt_id.dist continuousAt_const
    have hf := (hasStrictFDerivAt_field (q := q 0) (off y hy)).continuousAt
    exact ((hf.norm.mul ((continuousAt_id.dist continuousAt_const).pow 3)).div
      (continuousAt_const.mul hd) (mul_pos pos (dp y hy)).ne').continuousWithinAt
  obtain ⟨B,hB⟩ := compact.bddAbove_image cont
  filter_upwards [eventually_gt_atTop B] with t ht y hy
  have bound : ratio y < t := (hB (mem_image_of_mem ratio hy)).trans_lt ht
  have dj := dist_pos.mpr (off y hy j)
  have denom := mul_pos pos (dp y hy)
  have h : ‖field p (q 0) y‖ < τ * d y * weight p (q t) y j := by
    rw [weight, hj, ← mul_div_assoc, lt_div_iff₀ (pow_pos dj 3), mul_comm (τ * d y)]
    exact (div_lt_iff₀ denom).mp bound
  refine ⟨off y hy, ?_⟩
  rw [fixed, scale, ← mul_assoc]
  exact h.trans_le (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (Finset.single_le_sum (fun i _ => abs_nonneg (weight p (q t) y i)) (Finset.mem_univ j)))
    denom.le)

/-- For large cancelling strengths, all selected points share an open
preconnected low-field neighborhood stable under joint perturbations. -/
theorem network {J : Type} [Fintype J] {x : J → Space} (off : ∀ k i, x k ≠ p i)
    (fixed : ∀ t, field p (q t) = field p (q 0))
    (dominant : ∃ j, ∀ t : ℝ, q t j = t) (pos : 0 < τ) :
    ∀ᶠ t in atTop, ∃ U : Set Space, IsOpen U ∧ IsPreconnected U ∧ range x ⊆ U ∧
      ∀ᶠ z in 𝓝 (p,q t), U ⊆ smallField z.1 z.2 τ := by
  obtain ⟨K,compact,con,mem,away⟩ := compact_network off
  filter_upwards [compact_smallField compact away fixed dominant pos] with t ht
  obtain ⟨U,hu,cu,sub,stable⟩ := smallField_neighborhood compact con ht
  exact ⟨U,hu,cu,mem.trans sub,stable⟩

end
end Max.Hypotheses.PolyMax.Conditioned
