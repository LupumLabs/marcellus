import Max.Fracture.CollectiveFractureStress
import Max.Fracture.CollectiveFractureLoadSimplex
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A constant equilibrated force and corner offsets certify a whole load simplex. -/

namespace Max.CollectiveFracture.LoadStress

open scoped BigOperators

set_option autoImplicit false
noncomputable section

variable {I K V E : Type*} (A : Instance V E)

/-- Each surviving spring lies in a single block. A block may combine connected
components. Any prescribed interval must contain all pins of its block. -/
def clip (block : V → K) (lo hi : K → ℝ) (u : V → ℝ) (v : V) : ℝ :=
  max (min (u v) (hi (block v))) (lo (block v))

private theorem clip_fixed (block : V → K) (lo hi : K → ℝ) (u : V → ℝ) (v : V)
    (hlo : lo (block v) ≤ u v) (hhi : u v ≤ hi (block v)) :
    clip block lo hi u v = u v := by
  rw [clip, min_eq_left hhi, max_eq_left hlo]

private theorem abs_drop_clip_le (block : V → K) (lo hi : K → ℝ) (u : V → ℝ) (e : E)
    (same : block (A.source e) = block (A.target e)) :
    |A.drop (clip block lo hi u) e| ≤ |A.drop u e| := by
  unfold Instance.drop clip
  rw [← same]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (u (A.source e) - u (A.target e)))] using
    abs_min_sub_min_le_max (u (A.source e)) (hi (block (A.source e)))
      (u (A.target e)) (hi (block (A.source e)))

private theorem abs_drop_clip_le_width (block : V → K) (lo hi : K → ℝ) (u : V → ℝ) (e : E)
    (ordered : ∀ k, lo k ≤ hi k) (same : block (A.source e) = block (A.target e)) :
    |A.drop (clip block lo hi u) e| ≤ hi (block (A.source e)) - lo (block (A.source e)) := by
  have lower (v : V) : lo (block v) ≤ clip block lo hi u v := le_max_right _ _
  have upper (v : V) : clip block lo hi u v ≤ hi (block v) :=
    max_le (min_le_right _ _) (ordered _)
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · exact sub_le_sub (upper _) (same ▸ lower _)
  · exact sub_le_sub (same ▸ upper _) (lower _)

variable [DecidableEq E] [DecidableEq V] [Fintype V]

/-- A forced-deleted spring has no force or offset in the sum. A forced-retained
spring needs the quadratic inequality alone. -/
structure Valid (ctx : Context E) (d : I → V → ℚ) (block : V → K)
    (lo hi : I → K → ℝ) (p : E → ℝ) (offset : I → E → ℝ) : Prop where
  context : ctx.Valid A.current
  sameBlock : ∀ e ∈ A.current \ ctx.broken, block (A.source e) = block (A.target e)
  ordered : ∀ i k, lo i k ≤ hi i k
  pins : ∀ i v a, A.anchor v = some a →
    lo i (block v) ≤ (a : ℝ) + (d i v : ℝ) ∧ (a : ℝ) + (d i v : ℝ) ≤ hi i (block v)
  balanced : A.Balanced (A.current \ ctx.broken) p
  retained : ∀ i e, e ∈ A.current \ ctx.broken → p e ^ 2 / (2 * (A.stiffness e : ℝ)) ≤ offset i e
  deleted : ∀ i e, e ∈ A.current \ ctx.broken → e ∉ ctx.intact →
    (hi i (block (A.source e)) - lo i (block (A.source e))) * |p e| - (A.cost e : ℝ) ≤ offset i e

/-- Pin work at one corner, evaluated using the same signed forces at every load. -/
def cornerWork (ctx : Context E) (d : V → ℚ) (p : E → ℝ) : ℝ :=
  ∑ v, match A.anchor v with
    | none => 0
    | some a => ((a : ℝ) + (d v : ℝ)) * A.divergence (A.current \ ctx.broken) p v

/-- A corner lower value includes exactly the charges inherited from the context. -/
def cornerBound (ctx : Context E) (d : V → ℚ) (p offset : E → ℝ) : ℝ :=
  A.charge ctx.broken + cornerWork A ctx d p - ∑ e ∈ A.current \ ctx.broken, offset e

variable [Fintype I]

omit [DecidableEq E] [DecidableEq V] [Fintype V] in
private theorem affine_pin (d : I → V → ℚ) (w : I → ℝ) (hw : ∑ i, w i = 1)
    (u : V → ℝ) (feasible : LoadSimplex.FeasibleAt A d w u) (v : V) (a : ℚ)
    (pin : A.anchor v = some a) : u v = ∑ i, w i * ((a : ℝ) + (d i v : ℝ)) := by
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul, feasible v a pin]

private theorem work_eq (ctx : Context E) (d : I → V → ℚ) (p : E → ℝ) (w : I → ℝ)
    (hw : ∑ i, w i = 1) (u : V → ℝ) (feasible : LoadSimplex.FeasibleAt A d w u)
    (balanced : A.Balanced (A.current \ ctx.broken) p) :
    (∑ e ∈ A.current \ ctx.broken, p e * A.drop u e) = ∑ i, w i * cornerWork A ctx (d i) p := by
  rw [A.sum_drop_mul_eq]
  simp only [cornerWork, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  cases pin : A.anchor v with
  | none => simp [balanced v pin]
  | some a =>
    simp only [affine_pin A d w hw u feasible v a pin, Finset.sum_mul, mul_assoc]

/-- Affine interpolation of the boxes and the offsets preserves both local
mode inequalities. The resulting corner test covers every feasible real field. -/
theorem lower_of_corners (ctx : Context E) (d : I → V → ℚ) (block : V → K)
    (lo hi : I → K → ℝ) (p : E → ℝ) (offset : I → E → ℝ)
    (valid : Valid A ctx d block lo hi p offset) (q : ℝ)
    (threshold : ∀ i, q ≤ cornerBound A ctx (d i) p (offset i))
    (w : I → ℝ) (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (crack : Finset E) (covers : ctx.Covers A.current crack)
    (u : V → ℝ) (feasible : LoadSimplex.FeasibleAt A d w u) : q ≤ A.energy crack u := by
  let active := A.current \ ctx.broken
  let lower (k : K) := ∑ i, w i * lo i k
  let upper (k : K) := ∑ i, w i * hi i k
  let c (e : E) := ∑ i, w i * offset i e
  let clipped := clip block lower upper u
  have ordered (k : K) : lower k ≤ upper k :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (valid.ordered i k) (hw₀ i)
  have clipped_feasible : LoadSimplex.FeasibleAt A d w clipped := by
    intro v a pin
    have lower_pin : lower (block v) ≤ u v := by
      rw [affine_pin A d w hw₁ u feasible v a pin]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (valid.pins i v a pin).1 (hw₀ i)
    have upper_pin : u v ≤ upper (block v) := by
      rw [affine_pin A d w hw₁ u feasible v a pin]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (valid.pins i v a pin).2 (hw₀ i)
    exact (clip_fixed block lower upper u v lower_pin upper_pin).trans (feasible v a pin)
  have kept : A.current \ crack ⊆ active := Finset.sdiff_subset_sdiff_right _ covers.2.1
  have fresh : crack \ ctx.broken ⊆ active := Finset.sdiff_subset_sdiff_left _ covers.1
  have keep_bound (e : E) (member : e ∈ active) :
      p e * A.drop clipped e - c e ≤ (A.stiffness e : ℝ) * A.drop clipped e ^ 2 / 2 := by
    apply Instance.spring_minorant (by exact_mod_cast A.stiffness_pos e)
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (valid.retained i e member) (hw₀ i)
    simpa only [← Finset.sum_mul, hw₁, one_mul] using h
  have cut_bound (e : E) (member : e ∈ active) (optional : e ∉ ctx.intact) :
      p e * A.drop clipped e - c e ≤ (A.cost e : ℝ) := by
    apply Instance.rupture_minorant (abs_drop_clip_le_width A block lower upper u e ordered
      (valid.sameBlock e member))
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (valid.deleted i e member optional) (hw₀ i)
    have h' : (∑ i, w i * (hi i (block (A.source e)) - lo i (block (A.source e)))) * |p e| -
        (A.cost e : ℝ) ≤ c e := by
      simpa only [mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul, hw₁, one_mul] using h
    simpa only [mul_sub, Finset.sum_sub_distrib, lower, upper] using h'
  have partition : active = (A.current \ crack) ∪ (crack \ ctx.broken) := by
    ext e
    simp only [active, Finset.mem_sdiff, Finset.mem_union]
    by_cases h : e ∈ crack
    · simp [h, covers.1 h]
    · have hb : e ∉ ctx.broken := fun he => h (covers.2.1 he)
      simp [h, hb]
  have separate : Disjoint (A.current \ crack) (crack \ ctx.broken) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).1
  have local_sum : (∑ e ∈ active, (p e * A.drop clipped e - c e)) ≤
      A.elastic (A.current \ crack) clipped + A.charge (crack \ ctx.broken) := by
    rw [partition, Finset.sum_union separate]
    apply add_le_add (Finset.sum_le_sum fun e he => keep_bound e (kept he))
    exact Finset.sum_le_sum fun e he => cut_bound e (fresh he)
      (fun hi => Finset.disjoint_left.mp covers.2.2 hi (Finset.mem_sdiff.mp he).1)
  have charges : (A.charge ctx.broken : ℝ) + A.charge (crack \ ctx.broken) = A.charge crack := by
    unfold Instance.charge
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset covers.2.1]
  have contraction : A.elastic (A.current \ crack) clipped ≤ A.elastic (A.current \ crack) u := by
    apply Finset.sum_le_sum
    intro e he
    have hk : 0 < (A.stiffness e : ℝ) := by exact_mod_cast A.stiffness_pos e
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_left
      (sq_le_sq.mpr (abs_drop_clip_le A block lower upper u e (valid.sameBlock e (kept he)))) hk.le
  have blended : q ≤ ∑ i, w i * cornerBound A ctx (d i) p (offset i) := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (threshold i) (hw₀ i)
    simpa only [← Finset.sum_mul, hw₁, one_mul] using h
  calc
    q ≤ ∑ i, w i * cornerBound A ctx (d i) p (offset i) := blended
    _ = A.charge ctx.broken + ∑ e ∈ active, (p e * A.drop clipped e - c e) := by
      have hwork := work_eq A ctx d p w hw₁ clipped clipped_feasible valid.balanced
      simp only [cornerBound, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, hw₁, one_mul]
      rw [← hwork]
      simp only [c, active, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := A.current \ ctx.broken)]
      ring
    _ ≤ A.charge ctx.broken + (A.elastic (A.current \ crack) clipped +
          A.charge (crack \ ctx.broken)) := add_le_add_right local_sum _
    _ ≤ A.energy crack u := by
      rw [add_left_comm, charges, Instance.energy]
      exact add_le_add_left contraction _

end

end Max.CollectiveFracture.LoadStress

/-- info: 'Max.CollectiveFracture.LoadStress.lower_of_corners' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CollectiveFracture.LoadStress.lower_of_corners
