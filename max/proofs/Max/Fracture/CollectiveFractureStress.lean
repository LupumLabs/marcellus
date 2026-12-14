import Max.Fracture.CollectiveFracture
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Rational balanced-stress lower certificates for all real displacements at a branch. -/

namespace Max.CollectiveFracture

open scoped BigOperators

set_option autoImplicit false

namespace Instance

variable {V E : Type*} (A : Instance V E)

/-- Coordinatewise clipping preserves the prescribed displacements in a containing box. -/
noncomputable def clip (lo hi : ℚ) (u : V → ℝ) (v : V) : ℝ :=
  max (min (u v) (hi : ℝ)) (lo : ℝ)

def AnchorInBox (lo hi : ℚ) : Option ℚ → Prop
  | none => True
  | some a => lo ≤ a ∧ a ≤ hi

instance (lo hi : ℚ) (entry : Option ℚ) : Decidable (AnchorInBox lo hi entry) := by
  cases entry <;> unfold AnchorInBox <;> infer_instance

theorem feasible_clip (lo hi : ℚ) (u : V → ℝ)
    (anchors : ∀ v, AnchorInBox lo hi (A.anchor v)) (feasible : A.Feasible u) :
    A.Feasible (clip lo hi u) := by
  intro v a ha
  have h := anchors v
  rw [ha] at h
  obtain ⟨hlo, hhi⟩ := h
  have hl : (lo : ℝ) ≤ (a : ℝ) := by exact_mod_cast hlo
  have hh : (a : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi
  simp only [clip, feasible v a ha, min_eq_left hh, max_eq_left hl]

theorem abs_drop_clip_le (lo hi : ℚ) (u : V → ℝ) (e : E) :
    |A.drop (clip lo hi u) e| ≤ |A.drop u e| := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  simpa only [drop, sub_self, abs_zero, max_eq_left (abs_nonneg (u (A.source e) - u (A.target e)))] using
    abs_min_sub_min_le_max (u (A.source e)) (hi : ℝ) (u (A.target e)) (hi : ℝ)

theorem abs_drop_clip_le_width {lo hi : ℚ} (ordered : lo ≤ hi) (u : V → ℝ) (e : E) :
    |A.drop (clip lo hi u) e| ≤ (hi : ℝ) - lo := by
  have h : (lo : ℝ) ≤ hi := by exact_mod_cast ordered
  have lower (v : V) : (lo : ℝ) ≤ clip lo hi u v := le_max_right _ _
  have upper (v : V) : clip lo hi u v ≤ (hi : ℝ) := max_le (min_le_right _ _) h
  exact abs_sub_le_iff.mpr ⟨sub_le_sub (upper _) (lower _), sub_le_sub (upper _) (lower _)⟩

theorem elastic_clip_le (edges : Finset E) (lo hi : ℚ) (u : V → ℝ) :
    A.elastic edges (clip lo hi u) ≤ A.elastic edges u := by
  apply Finset.sum_le_sum
  intro e _
  have hk : 0 < (A.stiffness e : ℝ) := by exact_mod_cast A.stiffness_pos e
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (A.abs_drop_clip_le lo hi u e)) hk.le) (by norm_num)

theorem energy_clip_le [DecidableEq E] (crack : Finset E) (lo hi : ℚ) (u : V → ℝ) :
    A.energy crack (clip lo hi u) ≤ A.energy crack u :=
  add_le_add_left (A.elastic_clip_le _ lo hi u) _

/-- Completing the square bounds the work of an arbitrary stress on a kept spring. -/
theorem spring_minorant {k p c : ℝ} (hk : 0 < k) (hc : p ^ 2 / (2 * k) ≤ c) (d : ℝ) :
    p * d - c ≤ k * d ^ 2 / 2 := by
  have square : k * d ^ 2 / 2 - p * d + c =
      k * (d - p / k) ^ 2 / 2 + (c - p ^ 2 / (2 * k)) := by
    field_simp [hk.ne']
    ring
  linarith [mul_nonneg hk.le (sq_nonneg (d - p / k))]

/-- The box width controls the same affine minorant when the spring ruptures. -/
theorem rupture_minorant {H p c cost d : ℝ} (hd : |d| ≤ H) (hc : H * |p| - cost ≤ c) :
    p * d - c ≤ cost := by
  have bound : p * d ≤ H * |p| := calc
    p * d ≤ |p * d| := le_abs_self _
    _ = |p| * |d| := abs_mul p d
    _ ≤ |p| * H := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
    _ = H * |p| := mul_comm _ _
  linarith

variable [DecidableEq V] [DecidableEq E] [Fintype V]

/-- Quadratic offsets hold on every active spring. The rupture offset is needed
only on active springs that can still break. -/
def StressValid (ctx : Context E) (lo hi : ℚ) (p c : E → ℚ) : Prop :=
  let active := A.current \ ctx.broken
  ctx.Valid A.current ∧ lo ≤ hi ∧ (∀ v, AnchorInBox lo hi (A.anchor v)) ∧
    A.Balanced active p ∧
    (∀ e ∈ active, p e ^ 2 / (2 * A.stiffness e) ≤ c e) ∧
    (∀ e ∈ active, e ∉ ctx.intact → (hi - lo) * |p e| - A.cost e ≤ c e)

instance (ctx : Context E) (lo hi : ℚ) (p c : E → ℚ) :
    Decidable (A.StressValid ctx lo hi p c) := by
  unfold StressValid Balanced
  infer_instance

def stressBound (ctx : Context E) (p c : E → ℚ) : ℚ :=
  let active := A.current \ ctx.broken
  A.charge ctx.broken + A.boundaryWork active p - ∑ e ∈ active, c e

/-- Check supplied rational stresses and offsets and return their exact lower bound. -/
def checkStress (ctx : Context E) (lo hi : ℚ) (p c : E → ℚ) : Option ℚ :=
  if A.StressValid ctx lo hi p c then some (A.stressBound ctx p c) else none

theorem checkStress_eq_some_iff (ctx : Context E) (lo hi : ℚ) (p c : E → ℚ) (bound : ℚ) :
    A.checkStress ctx lo hi p c = some bound ↔
    A.StressValid ctx lo hi p c ∧ A.stressBound ctx p c = bound := by
  by_cases h : A.StressValid ctx lo hi p c <;> simp [checkStress, h]

omit [DecidableEq E] [Fintype V] in
private theorem cast_divergence (edges : Finset E) (p : E → ℚ) (v : V) :
    ((A.divergence edges p v : ℚ) : ℝ) = A.divergence edges (fun e => (p e : ℝ)) v := by
  simp only [divergence, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> push_cast <;> rfl

omit [DecidableEq E] in
private theorem cast_boundaryWork (edges : Finset E) (p : E → ℚ) :
    ((A.boundaryWork edges p : ℚ) : ℝ) = A.boundaryWork edges (fun e => (p e : ℝ)) := by
  simp only [boundaryWork, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro v _
  cases h : A.anchor v <;> simp [A.cast_divergence]

omit [DecidableEq V] [DecidableEq E] [Fintype V] in
private theorem cast_charge (crack : Finset E) :
    ((A.charge crack : ℚ) : ℝ) = A.charge crack := by
  simp [charge]

omit [Fintype V] in
private theorem sum_minorants (ctx : Context E) (lo hi : ℚ) (p c : E → ℚ)
    (valid : A.StressValid ctx lo hi p c) (crack : Finset E) (u : V → ℝ)
    (covers : ctx.Covers A.current crack) :
    (∑ e ∈ A.current \ ctx.broken, ((p e : ℝ) * A.drop (clip lo hi u) e - c e)) ≤
      A.elastic (A.current \ crack) (clip lo hi u) + A.charge (crack \ ctx.broken) := by
  obtain ⟨_, ordered, _, _, springs, ruptures⟩ := valid
  obtain ⟨within, forced, intact⟩ := covers
  have partition : A.current \ ctx.broken = (A.current \ crack) ∪ (crack \ ctx.broken) := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_union]
    by_cases h : e ∈ crack
    · simp [h, within h]
    · have hb : e ∉ ctx.broken := fun he => h (forced he)
      simp [h, hb]
  have separate : Disjoint (A.current \ crack) (crack \ ctx.broken) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).1
  rw [partition, Finset.sum_union separate]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro e he
    obtain ⟨member, kept⟩ := Finset.mem_sdiff.mp he
    have active := Finset.mem_sdiff.mpr ⟨member, fun hb => kept (forced hb)⟩
    apply spring_minorant
    · exact_mod_cast A.stiffness_pos e
    · exact_mod_cast springs e active
  · apply Finset.sum_le_sum
    intro e he
    obtain ⟨broken, fresh⟩ := Finset.mem_sdiff.mp he
    have active := Finset.mem_sdiff.mpr ⟨within broken, fresh⟩
    have optional := fun hi => Finset.disjoint_left.mp intact hi broken
    apply rupture_minorant (A.abs_drop_clip_le_width ordered u e)
    exact_mod_cast ruptures e active optional

/-- Every covered completion and feasible real displacement has energy at least
the returned rational value, including displacements outside the anchor box. -/
theorem checkStress_sound (ctx : Context E) (lo hi : ℚ) (p c : E → ℚ) (bound : ℚ)
    (accepted : A.checkStress ctx lo hi p c = some bound) : A.LowerBound ctx (bound : ℝ) := by
  obtain ⟨valid, rfl⟩ := (A.checkStress_eq_some_iff ctx lo hi p c bound).mp accepted
  intro crack u covers feasible
  have summed := A.sum_minorants ctx lo hi p c valid crack u covers
  obtain ⟨_, _, anchors, balanced, _, _⟩ := valid
  let active := A.current \ ctx.broken
  let clipped := clip lo hi u
  have realBalance : A.Balanced active (fun e => (p e : ℝ)) := by
    intro v hv
    rw [← A.cast_divergence, balanced v hv, Rat.cast_zero]
  have work := A.sum_drop_mul_of_balanced active (fun e => (p e : ℝ)) clipped
    (A.feasible_clip lo hi u anchors feasible) realBalance
  have charges : (A.charge ctx.broken : ℝ) + A.charge (crack \ ctx.broken) = A.charge crack := by
    unfold charge
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset covers.2.1]
  calc
    ((A.stressBound ctx p c : ℚ) : ℝ) =
        A.charge ctx.broken + ∑ e ∈ active, ((p e : ℝ) * A.drop clipped e - c e) := by
      simp only [stressBound, Rat.cast_sub, Rat.cast_add, A.cast_charge, A.cast_boundaryWork,
        Rat.cast_sum, Finset.sum_sub_distrib]
      rw [← work]
      ring
    _ ≤ A.charge ctx.broken +
        (A.elastic (A.current \ crack) clipped + A.charge (crack \ ctx.broken)) :=
      add_le_add_right summed _
    _ = A.energy crack clipped := by
      unfold energy
      rw [add_left_comm, charges]
    _ ≤ A.energy crack u := A.energy_clip_le crack lo hi u

end Instance

end Max.CollectiveFracture
