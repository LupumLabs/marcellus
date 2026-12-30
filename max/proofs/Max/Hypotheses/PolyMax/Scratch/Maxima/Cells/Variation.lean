import Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Envelope
import Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Section

/-! # Translating a lifted plane

Fix A and B. Write t for the intercept C in the section equation. For fixed inverse
distances the radicands are affine in t, while the marked terms are constant. The
partial derivative is the signed vertical moment. The second partial derivative
is positive as soon as there is one positive charge off the marked line.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Variation

open Chart Envelope Section Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n}
  {A B t : ℝ} {z : Param}

/-- Profile with the intercept as a joint variable. -/
def family (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n) (A B : ℝ) (r : State) : ℝ :=
  profile p q k l A B r.1 r.2

def rad (p : Fin n → Space) (A B : ℝ) (i : Fin n) (r : State) : ℝ :=
  Wall.L (ca p A B i) (cb p A B i) (cc p A r.1 i) r.2.1 r.2.2

def atom (p : Fin n → Space) (A B : ℝ) (i : Fin n) (r : State) : ℝ :=
  (Real.sqrt (rad p A B i r))⁻¹

/-- Inverse-distance coordinates of a regular source-free point of the continuation. -/
def Regular (p : Fin n → Space) (A B : ℝ) (r : State) : Prop :=
  Cone.Regular (ca p A B) (cb p A B) (cc p A r.1) r.2

/-- Positive charge off the marked line. -/
def Active (p : Fin n → Space) (q : Fin n → ℝ) : Prop :=
  ∃ i, 0 < q i ∧ p i 1 ≠ 0

/-- Spatial or continued vertical moment of the unmarked sources. -/
def flux (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n) (A B t : ℝ) (z : Param) : ℝ :=
  ∑ i, weight q k l i * (p i 1 * atom p A B i (t, z) ^ 3)

/-- Explicit lower bound for the curvature of a stationary maximum value. -/
def curvature (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n) (A B t : ℝ) (z : Param) : ℝ :=
  ∑ i, weight q k l i * (3 * p i 1 ^ 2 * atom p A B i (t, z) ^ 5)

theorem rad_smooth (p : Fin n → Space) (A B t : ℝ) (i : Fin n) (ha : 0 < z.1)
    (hb : 0 < z.2) : ContDiffAt ℝ 2 (rad p A B i) (t, z) := by
  have hu : ContDiffAt ℝ 2 (fun r : State => r.2.1⁻¹) (t, z) :=
    contDiffAt_snd.fst.inv ha.ne'
  have hv : ContDiffAt ℝ 2 (fun r : State => r.2.2⁻¹) (t, z) :=
    contDiffAt_snd.snd.inv hb.ne'
  unfold rad Wall.L cc Circle.lamC
  fun_prop

theorem regular_near (hr : Regular p A B (t, z)) : ∀ᶠ r in 𝓝 (t, z), Regular p A B r := by
  have ha : ∀ᶠ r : State in 𝓝 (t, z), 0 < r.2.1 :=
    continuous_snd.fst.continuousAt.eventually (lt_mem_nhds hr.1)
  have hb : ∀ᶠ r : State in 𝓝 (t, z), 0 < r.2.2 :=
    continuous_snd.snd.continuousAt.eventually (lt_mem_nhds hr.2.1)
  have hc : ∀ᶠ r in 𝓝 (t, z), ∀ i, 0 < rad p A B i r :=
    eventually_all.mpr fun i =>
      (rad_smooth p A B t i hr.1 hr.2.1).continuousAt.eventually (lt_mem_nhds (hr.2.2 i))
  filter_upwards [ha, hb, hc] with r a b c using ⟨a, b, c⟩

theorem smooth (q : Fin n → ℝ) (k l : Fin n) (hr : Regular p A B (t, z)) :
    ContDiffAt ℝ 2 (family p q k l A B) (t, z) := by
  have hh (i : Fin n) : ContDiffAt ℝ 2 (atom p A B i) (t, z) :=
    ((rad_smooth p A B t i hr.1 hr.2.1).sqrt (hr.2.2 i).ne').inv
      (Real.sqrt_pos.mpr (hr.2.2 i)).ne'
  exact ((ContDiffAt.sum fun i _ => contDiffAt_const.mul (hh i)).sub
    (contDiffAt_const.mul contDiffAt_snd.fst)).sub (contDiffAt_const.mul contDiffAt_snd.snd)

theorem atom_deriv (hr : Regular p A B (t, z)) (i : Fin n) :
    HasDerivAt (fun s => atom p A B i (s, z)) (p i 1 * atom p A B i (t, z) ^ 3) t := by
  have dr : HasDerivAt (fun s => rad p A B i (s, z)) (-2 * p i 1) t := by
    have h := (((hasDerivAt_id' t).const_mul (2 * p i 1)).const_sub
      (p i 0 ^ 2 + p i 1 ^ 2)).sub_const 1
    have D := (h.add_const (2 * p i 1 * A)).const_add
      (ca p A B i * (z.1⁻¹) ^ 2 + cb p A B i * (z.2⁻¹) ^ 2)
    exact D.congr_deriv (by ring)
  have D := (dr.sqrt (hr.2.2 i).ne').inv (Real.sqrt_pos.mpr (hr.2.2 i)).ne'
  exact D.congr_deriv (by simp only [atom, div_eq_mul_inv, inv_pow]; ring)

theorem rate_eq (q : Fin n → ℝ) (k l : Fin n) (hr : Regular p A B (t, z)) :
    rate (family p q k l A B) t z = flux p q k l A B t z := by
  have D : HasDerivAt (fun s => family p q k l A B (s, z)) (flux p q k l A B t z) t :=
    ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (atom_deriv hr i).const_mul (weight q k l i)).sub_const (-q k * z.1)).sub_const (-q l * z.2)
  exact (parameter_deriv (smooth q k l hr)).unique D

theorem flux_deriv (q : Fin n → ℝ) (k l : Fin n) (hr : Regular p A B (t, z)) :
    HasDerivAt (fun s => flux p q k l A B s z) (curvature p q k l A B t z) t := by
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul (weight q k l i) ?_
  exact (((atom_deriv hr i).fun_pow 3).const_mul (p i 1)).congr_deriv (by ring)

theorem hess_time (q : Fin n → ℝ) (k l : Fin n) (hr : Regular p A B (t, z)) :
    Local.hess (family p q k l A B) (t, z) axis axis = curvature p q k l A B t z := by
  have d : HasDerivAt (fun s => (s, z)) axis t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t z)
  have h := moving d (smooth q k l hr) axis
  have e : (fun s => flux p q k l A B s z) =ᶠ[𝓝 t]
      fun s => rate (family p q k l A B) s z := by
    filter_upwards [d.continuousAt.eventually (regular_near hr)] with s hs
    exact (rate_eq q k l hs).symm
  exact (h.congr_of_eventuallyEq e).unique (flux_deriv q k l hr)

theorem curvature_pos (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (ha : Active p q) (hr : Regular p A B (t, z)) : 0 < curvature p q k l A B t z := by
  have h (i : Fin n) : 0 < atom p A B i (t, z) :=
    inv_pos.mpr (Real.sqrt_pos.mpr (hr.2.2 i))
  obtain ⟨i, hi, hu⟩ := ha
  have hk : i ≠ k := fun e => hu (by rw [e, hp.left]; rfl)
  have hl : i ≠ l := fun e => hu (by rw [e, hp.right]; rfl)
  apply Finset.sum_pos'
  · intro j _
    exact mul_nonneg (weights_nonneg hp hq j)
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_pos (h j) _).le)
  refine ⟨i, Finset.mem_univ _, ?_⟩
  simp only [weight, if_neg hk, if_neg hl, sub_zero]
  exact mul_pos hi (mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hu)) (pow_pos (h i) _))

theorem height_weight (hp : Marks p k l) (q : Fin n → ℝ) (i : Fin n) :
    weight q k l i * p i 1 = q i * p i 1 := by
  by_cases hk : i = k
  · simp [hk, hp.left]
  by_cases hl : i = l
  · simp [hl, hp.right]
  simp [weight, hk, hl]

theorem flux_spatial (hp : Marks p k l) (q : Fin n → ℝ) {X : Space} (hX : X ∈ upper A B t) :
    flux p q k l A B t (coord X) = ∑ i, q i * p i 1 * (dist X (p i))⁻¹ ^ 3 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, height_weight hp]
  have e : atom p A B i (t, coord X) = (dist X (p i))⁻¹ := atom_eq hp hX i
  rw [e]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Variation
