import Navier.Analysis.ShearColumnReturn

/-!
# A signed return certificate with a separate exterior price

Write P and Q for complementary orthogonal bands and C = Q G P.
For a P-compressed state x the full residual is -C x. Testing against
the P-compressed adjoint p gives the *exact* detector correction as
the work of C p against the actual exterior, less all squared errors.

For an approximation independent of the true exterior, use a full test
p with nonzero Q component. Its signed credit is -⟪Q p,C x⟫. The
exterior part of the dual mismatch is charged at a rate set by the
spectral gap there, even if the resolved variables include neutral modes.
-/

namespace Navier.Shear.Nonlinear.Column.SignedReturn

open Set MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Fixed Fourier bands, represented in a common real inner product space. -/
structure Split (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  P : H →ₗ[ℝ] H
  Q : H →ₗ[ℝ] H
  total : ∀ z, P z + Q z = z
  orth : ∀ y z, ⟪P y, Q z⟫_ℝ = 0

namespace Split

variable (B : Split H) {G : ℝ → H →ₗ[ℝ] H} {b X x p s : ℝ → H}
  {F f : ℝ → ℝ} {a : H} {T c d k t : ℝ}

theorem orth' (y z : H) : ⟪B.Q y, B.P z⟫_ℝ = 0 := by
  rw [real_inner_comm, B.orth]

theorem left (y z : H) : ⟪B.Q y, z⟫_ℝ = ⟪B.Q y, B.Q z⟫_ℝ := by
  conv => lhs; rhs; rw [← B.total z]
  rw [inner_add_right, B.orth', zero_add]

theorem right (y z : H) : ⟪y, B.Q z⟫_ℝ = ⟪B.Q y, B.Q z⟫_ℝ := by
  conv => lhs; lhs; rw [← B.total y]
  rw [inner_add_left, B.orth, zero_add]

theorem resolved_inner {y : H} (hy : B.P y = y) (z : H) :
    ⟪y, B.P z⟫_ℝ = ⟪y, z⟫_ℝ := by
  have h := B.orth y z
  rw [hy] at h
  conv => rhs; rhs; rw [← B.total z]
  rw [inner_add_right, h, add_zero]

theorem split_inner (y z : H) :
    ⟪y, z⟫_ℝ = ⟪B.P y, B.P z⟫_ℝ + ⟪B.Q y, B.Q z⟫_ℝ := by
  conv => lhs; rw [← B.total y, ← B.total z]
  rw [inner_add_left, inner_add_right, inner_add_right, B.orth, B.orth', add_zero, zero_add]

theorem split_norm (z : H) : ‖z‖^2 = ‖B.P z‖^2 + ‖B.Q z‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using B.split_inner z z

theorem exterior (z : H) : B.Q (B.Q z) = B.Q z := by
  have hz := B.orth (B.Q z) z
  have h : ⟪B.P (B.Q z), B.Q z⟫_ℝ = ‖B.P (B.Q z)‖^2 := by
    conv => lhs; rhs; rw [← B.total (B.Q z)]
    rw [inner_add_right, B.orth, add_zero, real_inner_self_eq_norm_sq]
  have hp : B.P (B.Q z) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (h.symm.trans hz))
  simpa only [hp, zero_add] using B.total (B.Q z)

theorem mixed (z : H) : B.P (B.Q z) = 0 := by
  have h := B.total (B.Q z)
  rw [B.exterior] at h
  exact add_right_cancel (h.trans (zero_add _).symm)

/-- Skew off-diagonal blocks. The diagonal blocks need not be skew. -/
def Skew (G : ℝ → H →ₗ[ℝ] H) (T : ℝ) : Prop :=
  ∀ t ∈ Ioo 0 T, ∀ y z, ⟪B.P y, G t (B.Q z)⟫_ℝ + ⟪B.Q z, G t (B.P y)⟫_ℝ = 0

/-- The trial state's derivative is the projection of the full derivative. -/
structure Compressed (G : ℝ → H →ₗ[ℝ] H) (b : ℝ → H) (T : ℝ)
    (x : ℝ → H) (f : ℝ → ℝ) : Prop where
  state : ContinuousOn x (Icc 0 T)
  source : ContinuousOn f (Icc 0 T)
  resolved : ∀ t ∈ Icc 0 T, B.P (x t) = x t
  row : ∀ t ∈ Ioo 0 T, HasDerivAt x (B.P (G t (x t))) t
  read : ∀ t ∈ Ioo 0 T, HasDerivAt f ⟪b t, x t⟫_ℝ t

/-- A backward test restricted to the resolved rows. -/
structure Backward (G : ℝ → H →ₗ[ℝ] H) (b : ℝ → H) (T : ℝ) (p : ℝ → H) : Prop where
  state : ContinuousOn p (Icc 0 T)
  resolved : ∀ t ∈ Icc 0 T, B.P (p t) = p t
  source : ∀ t ∈ Ioo 0 T, B.P (b t) = b t
  row : ∀ t ∈ Ioo 0 T, ∃ v, HasDerivAt p v t ∧ B.P v = v ∧ ∀ z,
    ⟪v, B.P z⟫_ℝ + ⟪p t, G t (B.P z)⟫_ℝ + ⟪b t, B.P z⟫_ℝ = 0

variable {B}

theorem Compressed.path (h : B.Compressed G b T x f) :
    Path G b T x (fun t => -B.Q (G t (x t))) f where
  state := h.state
  source := h.source
  read := h.read
  row t ht := by
    refine (h.row t ht).congr_deriv ?_
    rw [← sub_eq_add_neg, eq_sub_iff_add_eq, B.total]

theorem Backward.dual (h : B.Backward G b T p) (skew : B.Skew G T) :
    Dual G b T p (fun t => -B.Q (G t (p t))) where
  state := h.state
  row t ht := by
    obtain ⟨v, dv, hv, eq⟩ := h.row t ht
    refine ⟨v, dv, fun z => ?_⟩
    have cross := skew t ht (p t) z
    rw [h.resolved t (Ioo_subset_Icc_self ht), real_inner_comm (G t (p t)) (B.Q z), B.right] at cross
    have dec := congrArg (fun w => ⟪p t, G t w⟫_ℝ) (B.total z)
    simp only [map_add, inner_add_right] at dec
    rw [inner_neg_left, B.left]
    specialize eq z
    rw [B.resolved_inner hv, B.resolved_inner (h.source t ht)] at eq
    linarith only [eq, cross, dec]

/-- The compressed adjoint measures the actual return, not passive
work. Both discrepancy squares enter with the adverse sign. -/
theorem signed_identity (hT : 0 ≤ T) (actual : Path G b T X 0 F)
    (trial : B.Compressed G b T x f) (dual : B.Backward G b T p)
    (skew : B.Skew G T) (start : x 0 = X 0) (terminal : p T = a + (2*c) • x T)
    (hi : IntervalIntegrable (fun t => ⟪B.Q (G t (p t)), B.Q (X t)⟫_ℝ) volume 0 T) :
    value T c a x f - value T c a X F =
      (∫ t in (0 : ℝ)..T, ⟪B.Q (G t (p t)), B.Q (X t)⟫_ℝ) -
        c * (‖x T - B.P (X T)‖^2 + ‖B.Q (X T)‖^2) := by
  have e : ‖x T - X T‖^2 = ‖x T - B.P (X T)‖^2 + ‖B.Q (X T)‖^2 := by
    have hq : B.Q (x T) = 0 := by
      have h := B.total (x T)
      rw [trial.resolved T (right_mem_Icc.mpr hT)] at h
      exact add_left_cancel (h.trans (add_zero _).symm)
    rw [B.split_norm (x T - X T), map_sub, map_sub,
      trial.resolved T (right_mem_Icc.mpr hT), hq, zero_sub, norm_neg]
  rw [← e]
  refine linearized hT actual trial.path (dual.dual skew) start terminal ?_ hi
  intro t ht
  have hp := B.orth (p t) (G t (x t))
  have hx := B.orth' (G t (p t)) (x t)
  rw [dual.resolved t (Ioo_subset_Icc_self ht)] at hp
  rw [trial.resolved t (Ioo_subset_Icc_self ht)] at hx
  rw [inner_neg_right, hp, inner_neg_left, inner_sub_right, hx, B.left _ (X t)]
  ring

/-- Check the diagonal dissipations independently of the coupling. -/
structure Damping (B : Split H) (G : ℝ → H →ₗ[ℝ] H) (T k : ℝ) : Prop where
  skew : B.Skew G T
  resolved : ∀ t ∈ Ioo 0 T, ∀ z, ⟪B.P z, G t (B.P z)⟫_ℝ ≤ 0
  exterior : ∀ t ∈ Ioo 0 T, ∀ z, ⟪B.Q z, G t (B.Q z)⟫_ℝ ≤ -k * ‖B.Q z‖^2

theorem Damping.bound (h : B.Damping G T k) (ht : t ∈ Ioo 0 T) (z : H) :
    ⟪z, G t z⟫_ℝ ≤ -k * ‖B.Q z‖^2 := by
  conv => lhs; rw [← B.total z]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right]
  linarith only [h.skew t ht z z, h.resolved t ht z, h.exterior t ht z]

/-- Lower credit independent of the actual exterior trajectory.
The first term is signed. The last term charges the exterior mismatch
at a denominator of 8 m k + 4 d. -/
def bandCredit (B : Split H) (T c d k : ℝ) (G : ℝ → H →ₗ[ℝ] H)
    (x p s : ℝ → H) (t : ℝ) : ℝ :=
  -⟪B.Q (p t), B.Q (G t (x t))⟫_ℝ - ‖B.P (s t)‖^2 / (4*d) -
    ‖B.Q (s t) + (2 * weight T c d t) • B.Q (G t (x t))‖^2 /
      (4 * (d + 2 * weight T c d t * k))

private theorem local_band (h : B.Damping G T k) (hc : 0 < c) (hd : 0 ≤ d)
    (hk : 0 < k) (ht : t ∈ Ioo 0 T) (hz : d = 0 → B.P (s t) = 0) (z : H) :
    B.bandCredit T c d k G x p s t ≤
      ⟪p t, -B.Q (G t (x t))⟫_ℝ +
        ⟪s t - (2 * weight T c d t) • -B.Q (G t (x t)), z⟫_ℝ +
        d * ‖z‖^2 - 2 * weight T c d t * ⟪z, G t z⟫_ℝ := by
  have hm : 0 < weight T c d t :=
    add_pos_of_pos_of_nonneg hc (mul_nonneg hd (sub_nonneg.mpr ht.2.le))
  have hp := defect_le (B.P (s t)) (B.P z) hd hz
  have hq : 0 < d + 2 * weight T c d t * k := by positivity
  have he := defect_le (B.Q (s t) + (2 * weight T c d t) • B.Q (G t (x t)))
    (B.Q z) hq.le (fun hz => (hq.ne' hz).elim)
  have diss := mul_le_mul_of_nonneg_left (h.bound ht z) hm.le
  unfold bandCredit
  rw [inner_neg_right, B.right (p t), smul_neg, sub_neg_eq_add,
    B.split_inner (s t + _) z, map_add, map_add, map_smul, map_smul, B.mixed, B.exterior,
    smul_zero, add_zero, B.split_norm z]
  linarith only [hp, he, diss]

/-- A computable certificate. If the resolved adjoint equation is exact
then d = 0 is allowed. This removes the artificial damping cost. -/
theorem band_le (hT : 0 ≤ T) (actual : Path G b T X 0 F)
    (trial : B.Compressed G b T x f) (dual : Dual G b T p s)
    (start : x 0 = X 0) (terminal : p T = a + (2*c) • x T)
    (damping : B.Damping G T k) (hc : 0 < c) (hk : 0 < k) (hd : 0 ≤ d)
    (hz : d = 0 → ∀ t ∈ Ioo 0 T, B.P (s t) = 0)
    (hi : IntegrableOn (B.bandCredit T c d k G x p s) (Icc 0 T)) :
    (∫ t in (0 : ℝ)..T, B.bandCredit T c d k G x p s t) ≤
      value T c a x f - value T c a X F := by
  apply gain_le (d := d) hT actual trial.path dual start terminal hi
  exact fun t ht => local_band damping hc hd hk ht (fun h => hz h t ht)

/-- With no exterior adjoint, this certificate cannot repair any
overshoot. This obstruction concerns the test, not the physical price. -/
theorem no_gain (hq : B.Q (p t) = 0) (hc : 0 ≤ c) (hd : 0 ≤ d) (hk : 0 ≤ k)
    (ht : t ≤ T) : B.bandCredit T c d k G x p s t ≤ 0 := by
  have hm : 0 ≤ weight T c d t := add_nonneg hc (mul_nonneg hd (sub_nonneg.mpr ht))
  unfold bandCredit
  rw [hq, inner_zero_left, neg_zero]
  exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))

variable {r : ℝ → H}

/-- Solve the backward equation with source b - 2 c r, where r is the
known residual of the primal trial. This can be on a *larger* window
than that trial. Outside the window the mismatch is just the spill of p. -/
theorem Backward.modified (h : B.Backward G (fun t => b t - (2*c) • r t) T p)
    (skew : B.Skew G T) :
    Dual G b T p (fun t => (2*c) • r t - B.Q (G t (p t))) where
  state := h.state
  row t ht := by
    obtain ⟨v, dv, eq⟩ := (h.dual skew).row t ht
    refine ⟨v, dv, fun z => ?_⟩
    specialize eq z
    rw [inner_sub_left, inner_neg_left] at eq
    rw [inner_sub_left]
    linarith only [eq]

/-- Only the part of the adjoint derivative jumping beyond the larger
window pays a penalty. No time derivatives of the omitted state or
bounds on its norm are needed to evaluate this expression. -/
def spillCredit (B : Split H) (c k : ℝ) (G : ℝ → H →ₗ[ℝ] H)
    (p r : ℝ → H) (t : ℝ) : ℝ :=
  ⟪p t, r t⟫_ℝ - ‖B.Q (G t (p t))‖^2 / (8*c*k)

/-- A finite test of the full price, with no penalty in the undamped
modes. The primal need only have its modified source inside the adjoint
window. The true solution may occupy all bands. -/
theorem spill_le (hT : 0 ≤ T) (actual : Path G b T X 0 F)
    (trial : Path G b T x r f) (dual : B.Backward G (fun t => b t - (2*c) • r t) T p)
    (start : x 0 = X 0) (terminal : p T = a + (2*c) • x T)
    (damping : B.Damping G T k) (hc : 0 < c) (hk : 0 < k)
    (hi : IntegrableOn (B.spillCredit c k G p r) (Icc 0 T)) :
    (∫ t in (0 : ℝ)..T, B.spillCredit c k G p r t) ≤
      value T c a x f - value T c a X F := by
  apply gain_le (d := 0) hT actual trial (dual.modified damping.skew) start terminal hi
  intro t ht z
  have hck : 0 < 2*c*k := by positivity
  have he := defect_le (-B.Q (G t (p t))) (B.Q z) hck.le (fun hz => (hck.ne' hz).elim)
  rw [norm_neg, inner_neg_left, show (4:ℝ) * (2*c*k) = 8*c*k by ring] at he
  simp only [spillCredit, weight, zero_mul, add_zero, sub_right_comm ((2*c) • r t),
    sub_self, zero_sub, inner_neg_left]
  rw [B.left _ z]
  linarith only [he, mul_le_mul_of_nonneg_left (damping.bound ht z) hc.le]

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {C : Response U}

/-- The price line follows from a forward trial and a finite backward
solve. For a three-row nearest-neighbor trial the modified source fits
on five rows and the two spill rows have damping at least nine. -/
theorem spill_supports (hT : 0 ≤ T) (actual : Path G b T X 0 F)
    (trial : Path G b T x r f) (dual : B.Backward G (fun t => b t - (2*c) • r t) T p)
    (start : x 0 = X 0) (terminal : p T = a + (2*c) • x T)
    (damping : B.Damping G T k) (hc : 0 < c) (hk : 0 < k)
    (hi : IntegrableOn (B.spillCredit c k G p r) (Icc 0 T))
    (forced : C.forced ≤ F T - F 0 + ⟪a, X T⟫_ℝ)
    (passive : ‖C.passive‖^2 ≤ 0.768 * (c * ‖X T‖^2))
    (price : value T c a x f - (∫ t in (0 : ℝ)..T, B.spillCredit c k G p r t) ≤
      1.68 + 0.192 * C.spend) : C.Supports 1.68 0.192 := by
  apply supports_of_value forced passive
  linarith only [price, spill_le hT actual trial dual start terminal damping hc hk hi]

end Split
end
end Navier.Shear.Nonlinear.Column.SignedReturn

/-- info: 'Navier.Shear.Nonlinear.Column.SignedReturn.Split.signed_identity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.SignedReturn.Split.signed_identity

/-- info: 'Navier.Shear.Nonlinear.Column.SignedReturn.Split.band_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.SignedReturn.Split.band_le

/-- info: 'Navier.Shear.Nonlinear.Column.SignedReturn.Split.no_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.SignedReturn.Split.no_gain

/-- info: 'Navier.Shear.Nonlinear.Column.SignedReturn.Split.spill_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.SignedReturn.Split.spill_le

/-- info: 'Navier.Shear.Nonlinear.Column.SignedReturn.Split.spill_supports' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.SignedReturn.Split.spill_supports
