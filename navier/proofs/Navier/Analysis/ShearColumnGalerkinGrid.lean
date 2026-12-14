import Navier.Analysis.ShearColumnGalerkinResidual

/-!
# Certified time cells for the scalar price

The trial detector and its dual must match across knots. Their derivatives
may jump there. Enclose one signed density over each open cell, multiply
by its width, and pay once for the terminal defect.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band

open SignedReturn Set Real
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {S : Band} {V : ℝ → Velocity} {T t : ℝ} {u x p : ℝ → S.Field}

def primalDefect (V : ℝ → Velocity) (T : ℝ) (x : ℝ → S.Field) (t : ℝ) :=
  deriv x t - S.reverseOp V T t (x t)

def dualDefect (V : ℝ → Velocity) (T : ℝ) (p : ℝ → S.Field) (t : ℝ) :=
  deriv p t - S.transport (V (T-t)) (p t) - S.damping (p t) + S.sourceTest t

def density (V : ℝ → Velocity) (T : ℝ) (x p : ℝ → S.Field) (t : ℝ) :=
  ⟪S.sourceTest t, x t⟫_ℝ - lower p (primalDefect V T x) (dualDefect V T p) t

def endpoint (T : ℝ) (x p : ℝ → S.Field) :=
  let c := massPrice 0.192 T
  ⟪S.sourceTest T, x T⟫_ℝ + c * ‖x T‖^2 + 2*T * ‖S.sourceTest T + (2*c) • x T - p T‖^2

/-- The time domain is covered exactly. An upper bound on the signed
density may be negative, and no cell may be traversed backwards. -/
structure Grid (V : ℝ → Velocity) (T : ℝ) (x p : ℝ → S.Field) where
  n : ℕ
  knot : ℕ → ℝ
  cap : ℕ → ℝ
  first : knot 0 = 0
  last : knot n = T
  order : ∀ i < n, knot i < knot (i+1)
  seed : x 0 = S.detector
  primal : ContinuousOn x (Icc 0 T)
  dual : ContinuousOn p (Icc 0 T)
  check : ∀ i < n, ∀ t ∈ Ioo (knot i) (knot (i+1)),
    DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ p t ∧ density V T x p t ≤ cap i

/-- A projected scalar may exchange energy with omitted waves. q is the
defect of the rescaled dual equation. e counts squared rescaled exterior
mass, and d pays for exterior launch energy in physical units. -/
structure Projected (V : ℝ → Velocity) (T : ℝ) (u x p : ℝ → S.Field) (d : ℝ) where
  q : ℝ → S.Field
  e : ℝ → ℝ
  row : Dual (S.reverseOp V T) S.sourceTest T (S.rescaled T u) q
  continuous : ContinuousOn e (Icc 0 T)
  nonneg : ∀ t ∈ Icc 0 T, 0 ≤ e t
  launch : 0 ≤ d ∧ e T ≤ exp (-T)^2 / 2 * d
  guard : ∀ t ∈ Ioo 0 T, ⟪q t, x t⟫_ℝ = 0 ∧ ⟪q t, p t⟫_ℝ = 0
  exchange : ∀ t ∈ Ioo 0 T, ∃ v, HasDerivAt e v t ∧
    -2 * ⟪q t, S.rescaled T u t⟫_ℝ ≤ v

/-- Construct the exchange estimate for any exterior Hilbert space.
In reverse time its free part is accretive. Only its action on the
current exterior state Z is needed, so it may be unbounded. -/
def Projected.ofExterior {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℝ} (q : ℝ → S.Field) (Z : ℝ → H) (C : ℝ → S.Field →ₗ[ℝ] H)
    (row : Dual (S.reverseOp V T) S.sourceTest T (S.rescaled T u) q)
    (cont : ContinuousOn Z (Icc 0 T))
    (launch : 0 ≤ d ∧ ‖Z T‖^2 ≤ exp (-T)^2 / 2 * d)
    (guard : ∀ t ∈ Ioo 0 T, C t (x t) = 0 ∧ C t (p t) = 0)
    (skew : ∀ t ∈ Ioo 0 T, ∀ z, ⟪q t,z⟫_ℝ = -⟪Z t,C t z⟫_ℝ)
    (ext : ∀ t ∈ Ioo 0 T, ∃ w, HasDerivAt Z (C t (S.rescaled T u t) + w) t ∧
      0 ≤ ⟪Z t,w⟫_ℝ) : Projected V T u x p d where
  q := q
  e t := ‖Z t‖^2
  row := row
  continuous := cont.norm.pow 2
  nonneg := fun _ _ => sq_nonneg _
  launch := launch
  guard t ht := by rw [skew t ht, skew t ht, (guard t ht).1, (guard t ht).2]; simp
  exchange t ht := by
    obtain ⟨w,hw,pos⟩ := ext t ht
    have e := HasDerivAt.inner ℝ hw hw
    simp_rw [real_inner_self_eq_norm_sq] at e
    refine ⟨_, e, ?_⟩
    rw [skew t ht, real_inner_comm (Z t) (C t (S.rescaled T u t) + w), inner_add_right]
    linarith only [pos]

def Forward.projected (flow : S.Forward V T u) (x p : ℝ → S.Field) :
    Projected V T u x p 0 where
  q := 0
  e := 0
  row := flow.dual
  continuous := continuousOn_const
  nonneg := fun _ _ => le_rfl
  launch := by simp
  guard := by simp
  exchange := fun t _ => ⟨0, hasDerivAt_const t 0, by simp⟩

namespace Grid

variable {d : ℝ} (w : Grid V T x p)

def price := endpoint T x p + ∑ i ∈ Finset.range w.n, (w.knot (i+1) - w.knot i) * w.cap i

private theorem mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ w.n) : w.knot i ≤ w.knot j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (w.order j (by omega)).le

private theorem cell (flow : Projected V T u x p d) (i : ℕ) (hi : i < w.n) :
    let A := fun t => potential (S.rescaled T u) x p t + t * flow.e t
    A (w.knot i) - A (w.knot (i+1)) ≤ (w.knot (i+1) - w.knot i) * w.cap i := by
  intro A
  have left : 0 ≤ w.knot i := w.first.symm.trans_le (w.mono (Nat.zero_le i) hi.le)
  have right : w.knot (i+1) ≤ T := (w.mono hi le_rfl).trans_eq w.last
  have slope (t : ℝ) (ht : t ∈ Ioo (w.knot i) (w.knot (i+1))) :
      DifferentiableAt ℝ A t ∧ -w.cap i ≤ deriv A t := by
    obtain ⟨dx,dp,cap⟩ := w.check i hi t ht
    have h : t ∈ Ioo (0:ℝ) T := ⟨left.trans_lt ht.1, ht.2.trans_le right⟩
    obtain ⟨a,ha,low⟩ := potential_rate (x := x) (p := p)
      (r := primalDefect V T x) (s := dualDefect V T p) flow.row h
      (dx.hasDerivAt.congr_deriv (by unfold primalDefect; abel))
      ⟨_, dp.hasDerivAt, fun z => by
        rw [dualDefect, reverseOp, S.adjoint]
        simp only [inner_add_left, inner_sub_left, inner_neg_left]
        ring⟩ (S.dissipative _)
    obtain ⟨v,hv,exchange⟩ := flow.exchange t h
    obtain ⟨hx,hp⟩ := flow.guard t h
    rw [hx, inner_sub_right (flow.q t), hp] at low
    have dA := ha.add ((hasDerivAt_id' t).mul hv)
    refine ⟨dA.differentiableAt, ?_⟩
    erw [dA.deriv]
    unfold density at cap
    linarith only [cap, low, flow.nonneg t (Ioo_subset_Icc_self h),
      mul_le_mul_of_nonneg_left exchange h.1.le]
  have cont : ContinuousOn A (Icc (w.knot i) (w.knot (i+1))) :=
    ((potential_cont flow.row.state w.primal w.dual).add
      (continuousOn_id.mul flow.continuous)).mono (Icc_subset_Icc left right)
  obtain ⟨t,ht,e⟩ := exists_deriv_eq_slope A (w.order i hi) cont
    (fun s hs => (slope s hs).1.differentiableWithinAt)
  have h := (le_div_iff₀ (sub_pos.mpr (w.order i hi))).mp ((slope t ht).2.trans_eq e)
  linarith only [h]

/-- The exchange cancels in the potential plus t times exterior mass. -/
theorem projected_bound (w : Grid V T x p) (flow : Projected V T u x p d) :
    ⟪S.detector, u T⟫_ℝ / 2 - 0.192 * (‖u 0‖^2 / 2 + d) ≤ w.price := by
  have ht := w.mono (Nat.zero_le w.n) le_rfl
  rw [w.first, w.last] at ht
  have h := Finset.sum_le_sum (s := Finset.range w.n)
    (fun i hi => w.cell flow i (Finset.mem_range.mp hi))
  let A := fun t => potential (S.rescaled T u) x p t + t * flow.e t
  rw [Finset.sum_range_sub' (fun i => A (w.knot i)), w.first, w.last] at h
  unfold A potential at h
  rw [w.seed, rescaled_start, rescaled_end, zero_mul, add_zero] at h
  unfold price endpoint
  dsimp
  linarith only [h, terminal ht (S.sourceTest T) (u 0) (x T) (p T),
    exterior_price ht flow.launch.1 flow.launch.2]

theorem bound (w : Grid V T x p) (flow : S.Forward V T u) :
    ⟪S.detector, u T⟫_ℝ / 2 - 0.192 * (‖u 0‖^2 / 2) ≤ w.price := by
  simpa only [add_zero] using w.projected_bound (flow.projected x p)

end Grid
end
end Navier.Shear.Nonlinear.Column.Galerkin.Band

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.Grid.bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.Grid.bound

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.Grid.projected_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.Grid.projected_bound

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.Projected.ofExterior' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.Projected.ofExterior
