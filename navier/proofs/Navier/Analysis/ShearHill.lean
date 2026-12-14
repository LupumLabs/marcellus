import Navier.Analysis.ShearFlow
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp

/-!
# Growth on the full shear lattice

An edge from the streamwise component at n to the vertical component
at n+1 costs 3r and 3/r at its two ends. Reflect the prices for the
downward edges. Advection and redistribution of the vertical charges
are exact differences of a summable flux. No cutoff or time derivative
of an infinite sum is needed.
-/

namespace Navier.Shear.Hill

open Set

set_option autoImplicit false
noncomputable section

def pair (x y : Mode) : ℝ := x.u * y.u + x.v * y.v + x.w * y.w

def rate (f : Wave → Mode) (k : Wave) : ℝ := pair (f k) (rhs 12 f k)

def cost (f : Wave → Mode) (k : Wave) : ℝ := (1 + weight k) * (f k).mass

/-- Only the vertical component of the complete mean needs to vanish. -/
structure FormDomain (f : Wave → Mode) : Prop where
  finite : Summable (cost f)
  solenoidal : ∀ k, (f k).dot k = 0
  mean : (f (0,0,0)).w = 0

private def up : Wave ≃ Wave where
  toFun k := (k.1, k.2.1, k.2.2 + 1)
  invFun k := (k.1, k.2.1, k.2.2 - 1)
  left_inv k := by simp
  right_inv k := by simp

private def transport (f : Wave → Mode) (k : Wave) :=
  6 * (k.1 : ℝ) * pair (f k) (f (up k))

variable {f : Wave → Mode}

private theorem project_pair {k : Wave} {q : Mode} (h : q.dot k = 0) (z : Mode) :
    pair q (project k z) = pair q z := by
  unfold pair project
  unfold Mode.dot at h
  linear_combination -(z.dot k / weight k) * h

private theorem rate_eq {k : Wave} (div : (f k).dot k = 0) :
    rate f k = -weight k * (f k).mass + transport f k - transport f (up.symm k) -
      6 * (f k).u * ((f (up.symm k)).w + (f (up k)).w) := by
  obtain ⟨a,b,n⟩ := k
  let l := f (a,b,n-1)
  let h := f (a,b,n+1)
  let z : Mode := ⟨12 / 2 * a * (l.u - h.u) + 12 / 2 * (l.w + h.w),
    12 / 2 * a * (l.v - h.v), 12 / 2 * a * (l.w - h.w)⟩
  have eq : rate f (a,b,n) =
      -weight (a,b,n) * (f (a,b,n)).mass - pair (f (a,b,n)) (project (a,b,n) z) := by
    simp only [rate, rhs, pair, Mode.mass, z, h, l]
    ring
  rw [eq, project_pair div]
  simp only [transport, Equiv.apply_symm_apply]
  simp only [up, Equiv.coe_fn_mk, Equiv.symm_mk, pair, z, l, h]
  ring

private theorem mass_nonneg (x : Mode) : 0 ≤ x.mass := by unfold Mode.mass; positivity

private theorem mass_le (f : Wave → Mode) (k : Wave) : (f k).mass ≤ cost f k := by
  unfold cost
  exact le_mul_of_one_le_left (mass_nonneg _) (by unfold weight; exact le_add_of_nonneg_right (by positivity))

theorem FormDomain.mass (h : FormDomain f) : Summable fun k => (f k).mass :=
  Summable.of_nonneg_of_le (fun _ => mass_nonneg _) (mass_le f) h.finite

private theorem transport_bound (f : Wave → Mode) (k : Wave) :
    |transport f k| ≤ 3 * (cost f k + cost f (up k)) := by
  have point (j : Wave) : |(j.1 : ℝ)| * (f j).mass ≤ cost f j := by
    apply mul_le_mul_of_nonneg_right _ (mass_nonneg _)
    unfold weight
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (j.1 + 1 : ℝ), sq_nonneg (j.1 - 1 : ℝ)]
  have cross (x y : Mode) : |pair x y| ≤ (x.mass + y.mass) / 2 := by
    unfold pair Mode.mass
    rw [abs_le]
    constructor
    · linarith only [sq_nonneg (x.u+y.u), sq_nonneg (x.v+y.v), sq_nonneg (x.w+y.w)]
    · linarith only [sq_nonneg (x.u-y.u), sq_nonneg (x.v-y.v), sq_nonneg (x.w-y.w)]
  rw [transport, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6)]
  have next : |(k.1 : ℝ)| * (f (up k)).mass ≤ cost f (up k) := point (up k)
  linarith only [point k, next, mul_le_mul_of_nonneg_left (cross (f k) (f (up k))) (abs_nonneg (k.1 : ℝ))]

private theorem transport_sum (h : FormDomain f) : Summable (transport f) := by
  refine Summable.of_norm_bounded ((h.finite.add (up.summable_iff.mpr h.finite)).mul_left 3) ?_
  intro k
  rw [Real.norm_eq_abs]
  exact transport_bound f k

theorem FormDomain.rate_sum (h : FormDomain f) : Summable (rate f) := by
  have tr := transport_sum h
  have visc : Summable (fun k => -weight k * (f k).mass) := by
    refine (h.mass.sub h.finite).congr fun k => ?_
    simp only [cost]
    ring
  have prod : Summable (fun k => 6 * (f k).u * ((f (up.symm k)).w + (f (up k)).w)) := by
    refine Summable.of_norm_bounded (((h.mass.add h.mass).add
      ((up.symm.summable_iff.mpr h.mass).add (up.summable_iff.mpr h.mass))).mul_left 3) ?_
    intro k
    rw [Real.norm_eq_abs, abs_le]
    simp only [Function.comp_apply, Mode.mass]
    constructor <;> nlinarith [sq_nonneg ((f k).u + (f (up.symm k)).w),
      sq_nonneg ((f k).u + (f (up k)).w), sq_nonneg ((f k).u - (f (up.symm k)).w),
      sq_nonneg ((f k).u - (f (up k)).w)]
  exact (((visc.add tr).sub (up.symm.summable_iff.mpr tr)).sub prod).congr
    fun k => (rate_eq (h.solenoidal k)).symm

/-- The two charges paid by a vertical Fourier row. The bound on the
reciprocal is uniform so shifted fluxes are absolutely summable. -/
structure Prices (r : Wave → ℝ) (κ : ℝ) : Prop where
  bounded : ∀ k, r k ∈ Icc (1/20 : ℝ) 20
  row : ∀ (a b n : ℤ) (q : Mode), q.dot (a,b,n) = 0 →
    ((a,b,n) = (0,0,0) → q.w = 0) →
    3 * (r (a,b,n) + r (a,b,-n)) * q.u^2 +
      (3 / r (a,b,n-1) + 3 / r (a,b,-n-1)) * q.w^2 ≤
      (weight (a,b,n) + κ) * q.mass

private def flux (r : Wave → ℝ) (f : Wave → Mode) (k : Wave) : ℝ :=
  let (a,b,n) := k
  transport f k + 3 / r k * (f (up k)).w^2 - 3 / r (a,b,-n-1) * (f k).w^2

variable {r : Wave → ℝ} {κ : ℝ}

private theorem Prices.flux_sum (p : Prices r κ) (h : FormDomain f) : Summable (flux r f) := by
  have charge (i : Wave → Wave) (g : Wave → Mode) (hg : Summable fun k => (g k).mass) :
      Summable fun k => 3 / r (i k) * (g k).w^2 := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (hg.mul_left 60)
    · have hr : 0 < r (i k) := by linarith only [(p.bounded (i k)).1]
      positivity
    · have le : 3 / r (i k) ≤ 60 := by
        have hr := (p.bounded (i k)).1
        rw [div_le_iff₀ (by linarith)]
        linarith only [hr]
      unfold Mode.mass
      linarith only [mul_le_mul_of_nonneg_right le (sq_nonneg (g k).w),
        sq_nonneg (g k).u, sq_nonneg (g k).v]
  exact ((transport_sum h).add (charge id (f ∘ up) (up.summable_iff.mpr h.mass))).sub
    (charge (fun k => (k.1,k.2.1,-k.2.2-1)) f h.mass)

private theorem edge {p : ℝ} (hp : 1/20 ≤ p) (x y : ℝ) :
    -6 * x * y ≤ 3 * p * x^2 + 3 / p * y^2 := by
  have pos : 0 < p := by linarith
  field_simp
  linarith only [sq_nonneg (p*x+y)]

private theorem Prices.point (p : Prices r κ) (h : FormDomain f) (k : Wave) :
    rate f k ≤ κ * (f k).mass + flux r f k - flux r f (up.symm k) := by
  obtain ⟨a,b,n⟩ := k
  have div := h.solenoidal (a,b,n)
  have row := p.row a b n _ div (fun eq => by rw [eq]; exact h.mean)
  have next := edge (p.bounded (a,b,n)).1 (f (a,b,n)).u (f (a,b,n+1)).w
  have prev := edge (p.bounded (a,b,-n)).1 (f (a,b,n)).u (f (a,b,n-1)).w
  rw [rate_eq div]
  simp only [flux, Equiv.apply_symm_apply]
  simp only [up, Equiv.coe_fn_mk, Equiv.symm_mk,
    show -(n-1)-1 = -n by omega]
  linarith only [row, next, prev]

theorem Prices.growth (p : Prices r κ) (h : FormDomain f) :
    (∑' k, rate f k) ≤ κ * ∑' k, (f k).mass := by
  have flow := (p.flux_sum h).hasSum
  have shifted := up.symm.hasSum_iff.mpr flow
  simpa only [add_sub_cancel_right] using
    hasSum_le (p.point h) h.rate_sum.hasSum (((h.mass.hasSum.mul_left κ).add flow).sub shifted)

end
end Navier.Shear.Hill

/-- info: 'Navier.Shear.Hill.FormDomain.rate_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Hill.FormDomain.rate_sum

/-- info: 'Navier.Shear.Hill.Prices.growth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Hill.Prices.growth
