import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Real mild equations for the shear branch

The regular trajectory space can differ from the energy space. The map
`N` includes tracing, normalizing and propagating the adjoint seed. The
bilinear maps include the time integrals and the duration factor.

A budget tests the residual of any proposed center, two local operator
estimates and scalar inequalities. Its two radii need not agree, and the
weight in the contraction argument can be chosen independently.
-/

namespace Navier.Shear.Nonlinear

set_option autoImplicit false
noncomputable section

structure MildSystem (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  p : X
  N : X → X
  B : X →ₗ[ℝ] X →ₗ[ℝ] X
  A : X →ₗ[ℝ] X →ₗ[ℝ] X

namespace MildSystem

open Set
open scoped NNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : MildSystem X) {ε r s : ℝ} {c z y : X × X}

def update (ε : ℝ) (z : X × X) : X × X :=
  (D.N z.2 + ε • D.B z.1 z.1, D.p + ε • D.A z.1 z.2)

def Solves (ε : ℝ) (z : X × X) : Prop :=
  z.1 = D.N z.2 + ε • D.B z.1 z.1 ∧ z.2 = D.p + ε • D.A z.1 z.2

theorem solves_iff : D.Solves ε z ↔ D.update ε z = z := by
  rw [Prod.ext_iff]
  exact and_congr eq_comm eq_comm

def InBox (c : X × X) (r s : ℝ) (z : X × X) : Prop :=
  ‖z.1 - c.1‖ ≤ r ∧ ‖z.2 - c.2‖ ≤ s

/-- The two scalar invariance tests use the *actual* residual at `c`.
In the difference of the bilinear terms one factor can still be bounded
at the center itself. -/
structure Budget (ε : ℝ) (c : X × X) (r s : ℝ) where
  u : ℝ
  v : ℝ
  L : ℝ
  β : ℝ
  α : ℝ
  k : ℝ
  q : ℝ
  hr : 0 ≤ r
  hs : 0 ≤ s
  hu : ‖c.1‖ ≤ u
  hv : ‖c.2‖ ≤ v
  hL : 0 ≤ L
  hβ : 0 ≤ β
  hα : 0 ≤ α
  hk : 0 < k
  hq : q ∈ Ico (0 : ℝ) 1
  lip : ∀ ψ φ : X, ‖ψ - c.2‖ ≤ s → ‖φ - c.2‖ ≤ s → ‖D.N ψ - D.N φ‖ ≤ L * ‖ψ - φ‖
  B_le : ∀ x y : X, ‖D.B x y‖ ≤ β * ‖x‖ * ‖y‖
  A_le : ∀ x y : X, ‖D.A x y‖ ≤ α * ‖x‖ * ‖y‖
  forward : ‖(D.update ε c).1 - c.1‖ + (L * s + |ε| * β * ((u + r) * r + r * u)) ≤ r
  backward : ‖(D.update ε c).2 - c.2‖ + |ε| * α * ((u + r) * s + r * v) ≤ s
  row₁ : L / k + |ε| * β * ((u + r) + (u + r)) ≤ q
  row₂ : |ε| * α * ((u + r) + k * (v + s)) ≤ q

private theorem bilinear_sub_le (T : X →ₗ[ℝ] X →ₗ[ℝ] X) {b : ℝ}
    (h : ∀ x y : X, ‖T x y‖ ≤ b * ‖x‖ * ‖y‖) (x y t w : X) :
    ‖T x y - T t w‖ ≤ b * (‖x‖ * ‖y - w‖ + ‖x - t‖ * ‖w‖) := by
  have e : T x y - T t w = T x (y - w) + T (x - t) w := by
    rw [map_sub, map_sub, LinearMap.sub_apply, sub_add_sub_cancel]
  rw [e, mul_add, ← mul_assoc, ← mul_assoc]
  exact (norm_add_le _ _).trans (add_le_add (h _ _) (h _ _))

namespace Budget

variable {D} (b : D.Budget ε c r s)
include b

theorem center : InBox c r s c := by
  simpa [InBox] using And.intro b.hr b.hs

theorem norm_le (hz : InBox c r s z) : ‖z.1‖ ≤ b.u + r ∧ ‖z.2‖ ≤ b.v + s := by
  constructor
  · calc
      ‖z.1‖ = ‖c.1 + (z.1 - c.1)‖ := by rw [add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add b.hu hz.1)
  · calc
      ‖z.2‖ = ‖c.2 + (z.2 - c.2)‖ := by rw [add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add b.hv hz.2)

theorem difference (hz : InBox c r s z) (hy : InBox c r s y) :
    ‖(D.update ε z).1 - (D.update ε y).1‖ ≤ b.L * ‖z.2 - y.2‖ +
      |ε| * b.β * (‖z.1‖ * ‖z.1 - y.1‖ + ‖z.1 - y.1‖ * ‖y.1‖) ∧
    ‖(D.update ε z).2 - (D.update ε y).2‖ ≤
      |ε| * b.α * (‖z.1‖ * ‖z.2 - y.2‖ + ‖z.1 - y.1‖ * ‖y.2‖) := by
  unfold update
  dsimp only
  constructor
  · rw [add_sub_add_comm, ← smul_sub, mul_assoc |ε|]
    refine (norm_add_le _ _).trans (add_le_add (b.lip _ _ hz.2 hy.2) ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (bilinear_sub_le _ b.B_le _ _ _ _) (abs_nonneg _)
  · rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc |ε|]
    exact mul_le_mul_of_nonneg_left (bilinear_sub_le _ b.A_le _ _ _ _) (abs_nonneg _)

theorem invariant (hz : InBox c r s z) : InBox c r s (D.update ε z) := by
  obtain ⟨f, g⟩ := b.difference hz b.center
  have hL := b.hL
  have hβ := b.hβ
  have hα := b.hα
  have hr := b.hr
  have hs := b.hs
  have hu := b.hu
  have hv := b.hv
  have hu₀ := (norm_nonneg _).trans hu
  have hv₀ := (norm_nonneg _).trans hv
  obtain ⟨hw, _⟩ := b.norm_le hz
  obtain ⟨h₁, h₂⟩ := hz
  constructor
  · calc
      _ ≤ ‖(D.update ε z).1 - (D.update ε c).1‖ + ‖(D.update ε c).1 - c.1‖ :=
        norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ _ := by
        rw [add_comm]
        refine le_trans (add_le_add_right f _) (le_trans ?_ b.forward)
        gcongr
  · calc
      _ ≤ ‖(D.update ε z).2 - (D.update ε c).2‖ + ‖(D.update ε c).2 - c.2‖ :=
        norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ _ := by
        rw [add_comm]
        refine le_trans (add_le_add_right g _) (le_trans ?_ b.backward)
        gcongr

omit b in
private def scale (k : ℝ) (z : X × X) : X × X := (z.1, k • z.2)

omit b in
private theorem cancel_scale {k : ℝ} (hk : 0 < k) (z : X × X) :
    scale k⁻¹ (scale k z) = z := by
  simp [scale, inv_smul_smul₀ hk.ne']

omit b in
private theorem dist_scale {k : ℝ} (hk : 0 < k) (z y : X × X) :
    dist (scale k z) (scale k y) = max ‖z.1 - y.1‖ (k * ‖z.2 - y.2‖) := by
  rw [Prod.dist_eq]
  simp only [scale, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos hk]

theorem contraction (hz : InBox c r s z) (hy : InBox c r s y) :
    max ‖(D.update ε z).1 - (D.update ε y).1‖ (b.k * ‖(D.update ε z).2 - (D.update ε y).2‖) ≤
      b.q * max ‖z.1 - y.1‖ (b.k * ‖z.2 - y.2‖) := by
  obtain ⟨f, g⟩ := b.difference hz hy
  let d := max ‖z.1 - y.1‖ (b.k * ‖z.2 - y.2‖)
  have hk := b.hk
  have h₁ : ‖z.1 - y.1‖ ≤ d := le_max_left _ _
  have h₂ : ‖z.2 - y.2‖ ≤ d / b.k := by
    rw [le_div_iff₀ hk, mul_comm]
    exact le_max_right _ _
  have hd := (norm_nonneg _).trans h₁
  have hL := b.hL
  have hβ := b.hβ
  have hα := b.hα
  obtain ⟨hw, _⟩ := b.norm_le hz
  obtain ⟨hu, hv⟩ := b.norm_le hy
  have hu₀ := (norm_nonneg _).trans hu
  have hv₀ := (norm_nonneg _).trans hv
  apply max_le
  · refine f.trans ?_
    calc
      _ ≤ b.L * (d / b.k) + |ε| * b.β * ((b.u + r) * d + d * (b.u + r)) := by gcongr
      _ = (b.L / b.k + |ε| * b.β * ((b.u + r) + (b.u + r))) * d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right b.row₁ hd
  · refine (mul_le_mul_of_nonneg_left g hk.le).trans ?_
    calc
      _ ≤ b.k * (|ε| * b.α * ((b.u + r) * (d / b.k) + d * (b.v + s))) := by gcongr
      _ = |ε| * b.α * ((b.u + r) + b.k * (b.v + s)) * d := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right b.row₂ hd

private theorem scaled_contraction (hz : InBox c r s z) (hy : InBox c r s y) :
    dist (scale b.k (D.update ε z)) (scale b.k (D.update ε y)) ≤
      b.q * dist (scale b.k z) (scale b.k y) := by
  rw [dist_scale b.hk, dist_scale b.hk]
  exact b.contraction hz hy

/-- The scale changes the product metric into the weighted maximum metric.
In these coordinates the closed product box is complete. -/
theorem existsUnique [CompleteSpace X] : ∃! z, InBox c r s z ∧ D.Solves ε z := by
  let C : Set (X × X) := {x | InBox c r s (scale b.k⁻¹ x)}
  have closed : IsClosed C := by
    change IsClosed ({x : X × X | ‖x.1 - c.1‖ ≤ r} ∩ {x | ‖b.k⁻¹ • x.2 - c.2‖ ≤ s})
    exact (isClosed_le (continuous_fst.sub continuous_const).norm continuous_const).inter
      (isClosed_le ((continuous_const.smul continuous_snd).sub continuous_const).norm continuous_const)
  let F := fun x : X × X => scale b.k (D.update ε (scale b.k⁻¹ x))
  have maps : MapsTo F C C := by
    intro x hx
    change InBox c r s (scale b.k⁻¹ (scale b.k _))
    rw [cancel_scale b.hk]
    exact b.invariant hx
  have k : ∀ x : X × X, scale b.k (scale b.k⁻¹ x) = x := by
    intro x
    simp [scale, smul_inv_smul₀ b.hk.ne']
  have h : ContractingWith (⟨b.q, b.hq.1⟩ : ℝ≥0) (maps.restrict F C C) := by
    refine ⟨b.hq.2, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have a := b.scaled_contraction (z := scale b.k⁻¹ x.val) (y := scale b.k⁻¹ y.val)
      x.property y.property
    rw [k, k] at a
    exact a
  have hc : scale b.k c ∈ C := by
    change InBox c r s (scale b.k⁻¹ (scale b.k c))
    rw [cancel_scale b.hk]
    exact b.center
  obtain ⟨x, hx, hfix, _⟩ := ContractingWith.exists_fixedPoint' closed.isComplete maps h hc
    (edist_ne_top _ _)
  have he : D.update ε (scale b.k⁻¹ x) = scale b.k⁻¹ x := by
    have a := congrArg (scale b.k⁻¹) hfix.eq
    unfold F at a
    rwa [cancel_scale b.hk] at a
  refine ⟨scale b.k⁻¹ x, ⟨hx, D.solves_iff.mpr he⟩, ?_⟩
  rintro y ⟨hy, hsol⟩
  have a := b.scaled_contraction hy (show InBox c r s (scale b.k⁻¹ x) from hx)
  rw [D.solves_iff.mp hsol, he] at a
  have eq := dist_le_zero.mp (le_of_not_gt fun hpos =>
    (mul_lt_of_lt_one_left hpos b.hq.2).not_ge a)
  simpa only [cancel_scale b.hk] using congrArg (scale b.k⁻¹) eq

theorem error (hz : InBox c r s z) (hy : InBox c r s y) (hsol : D.Solves ε z) :
    max ‖y.1 - z.1‖ (b.k * ‖y.2 - z.2‖) ≤
      max ‖y.1 - (D.update ε y).1‖ (b.k * ‖y.2 - (D.update ε y).2‖) / (1 - b.q) := by
  have a := b.scaled_contraction hy hz
  rw [D.solves_iff.mp hsol] at a
  have t := dist_triangle (scale b.k y) (scale b.k (D.update ε y)) (scale b.k z)
  rw [← dist_scale b.hk, ← dist_scale b.hk, le_div_iff₀ (sub_pos.mpr b.hq.2)]
  linarith only [a, t]

end Budget
end MildSystem
end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.MildSystem.Budget.existsUnique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.MildSystem.Budget.existsUnique

/-- info: 'Navier.Shear.Nonlinear.MildSystem.Budget.error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.MildSystem.Budget.error
