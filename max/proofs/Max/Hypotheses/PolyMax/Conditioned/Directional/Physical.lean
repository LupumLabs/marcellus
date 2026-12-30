import Max.Hypotheses.PolyMax.Conditioned.Directional.Count
import Max.Hypotheses.PolyMax.Conditioned.Directional.Regular

/-! # A signed directional count with root-dependent physical radii

At a regular root, `Ratio` is a bound on the field normalized by
the inverse Jacobian. Symmetry lets us express it without inverses,
using every scalar projection and its own slope. In particular a
regularity assumption is unnecessary for distinct active sites.
-/

namespace Max.Hypotheses.PolyMax.Conditioned.Directional

open Electrostatics Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n a c h : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {d R κ : ℝ}

/-- The directional slope, measured relative to the supremum of the
same signed projection on the closed observation ball. -/
def Ratio (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (R κ : ℝ) : Prop :=
  ∀ v y : Space, dist y x ≤ R →
    κ * |⟪v,field p q y⟫| ≤ R * ‖fderiv ℝ (field p q) x v‖

theorem Ratio.nondegenerate (ratio : Ratio p q x R κ) (hp : Function.Injective p)
    (active : ∃ i, q i ≠ 0) (root : Equilibrium p q x) (hr : 0 < R) (hk : 0 < κ) :
    Nondegenerate p q x := by
  apply regular hp active root (C := R/κ) hr
  intro v y hy
  rw [div_mul_eq_mul_div, le_div_iff₀ hk,mul_comm]
  exact ratio v y hy

/-- A radius as small as `d / 2^(a*(h+1)+6)` and a ratio as small as
`2^(-c*(h+1))` suffice at a root with a gap of h octaves on both sides.
The label, gap, radius and ratio are chosen after the root. -/
def Responsive (p : Fin n → Space) (q : Fin n → ℝ) (a c : ℕ) (x : Space) : Prop :=
  Equilibrium p q x ∧ ∃ (d : ℝ) (j : Fin n) (h : ℕ) (R κ : ℝ),
    (∃ i, dist x (p i) = d) ∧ (∀ i, d ≤ dist x (p i)) ∧ Adaptive.gap p x j h ∧
    d / 2^(a*(h+1)+6) ≤ R ∧ R ≤ d ∧ 1 ≤ 2^(c*(h+1)) * κ ∧ Ratio p q x R κ

private theorem as_test (hp : Function.Injective p) (active : ∃ i, q i ≠ 0)
    (root : Equilibrium p q x) (hd : 0 < d) (minim : ∀ i, d ≤ dist x (p i))
    (low : d/2^(a+6) ≤ R) (high : R ≤ d) (gain : 1 ≤ 2^c * κ)
    (ok : Ratio p q x R κ) : Test p q x d a (a+c) := by
  have hr : 0 < R := (by positivity : 0 < d/2^(a+6)).trans_le low
  have hk : 0 < κ := pos_of_mul_pos_right (zero_lt_one.trans_le gain) (by positivity)
  refine ⟨ok.nondegenerate hp active root hr hk,hd,fun i => by linarith [minim i],
    Nat.le_add_right ..,fun b y hy => ?_⟩
  obtain ⟨v,hv,sl⟩ := slope_eq root.1 q b
  rw [hv,sl]
  calc
    _ ≤ (2^c*κ) * |⟪v,field p q y⟫| := le_mul_of_one_le_left (abs_nonneg _) gain
    _ ≤ 2^c * (R * ‖fderiv ℝ (field p q) x v‖) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ok v y (hy.trans low)) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      gcongr
      · norm_num
      · omega

theorem Responsive.eligible (hp : Function.Injective p) (active : ∃ i, q i ≠ 0)
    (ok : Responsive p q a c x) : Eligible p q (cost n a (a+c)) x := by
  obtain ⟨root,d,j,h,R,κ,hit,minim,gap,low,high,gain,ratio⟩ := ok
  have hd : 0 < d := by
    obtain ⟨i,e⟩ := hit
    exact (dist_pos.mpr (root.1 i)).trans_eq e
  exact ⟨d,j,h,_,_,hit,minim,gap,as_test hp active root hd minim low high gain ratio,
    le_of_eq (by unfold cost; ring)⟩

/-- A polynomial bound for the physical slope-to-supremum criterion.
No genericity or finiteness assumption on the full root locus is used. -/
theorem responsive_count : ∃ C : ℕ, ∀ {n : ℕ} (p : Fin n → Space) (q : Fin n → ℝ)
    (a c : ℕ), Function.Injective p → (∃ i, q i ≠ 0) →
    {x | Responsive p q a c x}.encard ≤ ↑(C * n * (n*(1+a)+c)^3 : ℕ) := by
  obtain ⟨C,m⟩ := encard
  refine ⟨C * 133^3,fun {n} p q a c hp active => ?_⟩
  have hn : 0 < n := Nat.zero_lt_of_lt active.choose.isLt
  have sub : {x | Responsive p q a c x} ⊆ {x | Eligible p q (cost n a (a+c)) x} :=
    fun _ hx => Responsive.eligible hp active hx
  refine ((encard_le_encard sub).trans (m _ p q)).trans ?_
  apply Nat.cast_le.mpr
  have le : n + cost n a (a+c) ≤ 133*(n*(1+a)+c) := by
    unfold cost
    nlinarith [Nat.mul_le_mul_right a hn]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 3)).trans_eq (by ring)

end
end Max.Hypotheses.PolyMax.Conditioned.Directional
