import Navier.Analysis.ShearBranchBudget

/-!
# Explicit bounds for the real mild branch

At the linear seed the two residuals are purely bilinear. We evaluate
the scalar budget with the conservative constants, using only
real parameters. No extension to complex parameters is required.
-/

namespace Navier.Shear.Nonlinear.MildSystem

open Set
set_option autoImplicit false
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : MildSystem X) {ε δ : ℝ} {z y : X × X}

/-- Convert the seed estimates into a residual budget. The forward bound
uses `150 ^ 2 + 250 * 100 + 100 * 150 = 250 ^ 2`. -/
def seedBudget {v L s k q : ℝ} (hε : 0 ≤ ε)
    (hs : 0 ≤ s) (hL : 0 ≤ L) (hk : 0 < k) (hq : q ∈ Ico (0 : ℝ) 1)
    (hp : ‖D.p‖ ≤ v) (hf : ‖D.N D.p‖ ≤ 150)
    (hlip : ∀ ψ φ : X, ‖ψ - D.p‖ ≤ s → ‖φ - D.p‖ ≤ s → ‖D.N ψ - D.N φ‖ ≤ L * ‖ψ - φ‖)
    (hB : ∀ x y : X, ‖D.B x y‖ ≤ 50 * ‖x‖ * ‖y‖)
    (hA : ∀ x y : X, ‖D.A x y‖ ≤ 100 * ‖x‖ * ‖y‖)
    (forward : L * s + ε * 50 * 250^2 ≤ 100)
    (backward : ε * 100 * 250 * (v + s) ≤ s)
    (row₁ : L / k + ε * 50 * 500 ≤ q)
    (row₂ : ε * 100 * (250 + k * (v + s)) ≤ q) :
    D.Budget ε (D.N D.p, D.p) 100 s where
  u := 150
  v := v
  L := L
  β := 50
  α := 100
  k := k
  q := q
  hr := by norm_num
  hs := hs
  hu := hf
  hv := hp
  hL := hL
  hβ := by norm_num
  hα := by norm_num
  hk := hk
  hq := hq
  lip := hlip
  B_le := hB
  A_le := hA
  forward := by
    simp only [update, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
    have bound : ε * ‖D.B (D.N D.p) (D.N D.p)‖ ≤ ε * (50 * 150 * 150) := by
      apply mul_le_mul_of_nonneg_left _ hε
      exact (hB _ _).trans (by gcongr)
    linarith only [forward, bound]
  backward := by
    simp only [update, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
    have bound : ε * ‖D.A (D.N D.p) D.p‖ ≤ ε * (100 * 150 * v) := by
      apply mul_le_mul_of_nonneg_left _ hε
      exact (hA _ _).trans (by gcongr)
    linarith only [backward, bound]
  row₁ := by rw [abs_of_nonneg hε]; linarith only [row₁]
  row₂ := by rw [abs_of_nonneg hε]; linarith only [row₂]

/-- Bounds on the free adjoint, its normalized seed and the two Duhamel operators. -/
structure Bounds : Prop where
  p_le : ‖D.p‖ ≤ 18
  seed_le : ‖D.N D.p‖ ≤ 150
  lip : ∀ ψ φ : X, ‖ψ - D.p‖ ≤ 1 / 5 → ‖φ - D.p‖ ≤ 1 / 5 →
    ‖D.N ψ - D.N φ‖ ≤ 396 * ‖ψ - φ‖
  B_le : ∀ x y : X, ‖D.B x y‖ ≤ 50 * ‖x‖ * ‖y‖
  A_le : ∀ x y : X, ‖D.A x y‖ ≤ 100 * ‖x‖ * ‖y‖

def InBall (z : X × X) : Prop := InBox (D.N D.p, D.p) 100 (1 / 5) z

/-- The component defects are at most 80.45 and 0.182. The Lipschitz
row sums in the weighted maximum metric are at most 0.802 and 0.374. -/
def budget (h : D.Bounds) (hε : ε ∈ Icc (0 : ℝ) (4 / 10^7)) :
    D.Budget ε (D.N D.p, D.p) 100 (1 / 5) :=
  D.seedBudget (k := 500) (q := 401 / 500) (L := 396) (v := 18)
    hε.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num [Set.mem_Ico])
    h.p_le h.seed_le h.lip h.B_le h.A_le
    (by trans 80.45 <;> linarith only [hε.2])
    (by trans 0.182 <;> linarith only [hε.2])
    (by linarith only [hε.2])
    (by trans 0.374 <;> linarith only [hε.2])

theorem norm_le (h : D.Bounds) (hz : D.InBall z) :
    ‖z.1‖ ≤ 250 ∧ ‖z.2‖ ≤ 91 / 5 := by
  obtain ⟨hw, hp⟩ := (D.budget (ε := 0) h (by norm_num [Set.mem_Icc])).norm_le hz
  change ‖z.1‖ ≤ 150 + 100 at hw
  change ‖z.2‖ ≤ 18 + 1 / 5 at hp
  constructor <;> linarith only [hw, hp]

theorem existsUnique [CompleteSpace X] (h : D.Bounds) (hε : ε ∈ Icc (0 : ℝ) (4 / 10^7)) :
    ∃! z, D.InBall z ∧ D.Solves ε z :=
  (D.budget h hε).existsUnique

theorem error (h : D.Bounds) (hε : ε ∈ Icc (0 : ℝ) (4 / 10^7))
    (hz : D.InBall z) (hy : D.InBall y) (sz : D.Solves ε z) :
    max ‖y.1 - z.1‖ (500 * ‖y.2 - z.2‖) ≤
      max ‖y.1 - (D.update ε y).1‖ (500 * ‖y.2 - (D.update ε y).2‖) / (1 - 401 / 500) :=
  (D.budget h hε).error hz hy sz

/-- A second solution at another parameter gives an exact residual at the
first parameter. The seed terms cancel because the system is unchanged. -/
theorem param_error {c : X × X} {r s : ℝ} (b : D.Budget ε c r s)
    (hz : InBox c r s z) (hy : InBox c r s y) (sz : D.Solves ε z) (sy : D.Solves δ y) :
    max ‖y.1 - z.1‖ (b.k * ‖y.2 - z.2‖) ≤
      max (|δ - ε| * (b.β * (b.u + r) * (b.u + r)))
        (b.k * (|δ - ε| * (b.α * (b.u + r) * (b.v + s)))) / (1 - b.q) := by
  refine (b.error hz hy sz).trans (div_le_div_of_nonneg_right ?_ (sub_pos.mpr b.hq.2).le)
  have e : y - D.update ε y = ((δ - ε) • D.B y.1 y.1, (δ - ε) • D.A y.1 y.2) := by
    nth_rw 1 [← D.solves_iff.mp sy]
    ext <;> simp [update, sub_smul]
  change max ‖(y - D.update ε y).1‖ (b.k * ‖(y - D.update ε y).2‖) ≤ _
  rw [e]
  simp only [norm_smul, Real.norm_eq_abs]
  obtain ⟨hu, hv⟩ := b.norm_le hy
  have hβ := b.hβ
  have hα := b.hα
  have hk := b.hk
  have hu₀ := (norm_nonneg _).trans hu
  apply max_le_max
  · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (b.B_le _ _).trans (by gcongr)
  · apply mul_le_mul_of_nonneg_left _ hk.le
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (b.A_le _ _).trans (by gcongr)

theorem lipschitz (h : D.Bounds) (hε : ε ∈ Icc (0 : ℝ) (4 / 10^7))
    (hz : D.InBall z) (hy : D.InBall y) (sz : D.Solves ε z) (sy : D.Solves δ y) :
    max ‖y.1 - z.1‖ (500 * ‖y.2 - z.2‖) ≤ 227500000 * |δ - ε| / (1 - 401 / 500) := by
  refine (D.param_error (D.budget h hε) hz hy sz sy).trans ?_
  change max (|δ - ε| * (50 * (150 + 100) * (150 + 100)))
    (500 * (|δ - ε| * (100 * (150 + 100) * (18 + 1 / 5)))) / (1 - 401 / 500) ≤ _
  exact div_le_div_of_nonneg_right (max_le (by linarith only [abs_nonneg (δ - ε)])
    (by linarith only [abs_nonneg (δ - ε)])) (by norm_num)

end
end Navier.Shear.Nonlinear.MildSystem

/-- info: 'Navier.Shear.Nonlinear.MildSystem.existsUnique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.MildSystem.existsUnique

/-- info: 'Navier.Shear.Nonlinear.MildSystem.error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.MildSystem.error

/-- info: 'Navier.Shear.Nonlinear.MildSystem.lipschitz' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.MildSystem.lipschitz
