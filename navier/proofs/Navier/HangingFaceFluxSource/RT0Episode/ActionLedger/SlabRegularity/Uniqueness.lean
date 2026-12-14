import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity.Conditioning

/-! # Uniqueness of weak minimizers in the landed class

A landed cell term `q(v)/m` is a perspective; for masses `m₁, m₂ > 0` its midpoint gap is
`q(m₂ v₁ - m₁ v₂) / (2 m₁ m₂ (m₁ + m₂))`. Fix `T ≥ 0` and a class of paths closed under midpoints,
each absolutely continuous on `[0, T]`, with values in `D` on `[0, T]` and integrable landed action
on `(0, T]`. Two minimizers in the class with the same start have equal action `E`. Their midpoint
lies in the class, so its action is at least `E`; it also equals `E` minus the integral of the
summed cell gaps, each nonnegative because the masses are positive on `D`. So the summed gap
integrates to zero and vanishes almost everywhere, and with it every cell gap. For a semidefinite
form a vanishing value forces a vanishing polar, which gives one identity per cell; dividing each by
`2 m₁²` and summing writes the landed action at `x₁ = r₁(t)` of `v₁ - v₂`, `vᵢ = rate rᵢ t`, as a
sum of mass differences times polars. Ellipticity bounds that action below by `λ |v₁ - v₂|²`, and a
Lipschitz constant `B` of the masses, a bound `Q` of the forms and the floor `m₀` bound it above:
`λ |v₁ - v₂|² ≤ C |x₁ - x₂| |v₁| |v₁ - v₂|`, `C = n B Q / m₀²`, `n` the number of cells. So the
difference `d` of the two paths has `|d'| ≤ (C/λ) |v₁| |d|` almost everywhere on `[0, T]` and, since
the starts agree, `d(0) = 0`. The coefficient `(C/λ) |v₁|` is integrable because ellipticity and
integrable action make `v₁` square integrable, and Gronwall for absolutely continuous paths gives
`d = 0` on `[0, T]`. Of the cells, only a positive mass floor on `D` and ellipticity of the summed
action on `D` are assumed (`B` and `Q` exist for every finite family, `cell_bounds`): a form may be
rank deficient, a coordinate may freeze and the state set may be thin. With convex state sets `K₁`,
`K₂ ⊆ D` and `0 ≤ τ ≤ T` the weak timed problem is such a class; the proof of `timed_unique` shows
this, using ellipticity and the mass floor on `D` for the integrability of the midpoint's action.
-/

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity

open PotentialLower (Coord rate AC Cell)
open Navier.Semantics.MeanOscillation (sqNorm)

noncomputable section

/-! ## Gronwall for absolutely continuous paths -/

private theorem exp_min_lipschitz : LipschitzWith 1 (fun y : ℝ => Real.exp (min y 0)) := by
  have key : ∀ a b : ℝ, a ≤ b → b ≤ 0 → Real.exp b - Real.exp a ≤ b - a := by
    intro a b hab hb
    have h1 := Real.add_one_le_exp (a - b)
    have h2 : Real.exp b ≤ 1 := Real.exp_le_one_iff.2 hb
    have e : Real.exp a = Real.exp b * Real.exp (a - b) := by
      rw [← Real.exp_add]
      ring_nf
    rw [e]
    have := Real.exp_pos b
    nlinarith
  refine LipschitzWith.of_dist_le_mul fun y z => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  have hm : |min y 0 - min z 0| ≤ |y - z| :=
    (abs_min_sub_min_le_max y 0 z 0).trans (by simp)
  refine le_trans ?_ hm
  rcases le_total (min y 0) (min z 0) with h | h
  · rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.exp_le_exp.2 h]), abs_sub_comm,
      abs_of_nonneg (by linarith)]
    exact key _ _ h (min_le_right _ _)
  · rw [abs_of_nonneg (by linarith [Real.exp_le_exp.2 h]), abs_of_nonneg (by linarith)]
    exact key _ _ h (min_le_right _ _)

/-- **Gronwall.** For `T ≥ 0`, a path absolutely continuous on `[0, T]` and vanishing at `0` with
`|d'| ≤ g |d|` almost everywhere on `[0, T]`, `g ≥ 0` integrable on `[0, T]`, vanishes on
`[0, T]`. -/
theorem gronwall_zero {d : ℝ → Coord} {g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hd : AC d 0 T)
    (h0 : d 0 = 0) (hg : IntervalIntegrable g volume 0 T) (hg0 : ∀ t, 0 ≤ g t)
    (hb : ∀ᵐ t ∂volume.restrict (Ioc 0 T), norm2 (rate d t) ≤ g t * norm2 (d t)) :
    ∀ t ∈ Icc 0 T, d t = 0 := by
  set D : ℝ → ℝ := fun t => (d t).1 * (d t).1 + (d t).2 * (d t).2
  have Dac : AbsolutelyContinuousOnInterval D 0 T :=
    (hd.first.fun_mul hd.first).fun_add (hd.second.fun_mul hd.second)
  set Ψ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, 2 * g s
  have g2 : IntervalIntegrable (fun s => 2 * g s) volume 0 T := hg.const_mul 2
  have Ψac : AbsolutelyContinuousOnInterval Ψ 0 T :=
    g2.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have Ψ0 : ∀ t ∈ Icc 0 T, 0 ≤ Ψ t := fun t ht =>
    intervalIntegral.integral_nonneg ht.1 fun s _ => by have := hg0 s; positivity
  set E : ℝ → ℝ := fun t => Real.exp (min (-Ψ t) 0)
  have Eac : AbsolutelyContinuousOnInterval E 0 T :=
    acOn_comp_lipschitz exp_min_lipschitz Ψac.neg
  have Eeq : ∀ t ∈ Icc 0 T, E t = Real.exp (-Ψ t) := fun t ht => by
    simp only [E, min_eq_left (by linarith [Ψ0 t ht] : -Ψ t ≤ 0)]
  set φ : ℝ → ℝ := fun t => E t * D t
  have φac : AbsolutelyContinuousOnInterval φ 0 T := Eac.mul Dac
  -- `φ' ≤ 0` almost everywhere.
  have dΨ := g2.ae_hasDerivAt_integral
  have deriv_le : ∀ᵐ t ∂volume.restrict (Ioc 0 T), deriv φ t ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Ioc] at hb ⊢
    filter_upwards [hb, dΨ, hd.first.ae_differentiableAt, hd.second.ae_differentiableAt,
      (volume : Measure ℝ).ae_ne T] with t hbt hΨt h₁ h₂ hT' ht
    have htI : t ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact Ioc_subset_Icc_self ht
    have htO : t ∈ Ioo 0 T := ⟨ht.1, lt_of_le_of_ne ht.2 hT'⟩
    have dΨt := hΨt htI 0 (by simp [hT])
    have d₁ := (h₁ htI).hasDerivAt
    have d₂ := (h₂ htI).hasDerivAt
    have dD : HasDerivAt D (2 * (d t).1 * deriv (fun u => (d u).1) t +
        2 * (d t).2 * deriv (fun u => (d u).2) t) t := by
      have := (d₁.mul d₁).add (d₂.mul d₂)
      refine this.congr_deriv ?_
      ring
    -- Near `t`, `E = exp (-Ψ)`.
    have Enear : E =ᶠ[𝓝 t] fun u => Real.exp (-Ψ u) := by
      filter_upwards [Ioo_mem_nhds htO.1 htO.2] with u hu
      exact Eeq u (Ioo_subset_Icc_self hu)
    have dE : HasDerivAt E (Real.exp (-Ψ t) * -(2 * g t)) t :=
      (dΨt.neg.exp).congr_of_eventuallyEq Enear
    have dφ := dE.mul dD
    rw [show deriv φ t = deriv (E * D) t from rfl, dφ.deriv]
    have Et : 0 < Real.exp (-Ψ t) := Real.exp_pos _
    rw [show E t = Real.exp (-Ψ t) from Eeq t (Ioc_subset_Icc_self ht)]
    -- `D' ≤ 2 |d| |d'| ≤ 2 g D`.
    set a := (d t).1
    set b := (d t).2
    set p := deriv (fun u => (d u).1) t
    set q := deriv (fun u => (d u).2) t
    have hbt' : norm2 (p, q) ≤ g t * norm2 (a, b) := hbt ht
    have cs : a * p + b * q ≤ norm2 (a, b) * norm2 (p, q) := (le_abs_self _).trans
      (by simpa using abs_dot_le (a, b) (p, q))
    have nn : norm2 (a, b) ^ 2 = a ^ 2 + b ^ 2 := by rw [norm2_sq]; rfl
    have ineq : 2 * a * p + 2 * b * q ≤ 2 * g t * (a ^ 2 + b ^ 2) := by
      have n0 := norm2_nonneg (a, b)
      have : norm2 (a, b) * norm2 (p, q) ≤ norm2 (a, b) * (g t * norm2 (a, b)) :=
        mul_le_mul_of_nonneg_left hbt' n0
      have e : norm2 (a, b) * (g t * norm2 (a, b)) = g t * (a ^ 2 + b ^ 2) := by
        rw [← nn]
        ring
      linarith
    show Real.exp (-Ψ t) * -(2 * g t) * D t + Real.exp (-Ψ t) * (2 * a * p + 2 * b * q) ≤ 0
    have : D t = a ^ 2 + b ^ 2 := by simp only [D, a, b]; ring
    rw [this]
    nlinarith
  intro t ht
  have sub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]
    exact Icc_subset_Icc le_rfl ht.2
  have ftc := (φac.mono sub).integral_deriv_eq_sub
  have le0 : ∫ s in (0 : ℝ)..t, deriv φ s ≤ 0 := by
    have : 0 ≤ ∫ s in (0 : ℝ)..t, -deriv φ s := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict ht.1 ?_
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      rw [ae_restrict_iff' measurableSet_Ioc] at deriv_le
      filter_upwards [deriv_le, (volume : Measure ℝ).ae_ne 0] with s hs hs0 hsI
      have := hs ⟨lt_of_le_of_ne hsI.1 (Ne.symm hs0), hsI.2.trans ht.2⟩
      simp only [Pi.zero_apply]
      linarith
    rw [intervalIntegral.integral_neg] at this
    linarith
  have φ0 : φ 0 = 0 := by simp [φ, D, h0]
  have φt : φ t ≤ 0 := by linarith
  have Dt : D t = 0 := by
    have Ep : 0 < E t := Real.exp_pos _
    have Dn : 0 ≤ D t := by
      simp only [D]
      nlinarith [mul_self_nonneg (d t).1, mul_self_nonneg (d t).2]
    have : E t * D t ≤ 0 := φt
    nlinarith
  have h1 : (d t).1 = 0 := by nlinarith [sq_nonneg (d t).1, sq_nonneg (d t).2]
  have h2 : (d t).2 = 0 := by nlinarith [sq_nonneg (d t).1, sq_nonneg (d t).2]
  exact Prod.ext h1 h2

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity

open PotentialLower (Coord rate AC Cell)
open Navier.Semantics.MeanOscillation (sqNorm)
open Navier.HangingFaceFlux.RepairContract.OldOptimum (Faces)

noncomputable section

/-! ## Cell forms -/

/-- Twice the polar form of a landed cell form. -/
def polar (K : Cell) (y w : Coord) : ℝ := Cell.twiceGram K.square (K.faces y) (K.faces w)

theorem quadratic_add (K : Cell) (y w : Coord) :
    K.quadratic (y + w) = K.quadratic y + polar K y w + K.quadratic w := by
  simp only [Cell.quadratic, PhaseLift.cellQuadratic, polar, Cell.twiceGram, Cell.faces,
    Faces.meanSq, Prod.fst_add, Prod.snd_add]
  ring

theorem quadratic_smul (K : Cell) (t : ℝ) (y : Coord) :
    K.quadratic (t • y) = t ^ 2 * K.quadratic y := by
  simp only [Cell.quadratic, PhaseLift.cellQuadratic, Cell.faces, Faces.meanSq, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

theorem polar_self (K : Cell) (y : Coord) : polar K y y = 2 * K.quadratic y := by
  simp only [Cell.quadratic, PhaseLift.cellQuadratic, polar, Cell.twiceGram, Cell.faces,
    Faces.meanSq]
  ring

theorem polar_lin (K : Cell) (α β : ℝ) (y z w : Coord) :
    polar K (α • y + β • z) w = α * polar K y w + β * polar K z w := by
  simp only [polar, Cell.twiceGram, Cell.faces, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

theorem polar_comm (K : Cell) (y w : Coord) : polar K y w = polar K w y := by
  simp only [polar, Cell.twiceGram, Cell.faces]
  ring

/-- Cauchy and Schwarz for a positive semidefinite cell form. -/
theorem polar_sq_le (K : Cell) (y w : Coord) :
    polar K y w ^ 2 ≤ 4 * K.quadratic y * K.quadratic w := by
  have key : ∀ x : ℝ, 0 ≤ K.quadratic y * (x * x) + polar K y w * x + K.quadratic w := by
    intro x
    have := K.quadratic_nonneg (x • y + w)
    rw [quadratic_add, quadratic_smul, show polar K (x • y) w = x * polar K y w by
      simpa using polar_lin K x 0 y y w] at this
    nlinarith
  have := discrim_le_zero key
  rw [discrim] at this
  linarith

/-- The midpoint gap of the perspective `q(v)/m`. -/
theorem mid_gap (K : Cell) {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (v₁ v₂ : Coord) :
    (K.quadratic v₁ / m₁ + K.quadratic v₂ / m₂) / 2 -
        K.quadratic ((1 / 2 : ℝ) • (v₁ + v₂)) / ((m₁ + m₂) / 2) =
      K.quadratic (m₂ • v₁ - m₁ • v₂) / (2 * m₁ * m₂ * (m₁ + m₂)) := by
  simp only [Cell.quadratic, PhaseLift.cellQuadratic, Cell.faces, Faces.meanSq, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  field_simp
  ring

theorem mass_mid (K : Cell) (x₁ x₂ : Coord) :
    K.mass ((1 / 2 : ℝ) • (x₁ + x₂)) = (K.mass x₁ + K.mass x₂) / 2 := by
  rw [CornerDominance.mass_expand, CornerDominance.mass_expand K x₁,
    CornerDominance.mass_expand K x₂]
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  ring

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity

open PotentialLower (Coord rate AC Cell)
open Navier.Semantics.MeanOscillation (sqNorm)

noncomputable section

section Unique

variable {ι : Type*} [Fintype ι]

/-- Uniform bounds for the cell forms and the mass slopes of a finite family. -/
theorem cell_bounds (cells : ι → Cell) : ∃ Q B : ℝ, 0 ≤ Q ∧ 0 ≤ B ∧
    (∀ i v, (cells i).quadratic v ≤ Q * sqNorm v) ∧
    ∀ i x y, |(cells i).mass x - (cells i).mass y| ≤ B * norm2 (x - y) := by
  set q : ι → ℝ := fun i => |CornerDominance.s11 (cells i)| + |CornerDominance.s12 (cells i)| +
    |CornerDominance.s22 (cells i)|
  set p : ι → ℝ := fun i => |CornerDominance.slope1 (cells i)| +
    |CornerDominance.slope2 (cells i)|
  have q0 : ∀ i, 0 ≤ q i := fun i => by simp only [q]; positivity
  have p0 : ∀ i, 0 ≤ p i := fun i => by simp only [p]; positivity
  refine ⟨∑ i, q i, ∑ i, p i, Finset.sum_nonneg fun i _ => q0 i,
    Finset.sum_nonneg fun i _ => p0 i, fun i v => ?_, fun i x y => ?_⟩
  · have single : q i ≤ ∑ j, q j := Finset.single_le_sum (fun j _ => q0 j) (Finset.mem_univ i)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right single (sqNorm_nonneg v))
    rw [CornerDominance.quadratic_expand]
    show _ ≤ (|CornerDominance.s11 (cells i)| + |CornerDominance.s12 (cells i)| +
      |CornerDominance.s22 (cells i)|) * (v.1 ^ 2 + v.2 ^ 2)
    have a1 := le_abs_self (CornerDominance.s11 (cells i))
    have a3 := le_abs_self (CornerDominance.s22 (cells i))
    have a2 : 2 * CornerDominance.s12 (cells i) * v.1 * v.2 ≤
        |CornerDominance.s12 (cells i)| * (v.1 ^ 2 + v.2 ^ 2) := by
      have w : |2 * v.1 * v.2| ≤ v.1 ^ 2 + v.2 ^ 2 :=
        abs_le.2 ⟨by nlinarith [sq_nonneg (v.1 + v.2)], by nlinarith [sq_nonneg (v.1 - v.2)]⟩
      have : |2 * CornerDominance.s12 (cells i) * v.1 * v.2| ≤
          |CornerDominance.s12 (cells i)| * (v.1 ^ 2 + v.2 ^ 2) := by
        rw [show 2 * CornerDominance.s12 (cells i) * v.1 * v.2 =
          CornerDominance.s12 (cells i) * (2 * v.1 * v.2) by ring, abs_mul]
        exact mul_le_mul_of_nonneg_left w (abs_nonneg _)
      exact (le_abs_self _).trans this
    have b1 := mul_le_mul_of_nonneg_right a1 (sq_nonneg v.1)
    have b3 := mul_le_mul_of_nonneg_right a3 (sq_nonneg v.2)
    have c1 := mul_nonneg (abs_nonneg (CornerDominance.s11 (cells i))) (sq_nonneg v.2)
    have c3 := mul_nonneg (abs_nonneg (CornerDominance.s22 (cells i))) (sq_nonneg v.1)
    nlinarith
  · have single : p i ≤ ∑ j, p j := Finset.single_le_sum (fun j _ => p0 j) (Finset.mem_univ i)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right single (norm2_nonneg _))
    rw [CornerDominance.mass_expand (cells i) x, CornerDominance.mass_expand (cells i) y]
    have e : CornerDominance.slope1 (cells i) * x.1 + CornerDominance.slope2 (cells i) * x.2 -
        (CornerDominance.slope1 (cells i) * y.1 + CornerDominance.slope2 (cells i) * y.2) =
        CornerDominance.slope1 (cells i) * (x - y).1 +
          CornerDominance.slope2 (cells i) * (x - y).2 := by
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring
    have d₁ : |(x - y).1| ≤ norm2 (x - y) := by
      refine abs_le_of_sq_le_sq ?_ (norm2_nonneg _)
      rw [norm2_sq]
      simp only [sqNorm]
      nlinarith [sq_nonneg (x - y).2]
    have d₂ : |(x - y).2| ≤ norm2 (x - y) := by
      refine abs_le_of_sq_le_sq ?_ (norm2_nonneg _)
      rw [norm2_sq]
      simp only [sqNorm]
      nlinarith [sq_nonneg (x - y).1]
    rw [show (cells i).mass (0, 0) + CornerDominance.slope1 (cells i) * x.1 +
        CornerDominance.slope2 (cells i) * x.2 - ((cells i).mass (0, 0) +
        CornerDominance.slope1 (cells i) * y.1 + CornerDominance.slope2 (cells i) * y.2) =
        CornerDominance.slope1 (cells i) * (x - y).1 +
          CornerDominance.slope2 (cells i) * (x - y).2 by
      simp only [Prod.fst_sub, Prod.snd_sub]; ring]
    simp only [p]
    calc |CornerDominance.slope1 (cells i) * (x - y).1 +
          CornerDominance.slope2 (cells i) * (x - y).2|
        ≤ |CornerDominance.slope1 (cells i)| * |(x - y).1| +
          |CornerDominance.slope2 (cells i)| * |(x - y).2| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |CornerDominance.slope1 (cells i)| * norm2 (x - y) +
          |CornerDominance.slope2 (cells i)| * norm2 (x - y) := by gcongr
      _ = _ := by ring

/-- Let `x₁ ∈ D`, where every cell has mass at least `m₀ > 0` and the landed action is at least
`μ |v|²`, `μ > 0`; let `Q ≥ 0` bound every cell form by `Q |v|²` and `B ≥ 0` be a Lipschitz
constant of every mass. If every cell form vanishes at `m(x₂) v₁ - m(x₁) v₂`, `m` the mass of the
cell, then `|v₁ - v₂| ≤ κ |v₁| |x₁ - x₂|`, `κ = n B Q / (μ m₀²)`, `n` the number of cells. -/
theorem diff_bound {cells : ι → Cell} {D : Set Coord} {μ m₀ Q B : ℝ} (hμ : 0 < μ)
    (hm₀ : 0 < m₀) (hQ0 : 0 ≤ Q) (hB0 : 0 ≤ B)
    (hQ : ∀ i v, (cells i).quadratic v ≤ Q * sqNorm v)
    (hB : ∀ i x y, |(cells i).mass x - (cells i).mass y| ≤ B * norm2 (x - y))
    (wet : ∀ x ∈ D, ∀ i, m₀ ≤ (cells i).mass x)
    (ell : ∀ x ∈ D, ∀ v, μ * sqNorm v ≤ PotentialLower.action cells x v)
    {x₁ x₂ v₁ v₂ : Coord} (hx₁ : x₁ ∈ D)
    (eq : ∀ i, (cells i).quadratic ((cells i).mass x₂ • v₁ - (cells i).mass x₁ • v₂) = 0) :
    norm2 (v₁ - v₂) ≤ Fintype.card ι * B * Q / (μ * m₀ ^ 2) * norm2 v₁ * norm2 (x₁ - x₂) := by
  set u := v₁ - v₂
  set d := x₁ - x₂
  have mpos : ∀ i, 0 < (cells i).mass x₁ := fun i => hm₀.trans_le (wet x₁ hx₁ i)
  -- Each cell: `q(u)/m₁ = δ polar(v₁, u) / (2 m₁²)`.
  have cell : ∀ i, (cells i).quadratic u / (cells i).mass x₁ =
      ((cells i).mass x₁ - (cells i).mass x₂) * polar (cells i) v₁ u /
        (2 * (cells i).mass x₁ ^ 2) := by
    intro i
    set m₁ := (cells i).mass x₁
    set m₂ := (cells i).mass x₂
    have z : polar (cells i) (m₂ • v₁ - m₁ • v₂) u = 0 := by
      have := polar_sq_le (cells i) (m₂ • v₁ - m₁ • v₂) u
      rw [eq i, mul_zero, zero_mul] at this
      exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
    have split : m₂ • v₁ - m₁ • v₂ = m₁ • u + (-(m₁ - m₂)) • v₁ := by
      ext <;> simp only [u, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
    rw [split, polar_lin, polar_self] at z
    have hm := mpos i
    rw [div_eq_div_iff hm.ne' (by positivity)]
    linear_combination m₁ * z
  have act : PotentialLower.action cells x₁ u = ∑ i, ((cells i).mass x₁ - (cells i).mass x₂) *
      polar (cells i) v₁ u / (2 * (cells i).mass x₁ ^ 2) := by
    simp only [PotentialLower.action]
    exact Finset.sum_congr rfl fun i _ => cell i
  have term : ∀ i, ((cells i).mass x₁ - (cells i).mass x₂) * polar (cells i) v₁ u /
      (2 * (cells i).mass x₁ ^ 2) ≤ B * Q / m₀ ^ 2 * (norm2 v₁ * norm2 u * norm2 d) := by
    intro i
    have hm := mpos i
    have hpol : |polar (cells i) v₁ u| ≤ 2 * Q * norm2 v₁ * norm2 u := by
      have nv := norm2_nonneg v₁
      have nu := norm2_nonneg u
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      refine (polar_sq_le _ _ _).trans ?_
      have q1 := hQ i v₁
      have q2 := hQ i u
      have n1 := (cells i).quadratic_nonneg v₁
      have n2 := (cells i).quadratic_nonneg u
      rw [mul_pow, mul_pow, mul_pow, norm2_sq, norm2_sq]
      have := mul_le_mul q1 q2 n2 (mul_nonneg hQ0 (sqNorm_nonneg _))
      nlinarith
    have hδ := hB i x₁ x₂
    have h1 : ((cells i).mass x₁ - (cells i).mass x₂) * polar (cells i) v₁ u ≤
        B * norm2 d * (2 * Q * norm2 v₁ * norm2 u) := by
      calc _ ≤ |((cells i).mass x₁ - (cells i).mass x₂) * polar (cells i) v₁ u| := le_abs_self _
        _ = |(cells i).mass x₁ - (cells i).mass x₂| * |polar (cells i) v₁ u| := abs_mul _ _
        _ ≤ B * norm2 d * (2 * Q * norm2 v₁ * norm2 u) :=
          mul_le_mul hδ hpol (abs_nonneg _) (mul_nonneg hB0 (norm2_nonneg _))
    have h2 : 2 * m₀ ^ 2 ≤ 2 * (cells i).mass x₁ ^ 2 := by
      have := wet x₁ hx₁ i
      nlinarith
    have nn : 0 ≤ B * norm2 d * (2 * Q * norm2 v₁ * norm2 u) := by
      have := norm2_nonneg d; have := norm2_nonneg v₁; have := norm2_nonneg u; positivity
    calc _ ≤ B * norm2 d * (2 * Q * norm2 v₁ * norm2 u) / (2 * (cells i).mass x₁ ^ 2) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ B * norm2 d * (2 * Q * norm2 v₁ * norm2 u) / (2 * m₀ ^ 2) :=
          div_le_div_of_nonneg_left nn (by positivity) h2
      _ = B * Q / m₀ ^ 2 * (norm2 v₁ * norm2 u * norm2 d) := by
          field_simp
  have total : μ * norm2 u ^ 2 ≤ Fintype.card ι * (B * Q / m₀ ^ 2) *
      (norm2 v₁ * norm2 u * norm2 d) := by
    rw [norm2_sq]
    refine (ell x₁ hx₁ u).trans ?_
    rw [act]
    calc _ ≤ ∑ _i : ι, B * Q / m₀ ^ 2 * (norm2 v₁ * norm2 u * norm2 d) :=
          Finset.sum_le_sum fun i _ => term i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have nu := norm2_nonneg u
  rcases nu.eq_or_lt with h | h
  · rw [← h]
    have := norm2_nonneg v₁; have := norm2_nonneg d
    positivity
  · rw [show Fintype.card ι * B * Q / (μ * m₀ ^ 2) * norm2 v₁ * norm2 d =
      (Fintype.card ι * (B * Q / m₀ ^ 2) * (norm2 v₁ * norm2 d)) / μ by field_simp]
    rw [le_div_iff₀ hμ]
    have : μ * norm2 u * norm2 u ≤ Fintype.card ι * (B * Q / m₀ ^ 2) *
        (norm2 v₁ * norm2 d) * norm2 u := by
      have := total
      rw [pow_two] at this
      linarith [show Fintype.card ι * (B * Q / m₀ ^ 2) * (norm2 v₁ * norm2 u * norm2 d) =
        Fintype.card ι * (B * Q / m₀ ^ 2) * (norm2 v₁ * norm2 d) * norm2 u by ring]
    nlinarith

/-- The midpoint gap of the landed action, a sum of cell terms that are nonnegative when all masses
are positive. -/
def midGap (cells : ι → Cell) (x₁ x₂ v₁ v₂ : Coord) : ℝ :=
  ∑ i, (cells i).quadratic ((cells i).mass x₂ • v₁ - (cells i).mass x₁ • v₂) /
    (2 * (cells i).mass x₁ * (cells i).mass x₂ * ((cells i).mass x₁ + (cells i).mass x₂))

omit [Fintype ι] in
theorem midGap_term_nonneg (cells : ι → Cell) {x₁ x₂ : Coord} (h₁ : ∀ i, 0 < (cells i).mass x₁)
    (h₂ : ∀ i, 0 < (cells i).mass x₂) (v₁ v₂ : Coord) (i : ι) :
    0 ≤ (cells i).quadratic ((cells i).mass x₂ • v₁ - (cells i).mass x₁ • v₂) /
      (2 * (cells i).mass x₁ * (cells i).mass x₂ * ((cells i).mass x₁ + (cells i).mass x₂)) := by
  have := h₁ i
  have := h₂ i
  exact div_nonneg ((cells i).quadratic_nonneg _) (by positivity)

theorem action_mid (cells : ι → Cell) {x₁ x₂ : Coord} (h₁ : ∀ i, 0 < (cells i).mass x₁)
    (h₂ : ∀ i, 0 < (cells i).mass x₂) (v₁ v₂ : Coord) :
    PotentialLower.action cells ((1 / 2 : ℝ) • (x₁ + x₂)) ((1 / 2 : ℝ) • (v₁ + v₂)) =
      (PotentialLower.action cells x₁ v₁ + PotentialLower.action cells x₂ v₂) / 2 -
        midGap cells x₁ x₂ v₁ v₂ := by
  simp only [PotentialLower.action, midGap, mass_mid]
  rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := mid_gap (cells i) (h₁ i) (h₂ i) v₁ v₂
  linarith

omit [Fintype ι] in
/-- Rates of the midpoint and of the difference of two absolutely continuous paths. -/
theorem rate_mid_sub {r₁ r₂ : ℝ → Coord} {T : ℝ} (hT : 0 ≤ T) (ac₁ : AC r₁ 0 T)
    (ac₂ : AC r₂ 0 T) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      rate (fun t => (1 / 2 : ℝ) • (r₁ t + r₂ t)) t = (1 / 2 : ℝ) • (rate r₁ t + rate r₂ t) ∧
        rate (fun t => r₁ t - r₂ t) t = rate r₁ t - rate r₂ t := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [ac₁.first.ae_differentiableAt, ac₁.second.ae_differentiableAt,
    ac₂.first.ae_differentiableAt, ac₂.second.ae_differentiableAt] with t a b c d ht
  have htI : t ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact Ioc_subset_Icc_self ht
  have a' := (a htI).hasDerivAt
  have b' := (b htI).hasDerivAt
  have c' := (c htI).hasDerivAt
  have d' := (d htI).hasDerivAt
  constructor
  · simp only [rate, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    rw [show deriv (fun u => 1 / 2 * ((r₁ u).1 + (r₂ u).1)) t =
        1 / 2 * (deriv (fun u => (r₁ u).1) t + deriv (fun u => (r₂ u).1) t) from
        ((a'.add c').const_mul (1 / 2 : ℝ)).deriv,
      show deriv (fun u => 1 / 2 * ((r₁ u).2 + (r₂ u).2)) t =
        1 / 2 * (deriv (fun u => (r₁ u).2) t + deriv (fun u => (r₂ u).2) t) from
        ((b'.add d').const_mul (1 / 2 : ℝ)).deriv]
    ext <;> simp
  · simp only [rate, Prod.fst_sub, Prod.snd_sub]
    rw [show deriv (fun u => (r₁ u).1 - (r₂ u).1) t =
        deriv (fun u => (r₁ u).1) t - deriv (fun u => (r₂ u).1) t from (a'.sub c').deriv,
      show deriv (fun u => (r₁ u).2 - (r₂ u).2) t =
        deriv (fun u => (r₁ u).2) t - deriv (fun u => (r₂ u).2) t from (b'.sub d').deriv]
    rfl

/-- **R10, uniqueness.** Let `T ≥ 0` and let a class of paths on `[0, T]` be closed under
midpoints, with every path absolutely continuous, in a set `D` and of integrable landed action. If
the cells are wet on `D`, masses at least `m₀ > 0`, and the landed action is elliptic there, two
minimizers of the landed action over the class with the same start agree on `[0, T]`.
Rank-deficient forms, frozen coordinates and thin `D` are allowed. -/
theorem unique_of_midpoint {cells : ι → Cell} {D : Set Coord} {μ Λ m₀ T : ℝ} (hT : 0 ≤ T)
    (hG : Elliptic (cellMetric cells) D μ Λ)
    (wet : ∀ x ∈ D, ∀ i, m₀ ≤ (cells i).mass x) (hm₀ : 0 < m₀) {𝒜 : Set (ℝ → Coord)}
    (closed : ∀ r₁ ∈ 𝒜, ∀ r₂ ∈ 𝒜, (fun t => (1 / 2 : ℝ) • (r₁ t + r₂ t)) ∈ 𝒜)
    (adm : ∀ r ∈ 𝒜, AC r 0 T ∧ (∀ t ∈ Icc 0 T, r t ∈ D) ∧
      IntegrableOn (fun t => PotentialLower.action cells (r t) (rate r t)) (Ioc 0 T))
    {r₁ r₂ : ℝ → Coord} (h₁ : r₁ ∈ 𝒜) (h₂ : r₂ ∈ 𝒜) (start : r₁ 0 = r₂ 0)
    (min₁ : ∀ ρ ∈ 𝒜, ∫ t in (0 : ℝ)..T, PotentialLower.action cells (r₁ t) (rate r₁ t) ≤
      ∫ t in (0 : ℝ)..T, PotentialLower.action cells (ρ t) (rate ρ t))
    (min₂ : ∀ ρ ∈ 𝒜, ∫ t in (0 : ℝ)..T, PotentialLower.action cells (r₂ t) (rate r₂ t) ≤
      ∫ t in (0 : ℝ)..T, PotentialLower.action cells (ρ t) (rate ρ t)) :
    ∀ t ∈ Icc 0 T, r₁ t = r₂ t := by
  set m : ℝ → Coord := fun t => (1 / 2 : ℝ) • (r₁ t + r₂ t)
  have hm := closed r₁ h₁ r₂ h₂
  obtain ⟨ac₁, mem₁, fin₁⟩ := adm r₁ h₁
  obtain ⟨ac₂, mem₂, fin₂⟩ := adm r₂ h₂
  obtain ⟨-, -, finm⟩ := adm m hm
  have A₁₂ := min₁ r₂ h₂
  have A₂₁ := min₂ r₁ h₁
  have A₁m := min₁ m hm
  have pos : ∀ x ∈ D, ∀ i, 0 < (cells i).mass x := fun x hx i => hm₀.trans_le (wet x hx i)
  -- Rates of the midpoint and of the difference.
  have diffAe := rate_mid_sub hT ac₁ ac₂
  -- The gap integrates to zero.
  set gap : ℝ → ℝ := fun t => midGap cells (r₁ t) (r₂ t) (rate r₁ t) (rate r₂ t)
  have gapEq : ∀ᵐ t ∂volume.restrict (Ioc 0 T), gap t =
      (PotentialLower.action cells (r₁ t) (rate r₁ t) +
        PotentialLower.action cells (r₂ t) (rate r₂ t)) / 2 -
      PotentialLower.action cells (m t) (rate m t) := by
    rw [ae_restrict_iff' measurableSet_Ioc] at diffAe ⊢
    filter_upwards [diffAe] with t ht hI
    have hx₁ := mem₁ t (Ioc_subset_Icc_self hI)
    have hx₂ := mem₂ t (Ioc_subset_Icc_self hI)
    rw [(ht hI).1, show m t = (1 / 2 : ℝ) • (r₁ t + r₂ t) from rfl,
      action_mid cells (pos _ hx₁) (pos _ hx₂)]
    ring
  have avgInt : IntegrableOn (fun t => (PotentialLower.action cells (r₁ t) (rate r₁ t) +
      PotentialLower.action cells (r₂ t) (rate r₂ t)) / 2) (Ioc 0 T) :=
    (fin₁.add fin₂).div_const 2
  have baseInt : IntegrableOn (fun t => (PotentialLower.action cells (r₁ t) (rate r₁ t) +
      PotentialLower.action cells (r₂ t) (rate r₂ t)) / 2 -
        PotentialLower.action cells (m t) (rate m t)) (Ioc 0 T) := avgInt.sub finm
  have gapInt : IntegrableOn gap (Ioc 0 T) := by
    refine baseInt.congr ?_
    filter_upwards [gapEq] with t ht
    exact ht.symm
  have gapNonneg : ∀ t ∈ Ioc 0 T, 0 ≤ gap t := fun t ht =>
    Finset.sum_nonneg fun i _ => midGap_term_nonneg cells (pos _ (mem₁ t (Ioc_subset_Icc_self ht)))
      (pos _ (mem₂ t (Ioc_subset_Icc_self ht))) _ _ i
  have gapZero : ∫ t in Ioc 0 T, gap t = 0 := by
    have val : ∫ t in Ioc 0 T, gap t =
        ((∫ t in Ioc 0 T, PotentialLower.action cells (r₁ t) (rate r₁ t)) +
          ∫ t in Ioc 0 T, PotentialLower.action cells (r₂ t) (rate r₂ t)) / 2 -
        ∫ t in Ioc 0 T, PotentialLower.action cells (m t) (rate m t) := by
      rw [setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).1 gapEq),
        integral_sub avgInt finm, integral_div, integral_add fin₁ fin₂]
    have le : ∫ t in Ioc 0 T, gap t ≤ 0 := by
      rw [val]
      simp only [intervalIntegral.integral_of_le hT] at A₁₂ A₂₁ A₁m
      linarith only [A₁₂, A₂₁, A₁m]
    exact le_antisymm le (setIntegral_nonneg measurableSet_Ioc gapNonneg)
  have gapAe : ∀ᵐ t ∂volume.restrict (Ioc 0 T), gap t = 0 := by
    have := (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ gapNonneg)) gapInt).1 gapZero
    filter_upwards [this] with t ht
    exact ht
  -- Every cell term vanishes, hence the difference bound.
  obtain ⟨Q, B, hQ0, hB0, hQ, hB⟩ := cell_bounds cells
  have ell : ∀ x ∈ D, ∀ v, μ * sqNorm v ≤ PotentialLower.action cells x v := fun x hx v => by
    rw [← cellMetric_energy]
    exact hG.lower x hx v
  have bound : ∀ᵐ t ∂volume.restrict (Ioc 0 T), norm2 (rate (fun t => r₁ t - r₂ t) t) ≤
      (Fintype.card ι * B * Q / (μ * m₀ ^ 2) * norm2 (rate r₁ t)) *
        norm2 (r₁ t - r₂ t) := by
    rw [ae_restrict_iff' measurableSet_Ioc] at gapAe diffAe ⊢
    filter_upwards [gapAe, diffAe] with t hg hd hI
    have hx₁ := mem₁ t (Ioc_subset_Icc_self hI)
    have hx₂ := mem₂ t (Ioc_subset_Icc_self hI)
    have terms := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      midGap_term_nonneg cells (pos _ hx₁) (pos _ hx₂) (rate r₁ t) (rate r₂ t) i).1 (hg hI)
    have eq : ∀ i, (cells i).quadratic ((cells i).mass (r₂ t) • rate r₁ t -
        (cells i).mass (r₁ t) • rate r₂ t) = 0 := by
      intro i
      have h := terms i (Finset.mem_univ i)
      have := pos _ hx₁ i
      have := pos _ hx₂ i
      rcases div_eq_zero_iff.1 h with h | h
      · exact h
      · exfalso
        have : 0 < 2 * (cells i).mass (r₁ t) * (cells i).mass (r₂ t) *
            ((cells i).mass (r₁ t) + (cells i).mass (r₂ t)) := by positivity
        exact this.ne' h
    rw [(hd hI).2]
    exact diff_bound hG.pos hm₀ hQ0 hB0 hQ hB wet ell hx₁ eq
  -- Gronwall.
  have rateSq : IntegrableOn (fun t => sqNorm (rate r₁ t)) (Ioc 0 T) := by
    refine (fin₁.const_mul (1 / μ)).mono' ?_ ((ae_restrict_iff' measurableSet_Ioc).2
      (ae_of_all _ fun t ht => ?_))
    · simp only [sqNorm]
      exact (((measurable_deriv _).pow_const 2).add
        ((measurable_deriv _).pow_const 2)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sqNorm_nonneg _), div_mul_eq_mul_div, one_mul,
        le_div_iff₀ hG.pos, mul_comm]
      exact ell _ (mem₁ t (Ioc_subset_Icc_self ht)) _
  have gInt : IntervalIntegrable (fun t => Fintype.card ι * B * Q / (μ * m₀ ^ 2) *
      norm2 (rate r₁ t)) volume 0 T := by
    refine IntervalIntegrable.const_mul ?_ _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine ((rateSq.add (integrableOn_const (C := (1 : ℝ)) (by simp [Real.volume_Ioc]))).div_const
      2).mono' ?_ (ae_of_all _ fun t => ?_)
    · simp only [norm2, sqNorm]
      exact ((((measurable_deriv _).pow_const 2).add
        ((measurable_deriv _).pow_const 2)).sqrt).aestronglyMeasurable
    · show ‖norm2 (rate r₁ t)‖ ≤ (sqNorm (rate r₁ t) + 1) / 2
      rw [Real.norm_eq_abs, abs_of_nonneg (norm2_nonneg _), ← norm2_sq]
      nlinarith [sq_nonneg (norm2 (rate r₁ t) - 1)]
  have dz := gronwall_zero (d := fun t => r₁ t - r₂ t)
    (g := fun t => Fintype.card ι * B * Q / (μ * m₀ ^ 2) * norm2 (rate r₁ t)) hT
    ⟨ac₁.first.fun_sub ac₂.first, ac₁.second.fun_sub ac₂.second⟩ (by simp [start]) gInt
    (fun t => mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0) hQ0)
      (by have := hG.pos; positivity)) (norm2_nonneg _)) bound
  intro t ht
  exact sub_eq_zero.1 (dz t ht)

/-- The weak timed problem in the landed class: absolutely continuous on `[0, T]` from `p` to
`e`, in `K₁` up to `τ` and in `K₂` from `τ`, forward rates, the contact `n · r(τ) = θ`, integrable
landed action. -/
structure Timed (cells : ι → Cell) (K₁ K₂ : Set Coord) (τ T : ℝ) (n : Coord) (θ : ℝ)
    (p e : Coord) (r : ℝ → Coord) : Prop where
  ac : AC r 0 T
  start : r 0 = p
  finish : r T = e
  before : ∀ t ∈ Icc 0 τ, r t ∈ K₁
  after : ∀ t ∈ Icc τ T, r t ∈ K₂
  forward : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2
  contact : n.1 * (r τ).1 + n.2 * (r τ).2 = θ
  finite : IntegrableOn (fun t => PotentialLower.action cells (r t) (rate r t)) (Ioc 0 T)

/-- **R10, the timed problem.** With `0 ≤ τ ≤ T` and convex state sets inside a set `D` on which
the cells are wet (masses at least `m₀ > 0`) and the landed action elliptic, the weak timed problem
has at most one minimizer: two minimizers agree on `[0, T]`. -/
theorem timed_unique {cells : ι → Cell} {D K₁ K₂ : Set Coord} {μ Λ m₀ τ T θ : ℝ}
    {n p e : Coord} (hτ : 0 ≤ τ) (hτT : τ ≤ T) (hK₁ : Convex ℝ K₁) (hK₂ : Convex ℝ K₂)
    (sub₁ : K₁ ⊆ D) (sub₂ : K₂ ⊆ D) (hG : Elliptic (cellMetric cells) D μ Λ)
    (wet : ∀ x ∈ D, ∀ i, m₀ ≤ (cells i).mass x) (hm₀ : 0 < m₀) {r₁ r₂ : ℝ → Coord}
    (h₁ : Timed cells K₁ K₂ τ T n θ p e r₁) (h₂ : Timed cells K₁ K₂ τ T n θ p e r₂)
    (min₁ : ∀ ρ, Timed cells K₁ K₂ τ T n θ p e ρ →
      ∫ t in (0 : ℝ)..T, PotentialLower.action cells (r₁ t) (rate r₁ t) ≤
        ∫ t in (0 : ℝ)..T, PotentialLower.action cells (ρ t) (rate ρ t))
    (min₂ : ∀ ρ, Timed cells K₁ K₂ τ T n θ p e ρ →
      ∫ t in (0 : ℝ)..T, PotentialLower.action cells (r₂ t) (rate r₂ t) ≤
        ∫ t in (0 : ℝ)..T, PotentialLower.action cells (ρ t) (rate ρ t)) :
    ∀ t ∈ Icc 0 T, r₁ t = r₂ t := by
  have hT : 0 ≤ T := hτ.trans hτT
  have memD : ∀ r, Timed cells K₁ K₂ τ T n θ p e r → ∀ t ∈ Icc 0 T, r t ∈ D := by
    intro r hr t ht
    rcases le_total t τ with h | h
    · exact sub₁ (hr.before t ⟨ht.1, h⟩)
    · exact sub₂ (hr.after t ⟨h, ht.2⟩)
  have pos : ∀ x ∈ D, ∀ i, 0 < (cells i).mass x := fun x hx i => hm₀.trans_le (wet x hx i)
  have conv : ∀ {K : Set Coord}, Convex ℝ K → ∀ x ∈ K, ∀ y ∈ K, (1 / 2 : ℝ) • (x + y) ∈ K := by
    intro K hK x hx y hy
    rw [smul_add]
    exact hK hx hy (by norm_num) (by norm_num) (by norm_num)
  have closed : ∀ a ∈ {r | Timed cells K₁ K₂ τ T n θ p e r},
      ∀ b ∈ {r | Timed cells K₁ K₂ τ T n θ p e r},
      (fun t => (1 / 2 : ℝ) • (a t + b t)) ∈ {r | Timed cells K₁ K₂ τ T n θ p e r} := by
    intro a ha b hb
    simp only [mem_setOf_eq] at ha hb ⊢
    set c : ℝ → Coord := fun t => (1 / 2 : ℝ) • (a t + b t)
    have ac : AC c 0 T :=
      ⟨(ha.ac.first.fun_add hb.ac.first).const_mul (1 / 2),
        (ha.ac.second.fun_add hb.ac.second).const_mul (1 / 2)⟩
    have hmem : ∀ t ∈ Icc 0 T, c t ∈ D := by
      intro t ht
      rcases le_total t τ with h | h
      · exact sub₁ (conv hK₁ _ (ha.before t ⟨ht.1, h⟩) _ (hb.before t ⟨ht.1, h⟩))
      · exact sub₂ (conv hK₂ _ (ha.after t ⟨h, ht.2⟩) _ (hb.after t ⟨h, ht.2⟩))
    have rm := rate_mid_sub hT ha.ac hb.ac
    refine ⟨ac, ?_, ?_, fun t ht => ?_, fun t ht => ?_, ?_, ?_, ?_⟩
    · simp only [c, ha.start, hb.start]
      ext <;> simp <;> ring
    · simp only [c, ha.finish, hb.finish]
      ext <;> simp <;> ring
    · exact conv hK₁ _ (ha.before t ht) _ (hb.before t ht)
    · exact conv hK₂ _ (ha.after t ht) _ (hb.after t ht)
    · filter_upwards [rm, ha.forward, hb.forward] with t h hA hB
      rw [h.1]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      constructor <;> nlinarith [hA.1, hA.2, hB.1, hB.2]
    · simp only [c, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      linear_combination (1 / 2 : ℝ) * ha.contact + (1 / 2 : ℝ) * hb.contact
    · have cont : ContinuousOn c (Icc 0 T) := by
        have := ac_continuousOn ac
        rwa [uIcc_of_le hT] at this
      have meas := energy_aestronglyMeasurable hG cont hmem
      simp only [cellMetric_energy] at meas
      refine Integrable.mono' ((ha.finite.add hb.finite).div_const 2) meas ?_
      rw [ae_restrict_iff' measurableSet_Ioc] at rm ⊢
      filter_upwards [rm] with t h hI
      have hx₁ := memD a ha t (Ioc_subset_Icc_self hI)
      have hx₂ := memD b hb t (Ioc_subset_Icc_self hI)
      rw [(h hI).1, show c t = (1 / 2 : ℝ) • (a t + b t) from rfl,
        action_mid cells (pos _ hx₁) (pos _ hx₂)]
      have g0 : 0 ≤ midGap cells (a t) (b t) (rate a t) (rate b t) :=
        Finset.sum_nonneg fun i _ => midGap_term_nonneg cells (pos _ hx₁) (pos _ hx₂) _ _ i
      have n0 : 0 ≤ PotentialLower.action cells ((1 / 2 : ℝ) • (a t + b t))
          ((1 / 2 : ℝ) • (rate a t + rate b t)) := by
        rw [← cellMetric_energy]
        refine hG.energy_nonneg ?_ _
        exact hmem t (Ioc_subset_Icc_self hI)
      rw [action_mid cells (pos _ hx₁) (pos _ hx₂)] at n0
      rw [Real.norm_eq_abs, abs_of_nonneg n0]
      simp only [Pi.add_apply]
      linarith
  exact unique_of_midpoint hT hG wet hm₀ closed
    (fun r hr => ⟨hr.ac, memD r hr, hr.finite⟩) h₁ h₂ (h₁.start.trans h₂.start.symm)
    (fun ρ hρ => min₁ ρ hρ) (fun ρ hρ => min₂ ρ hρ)

end Unique

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity
