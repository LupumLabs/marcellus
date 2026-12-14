import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate.Uniqueness
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate.Atoms

/-! # Lower-dimensional polygons, consistency examples, and the exit corner (C10, C11)

Singleton (`singleton_constant`, `zero_costate`): every path in a one-point polygon is constant,
and on a slab with zero velocity, zero momentum and zero force the zero system is a costate.

Axis polygons (`axis_costate`): if every face is horizontal or vertical, which covers the axis
segments and the boxes, the non-axis conditions of `canonical_costate` are vacuous and the
canonical costate has zero face densities, so `P' = f` almost everywhere.

The premises are consistent: the horizontal ride of `Atoms` satisfies every premise of
`axis_costate` except I3 (`ride_transfer`, `ride_residual`, `ride_costate`). The diagonal ride
`r t = (t, t)` on the face `x₁ ≤ x₂` with `M = (2, 2)`, `f = (-2, 2)` (the data of
`|v|² / (1 + x₁ - x₂)` along the face) satisfies every premise of `canonical_costate` except I3,
and its canonical density is `2` on `(0, 1)` (`diagonal_costate`). The ride
`r t = (2t, 2t + (t - 1)²)` on `[0, 2]` touches that face only at `t = 1`, between two gaps,
and satisfies every premise of `canonical_costate` except I3 (`touch_costate`). With
`M t = (2, t)` on the horizontal ride the second coordinate is frozen and the canonical costate
takes the largest constant: its second coordinate is `0`, below `M₂ = t` (`frozen_costate`).

Oblique exit (`exit_kink`): with the report's formulas for the oblique-exit example (section
10.2), `P_z = 0` up to the exit time `t₀` and `2k tan(k(t - t₀)/2)` after; its one-sided
derivatives at `t₀` are `0` and `k²`, so it is not differentiable there for `k ≠ 0`. That the
formulas give the minimizer and its forced costate is not mechanized here.
-/

open Set MeasureTheory Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate

open PotentialLower (Coord dot)

noncomputable section

/-- Paths in a one-point polygon are constant. -/
theorem singleton_constant {p : ℕ} {n : Fin p → Coord} {c : Fin p → ℝ} {x₀ : Coord}
    (hK : ∀ x ∈ polygon n c, x = x₀) {h : ℝ} {r : ℝ → Coord}
    (hr : ∀ t ∈ Icc 0 h, r t ∈ polygon n c) : ∀ t ∈ Icc 0 h, r t = x₀ :=
  fun t ht => hK _ (hr t ht)

/-- On a slab with zero velocity, momentum and force the zero system is a costate. -/
theorem zero_costate {p : ℕ} {n : Fin p → Coord} {c : Fin p → ℝ} {h : ℝ} {r v M f : ℝ → Coord}
    (hv : ∀ t ∈ Icc 0 h, v t = 0) (hM : ∀ t ∈ Icc 0 h, M t = 0) (hf : ∀ t ∈ Ioo 0 h, f t = 0) :
    IsCostate n c h r v M f (fun _ => 0) (fun _ _ => 0) := by
  refine ⟨⟨0, fun s _ t _ => by simp [len, dot]⟩, Eventually.of_forall fun t ht => ?_,
    fun _ => Eventually.of_forall fun _ _ => le_rfl, fun _ => intervalIntegrable_const,
    fun _ _ _ hρ => absurd rfl hρ,
    fun t ht => ?_⟩
  · simp only [force, zero_smul, Finset.sum_const_zero, add_zero, hf t ht]
    exact hasDerivAt_const t 0
  · rw [hM t ht, hv t ht]; exact cone_self 0 0

open Premises in
/-- **Axis polygons.** If every face is horizontal or vertical, the conditions of
`canonical_costate` on non-axis faces are vacuous, and its costate has zero face densities. -/
theorem axis_costate {p : ℕ} (n : Fin p → Coord) (c : Fin p → ℝ) (hax : ∀ j, Axis (n j))
    {h B F Mmax : ℝ} (r v M f : ℝ → Coord) (hh : 0 < h)
    (hr_cont : ContinuousOn r (Icc 0 h)) (hr_deriv : ∀ t ∈ Ioo 0 h, HasDerivAt r (v t) t)
    (hr_mem : ∀ t ∈ Icc 0 h, r t ∈ polygon n c)
    (hv_cont : ContinuousOn v (Icc 0 h)) (hv_cone : ∀ t ∈ Icc 0 h, 0 ≤ (v t).1 ∧ 0 ≤ (v t).2)
    (hv_ne : ∀ t ∈ Ioo 0 h, v t ≠ 0)
    (hM_lip : ∀ s ∈ Icc 0 h, ∀ t ∈ Icc 0 h, len (M t - M s) ≤ B * |t - s|)
    (hM_bound : ∀ t ∈ Icc 0 h, |(M t).1| ≤ Mmax ∧ |(M t).2| ≤ Mmax)
    (hf_cont : ContinuousOn f (Icc 0 h)) (hf_bound : ∀ t ∈ Icc 0 h, len (f t) ≤ F)
    (hFB : F ≤ B)
    (htransfer : ∀ I ⊆ Ioo 0 h, IsOpen I → I.OrdConnected → ∀ t₀ ∈ I,
        Transfer I (fun t => (M t).1 - (primitive f t₀ t).1) (fun t => (v t).1) ∧
        Transfer I (fun t => (M t).2 - (primitive f t₀ t).2) (fun t => (v t).2))
    (hresidual : ∀ U ⊆ Ioo 0 h, IsOpen U → ∀ γ > 0, (∀ t ∈ U, γ ≤ (v t).1 ∧ γ ≤ (v t).2) →
      ∀ᵐ t, t ∈ U → deriv M t - f t ∈ normalCone (polygon n c) (r t))
    (hI3 : FaceFreeCostate) :
    ∃ P : ℝ → Coord,
      (∀ s ∈ Icc 0 h, ∀ t ∈ Icc 0 h, len (P t - P s) ≤ B * |t - s|) ∧
      (∀ᵐ t, t ∈ Ioo 0 h → HasDerivAt P (f t) t) ∧
      (∀ t ∈ Icc 0 h, Cone (M t) (v t) (P t)) ∧
      (∀ t ∈ Icc 0 h, |(P t).1| ≤ Mmax + h * F ∧ |(P t).2| ≤ Mmax + h * F) := by
  have hcontact : ∀ t, t ∉ contact n c h r := fun t ht => by
    obtain ⟨-, j, hj, -⟩ := ht; exact hj (hax j)
  obtain ⟨P, hlip, heul, hcone, hbd, -⟩ := canonical_costate n c r v M f hh
    ⟨0, fun j hj => absurd (hax j) hj⟩ (fun j _ _ hj => absurd (hax j) hj) hr_cont hr_deriv
    hr_mem hv_cont hv_cone hv_ne hM_lip hM_bound hf_cont hf_bound hFB
    (fun I hI hIo hIc _ t₀ ht₀ => htransfer I hI hIo hIc t₀ ht₀)
    hresidual hI3
  refine ⟨P, hlip, ?_, hcone, hbd⟩
  filter_upwards [heul] with t ht ht'
  have := ht ht'
  rwa [Finset.sum_eq_zero fun j _ => by rw [density_off (hcontact t), zero_smul],
    add_zero] at this

/-- A constant `H` passes the transfer inequality. -/
theorem transfer_const (I : Set ℝ) (a : ℝ) {w : ℝ → ℝ} (hw : Continuous w) :
    Transfer I (fun _ => a) w := by
  intro α β hαβ _ z hz ⟨C, hC⟩ _ hmass
  have hzi : IntervalIntegrable z volume α β := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ]
    refine Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne
      hz.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun t ht => by
      rw [Real.norm_eq_abs]; exact hC t (Ioc_subset_Icc_self ht)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hzi (hw.intervalIntegrable _ _), hmass, sub_self, mul_zero]

theorem ride_transfer : ∀ I ⊆ Ioo (0 : ℝ) 1, IsOpen I → I.OrdConnected → ∀ t₀ ∈ I,
    Transfer I (fun t => ((fun _ => ((2 : ℝ), (0 : ℝ))) t).1 -
        (primitive (fun _ => (0 : Coord)) t₀ t).1) (fun t => ((fun _ => ((1 : ℝ), (0 : ℝ))) t).1) ∧
      Transfer I (fun t => ((fun _ => ((2 : ℝ), (0 : ℝ))) t).2 -
        (primitive (fun _ => (0 : Coord)) t₀ t).2)
        (fun t => ((fun _ => ((1 : ℝ), (0 : ℝ))) t).2) := by
  intro I _ _ _ t₀ _
  simp only [primitive, Prod.fst_zero, Prod.snd_zero, intervalIntegral.integral_zero, sub_zero]
  exact ⟨transfer_const I 2 continuous_const, transfer_const I 0 continuous_const⟩

theorem ride_residual : ∀ U ⊆ Ioo (0 : ℝ) 1, IsOpen U → ∀ γ > 0,
    (∀ t ∈ U, γ ≤ ((fun _ => ((1 : ℝ), (0 : ℝ))) t).1 ∧
      γ ≤ ((fun _ => ((1 : ℝ), (0 : ℝ))) t).2) →
    ∀ᵐ t, t ∈ U → deriv (fun _ => ((2 : ℝ), (0 : ℝ))) t - (fun _ => (0 : Coord)) t ∈
      normalCone (polygon squareNormals squareLevels) (ride t) := by
  intro U _ _ γ _ _
  refine Eventually.of_forall fun t _ y _ => ?_
  simp [dot]

/-- **Consistency.** With I3, the horizontal ride in the unit square, `v = (1, 0)`,
`M = (2, 0)`, `f = 0`, gets its costate from `axis_costate`: the premises other than I3 hold. -/
theorem ride_costate (hI3 : FaceFreeCostate) :
    ∃ P : ℝ → Coord,
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, len (P t - P s) ≤ 0 * |t - s|) ∧
      (∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → HasDerivAt P 0 t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Cone (2, 0) (1, 0) (P t)) := by
  obtain ⟨P, hlip, hder, hcone, -⟩ := axis_costate squareNormals squareLevels
    (fun j => by fin_cases j <;> simp [Axis, squareNormals]) (Mmax := 2) (F := 0) ride
    (fun _ => (1, 0)) (fun _ => (2, 0)) (fun _ => 0) one_pos (by unfold ride; fun_prop)
    (fun t _ => (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ)))
    (fun t ht => by
      rw [polygon_square]; exact ⟨ht, le_rfl, zero_le_one⟩)
    continuousOn_const (fun _ _ => ⟨zero_le_one, le_rfl⟩)
    (fun _ _ h => by simpa using congrArg Prod.fst h)
    (fun s _ t _ => by simp [len, dot])
    (fun _ _ => by norm_num)
    continuousOn_const (fun _ _ => by simp [len, dot]) le_rfl ride_transfer ride_residual hI3
  exact ⟨P, hlip, hder, hcone⟩

/-- The half-plane `x₁ ≤ x₂`. -/
def diagonalNormal : Fin 1 → Coord := fun _ => (1, -1)

def diagonalLevel : Fin 1 → ℝ := fun _ => 0

/-- **Consistency at an oblique contact.** With I3, `canonical_costate` applies to the diagonal
ride with `v = (1, 1)`, `M = (2, 2)`, `f = (-2, 2)`, `B = F = 3`, `Mmax = 2`; every interior time
is a contact, the canonical density is `2` there, and the costate is `(2, 2)`. -/
theorem diagonal_costate (hI3 : FaceFreeCostate) :
    ∃ P : ℝ → Coord, (∀ t ∈ Icc (0 : ℝ) 1, P t = (2, 2)) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, density diagonalNormal diagonalLevel 1 (fun t => (t, t))
        (fun _ => (2, 2)) (fun _ => (-2, 2)) 0 t = 2 := by
  have hn : ¬ Axis (diagonalNormal 0) := by simp [Axis, diagonalNormal]
  have hmem : ∀ t : ℝ, dot (diagonalNormal 0) (t, t) = diagonalLevel 0 := fun t => by
    simp [dot, diagonalNormal, diagonalLevel]
  obtain ⟨P, -, -, hcone, -⟩ := canonical_costate diagonalNormal diagonalLevel
    (h := 1) (B := 3) (F := 3) (Mmax := 2) (fun t => (t, t)) (fun _ => (1, 1))
    (fun _ => (2, 2)) (fun _ => (-2, 2)) one_pos
    ⟨(0, 1), fun j _ => by fin_cases j; simp [dot, diagonalNormal, diagonalLevel]⟩
    (fun j k hjk => absurd (Subsingleton.elim j k) hjk) (by fun_prop)
    (fun t _ => (hasDerivAt_id t).prodMk (hasDerivAt_id t))
    (fun t _ j => by fin_cases j; exact (hmem t).le) continuousOn_const
    (fun _ _ => ⟨zero_le_one, zero_le_one⟩)
    (fun _ _ h => by simpa using congrArg Prod.fst h)
    (fun s _ t _ => by
      simp only [sub_self]
      simp [len, dot])
    (fun _ _ => by norm_num)
    continuousOn_const
    (fun _ _ => by
      simp only [len, dot]
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num)
    le_rfl
    (fun I _ _ _ hfree t₀ ht₀ => by
      have := hfree t₀ ht₀ 0 hn
      rw [hmem] at this
      exact absurd this (lt_irrefl _))
    (fun U _ _ _ _ _ => Eventually.of_forall fun t _ y hy => by
      have := hy 0
      simp only [deriv_const, dot, diagonalNormal, diagonalLevel] at this ⊢
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]
      linarith)
    hI3
  refine ⟨P, fun t ht => cone_eq_of_pos (hcone t ht) one_pos one_pos, fun t ht => ?_⟩
  rw [density, if_pos ⟨ht, hn, hmem t⟩, deriv_const]
  simp [dot, diagonalNormal]
  norm_num

/-- **Consistency across a contact between two gaps.** With I3, `canonical_costate` applies to
`r t = (2t, 2t + (t - 1)²)` in the half-plane `x₁ ≤ x₂` on `[0, 2]` with `v t = (2, 2t)`,
`M = (2, 2)`, `f = 0`, `B = F = 0`, `Mmax = 2`; the contact set is `{1}` and the costate is
`(2, 2)` on `(0, 2]`. -/
theorem touch_costate (hI3 : FaceFreeCostate) :
    contact diagonalNormal diagonalLevel 2 (fun t => (2 * t, 2 * t + (t - 1) ^ 2)) = {1} ∧
      ∃ P : ℝ → Coord, ∀ t ∈ Ioc (0 : ℝ) 2, P t = (2, 2) := by
  have hdot : ∀ (j : Fin 1) (t : ℝ),
      dot (diagonalNormal j) (2 * t, 2 * t + (t - 1) ^ 2) = -(t - 1) ^ 2 :=
    fun _ t => by simp only [dot, diagonalNormal]; ring
  have hlev : ∀ j : Fin 1, diagonalLevel j = 0 := fun _ => rfl
  refine ⟨?_, ?_⟩
  · ext t
    simp only [contact, mem_setOf_eq, mem_singleton_iff]
    constructor
    · rintro ⟨-, j, -, hj⟩
      rw [hdot, hlev, neg_eq_zero, pow_eq_zero_iff two_ne_zero, sub_eq_zero] at hj
      exact hj
    · rintro rfl
      refine ⟨⟨one_pos, one_lt_two⟩, 0, by simp [Axis, diagonalNormal], ?_⟩
      rw [hdot, hlev]; simp
  obtain ⟨P, -, -, hcone, -⟩ := canonical_costate diagonalNormal diagonalLevel
    (h := 2) (B := 0) (F := 0) (Mmax := 2) (fun t => (2 * t, 2 * t + (t - 1) ^ 2))
    (fun t => (2, 2 * t)) (fun _ => (2, 2)) (fun _ => 0) two_pos
    ⟨(0, 1), fun j _ => by fin_cases j; simp [dot, diagonalNormal, diagonalLevel]⟩
    (fun j k hjk => absurd (Subsingleton.elim j k) hjk) (by fun_prop)
    (fun t _ => by
      have h1 := (hasDerivAt_id t).const_mul 2
      have h3 := ((hasDerivAt_id t).const_mul 2).add (((hasDerivAt_id t).sub_const 1).pow 2)
      refine (h1.prodMk h3).congr_deriv ?_
      simp only [id, mul_one, Nat.cast_ofNat]
      ext
      · simp
      · simp; ring)
    (fun t _ j => by rw [hdot, hlev]; nlinarith [sq_nonneg (t - 1)])
    (by fun_prop)
    (fun t ht => ⟨by norm_num, by linarith [ht.1]⟩)
    (fun _ _ h => by simpa using congrArg Prod.fst h)
    (fun s _ t _ => by simp [len, dot])
    (fun _ _ => by norm_num)
    continuousOn_const
    (fun _ _ => by simp [len, dot])
    le_rfl
    (fun I _ _ _ _ t₀ _ => by
      simp only [primitive, Prod.fst_zero, Prod.snd_zero, intervalIntegral.integral_zero,
        sub_zero]
      exact ⟨transfer_const I 2 continuous_const, transfer_const I 2 (by fun_prop)⟩)
    (fun U _ _ _ _ _ => Eventually.of_forall fun t _ y _ => by simp [dot])
    hI3
  exact ⟨P, fun t ht => cone_eq_of_pos (hcone t (Ioc_subset_Icc_self ht)) two_pos
    (by simp only; linarith [ht.1])⟩

theorem square_axis (j : Fin 4) : Axis (squareNormals j) := by
  fin_cases j <;> simp [Axis, squareNormals]

/-- **The largest constant in a frozen coordinate.** With I3, on the horizontal ride with
`v = (1, 0)`, `M t = (2, t)`, `f = 0`, `B = 1`, `F = 0`, `Mmax = 2`, the canonical system of
`canonical_unique` is a costate and equals `(2, 0)` on `[0, 1]`: in the frozen second coordinate
it is `inf M₂ = 0`, not `M₂ = t`. -/
theorem frozen_costate (hI3 : FaceFreeCostate) :
    ∃ P : ℝ → Coord, IsCostate squareNormals squareLevels 1 ride (fun _ => (1, 0))
        (fun t => (2, t)) (fun _ => 0) P
        (density squareNormals squareLevels 1 ride (fun t => (2, t)) (fun _ => 0)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, P t = (2, 0) := by
  obtain ⟨P, hP, -, -, h2, -⟩ := canonical_unique squareNormals squareLevels (h := 1) (B := 1)
    (F := 0) (Mmax := 2) ride (fun _ => (1, 0)) (fun t => (2, t)) (fun _ => 0) one_pos
    ⟨0, fun j hj => absurd (square_axis j) hj⟩ (fun j _ _ hj => absurd (square_axis j) hj)
    (by unfold ride; fun_prop) (fun t _ => (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ)))
    (fun t ht => by rw [polygon_square]; exact ⟨ht, le_rfl, zero_le_one⟩)
    continuousOn_const (fun _ _ => ⟨zero_le_one, le_rfl⟩)
    (fun _ _ h => by simpa using congrArg Prod.fst h)
    (fun s _ t _ => by
      show len ((2, t) - (2, s)) ≤ 1 * |t - s|
      simp only [len, dot, Prod.mk_sub_mk, sub_self, mul_zero, zero_add, one_mul]
      rw [Real.sqrt_mul_self_eq_abs])
    (fun t ht => ⟨by norm_num, by rw [abs_of_nonneg ht.1]; linarith [ht.2]⟩)
    continuousOn_const (fun _ _ => by simp [len, dot]) zero_le_one
    (fun I hI _ _ _ t₀ _ => by
      simp only [primitive, Prod.fst_zero, Prod.snd_zero, intervalIntegral.integral_zero,
        sub_zero]
      refine ⟨transfer_const I 2 continuous_const, ?_⟩
      intro α β hαβ hsub z _ _ hz _
      refine intervalIntegral.integral_nonneg hαβ fun t ht => ?_
      exact mul_nonneg (hI (hsub ht)).1.le (by simpa using hz t ht))
    (fun U _ _ γ hγ hrates => Eventually.of_forall fun t ht => by
      have := (hrates t ht).2
      simp only at this
      linarith)
    hI3
  refine ⟨P, hP, fun t ht => Prod.ext ?_ ?_⟩
  · exact (hP.touch ht).1 one_pos
  · have hΨ : ∀ s, IsCostate.Ψ squareNormals (fun _ => (0 : Coord))
        (density squareNormals squareLevels 1 ride (fun t => (2, t)) (fun _ => 0)) s = 0 := by
      intro s
      simp [IsCostate.Ψ, primitive, force, Premises.density_axis (square_axis _)]
    rw [h2 t ht]
    simp only [hΨ, Prod.snd_zero, sub_zero, zero_add, image_id']
    exact csInf_Icc zero_le_one

/-- The `z` costate of the oblique-exit example: zero on the edge, `2k tan(k(t - t₀)/2)` after
the exit. -/
def exitCostate (k t₀ : ℝ) (t : ℝ) : ℝ :=
  if t ≤ t₀ then 0 else 2 * k * Real.tan (k * (t - t₀) / 2)

/-- **A corner in the exit formula (C10).** The one-sided derivatives of the exit formula at the
exit time are `0` and `k²`; for `k ≠ 0` it is not differentiable there. -/
theorem exit_kink (k t₀ : ℝ) :
    HasDerivWithinAt (exitCostate k t₀) 0 (Iio t₀) t₀ ∧
      HasDerivWithinAt (exitCostate k t₀) (k ^ 2) (Ioi t₀) t₀ ∧
      (k ≠ 0 → ¬ DifferentiableAt ℝ (exitCostate k t₀) t₀) := by
  have left : HasDerivWithinAt (exitCostate k t₀) 0 (Iio t₀) t₀ :=
    (hasDerivWithinAt_const t₀ (Iio t₀) (0 : ℝ)).congr (fun t ht => by
      simp [exitCostate, (mem_Iio.1 ht).le]) (by simp [exitCostate])
  have hinner : HasDerivAt (fun t => k * (t - t₀) / 2) (k / 2) t₀ := by
    have := ((hasDerivAt_id t₀).sub_const t₀).const_mul k |>.div_const 2
    simpa using this
  have htan : HasDerivAt (fun t => 2 * k * Real.tan (k * (t - t₀) / 2)) (k ^ 2) t₀ := by
    have hc : Real.cos (k * (t₀ - t₀) / 2) ≠ 0 := by simp
    have := ((Real.hasDerivAt_tan hc).comp t₀ hinner).const_mul (2 * k)
    refine this.congr_deriv ?_
    rw [sub_self, mul_zero, zero_div, Real.cos_zero]; ring
  have right : HasDerivWithinAt (exitCostate k t₀) (k ^ 2) (Ioi t₀) t₀ :=
    htan.hasDerivWithinAt.congr (fun t ht => by simp [exitCostate, not_le.2 (mem_Ioi.1 ht)])
      (by simp [exitCostate])
  refine ⟨left, right, fun hk hd => ?_⟩
  have e1 := (uniqueDiffWithinAt_Iio t₀).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt left
  have e2 := (uniqueDiffWithinAt_Ioi t₀).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt right
  exact pow_ne_zero 2 hk (by rw [← e2, e1])

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate
