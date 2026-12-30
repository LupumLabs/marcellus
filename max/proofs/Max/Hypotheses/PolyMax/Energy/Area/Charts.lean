import Max.Hypotheses.PolyMax.Energy.Balance
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Disjoint charts for the logarithmic gradient

Partition the regular part of the domain into countably many measurable
pieces. On each piece the level map is injective and its determinant has
constant sign. The empty pieces cause no difficulty.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics Filter Topology Set MeasureTheory

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

theorem smooth_level (hx : domain p q x) : ContDiffAt ℝ 1 (level p q) x := by
  have an := analyticAt_field hx.1 q
  have smooth : ContDiffAt ℝ 1 (field p q) x := an.contDiffAt
  have hj : ContDiffAt ℝ 1 (jacobian p q) x := by
    refine an.fderiv.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [eventually_all.mpr fun i => eventually_ne_nhds (hx.1 i)] with y hy
    exact (fderiv_field hy).symm
  exact (((smooth.norm_sq ℝ).inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx.2))).neg).smul
    (hj.clm_apply smooth)

namespace Area

/-- The determinant density on the physical nonvanishing domain. -/
def density (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : ℝ :=
  (fderiv ℝ (level p q) x).det

theorem continuousAt_density (hx : domain p q x) : ContinuousAt (density p q) x :=
  ContinuousLinearMap.continuous_det.continuousAt.comp
    ((smooth_level hx).continuousAt_fderiv one_ne_zero)

/-- We omit the critical points only in the partition. Their signed
and unsigned Jacobian densities are both zero. -/
def regularSet (p : Fin n → Space) (q : Fin n → ℝ) : Set Space :=
  {x | domain p q x ∧ density p q x ≠ 0}

private theorem local_sign (hx : x ∈ regularSet p q) :
    ∀ᶠ y in 𝓝 x, y ∈ regularSet p q ∧
      Index.orientation (density p q y) = Index.orientation (density p q x) := by
  have hd := (domain_open p q).mem_nhds hx.1
  have c := continuousAt_density hx.1
  rcases hx.2.lt_or_gt with h | h
  · filter_upwards [hd, c.eventually_lt continuousAt_const h] with y hy hneg
    exact ⟨⟨hy, hneg.ne⟩, by simp [Index.orientation, h, h.not_gt, hneg, hneg.not_gt]⟩
  · filter_upwards [hd, continuousAt_const.eventually_lt c h] with y hy hpos
    exact ⟨⟨hy, hpos.ne'⟩, by simp [Index.orientation, h, h.not_gt, hpos, hpos.not_gt]⟩

private def Chart (p : Fin n → Space) (q : Fin n → ℝ) (s : Set Space) : Prop :=
  s ⊆ regularSet p q ∧ InjOn (level p q) s ∧
    ∃ c : ℝ, |c| = 1 ∧ ∀ x ∈ s, Index.orientation (density p q x) = c

private theorem small_chart (hx : x ∈ regularSet p q) :
    ∃ U ∈ 𝓝 x, Chart p q U := by
  have reg := (det_ne_iff_bijective (fderiv ℝ (level p q) x)).mp hx.2
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ (level p q) x)
    (LinearMap.ker_eq_bot.mpr reg.1) (LinearMap.range_eq_top.mpr reg.2)
  have hd : HasStrictFDerivAt (level p q) (L : Space →L[ℝ] Space) x :=
    (smooth_level hx.1).hasStrictFDerivAt one_ne_zero
  obtain ⟨U, sub, op, mem⟩ := mem_nhds_iff.mp
    (inter_mem hd.eventually_left_inverse (local_sign hx))
  refine ⟨U, op.mem_nhds mem, fun _ h => (sub h).2.1, ?_, Index.orientation (density p q x),
    ?_, fun _ h => (sub h).2.2⟩
  · intro y hy z hz eq
    exact (sub hy).1.symm.trans ((congrArg _ eq).trans (sub hz).1)
  · rcases hx.2.lt_or_gt with h | h <;> simp [Index.orientation, h, h.not_gt]

private theorem Chart.mono {s t : Set Space} (h : Chart p q s) (sub : t ⊆ s) :
    Chart p q t := by
  obtain ⟨hs, inj, c, hc, eq⟩ := h
  exact ⟨sub.trans hs, inj.mono sub, c, hc, fun _ hx => eq _ (sub hx)⟩

/-- A countable decomposition with a chosen orientation per chart. -/
structure Charts (p : Fin n → Space) (q : Fin n → ℝ) where
  piece : ℕ → Set Space
  sign : ℕ → ℝ
  disjoint : Pairwise fun i j => Disjoint (piece i) (piece j)
  measurable : ∀ i, MeasurableSet (piece i)
  cover : ⋃ i, piece i = regularSet p q
  inj : ∀ i, InjOn (level p q) (piece i)
  abs_sign : ∀ i, |sign i| = 1
  orient : ∀ i, ∀ x ∈ piece i, Index.orientation (density p q x) = sign i

theorem charts_nonempty (p : Fin n → Space) (q : Fin n → ℝ) : Nonempty (Charts p q) := by
  classical
  obtain ⟨b, hb⟩ := TopologicalSpace.exists_seq_basis Space
  let U (i : ℕ) := if Chart p q (b i) then b i else ∅
  have good (i : ℕ) : Chart p q (U i) := by
    dsimp [U]
    split
    · assumption
    · exact ⟨empty_subset _, injOn_empty _, 1, abs_one, by simp⟩
  have meas (i : ℕ) : MeasurableSet (U i) := by
    dsimp [U]
    split
    · exact (hb.isOpen (mem_range_self i)).measurableSet
    · exact MeasurableSet.empty
  have cover : ⋃ i, U i = regularSet p q := by
    refine Subset.antisymm (iUnion_subset fun i => (good i).1) fun x hx => ?_
    obtain ⟨V, hv, chart⟩ := small_chart hx
    obtain ⟨_, ⟨i, rfl⟩, hi, sub⟩ := hb.mem_nhds_iff.mp hv
    exact mem_iUnion.mpr ⟨i, by simpa [U, chart.mono sub]⟩
  choose c hsign horient using fun i => (good i).2.2
  exact ⟨⟨disjointed U, c, disjoint_disjointed U, MeasurableSet.disjointed meas,
    iUnion_disjointed.trans cover,
    fun i => (good i).2.1.mono (disjointed_subset U i), hsign,
    fun i _ hx => horient i _ (disjointed_subset U i hx)⟩⟩

end Area
end
end Max.Hypotheses.PolyMax.Energy
