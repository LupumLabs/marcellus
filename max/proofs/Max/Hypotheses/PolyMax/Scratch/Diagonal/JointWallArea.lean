import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWall
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThresholdArea
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSeriesArea

/-! # The signed part of a moving comparison surface

An off-site witness that the test is nonzero excludes every flat germ.
The surface is cut down to the union of the paid regions, retaining the
physical multiplicity of its bearing map. Only that part is charged.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWallArea

open Electrostatics JointWall JointThresholdDomain JointLimited RayAtlas RayIntegral
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n d D : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {w : Wall} {x : Space}

def Live (p : Fin n → Space) (q : Fin n → ℝ) (w : Wall) :=
  ∃ y ∈ (range p)ᶜ, value p q w y ≠ 0

def sheet (p : Fin n → Space) (q : Fin n → ℝ) (w : Wall) :=
  Above p q ∩ {x | value p q w x = 0}

def patch (p : Fin n → Space) (q : Fin n → ℝ) (d : ℕ) (w : Wall) :=
  sheet p q w ∩ JointSeriesZone.zone p q d

theorem nonflat (alive : Live p q w) (off : x ∈ (range p)ᶜ) :
    ¬ ∀ᶠ y in 𝓝 x, value p q w y = 0 := by
  intro flat
  obtain ⟨z,hz,nz⟩ := alive
  have dim : 1 < Module.rank ℝ Space :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [Space])
  have con := ((finite_range p).countable.isConnected_compl_of_one_lt_rank dim).isPreconnected
  exact nz ((JointWall.analytic p q w).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := (0:ℝ))) con off flat hz)

theorem measured (p : Fin n → Space) (q : Fin n → ℝ) (w : Wall) :
    MeasurableSet (sheet p q w) := by
  have op : IsOpen {x | x ∈ Above p q ∧ value p q w x ≠ 0} :=
    isOpen_iff_mem_nhds.mpr fun x h =>
      inter_mem ((above_open p q).mem_nhds h.1)
        ((JointWall.analytic p q w x (fun ⟨j,e⟩ => h.1.1 j e.symm)).continuousAt.eventually_ne
          h.2)
  convert (above_open p q).measurableSet.diff op.measurableSet using 1
  ext x
  by_cases hx : x ∈ Above p q <;> simp [sheet,hx]

theorem atlas (alive : Live p q w) : Nonempty (Atlas (sheet p q w)) := by
  have sub : sheet p q w ⊆ (range p)ᶜ := fun _ h ⟨j,e⟩ => h.1.1 j e.symm
  exact FlowLevel.atlas (finite_range p).isClosed.isOpen_compl (JointWall.analytic p q w)
    sub (measured ..) (fun _ h => h.2) (fun _ h => nonflat alive (sub h))

theorem charts (alive : Live p q w) (d : ℕ) : Nonempty (Atlas (patch p q d w)) := by
  obtain ⟨A⟩ := atlas alive
  exact ⟨trim A inter_subset_left ((measured ..).inter (JointSeriesZone.measured ..))⟩

theorem charge [NeZero n] (hn : 2 ≤ n) (alive : Live p q w) (low : Low w D)
    (high : D ≤ RaySeriesModel.degree n (d+3) + RaySeriesModel.degree n (d+3)) :
    RayApart.charge p q (patch p q d w) ≤ (JointSeriesPrice.budget n d : ℝ≥0∞) := by
  obtain ⟨A⟩ := atlas alive
  obtain ⟨B⟩ := charts alive d
  have ha : Fintype.card (Option (Fin n)) ≤ n^3 := by
    have h := JointThresholdArea.terms hn
    simp only [Fintype.card_sum,Fintype.card_fin] at h
    rw [Fintype.card_option,Fintype.card_fin]
    omega
  apply JointSeriesArea.over (fun _ h => h.1.1) B _ inter_subset_right
  exact smaller (JointPowerArea.system (above_open p q) (fun _ h => h.1)
    (formula p q low) le_rfl ha A _ (by omega)) inter_subset_left

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWallArea
