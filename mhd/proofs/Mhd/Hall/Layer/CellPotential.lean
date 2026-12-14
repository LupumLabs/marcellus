import Mhd.Hall.Layer.DualFlux

/-!
# Flux of a periodic potential under a cell-constant load

A physical cell has width ε. Its local coordinate runs from zero to one.
The face potential u closes after one circuit. The flux q is given on
whole cells, including both endpoints.
-/

noncomputable section

namespace Mhd.HallLayer.DualFlux

open Finset MeasureTheory Resistance

/-- Integrated divergence and the potential increment on each cell. -/
structure CellPotential (N : ℕ) (ε : ℝ) (ρ : ℕ → ℝ → ℝ) (f u : ℕ → ℝ)
    (q : ℕ → ℝ → ℝ) : Prop where
  periodic : u N = u 0
  flux_periodic : q N 0 = q 0 0
  join : ∀ i < N, q i 1 = q (i + 1) 0
  divergence : ∀ i < N, ∀ s ∈ Set.Icc (0 : ℝ) 1,
    q i 0 - q i s = ε * ∫ _ in (0 : ℝ)..s, f i
  gradient : ∀ i < N, u (i + 1) - u i = ε * ∫ s in (0 : ℝ)..1, ρ i s * q i s

def fluxEnergy (N : ℕ) (ε : ℝ) (ρ q : ℕ → ℝ → ℝ) : ℝ :=
  ∑ i ∈ range N, ε * ∫ s in (0 : ℝ)..1, ρ i s * q i s ^ 2

namespace CellPotential

variable {N : ℕ} {ε : ℝ} {ρ q : ℕ → ℝ → ℝ} {f u : ℕ → ℝ}
  (h : CellPotential N ε ρ f u q)

include h

theorem jump (i : ℕ) (hi : i < N) : q i 0 - q (i + 1) 0 = ε * f i := by
  simpa only [h.join i hi, intervalIntegral.integral_const, sub_zero, one_smul]
    using h.divergence i hi 1 ⟨zero_le_one, le_rfl⟩

theorem profile (i : ℕ) (hi : i < N) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    q i s = affine (fun j ↦ q j 0) i s := by
  have hd := h.divergence i hi s hs
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hd
  unfold affine
  linarith only [hd, congrArg (s * ·) (h.jump i hi)]

/-- Periodicity of the potential fixes the additive flux constant. -/
theorem gauge : DualFlux.gauge N ε ρ (fun j ↦ q j 0) = 0 := by
  calc
    _ = ∑ i ∈ range N, (u (i + 1) - u i) := by
      refine sum_congr rfl fun i hi ↦ ?_
      rw [h.gradient i (mem_range.mp hi)]
      congr 1
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le zero_le_one]
      exact fun s hs ↦ congrArg (ρ i s * ·) (h.profile i (mem_range.mp hi) s hs).symm
    _ = 0 := by rw [sum_range_sub, h.periodic, sub_self]

/-- The registered face flux is forced by the divergence and periodic gauge. -/
theorem face_eq {r w p : ℕ → ℝ} (hN : 0 < N) (hr : ∀ i < N, 0 < r i)
    (hρ : ∀ i < N, IntervalIntegrable (ρ i) volume 0 1)
    (hl : left ε ρ N = left ε ρ 0)
    (links : ∀ i < N, r i = corrected (left ε ρ) (right ε ρ) i)
    (graph : Solution N r (fun i ↦ ε * f i) w p) (j : ℕ) (hj : j ≤ N) :
    q j 0 = p j := by
  have pos : 0 < ∑ i ∈ range N, corrected (left ε ρ) (right ε ρ) i := by
    refine sum_pos (fun i hi ↦ ?_) ⟨0, mem_range.mpr hN⟩
    exact (hr i (mem_range.mp hi)).trans_eq (links i (mem_range.mp hi))
  have sol : Solution N (corrected (left ε ρ) (right ε ρ)) (fun i ↦ ε * f i) w p := by
    refine ⟨graph.periodic, graph.flux_periodic, graph.divergence, fun i hi ↦ ?_⟩
    rw [← links i hi, graph.gradient i hi]
  exact gauge_unique hρ hl pos sol h.flux_periodic h.jump h.gauge j hj

theorem energy_eq {r w p : ℕ → ℝ} (hN : 0 < N) (hr : ∀ i < N, 0 < r i)
    (hρ : ∀ i < N, IntervalIntegrable (ρ i) volume 0 1)
    (hl : left ε ρ N = left ε ρ 0)
    (links : ∀ i < N, r i = corrected (left ε ρ) (right ε ρ) i)
    (graph : Solution N r (fun i ↦ ε * f i) w p) :
    fluxEnergy N ε ρ q = pairing N ε ρ p p := by
  have he := h.face_eq hN hr hρ hl links graph
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.mp hi
  congr 1
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro s hs
  simp only [h.profile i hi' s hs, affine, he i hi'.le, he (i + 1) hi', sq]

end CellPotential

end Mhd.HallLayer.DualFlux
