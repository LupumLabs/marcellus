import Mhd.Bridges.HallLayer.ChainFlux
import Mhd.Bridges.HallLayer.Inexact
import Mhd.Hall.Layer.SpectralCut

/-! Recover the nearest-neighbor stencil from the inverse work on the mean-zero space. -/

noncomputable section

namespace Mhd.LayerCertificate.Moments

open Finset Mhd.HallLayer.SpectralCut
open scoped ComplexConjugate

variable {N : ℕ} {ε : ℝ} (width : 0 < ε) {r : ℕ → ℝ}

private theorem work_test (v z : zeroMean N) (u : ℕ → ℂ)
    (period : u N = u 0)
    (grad : ∀ i < N, u (i + 1) - u i = r i * (massFrame N width).flux r (i + 1) z) :
    inner ℂ v ((massFrame N width).graphInverse r z) =
      ∑ i : Fin N, (ε : ℂ) * conj ((massFrame N width).density i.val v) * u i.val := by
  let d := massFrame N width
  let p := fun i ↦ conj (d.flux r i v)
  have shift := sum_range_sub (fun i ↦ p i * u i) N
  rw [sum_sub_distrib, period, show p N = p 0 by unfold p; rw [d.closed], sub_self] at shift
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (ε : ℂ) * conj (d.density i v) * u i) N]
  calc
    _ = ∑ i ∈ range N, p (i + 1) * (u (i + 1) - u i) := by
      simp only [DensityFrame.graphInverse, DensityFrame.gram, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.comp_apply, inner_sum, inner_smul_right,
        LinearMap.adjoint_inner_right]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [grad i (mem_range.mp hi)]
      change (r i : ℂ) * (d.flux r (i + 1) z * p (i + 1)) = _
      ring
    _ = ∑ i ∈ range N, (p i - p (i + 1)) * u i := by
      simp only [mul_sub, sub_mul, sum_sub_distrib, sub_eq_zero.mp shift]
    _ = _ := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [show p i - p (i + 1) = (ε : ℂ) * conj (d.density i v) by
        unfold p; rw [← map_sub, d.balance, Complex.real_smul, map_mul, Complex.conj_ofReal]]

private theorem test_difference (z : zeroMean N) (u : ℕ → ℂ)
    (work : ∀ v : zeroMean N, inner ℂ v z =
      ∑ i : Fin N, (ε : ℂ) * conj ((massFrame N width).density i.val v) * u i.val)
    (i j : Fin N) :
    (massFrame N width).density i.val z - (massFrame N width).density j.val z =
      u i.val - u j.val := by
  let δ (k l : Fin N) : ℂ := if l = k then 1 else 0
  obtain ⟨v, hv⟩ := massFrame_surjective width (fun l ↦ δ i l - δ j l)
    (by simp [δ, sum_sub_distrib])
  have h := work v
  rw [mass_inner width] at h
  simp only [hv, map_sub, δ, apply_ite (conj : ℂ → ℂ), map_one, map_zero, mul_sub, sub_mul,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq', mem_univ,
    if_true] at h
  rw [← mul_sub, ← mul_sub] at h
  exact mul_left_cancel₀ (by exact_mod_cast width.ne' : (ε : ℂ) ≠ 0) h

private theorem edge_gradient {A : zeroMean N →ₗ[ℂ] zeroMean N}
    (hA : A.IsPositive) (inv : inverse hA = (massFrame N width).graphInverse r)
    (hr : ∀ i < N, 0 < r i) (z : zeroMean N) (i j : Fin N)
    (next : j.val = (i.val + 1) % N) :
    (massFrame N width).density j.val z - (massFrame N width).density i.val z =
      r i.val * (massFrame N width).flux r (i.val + 1) (A z) := by
  let d := massFrame N width
  let w := A z
  let u (k : ℕ) := ∑ l ∈ range k, (r l : ℂ) * d.flux r (l + 1) w
  have grad (k : ℕ) (_ : k < N) : u (k + 1) - u k = r k * d.flux r (k + 1) w := by
    simp [u, sum_range_succ]
  have period : u N = u 0 := by
    obtain ⟨_, re⟩ := d.projected_solution hr w Complex.reLm
    obtain ⟨_, im⟩ := d.projected_solution hr w Complex.imLm
    apply Complex.ext
    · simpa [u, Complex.re_sum] using re.sum_weighted_flux
    · simpa [u, Complex.im_sum] using im.sum_weighted_flux
  have inj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    apply LinearMap.ker_eq_bot.mp (d.graph_positive width hr).2
    rw [map_zero, ← inv, inverse_zero hA hv]
  have hz : d.graphInverse r w = z := by rw [← inv]; exact inj (reinvert hA z)
  have h := test_difference width (d.graphInverse r w) u
    (fun v ↦ work_test width v w u period grad) j i
  rw [hz, next] at h
  have wrap : u ((i.val + 1) % N) = u (i.val + 1) := by
    rcases (Nat.succ_le_of_lt i.isLt).eq_or_lt with he | hl
    · change i.val + 1 = N at he; rw [he, Nat.mod_self, period]
    rw [Nat.mod_eq_of_lt hl]
  rw [wrap, grad i.val i.isLt, ← next] at h
  exact h

/-- Incoming minus outgoing midpoint flux, divided by the cell width.
An arbitrary common offset cancels from both gradients. -/
theorem graph_stencil {A : zeroMean N →ₗ[ℂ] zeroMean N}
    (hA : A.IsPositive) (inv : inverse hA = (massFrame N width).graphInverse r)
    (hr : ∀ i < N, 0 < r i) (z : zeroMean N) (m : ℂ) (l i j : Fin N)
    (left : i.val = (l.val + 1) % N) (right : j.val = (i.val + 1) % N) :
    let a (k : Fin N) := (massFrame N width).density k.val z + m
    (massFrame N width).density i.val (A z) =
      ((a i - a l) / r l.val - (a j - a i) / r i.val) / ε := by
  dsimp only
  let d := massFrame N width
  have closed : d.flux r (l.val + 1) (A z) = d.flux r i.val (A z) := by
    rw [left]
    rcases (show l.val + 1 ≤ N by omega).eq_or_lt with he | hl
    · rw [he, Nat.mod_self, d.closed]
    rw [Nat.mod_eq_of_lt hl]
  rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub,
    edge_gradient width hA inv hr z l i left, edge_gradient width hA inv hr z i j right,
    mul_div_cancel_left₀ _ (by exact_mod_cast (hr l.val l.isLt).ne' : (r l.val : ℂ) ≠ 0),
    mul_div_cancel_left₀ _ (by exact_mod_cast (hr i.val i.isLt).ne' : (r i.val : ℂ) ≠ 0),
    closed, d.balance, Complex.real_smul,
    mul_div_cancel_left₀ _ (by exact_mod_cast width.ne' : (ε : ℂ) ≠ 0)]

/-- The executable residual uses only the two adjacent resistances and three
endpoint pairs. No projection onto mean-zero data is needed. -/
theorem Inexact.stencil_defect {A : zeroMean N →ₗ[ℂ] zeroMean N}
    (hA : A.IsPositive) (inv : inverse hA = (massFrame N width).graphInverse r)
    (hr : ∀ i < N, 0 < r i) (d : ℝ) (x y : zeroMean N) (p q : ℂ)
    (prev next : Fin N → Fin N) (left : ∀ i, i.val = ((prev i).val + 1) % N)
    (right : ∀ i, (next i).val = (i.val + 1) % N) :
    let a := values width x p
    let b := values width y q
    let mid (i : Fin N) := (b i + a i) / 2
    Inexact.defect width A d x y p q = Inexact.mass ε (fun i ↦ b i - a i -
      (Complex.I * (d : ℂ)) * (((mid i - mid (prev i)) / r (prev i).val -
        (mid (next i) - mid i) / r i.val) / ε)) := by
  dsimp only
  rw [Inexact.defect_eq]
  congr 1
  funext i
  rw [graph_stencil width hA inv hr _ ((q + p) / 2) (prev i) i (next i) (left i) (right i)]
  have mid (j : Fin N) :
      (massFrame N width).density j.val ((2 : ℂ)⁻¹ • (y + x)) + (q + p) / 2 =
        (values width y q j + values width x p j) / 2 := by
    rw [values, values, map_smul, map_add, smul_eq_mul]
    ring
  simp only [mid]

end Mhd.LayerCertificate.Moments
