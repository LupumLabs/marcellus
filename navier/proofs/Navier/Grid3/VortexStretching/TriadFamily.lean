import Navier.Grid3.VortexStretching.TriadAlgebra
import Navier.Grid3.VortexStretching.Triad

/-! Half-period translations select the terms containing all three modes.
The two integer fixtures then determine both observables for real amplitudes. -/

namespace Navier.Grid3.VortexStretching.TriadFamily

open Aeneas Aeneas.Std Finset FaceTable
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.grid3.layout
open IntegerStencil TriadAlgebra
open MomentumTransport (faceValue)
open Triad (layout admitted)

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

noncomputable section

abbrev Sample := RealSamples layout
abbrev Offset := Fin 6 × Fin 6 × Fin 6

private def shiftPoint (d : Offset) (p : Point layout) : Point layout :=
  let x : Fin 6 := p.1
  let y : Fin 6 := p.2.1
  let z : Fin 6 := p.2.2
  (x + d.1, y + d.2.1, z + d.2.2)

private theorem rotate_add (positive : Bool) (x t : Fin 6) :
    rotate 6 positive (x + t) = rotate 6 positive x + t := by
  cases positive <;> simp [rotate, finRotate_symm_apply] <;> abel

private theorem move_shiftPoint (d : Offset) (i : Fin 3) (positive : Bool) (p : Point layout) :
    move i positive (shiftPoint d p) = shiftPoint d (move i positive p) := by
  let x : Fin 6 := p.1
  let y : Fin 6 := p.2.1
  let z : Fin 6 := p.2.2
  fin_cases i
  · change (rotate 6 positive (x + d.1), y + d.2.1, z + d.2.2) =
      (rotate 6 positive x + d.1, y + d.2.1, z + d.2.2)
    rw [rotate_add]
  · change (x + d.1, rotate 6 positive (y + d.2.1), z + d.2.2) =
      (x + d.1, rotate 6 positive y + d.2.1, z + d.2.2)
    rw [rotate_add]
  · change (x + d.1, y + d.2.1, rotate 6 positive (z + d.2.2)) =
      (x + d.1, y + d.2.1, rotate 6 positive z + d.2.2)
    rw [rotate_add]

private def shiftSamples (d : Offset) (v : Sample) : Sample :=
  fun i p => v i (shiftPoint d p)

private theorem gradient_shift (d : Offset) (v : Sample) (i j : Fin 3) (p : Point layout) :
    gradient4 (shiftSamples d v) i j p = gradient4 v i j (shiftPoint d p) := by
  simp only [gradient4, fwd, shiftSamples, move_shiftPoint]

private theorem curl_shift (d : Offset) (v : Sample) (i : Fin 3) (p : Point layout) :
    curl4 (shiftSamples d v) i p = curl4 v i (shiftPoint d p) := by
  fin_cases i <;> simp only [curl4, gradient_shift]

private theorem convection_shift (d : Offset) (v : Sample) :
    convection4 (shiftSamples d v) = shiftSamples d (convection4 v) := by
  funext i p
  simp only [convection4, flux4, shiftSamples, move_shiftPoint]

private theorem sum_shift (d : Offset) (f : Point layout → ℝ) :
    (∑ x : Fin 6, ∑ y : Fin 6, ∑ z : Fin 6, f (shiftPoint d (x, y, z))) =
      ∑ x : Fin 6, ∑ y : Fin 6, ∑ z : Fin 6, f (x, y, z) := by
  let shift : Offset ≃ Offset :=
    (Equiv.addRight d.1).prodCongr ((Equiv.addRight d.2.1).prodCongr (Equiv.addRight d.2.2))
  have shifted := Equiv.sum_comp shift f
  change (∑ p : Offset, f (shiftPoint d p)) = (∑ p : Offset, f p) at shifted
  simp only [Fintype.sum_prod_type] at shifted
  exact shifted

private theorem stretchInvariant (d : Offset) (v : Sample) :
    diagonal (stretchForm layout) (shiftSamples d v) = diagonal (stretchForm layout) v := by
  simp only [stretchForm_eq, stretchNumerator, gradient_shift, curl_shift]
  exact sum_shift d (fun p => ∑ i : Fin 3, ∑ j : Fin 3,
    curl4 v i p * gradient4 v i j p * curl4 v j p)

private theorem advectionInvariant (d : Offset) (v : Sample) :
    diagonal (advectionForm layout) (shiftSamples d v) = diagonal (advectionForm layout) v := by
  simp only [advectionForm_eq, advectionNumerator, convection_shift, curl_shift]
  congr 1
  apply sum_congr rfl
  intro i _
  exact sum_shift d (fun p => curl4 v i p * curl4 (convection4 v) i p)

private theorem wave_half_integer : ∀ i : Fin 6, Triad.wave (i + 3) = -Triad.wave i := by
  decide +kernel

private def wave (i : Fin 6) : ℝ := (Triad.wave i : ℝ)

private theorem wave_half (i : Fin 6) : wave (i + 3) = -wave i := by
  simp only [wave, wave_half_integer, Int.cast_neg]

private def alongPhase (p : Point layout) : Fin 6 :=
  let x : Fin 6 := p.1
  let y : Fin 6 := p.2.1
  let z : Fin 6 := p.2.2
  x + y + z

private def acrossPhase (p : Point layout) : Fin 6 :=
  let x : Fin 6 := p.1
  let y : Fin 6 := p.2.1
  x + y

private def verticalPhase (p : Point layout) : Fin 6 := p.2.2

private theorem along_shift (d : Offset) (p : Point layout) :
    alongPhase (shiftPoint d p) = alongPhase p + (d.1+d.2.1+d.2.2) := by
  simp only [alongPhase, shiftPoint]
  abel

private theorem across_shift (d : Offset) (p : Point layout) :
    acrossPhase (shiftPoint d p) = acrossPhase p + (d.1+d.2.1) := by
  simp only [acrossPhase, shiftPoint]
  abel

private theorem vertical_shift (d : Offset) (p : Point layout) :
    verticalPhase (shiftPoint d p) = verticalPhase p + d.2.2 := rfl

private def along (a b : ℝ) : Sample := fun i p => ![a+b, -a, -b] i * wave (alongPhase p)
private def across : Sample := fun i p => ![1, -1, 0] i * wave (acrossPhase p)
private def vertical : Sample := fun i p => ![1, 0, 0] i * wave (verticalPhase p)

def samples (a b : ℝ) : Sample := along a b + across + vertical

private theorem shift_x (a b : ℝ) :
    shiftSamples (3, 0, 0) (samples a b) = -along a b + -across + vertical := by
  funext i p
  simp only [shiftSamples, samples, along, across, vertical, along_shift, across_shift,
    vertical_shift, Pi.add_apply, Pi.neg_apply, add_zero, wave_half, mul_neg]

private theorem shift_z (a b : ℝ) :
    shiftSamples (0, 0, 3) (samples a b) = -along a b + across + -vertical := by
  funext i p
  simp only [shiftSamples, samples, along, across, vertical, along_shift, across_shift,
    vertical_shift, Pi.add_apply, Pi.neg_apply, zero_add, add_zero, wave_half, mul_neg]

private theorem shift_xz (a b : ℝ) :
    shiftSamples (3, 0, 3) (samples a b) = along a b + -across + -vertical := by
  funext i p
  simp only [shiftSamples, samples, along, across, vertical, along_shift, across_shift,
    vertical_shift, Pi.add_apply, Pi.neg_apply, add_zero,
    show (3 : Fin 6) + 3 = 0 by decide, wave_half, mul_neg]

private theorem along_basis (a b : ℝ) :
    along a b = ((7*a+b)/4) • along 1 (-3) + ((-3*a-b)/4) • along 1 (-7) := by
  funext i p
  fin_cases i <;> simp [along, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem diagonal_basis (T : Trilinear (V := Sample))
    (invariant : ∀ d : Offset, ∀ v : Sample, diagonal T (shiftSamples d v) = diagonal T v)
    (a b : ℝ) :
    diagonal T (samples a b) =
      ((7*a+b)/4) * diagonal T (samples 1 (-3)) + ((-3*a-b)/4) * diagonal T (samples 1 (-7)) := by
  have mixed (a b : ℝ) : diagonal T (samples a b) = threeMode T (along a b) across vertical := by
    apply three_mode_identity
    · rw [← shift_x]
      exact invariant (3, 0, 0) (samples a b)
    · rw [← shift_z]
      exact invariant (0, 0, 3) (samples a b)
    · rw [← shift_xz]
      exact invariant (3, 0, 3) (samples a b)
  rw [mixed a b, mixed 1 (-3), mixed 1 (-7), along_basis a b, three_mode_linear]

theorem samples_at (a b : ℝ) (i : Fin 3) (p : Point layout) :
    samples a b i p =
      let x : Fin 6 := p.1
      let y : Fin 6 := p.2.1
      let z : Fin 6 := p.2.2
      let along := (Triad.wave (x + y + z) : ℝ)
      let across := (Triad.wave (x + y) : ℝ)
      let vertical := (Triad.wave z : ℝ)
      match i.val with
      | 0 => (a + b) * along + across + vertical
      | 1 => -a * along - across
      | _ => -b * along := by
  fin_cases i <;> simp [samples, along, across, vertical, alongPhase, acrossPhase, verticalPhase, wave,
    sub_eq_add_neg]

def velocity (a b : ℝ) : Faces layout → ℝ :=
  embed layout admitted (RingHom.id ℝ) (samples a b)

theorem velocity_at (a b : ℝ) (i : Fin 3) (p : Point layout) :
    faceValue layout admitted (velocity a b) i (Coordinates.flatten layout admitted p) =
      samples a b i p :=
  embed_at layout admitted (RingHom.id ℝ) (samples a b) i p

theorem velocity_integer (a b : ℤ) :
    velocity (a : ℝ) (b : ℝ) = Triad.velocity a b := by
  have values (i : Fin 3) (p : Point layout) :
      samples (a : ℝ) (b : ℝ) i p = (Triad.samples a b i p : ℝ) := by
    fin_cases i <;> simp [samples_at, Triad.samples, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_neg]
  funext face
  simp only [velocity, Triad.velocity, embed, IntegerStencil.field, RingHom.id_apply, values]
  rfl

theorem divergence_zero (a b : ℝ) :
    MomentumTransport.divergence layout admitted unitSpacing (velocity a b) = 0 := by
  refine divergence_of_trace_embed layout admitted (RingHom.id ℝ) (samples a b) ?_
  intro p
  let x : Fin 6 := p.1
  let y : Fin 6 := p.2.1
  let z : Fin 6 := p.2.2
  have backX : move 0 false p = shiftPoint (-1, 0, 0) p := by
    change (rotate 6 false x, y, z) = (x + (-1), y + 0, z + 0)
    simp [rotate, finRotate_symm_apply, sub_eq_add_neg]
  have backY : move 1 false p = shiftPoint (0, -1, 0) p := by
    change (x, rotate 6 false y, z) = (x + 0, y + (-1), z + 0)
    simp [rotate, finRotate_symm_apply, sub_eq_add_neg]
  have backZ : move 2 false p = shiftPoint (0, 0, -1) p := by
    change (x, y, rotate 6 false z) = (x + 0, y + 0, z + (-1))
    simp [rotate, finRotate_symm_apply, sub_eq_add_neg]
  simp [Fin.sum_univ_three, gradient4, backX, backY, backZ, samples, along, across, vertical,
    along_shift, across_shift, vertical_shift]
  ring

theorem stretching (a b : ℝ) :
    VortexStretching.mean layout admitted unitSpacing (velocity a b) = 9 * (2*a+b) / 8 := by
  have interpolates :
      VortexStretching.mean layout admitted unitSpacing (velocity a b) =
        ((7*a+b)/4) * VortexStretching.mean layout admitted unitSpacing (velocity 1 (-3)) +
          ((-3*a-b)/4) * VortexStretching.mean layout admitted unitSpacing (velocity 1 (-7)) := by
    simp only [velocity, stretch_embed_eq, RingHom.id_apply, ← stretchForm_eq]
    rw [diagonal_basis (stretchForm layout) stretchInvariant a b]
    ring
  have v3 : velocity 1 (-3) = Triad.velocity 1 (-3) := by
    simpa only [Int.cast_one, Int.cast_neg, Int.cast_ofNat] using velocity_integer 1 (-3)
  have v7 : velocity 1 (-7) = Triad.velocity 1 (-7) := by
    simpa only [Int.cast_one, Int.cast_neg, Int.cast_ofNat] using velocity_integer 1 (-7)
  rw [interpolates, v3, v7, Triad.fixture_three.2.1, Triad.fixture_seven.2.1]
  ring

theorem advection (a b : ℝ) :
    centeredAdvectionWork layout admitted unitSpacing (velocity a b) = 9 * (6*a+b) / 32 := by
  have interpolates :
      centeredAdvectionWork layout admitted unitSpacing (velocity a b) =
        ((7*a+b)/4) * centeredAdvectionWork layout admitted unitSpacing (velocity 1 (-3)) +
          ((-3*a-b)/4) * centeredAdvectionWork layout admitted unitSpacing (velocity 1 (-7)) := by
    simp only [velocity, advection_embed_eq, RingHom.id_apply, ← advectionForm_eq]
    rw [diagonal_basis (advectionForm layout) advectionInvariant a b]
    ring
  have v3 : velocity 1 (-3) = Triad.velocity 1 (-3) := by
    simpa only [Int.cast_one, Int.cast_neg, Int.cast_ofNat] using velocity_integer 1 (-3)
  have v7 : velocity 1 (-7) = Triad.velocity 1 (-7) := by
    simpa only [Int.cast_one, Int.cast_neg, Int.cast_ofNat] using velocity_integer 1 (-7)
  rw [interpolates, v3, v7, Triad.fixture_three.2.2, Triad.fixture_seven.2.2]
  ring

theorem reconstruction (a b : ℝ) :
    4 * centeredAdvectionWork layout admitted unitSpacing (velocity a b) -
      VortexStretching.mean layout admitted unitSpacing (velocity a b) = 9*a/2 := by
  rw [advection, stretching]
  ring

end

end Navier.Grid3.VortexStretching.TriadFamily
