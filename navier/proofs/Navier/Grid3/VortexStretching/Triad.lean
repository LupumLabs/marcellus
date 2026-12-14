import Navier.Grid3.VortexStretching.IntegerStencil

/-! A three-mode family on the periodic 6³ grid. Translations preserving the
phase x + y reduce each exact evaluation to 36 phases. -/

namespace Navier.Grid3.VortexStretching.Triad

open Aeneas Aeneas.Std Finset Result
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.grid3.layout
open FaceTable IntegerStencil

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def layout : Layout3 :=
  ⟨Std.Array.make 3#usize [6#usize, 6#usize, 6#usize], 216#usize, 648#usize⟩

theorem admitted : AdmittedIntegerLayout layout := by
  apply admitted_of_counts
  all_goals norm_num [layout, nx, ny, nz, component, Std.Array.make]

theorem layout_constructed : Layout3.new layout.shape = ok (some layout) := by
  apply (layout_new_success_iff _ _).mpr
  refine ⟨?_, rfl, admitted⟩
  constructor
  all_goals norm_num [layout, component, Std.Array.make]
  simpa [nx, ny, nz, layout, component, Std.Array.make] using admitted.count_safe

def wave (i : Fin 6) : ℤ :=
  match i.val with
  | 0 | 4 => 1
  | 1 | 3 => -1
  | 2 => -2
  | _ => 2

def samples (a b : ℤ) (i : Fin 3) (p : Point layout) : ℤ :=
  let x : Fin 6 := p.1
  let y : Fin 6 := p.2.1
  let z : Fin 6 := p.2.2
  let along := wave (x + y + z)
  let across := wave (x + y)
  match i.val with
  | 0 => (a + b) * along + across + wave z
  | 1 => -a * along - across
  | _ => -b * along

private def translate (t : Fin 6) (p : Point layout) : Point layout :=
  let x : Fin 6 := p.1
  let y : Fin 6 := p.2.1
  (x + t, y - t, p.2.2)

private theorem rotate_add (positive : Bool) (x t : Fin 6) :
    rotate 6 positive (x + t) = rotate 6 positive x + t := by
  cases positive <;> simp [rotate, finRotate_symm_apply] <;> abel

private theorem rotate_sub (positive : Bool) (x t : Fin 6) :
    rotate 6 positive (x - t) = rotate 6 positive x - t := by
  simp only [sub_eq_add_neg, rotate_add]

private theorem move_translate (t : Fin 6) (i : Fin 3) (positive : Bool) (p : Point layout) :
    move i positive (translate t p) = translate t (move i positive p) := by
  let x : Fin 6 := p.1
  let y : Fin 6 := p.2.1
  let z : Fin 6 := p.2.2
  fin_cases i
  · change (rotate 6 positive (x + t), y - t, z) = (rotate 6 positive x + t, y - t, z)
    rw [rotate_add]
  · change (x + t, rotate 6 positive (y - t), z) = (x + t, rotate 6 positive y - t, z)
    rw [rotate_sub]
  · rfl

private theorem samples_translate (a b : ℤ) (t : Fin 6) (i : Fin 3) (p : Point layout) :
    samples a b i (translate t p) = samples a b i p := by
  let x : Fin 6 := p.1
  let y : Fin 6 := p.2.1
  have same : (x + t) + (y - t) = x + y := by abel
  simp only [samples, translate, ← show x = p.1 from rfl, ← show y = p.2.1 from rfl, same]

private theorem gradient4_translate (v : Samples layout) (t : Fin 6)
    (invariant : ∀ i p, v i (translate t p) = v i p) (i j : Fin 3) (p : Point layout) :
    gradient4 v i j (translate t p) = gradient4 v i j p := by
  simp only [gradient4, fwd, move_translate, invariant]

private theorem curl4_translate (v : Samples layout) (t : Fin 6)
    (invariant : ∀ i p, v i (translate t p) = v i p) (i : Fin 3) (p : Point layout) :
    curl4 v i (translate t p) = curl4 v i p := by
  fin_cases i <;> simp only [curl4, gradient4_translate v t invariant]

private theorem convection4_translate (v : Samples layout) (t : Fin 6)
    (invariant : ∀ i p, v i (translate t p) = v i p) (i : Fin 3) (p : Point layout) :
    convection4 v i (translate t p) = convection4 v i p := by
  simp only [convection4, flux4, move_translate, invariant]

private theorem sum_reduce (f : Point layout → ℤ)
    (invariant : ∀ t p, f (translate t p) = f p) :
    (∑ x : Fin 6, ∑ y : Fin 6, ∑ z : Fin 6, f (x, y, z)) =
      6 * ∑ y : Fin 6, ∑ z : Fin 6, f ((0 : Fin 6), y, z) := by
  have perX (x : Fin 6) :
      (∑ y : Fin 6, ∑ z : Fin 6, f (x, y, z)) = ∑ y : Fin 6, ∑ z : Fin 6, f ((0 : Fin 6), y, z) := by
    calc
      _ = ∑ y : Fin 6, ∑ z : Fin 6, f (x, y - x, z) := by
        have rotation := (Equiv.sum_comp (Equiv.addRight (-x))
          (fun y : Fin 6 => ∑ z : Fin 6, f (x, y, z))).symm
        change (∑ y : Fin 6, ∑ z : Fin 6, f (x, y, z)) =
          (∑ y : Fin 6, ∑ z : Fin 6, f (x, y + -x, z)) at rotation
        simpa only [sub_eq_add_neg] using rotation
      _ = _ := by
        apply sum_congr rfl
        intro y _
        apply sum_congr rfl
        intro z _
        simpa only [translate, zero_add] using invariant x ((0 : Fin 6), y, z)
  simp only [perX, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

private def stretchPoint (v : Samples layout) (p : Point layout) : ℤ :=
  ∑ i : Fin 3, ∑ j : Fin 3, curl4 v i p * gradient4 v i j p * curl4 v j p

private def advectionPoint (v : Samples layout) (i : Fin 3) (p : Point layout) : ℤ :=
  curl4 v i p * curl4 (convection4 v) i p

def stretchSlab (a b : ℤ) : ℤ :=
  ∑ y : Fin 6, ∑ z : Fin 6, stretchPoint (samples a b) ((0 : Fin 6), y, z)

def advectionSlab (a b : ℤ) : ℤ :=
  -(∑ i : Fin 3, ∑ y : Fin 6, ∑ z : Fin 6, advectionPoint (samples a b) i ((0 : Fin 6), y, z))

theorem stretch_polarized_reduced (a b : ℤ) :
    stretchNumerator (samples a b) = 6 * stretchSlab a b := by
  change (∑ x : Fin 6, ∑ y : Fin 6, ∑ z : Fin 6, stretchPoint (samples a b) (x, y, z)) = _
  apply sum_reduce
  intro t p
  simp only [stretchPoint, gradient4_translate _ t (samples_translate a b t),
    curl4_translate _ t (samples_translate a b t)]

theorem advection_polarized_reduced (a b : ℤ) :
    advectionNumerator (samples a b) = 6 * advectionSlab a b := by
  have perI (i : Fin 3) : ∀ t p,
      advectionPoint (samples a b) i (translate t p) = advectionPoint (samples a b) i p := by
    intro t p
    simp only [advectionPoint, curl4_translate _ t (samples_translate a b t),
      curl4_translate _ t (convection4_translate _ t (samples_translate a b t))]
  change -(∑ i : Fin 3, ∑ x : Fin 6, ∑ y : Fin 6, ∑ z : Fin 6,
    advectionPoint (samples a b) i (x, y, z)) = _
  simp only [sum_reduce _ (perI _), advectionSlab, mul_sum, mul_neg]

theorem stretch3_slab_eval : stretchSlab 1 (-3) = -2592 := by decide +kernel

theorem advection3_slab_eval : advectionSlab 1 (-3) = 1944 := by decide +kernel

theorem stretch7_slab_eval : stretchSlab 1 (-7) = -12960 := by decide +kernel

theorem advection7_slab_eval : advectionSlab 1 (-7) = -648 := by decide +kernel

private theorem trace_three (p : Point layout) :
    (∑ i : Fin 3, gradient4 (samples 1 (-3)) i i p) = 0 := by
  revert p
  decide +kernel

private theorem trace_seven (p : Point layout) :
    (∑ i : Fin 3, gradient4 (samples 1 (-7)) i i p) = 0 := by
  revert p
  decide +kernel

noncomputable def velocity (a b : ℤ) : Faces layout → ℝ :=
  field layout admitted (samples a b)

theorem fixture_three :
    MomentumTransport.divergence layout admitted unitSpacing (velocity 1 (-3)) = 0 ∧
    mean layout admitted unitSpacing (velocity 1 (-3)) = -9 / 8 ∧
    centeredAdvectionWork layout admitted unitSpacing (velocity 1 (-3)) = 27 / 32 := by
  refine ⟨divergence_of_trace layout admitted (samples 1 (-3)) trace_three, ?_⟩
  unfold velocity
  rw [stretch_eq, advection_eq, stretch_polarized_reduced, advection_polarized_reduced,
    stretch3_slab_eval, advection3_slab_eval]
  norm_num [layout]

theorem fixture_seven :
    MomentumTransport.divergence layout admitted unitSpacing (velocity 1 (-7)) = 0 ∧
    mean layout admitted unitSpacing (velocity 1 (-7)) = -45 / 8 ∧
    centeredAdvectionWork layout admitted unitSpacing (velocity 1 (-7)) = -9 / 32 := by
  refine ⟨divergence_of_trace layout admitted (samples 1 (-7)) trace_seven, ?_⟩
  unfold velocity
  rw [stretch_eq, advection_eq, stretch_polarized_reduced, advection_polarized_reduced,
    stretch7_slab_eval, advection7_slab_eval]
  norm_num [layout]

theorem reconstruction_three :
    4 * centeredAdvectionWork layout admitted unitSpacing (velocity 1 (-3)) -
      mean layout admitted unitSpacing (velocity 1 (-3)) = 9 / 2 := by
  rw [fixture_three.2.2, fixture_three.2.1]
  norm_num

theorem reconstruction_seven :
    4 * centeredAdvectionWork layout admitted unitSpacing (velocity 1 (-7)) -
      mean layout admitted unitSpacing (velocity 1 (-7)) = 9 / 2 := by
  rw [fixture_seven.2.2, fixture_seven.2.1]
  norm_num

end Navier.Grid3.VortexStretching.Triad
