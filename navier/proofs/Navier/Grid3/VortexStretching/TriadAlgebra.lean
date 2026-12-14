import Navier.Grid3.VortexStretching.IntegerStencil

/-! The unit-grid stencil numerators are diagonals of trilinear maps.
Averaging the original value and three pairwise sign flips leaves only terms
using each mode once. -/

namespace Navier.Grid3.VortexStretching.TriadAlgebra

open Finset IntegerStencil
open NavierGrid3Source.cartesian.grid3.layout

set_option autoImplicit false
set_option warningAsError true

noncomputable section

section Parity

variable {V : Type} [AddCommGroup V] [Module ℝ V]

abbrev Trilinear := V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ

def diagonal (T : Trilinear (V := V)) (u : V) : ℝ := T u u u

def threeMode (T : Trilinear (V := V)) (left middle right : V) : ℝ :=
  T left middle right + T left right middle + T middle left right +
  T middle right left + T right left middle + T right middle left

theorem three_mode_identity (T : Trilinear (V := V)) (left middle right : V)
    (flipLM : diagonal T (-left + -middle + right) = diagonal T (left + middle + right))
    (flipLR : diagonal T (-left + middle + -right) = diagonal T (left + middle + right))
    (flipMR : diagonal T (left + -middle + -right) = diagonal T (left + middle + right)) :
    diagonal T (left + middle + right) = threeMode T left middle right := by
  have average :
      diagonal T (left + middle + right) +
        diagonal T (-left + -middle + right) +
        diagonal T (-left + middle + -right) +
        diagonal T (left + -middle + -right) =
          4 * threeMode T left middle right := by
    simp only [diagonal, threeMode, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply]
    ring
  rw [flipLM, flipLR, flipMR] at average
  linarith

theorem three_mode_linear (T : Trilinear (V := V)) (left other middle right : V)
    (a b : ℝ) :
    threeMode T (a • left + b • other) middle right =
      a * threeMode T left middle right + b * threeMode T other middle right := by
  simp only [threeMode, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

end Parity

abbrev RealSamples (grid : Layout3) := SamplesOver grid ℝ

variable {grid : Layout3}

private def gradientMap (i j : Fin 3) (p : Point grid) : RealSamples grid →ₗ[ℝ] ℝ where
  toFun v := gradient4 v i j p
  map_add' u v := by
    by_cases same : i = j <;>
      simp only [gradient4, same, if_true, if_false, fwd, Pi.add_apply] <;> ring
  map_smul' t v := by
    by_cases same : i = j <;>
      simp only [gradient4, same, if_true, if_false, fwd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring

@[simp] private theorem gradientMap_apply (i j : Fin 3) (p : Point grid) (u : RealSamples grid) :
    gradientMap i j p u = gradient4 u i j p := rfl

private def curlMap (i : Fin 3) (p : Point grid) : RealSamples grid →ₗ[ℝ] ℝ :=
  match i.val with
  | 0 => gradientMap 2 1 p - gradientMap 1 2 p
  | 1 => gradientMap 0 2 p - gradientMap 2 0 p
  | _ => gradientMap 1 0 p - gradientMap 0 1 p

@[simp] private theorem curlMap_apply (i : Fin 3) (p : Point grid) (u : RealSamples grid) :
    curlMap i p u = curl4 u i p := by
  fin_cases i <;> rfl

private def convectionBetween (u v : RealSamples grid) (i : Fin 3) (p : Point grid) : ℝ :=
  let transfer (j : Fin 3) (q : Point grid) :=
    (u j q + u j (move i true q)) * (v i q + v i (move j true q))
  ∑ j : Fin 3, (transfer j p - transfer j (move j false p))

private def convectionMap : RealSamples grid →ₗ[ℝ] RealSamples grid →ₗ[ℝ] RealSamples grid :=
  LinearMap.mk₂ ℝ convectionBetween
    (by
      intro u v w
      funext i p
      simp only [convectionBetween, Pi.add_apply, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      ring)
    (by
      intro t v w
      funext i p
      simp only [convectionBetween, Pi.smul_apply, smul_eq_mul, mul_sum]
      apply sum_congr rfl
      intro j _
      ring)
    (by
      intro u v w
      funext i p
      simp only [convectionBetween, Pi.add_apply, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      ring)
    (by
      intro t u v
      funext i p
      simp only [convectionBetween, Pi.smul_apply, smul_eq_mul, mul_sum]
      apply sum_congr rfl
      intro j _
      ring)

private theorem convectionMap_diagonal (u : RealSamples grid) :
    convectionMap u u = convection4 u := rfl

private def product3 (first second third : RealSamples grid →ₗ[ℝ] ℝ) :
    Trilinear (V := RealSamples grid) :=
  LinearMap.mk₂ ℝ (fun u v => (first u * second v) • third)
    (by intros; simp only [map_add, add_mul, add_smul])
    (by intros; simp only [map_smul, smul_eq_mul, mul_assoc, mul_smul])
    (by intros; simp only [map_add, mul_add, add_smul])
    (by
      intro t u v
      apply LinearMap.ext
      intro w
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring)

private def advectionPointMap (i : Fin 3) (p : Point grid) : Trilinear (V := RealSamples grid) :=
  let k := curlMap i p
  LinearMap.mk₂ ℝ (fun u v => (-(k u)) • (k.comp (convectionMap v)))
    (by intros; simp only [map_add, neg_add, add_smul])
    (by
      intro t u v
      apply LinearMap.ext
      intro w
      simp only [map_smul, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
      ring)
    (by
      intro u v w
      apply LinearMap.ext
      intro q
      simp only [map_add, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply, smul_eq_mul, mul_add])
    (by
      intro t u v
      apply LinearMap.ext
      intro w
      simp only [map_smul, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
      ring)

open NavierGrid3Source.cartesian.grid3 in
def stretchForm (grid : Layout3) : Trilinear (V := RealSamples grid) :=
  ∑ x : Fin (nx grid), ∑ y : Fin (ny grid), ∑ z : Fin (nz grid), ∑ i : Fin 3, ∑ j : Fin 3,
    let p : Point grid := (x, y, z)
    product3 (curlMap i p) (gradientMap i j p) (curlMap j p)

open NavierGrid3Source.cartesian.grid3 in
def advectionForm (grid : Layout3) : Trilinear (V := RealSamples grid) :=
  ∑ i : Fin 3, ∑ x : Fin (nx grid), ∑ y : Fin (ny grid), ∑ z : Fin (nz grid),
    advectionPointMap i (x, y, z)

theorem stretchForm_eq (v : RealSamples grid) :
    diagonal (stretchForm grid) v = stretchNumerator v := by
  simp only [diagonal, stretchForm, stretchNumerator, LinearMap.sum_apply,
    product3, LinearMap.mk₂_apply, LinearMap.smul_apply, smul_eq_mul, gradientMap_apply, curlMap_apply]

theorem advectionForm_eq (v : RealSamples grid) :
    diagonal (advectionForm grid) v = advectionNumerator v := by
  simp only [diagonal, advectionForm, advectionNumerator, LinearMap.sum_apply, advectionPointMap,
    LinearMap.mk₂_apply, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul,
    convectionMap_diagonal, curlMap_apply, neg_mul, sum_neg_distrib]

end

end Navier.Grid3.VortexStretching.TriadAlgebra
