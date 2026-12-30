import Max.Hypotheses.PolyMax.Realization.Meridians.Longitude
import Max.Hypotheses.Electrostatics.PolarQuadrature

/-! # The spherical nodes

Each orbit of four longitudes has its own positive Gauss rule.
The orbit through the coordinate planes uses extra interior heights.
The total count is independent of the actual Gauss roots.
-/

namespace Max.Hypotheses.PolyMax.Realization

open Electrostatics SpherePolynomial RepresentedKernel Finset
open scoped Polynomial

set_option autoImplicit false
noncomputable section

def gridSize (D : ℕ) : ℕ := 4 * (D/4) * (D/2+1) + 4 * (D+1)

namespace Meridians

structure Rule (D n : ℕ) where
  t : Fin n → ℝ
  w : Fin n → ℝ
  inj : Function.Injective t
  inside : ∀ i, t i ∈ Set.Ioo (-1 : ℝ) 1
  pos : ∀ i, 0 < w i
  integrate : ∀ P : ℝ[X], P.natDegree ≤ D →
    ∑ i, w i * P.eval (t i) = (∫ u in (-1 : ℝ)..1, P.eval u) / 2

variable {D : ℕ}

private theorem rule_exists (n : ℕ) (hn : D < 2*n) : Nonempty (Rule D n) := by
  classical
  obtain ⟨p,w,_,_,_,size,inside,pos,test⟩ := PolarGap.exists_legendre_quadrature n
  let s := p.roots.toFinset
  let E : s ≃ Fin n := Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans size)
  let t (i : Fin n) : ℝ := E.symm i
  refine ⟨⟨t, w ∘ t, fun i j h => E.symm.injective (Subtype.ext h),
    fun i => inside _ (E.symm i).2, fun i => pos _ (E.symm i).2, ?_⟩⟩
  intro P hP
  rw [test P (hP.trans_lt hn), sum_subtype s (fun _ => Iff.rfl)]
  exact E.symm.sum_comp (fun i => w i.val * P.eval i.val)

def size (k : Fin (groups D)) := if k = 0 then D+1 else D/2+1

def rule (k : Fin (groups D)) : Rule D (size k) :=
  Classical.choice (rule_exists _ (by unfold size; split <;> omega))

abbrev Node (D : ℕ) := Σ k : Fin (groups D), Fin 4 × Fin (size k)

theorem card_node (D : ℕ) : Fintype.card (Node D) = gridSize D := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin, Fin.sum_univ_succ, size,
    if_true, Fin.succ_ne_zero, if_false, sum_const, card_univ, smul_eq_mul, gridSize]
  ring

def radius (t : ℝ) := Real.sqrt (1 - t^2)

def place (z : ℂ) (t : ℝ) : Space := !₂[radius t * z.re, t, radius t * z.im]

def point (i : Node D) := place (longitude i.1 i.2.1) ((rule i.1).t i.2.2)

def weight (i : Node D) := (rule i.1).w i.2.2 / count D

theorem weight_pos (i : Node D) : 0 < weight i :=
  div_pos ((rule _).pos _) (by exact_mod_cast (Nat.zero_le D).trans_lt (count_gt D))

theorem radius_pos {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : 0 < radius t :=
  Real.sqrt_pos_of_pos (by nlinarith [ht.1, ht.2])

theorem radius_sq {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : (radius t)^2 = 1 - t^2 :=
  Real.sq_sqrt (by nlinarith [ht.1, ht.2])

theorem place_height (z : ℂ) (t : ℝ) : place z t 1 = t := rfl

theorem place_transverse (z : ℂ) (t : ℝ) :
    transverse (place z t) = radius t * z := by
  change (↑(radius t * z.re) : ℂ) + ↑(radius t * z.im) * Complex.I = _
  apply Complex.ext <;> simp

theorem point_unit (i : Node D) : ‖point i‖ = 1 := by
  have unit {z : ℂ} {t : ℝ} (hz : ‖z‖ = 1) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
      ‖place z t‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change (radius t * z.re)^2 + t^2 + (radius t * z.im)^2 = (1 : ℝ)^2
    linear_combination (radius t)^2 * unit_sum_sq hz + radius_sq ht
  exact unit (unit_longitude _ _) ((rule _).inside _)

theorem point_injective (D : ℕ) : Function.Injective (point (D := D)) := by
  rintro ⟨k, i, r⟩ ⟨l, j, s⟩ h
  change place (longitude k i) ((rule k).t r) = place (longitude l j) ((rule l).t s) at h
  have t : (rule k).t r = (rule l).t s := congrArg (fun x : Space => x 1) h
  have z := congrArg transverse h
  rw [place_transverse, place_transverse, ← t] at z
  have nz : (radius ((rule k).t r) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (radius_pos ((rule k).inside r)).ne'
  obtain ⟨rfl, rfl⟩ := longitude_inj (mul_left_cancel₀ nz z)
  rw [(rule k).inj t]

private def pair (a : Fin 3) : Fin 2 → Fin 4 :=
  if a = 0 then ![1,3] else ![0,2]

private theorem pair_injective (a : Fin 3) : Function.Injective (pair a) := by
  intro i j h
  fin_cases a <;> fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

private theorem special_zero (a : Fin 3) (ha : a ≠ 1) (i : Fin 2)
    (j : Fin (size (0 : Fin (groups D)))) :
    point (D := D) ⟨0, pair a i, j⟩ a = 0 := by
  change place (longitude (0 : Fin (groups D)) (pair a i)) _ a = 0
  rw [special]
  fin_cases a
  · fin_cases i <;> norm_num [pair, place, pow_succ, Complex.I_sq]
  · exact (ha rfl).elim
  · fin_cases i <;> norm_num [pair, place, pow_succ, Complex.I_sq]

theorem many_special (D : ℕ) (a : Fin 3) (ha : a ≠ 1) :
    2*D+1 ≤ Fintype.card {i : Node D // point i a = 0} := by
  let e : Fin 2 × Fin (size (0 : Fin (groups D))) → {i : Node D // point i a = 0} :=
    fun ij => ⟨⟨0, pair a ij.1, ij.2⟩, special_zero a ha _ _⟩
  have inj : Function.Injective e := by
    rintro ⟨i,r⟩ ⟨j,s⟩ h
    have eq : pair a i = pair a j ∧ r = s := by simpa [e] using h
    exact Prod.ext (pair_injective _ eq.1) eq.2
  refine le_trans ?_ (Fintype.card_le_of_injective e inj)
  simp [size]

end Meridians
end
end Max.Hypotheses.PolyMax.Realization
