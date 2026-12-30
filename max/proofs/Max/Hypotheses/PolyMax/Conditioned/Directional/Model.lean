import Max.Hypotheses.PolyMax.Conditioned.Directional.Outward
import Max.Hypotheses.PolyMax.Conditioned.Polynomial.Degree
import Max.Hypotheses.PolyMax.Index.Physical.Cubic
import Max.Hypotheses.PolyMax.Degree

/-! # Counting outward balls for a polynomial plus a norm cube times a polynomial

A small diagonal perturbation gives pure leading powers after squaring.
The perturbed systems need not be regular and the unperturbed system
may have positive-dimensional fibers. No estimate for the coefficient
height of the system or for the inverses of the output changes occurs.
-/

namespace Max.Hypotheses.PolyMax.Conditioned.Directional

open Filter Topology MvPolynomial
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

/-- Polynomial degree in ordinary, untranslated Cartesian coordinates. -/
def PolynomialMap (d : ℕ) (F : Space → Space) : Prop :=
  ∀ i : Fin 3, Degree d (fun z => F (WithLp.toLp 2 z) i)

variable {d : ℕ} {F : Space → Space}

theorem PolynomialMap.smooth (h : PolynomialMap d F) : ContDiff ℝ 2 F := by
  have sm (P : MvPolynomial (Fin 3) ℝ) : ContDiff ℝ 2 (fun x : Space => eval x.ofLp P) := by
    induction P using MvPolynomial.induction_on with
    | C a => simp only [eval_C]; exact contDiff_const
    | add p q hp hq => simpa only [map_add] using hp.add hq
    | mul_X p i hp =>
      simp only [map_mul,eval_X]
      exact hp.mul (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff
  apply (contDiff_piLp 2).mpr
  intro i
  obtain ⟨P,_,ev⟩ := h i
  rw [show (fun x => F x i) = (fun x : Space => eval x.ofLp P) from funext fun x => (ev x.ofLp).symm]
  exact sm P

/-- A common radial model. Both polynomials are evaluated on
displacements from the common chart center. -/
structure Model (d : ℕ) where
  even : Space → Space
  odd : Space → Space
  first : PolynomialMap d even
  second : PolynomialMap d odd

namespace Model

def value (P : Model d) (v : Space) := P.even v + ‖v‖^3 • P.odd v

theorem smooth (P : Model d) : ContDiff ℝ 2 P.value :=
  P.first.smooth.add (Index.contDiff_norm_cube.smul P.second.smooth)

private def powers (D : ℕ) (x : Space) := WithLp.toLp 2 (fun i : Fin 3 => x i ^ D)

private theorem smooth_powers (D : ℕ) : ContDiff ℝ 2 (powers D) :=
  (contDiff_piLp 2).mpr fun i => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.pow D

private theorem norm_sq : Degree 2 (fun z => ‖(WithLp.toLp 2 z : Space)‖^2) := by
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  exact Degree.sum (g := fun i z => z i ^ 2) _ fun i _ => (Degree.coord i).pow 2

private def lower (P : Model d) (t : ℝ) (i : Fin 3) (z : Parameter) :=
  let v : Space := WithLp.toLp 2 z
  (t^2)⁻¹ * (((‖v‖^2)^3 * (P.odd v i)^2 - (P.even v i)^2) -
    (2*t) * (z i^(d+4) * P.even v i))

private theorem degree_lower (P : Model d) (t : ℝ) (i : Fin 3) :
    Degree (2*(d+4)-1) (P.lower t i) := by
  apply Degree.scale
  apply Degree.sub
  · exact (((norm_sq.pow 3).mul ((P.second i).pow 2)).mono (by omega)).sub
      (((P.first i).pow 2).mono (by omega))
  exact ((((Degree.coord i).pow (d+4)).mul (P.first i)).scale (2*t)).mono (by omega)

private theorem lower_eq (P : Model d) {t : ℝ} (ht : t ≠ 0) {v : Space}
    (zero : P.value v + t • powers (d+4) v = 0) (i : Fin 3) :
    v i ^ (2*(d+4)) = P.lower t i v.ofLp := by
  have h := congrArg (fun w : Space => w i) zero
  change P.even v i + ‖v‖^3 * P.odd v i + t * v i^(d+4) = 0 at h
  have eq := congrArg (fun s : ℝ => s^2)
    (show ‖v‖^3 * P.odd v i = -(P.even v i + t * v i^(d+4)) by linarith)
  change _ = (t^2)⁻¹ * (((‖v‖^2)^3 * (P.odd v i)^2 - (P.even v i)^2) -
    (2*t) * (v i^(d+4) * P.even v i))
  rw [Nat.mul_comm 2 _, pow_mul]
  field_simp
  linarith only [eq]

/-- Simultaneous sign tests on disjoint balls can use completely
different output maps. Only the model and its input coordinates are fixed. -/
theorem count {ι : Type*} [Fintype ι] (P : Model d) (c : Space) (x : ι → Space)
    (R : ι → ℝ) (pos : ∀ i, 0 < R i)
    (dis : ∀ i j y, dist (x i) y ≤ R i → dist (x j) y ≤ R j → i = j)
    (A : ι → Space →L[ℝ] Space) (inj : ∀ i, Function.Injective (A i))
    (out : ∀ i y, R i/2 ≤ dist (x i) y → dist (x i) y ≤ R i →
      0 < ⟪y - x i, A i (P.value (y-c))⟫) :
    Fintype.card ι ≤ (2*(d+4))^3 := by
  have near : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, ∃ y, dist (x i) y ≤ R i ∧
      P.value (y-c) + t • powers (d+4) (y-c) = 0 := by
    apply eventually_all.mpr
    intro i
    exact eventually_zero (P.smooth.comp (contDiff_id.sub contDiff_const))
      ((smooth_powers _).comp (contDiff_id.sub contDiff_const)) (pos i) (A i) (inj i) (out i)
  have ne : ∀ᶠ t in 𝓝[≠] (0:ℝ), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t,ht,h⟩ := (ne.and (near.filter_mono nhdsWithin_le_nhds)).exists
  choose y hy zero using h
  have one : Function.Injective (fun i => (y i - c).ofLp) := by
    intro i j e
    have eq : y i = y j := sub_left_injective (b := c) (congrArg (WithLp.toLp 2) e)
    exact dis i j (y j) (by rw [← eq]; exact hy i) (hy j)
  choose f deg ev using fun i => P.degree_lower t i
  have bd (i) : (f i).totalDegree < 2*(d+4) := by specialize deg i; omega
  have h := power_system_bound one bd fun j i =>
    (P.lower_eq ht (zero j) i).trans (ev i _).symm
  simpa using h

end Model
end
end Max.Hypotheses.PolyMax.Conditioned.Directional
