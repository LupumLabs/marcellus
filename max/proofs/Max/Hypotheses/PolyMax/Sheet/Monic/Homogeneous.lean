import Max.Hypotheses.PolyMax.Sheet.Monic.System
import Max.Hypotheses.PolyMax.Sheet.Monic.Window
import Max.Hypotheses.PolyMax.Sheet.Proper.Extension

/-! # Homogeneous coordinates for the monic reference system

The reference coordinates scale with the spatial block. Each factor
of the cleared numerator contributes one spatial degree. Exactly one
ratio degree comes from the test coordinate or from its homogenizer.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Monic

open Finset
open Proper (Blocks chart)

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {j : Fin n} {E : Finset (Fin n)}

abbrev Domain (j : Fin n) (E : Finset (Fin n)) := Blocks (X j E) (Test j E)

def radial (p : Fin n → Space) (t : ℝ) (z : Domain j E) (i : Fin n) :=
  z.1.2 (.inl none) + z.1.1 * (‖p i‖ ^ 2 + t^2) -
    2 * ∑ k, z.1.2 (.inl (some k)) * p i k

def hProduct (p : Fin n → Space) (t : ℝ) (z : Domain j E) : ℝ :=
  ∏ l : Ref j E, radial p t z l.val.val

def hNumerator (p : Fin n → Space) (t : ℝ) (z : Domain j E) (i : Fin n) : ℝ :=
  if a : i = j then hProduct p t z * z.2.1
  else if b : i ∈ E then hProduct p t z * z.2.2 ⟨⟨i,a⟩,b⟩
  else
    let h : Ref j E := ⟨⟨i,a⟩,b⟩
    z.1.2 (.inr h) * z.2.1 * ∏ l ∈ univ.erase h, radial p t z l.val.val

def homogeneous (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (E : Finset (Fin n))
    (t : ℝ) (z : Domain j E) : X j E ⊕ Test j E → ℝ :=
  Sum.elim (Sum.elim (fun a => a.elim
    (z.1.1 * z.1.2 (.inl none) - ∑ k, z.1.2 (.inl (some k)) ^ 2)
    (fun k => (∑ i, q i * hNumerator p t z i ^ 3 *
        (z.1.2 (.inl (some k)) - z.1.1 * p i k)) -
      t * (radial p t z j - z.1.1 * t^2) * (hProduct p t z * z.2.1)^3 *
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Space) k))
    (fun i => z.1.2 (.inr i) ^ 2 - radial p t z i.val.val * radial p t z j))
    (fun i => z.2.2 i ^ 2 * radial p t z i.val.val - z.2.1^2 * radial p t z j)

theorem continuous_homogeneous (p : Fin n → Space) (q : Fin n → ℝ)
    (j : Fin n) (E : Finset (Fin n)) (t : ℝ) :
    Continuous (homogeneous p q j E t) := by
  have cp : Continuous (fun z : Domain j E => hProduct p t z) := by
    unfold hProduct radial
    fun_prop
  have cn (i) : Continuous (fun z : Domain j E => hNumerator p t z i) := by
    by_cases a : i = j
    · simp only [hNumerator,dif_pos a]
      fun_prop
    by_cases b : i ∈ E <;> simp only [hNumerator, a, b, ↓reduceDIte, radial] <;> fun_prop
  refine continuous_pi fun i => ?_
  rcases i with ((_ | k) | i) | i <;>
    simp only [homogeneous, Sum.elim_inl, Sum.elim_inr, Option.elim, radial] <;> fun_prop

private theorem radial_chart (p : Fin n → Space) (t : ℝ) (z : Point j E)
    (a b : ℝ) (i : Fin n) : radial p t (chart z a b) i = a * D p j E t z i := by
  simp only [chart,radial,D,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three]
  ring

private theorem product_chart (p : Fin n → Space) (t : ℝ) (z : Point j E) (a b : ℝ) :
    hProduct p t (chart z a b) = a ^ Fintype.card (Ref j E) * product p t z := by
  simp only [hProduct,radial_chart,prod_mul_distrib,prod_const,card_univ,product]

private theorem numerator_chart (p : Fin n → Space) (t : ℝ) (z : Point j E)
    (a b : ℝ) (i : Fin n) :
    hNumerator p t (chart z a b) i = a ^ Fintype.card (Ref j E) * b * numerator p t z i := by
  by_cases hi : i = j
  · simp only [hNumerator,numerator,dif_pos hi,product_chart]
    simp only [chart]
    ring
  by_cases he : i ∈ E
  · simp only [hNumerator,numerator,dif_neg hi,dif_pos he,product_chart]
    simp only [chart,Pi.smul_apply,smul_eq_mul]
    ring
  let l : Ref j E := ⟨⟨i,hi⟩,he⟩
  have card : (univ.erase l).card + 1 = Fintype.card (Ref j E) := by
    rw [card_erase_add_one (mem_univ l),card_univ]
  simp only [hNumerator,numerator,dif_neg hi,dif_neg he,radial_chart,
    prod_mul_distrib,prod_const]
  rw [← card,pow_succ]
  simp only [chart,Pi.smul_apply,smul_eq_mul,l]
  ring

theorem homogeneous_chart (p : Fin n → Space) (q : Fin n → ℝ)
    (j : Fin n) (E : Finset (Fin n)) (t : ℝ) (z : Point j E) (a b : ℝ)
    (i : X j E ⊕ Test j E) :
    homogeneous p q j E t (chart z a b) i =
      a ^ (degrees j E i).1 * b ^ (degrees j E i).2 * system p q j E t z i := by
  rcases i with ((_ | k) | i) | i
  · simp only [homogeneous,system,Sum.elim_inl,Option.elim,degrees,chart,Pi.smul_apply,
      smul_eq_mul,Fin.sum_univ_three]
    ring
  · simp only [homogeneous,system,Sum.elim_inl,Option.elim,degrees,numerator_chart,
      radial_chart,product_chart]
    rw [pow_succ a (3*Fintype.card (Ref j E)),Nat.mul_comm 3,pow_mul,
      mul_sub (_ * b^3),mul_sum]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      simp only [chart,Pi.smul_apply,smul_eq_mul]
      ring
    simp only [chart]
    ring
  · simp only [homogeneous,system,Sum.elim_inl,Sum.elim_inr,degrees,radial_chart]
    simp only [chart,Pi.smul_apply,smul_eq_mul]
    ring
  simp only [homogeneous,system,Sum.elim_inr,degrees,radial_chart]
  simp only [chart,Pi.smul_apply,smul_eq_mul]
  ring

end
end Max.Hypotheses.PolyMax.Sheet.Monic
