import Max.Hypotheses.PolyMax.Annulus.WeakCore.Sparse
import Max.Hypotheses.PolyMax.ComplexDegree.Linearization
import Mathlib.Data.Sym.Card

/-! # A common set of thirteen sites for every cleared spatial jet -/

namespace Max.Hypotheses.PolyMax.Annulus.WeakCore

open Filter Topology ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset ComplexDegree ComplexDegree.Linearization
open scoped Classical

variable {n : ℕ} {p : Fin n → Space} {a b : Fin n → ℂ}

/-- Clear the fifth power of the inverse distance. -/
def cleared (v : V) : Entry → ℂ :=
  Sum.elim (fun j => square v * v j) fun (j,k) =>
    (if k = j then square v else 0) - 3 * v j * v k

theorem factor {r : ℂ} {v : V} (h : r^2 * square v = 1) (k : Entry) :
    column v r k = r^5 * cleared v k := by
  have eq : r^5 * square v = r^3 := by linear_combination r^3 * h
  rcases k with j|⟨j,k⟩
  · simp only [column,cleared,Sum.elim_inl,← mul_assoc,eq]
  · simp only [column,cleared,Sum.elim_inr,mul_sub,mul_ite,mul_zero,eq]
    ring

private abbrev Index := Option (Fin 3 ⊕ Sym2 (Fin 3) ⊕ Fin 3)

/-- Constant, linear, quadratic and radial cubic coordinates. -/
private def feature (v : V) : Index → ℂ
  | none => 1
  | some (.inl i) => v i
  | some (.inr (.inl ij)) => Sym2.lift ⟨fun i j => v i * v j,fun _ _ => mul_comm ..⟩ ij
  | some (.inr (.inr i)) => square v * v i

private def Matches (p : Fin n → Space) (a b : Fin n → ℂ) (f : V → ℂ) : Prop :=
  ∑ i, a i * f (embed (p i)) = ∑ i, b i * f (embed (p i))

namespace Matches

variable {f g : V → ℂ}

private theorem sub (h : Matches p a b f) (k : Matches p a b g) :
    Matches p a b (fun v => f v - g v) := by
  unfold Matches at *
  simp only [mul_sub,sum_sub_distrib,h,k]

private theorem add (h : Matches p a b f) (k : Matches p a b g) :
    Matches p a b (fun v => f v + g v) := by
  unfold Matches at *
  simp only [mul_add,sum_add_distrib,h,k]

private theorem mul (h : Matches p a b f) (c : ℂ) :
    Matches p a b (fun v => c * f v) := by
  unfold Matches at *
  simp only [mul_left_comm (a _) c, mul_left_comm (b _) c,← mul_sum,h]

private theorem sum {f : Fin 3 → V → ℂ} (h : ∀ j, Matches p a b (f j)) :
    Matches p a b (fun v => ∑ j, f j v) := by
  unfold Matches at *
  simp only [mul_sum]
  rw [sum_comm,sum_comm (f := fun i j => b i * f j (embed (p i)))]
  exact sum_congr rfl fun j _ => h j

private theorem jet (h : ∀ k, Matches p a b (fun v => feature v k))
    (x : V) (l : Entry) : Matches p a b (fun v => cleared (x - v) l) := by
  have c (r : ℂ) : Matches p a b (fun _ => r) := by
    simpa only [feature,mul_one] using (h none).mul r
  have lin (i) : Matches p a b (fun v => v i) := h (some (.inl i))
  have quad (i j) : Matches p a b (fun v => v i * v j) :=
    h (some (.inr (.inl s(i,j))))
  have rad (i) : Matches p a b (fun v => square v * v i) := h (some (.inr (.inr i)))
  have sq : Matches p a b square := Matches.sum (fun j => quad j j)
  have shift (v : V) : square (x - v) =
      square x - (∑ j, (2 * x j) * v j) + square v := by
    simp only [square,dotProduct,Pi.sub_apply,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  have dist : Matches p a b (fun v => square (x-v)) := by
    simp_rw [shift]
    exact ((c (square x)).sub (Matches.sum fun j => (lin j).mul (2*x j))).add sq
  rcases l with j|⟨j,k⟩
  · have mixed : Matches p a b (fun v => square (x-v) * v j) := by
      simp_rw [shift,add_mul,sub_mul,sum_mul,mul_assoc]
      exact (((lin j).mul (square x)).sub (Matches.sum fun k =>
        ((quad k j).mul (x k)).mul 2)).add (rad j)
    have eq (v : V) : cleared (x-v) (.inl j) = x j * square (x-v) - square (x-v) * v j := by
      simp only [cleared,Sum.elim_inl,Pi.sub_apply]
      ring
    simp_rw [eq]
    exact (dist.mul (x j)).sub mixed
  · have prod : Matches p a b (fun v => (x j - v j) * (x k - v k)) := by
      have expand (v : V) : (x j - v j) * (x k - v k) =
          x j * x k - x j * v k - x k * v j + v j * v k := by ring
      simp_rw [expand]
      exact (((c (x j*x k)).sub ((lin k).mul (x j))).sub ((lin j).mul (x k))).add (quad j k)
    simp only [cleared,Sum.elim_inr,Pi.sub_apply,mul_assoc]
    split_ifs
    · exact dist.sub (prod.mul _)
    · exact (c _).sub (prod.mul _)

end Matches

/-- The same labels work for all positions, branches and perturbations. -/
def Spans (p : Fin n → Space) (K : Finset (Fin n)) : Prop :=
  ∀ a : Fin n → ℂ, ∃ b : Fin n → ℂ, (∀ j, j ∉ K → b j = 0) ∧
    (∀ (x : V) (k : Entry), ∑ j, b j * cleared (x - embed (p j)) k =
      ∑ j, a j * cleared (x - embed (p j)) k) ∧
    (∑ j, ‖b j‖) ≤ 3^13 * ∑ j, ‖a j‖

theorem common_sites [Nonempty (Fin n)] (p : Fin n → Space) :
    ∃ K : Finset (Fin n), K.card ≤ 13 ∧ Spans p K := by
  have size : (univ : Finset Index).card = 13 := by
    rw [card_univ,Fintype.card_option,Fintype.card_sum,Fintype.card_sum,Sym2.card]
    decide
  obtain ⟨K,small,reduce⟩ := pivots univ (fun i => feature (embed (p i)))
  rw [size] at small reduce
  refine ⟨K,small,fun a => ?_⟩
  obtain ⟨b,supp,same,cost⟩ := reduce a
  exact ⟨b,supp,Matches.jet (fun k => same k (mem_univ _)),cost⟩

end
end Max.Hypotheses.PolyMax.Annulus.WeakCore
