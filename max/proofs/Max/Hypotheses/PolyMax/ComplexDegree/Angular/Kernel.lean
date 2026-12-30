import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Linear
import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Characters

/-! # An angular path kernel of fixed complex trace -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Angular

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Lift Moments Sheet
open Max.Hypotheses.PolyMax.ComplexDegree.Moments.PathTest

variable {n D : ℕ} {p : Fin n → Space} {a : Fin n → ℂ}
  {h : Bounded (system p) D} {s : Finset (Fin n)} {z : Point n}

/-- The two possible edge parities have complementary real weights. -/
def kernel (p : Fin n → Space) (e : Equiv.Perm (Fin n)) (s : Finset (Fin n))
    (y : Space) (z : Point n) :=
  ∏ i ∈ s, (1 + graphEdge e (forms p e y) z i) / 2

theorem total (gp : General p) (four : 4 ≤ n) (ha : a ∈ locus h)
    (e : Equiv.Perm (Fin n)) (cut : s ≠ univ) (y : Space) :
    Moments.trace h (kernel p e s y) a = (degree n : ℂ) / 2^s.card := by
  simp only [Moments.trace,kernel,prod_div_distrib,prod_const,← sum_div]
  rw [graph_sum gp four ha e cut]

theorem physical_value (p : Fin n → Space) (e : Equiv.Perm (Fin n)) (s : Finset (Fin n))
    (x y : Space) :
    kernel p e s y (physical p x) = ((∏ i ∈ s, (1 + angle p e x y i)/2 : ℝ) : ℂ) := by
  simp only [kernel,at_physical,Complex.ofReal_prod,Complex.ofReal_div,
    Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_ofNat]

theorem center {x : Space} (off : ∀ i, x ≠ p i) (e : Equiv.Perm (Fin n))
    (s : Finset (Fin n)) : kernel p e s x (physical p x) = 1 := by
  rw [physical_value,prod_eq_one]
  · exact Complex.ofReal_one
  intro i _
  rw [angle,cosine_self (off _) (off _)]
  norm_num

def weight (p : Fin n → Space) (e : Equiv.Perm (Fin n)) (x y : Space)
    (u : Signs n) (i : Fin n) := (1 + parity e u i * angle p e x y i)/2

theorem weight_bounds (p : Fin n → Space) (e : Equiv.Perm (Fin n)) (x y : Space)
    (u : Signs n) (i : Fin n) :
    0 ≤ weight p e x y u i ∧ weight p e x y u i ≤ 1 := by
  have unit : |parity e u i| = 1 := by simp [parity,polarity,apply_ite abs]
  have le : |parity e u i * angle p e x y i| ≤ 1 := by
    rw [abs_mul,unit,one_mul]
    exact cosine_bounds ..
  obtain ⟨lo,hi⟩ := abs_le.mp le
  unfold weight
  constructor <;> linarith

theorem signed_value (p : Fin n → Space) (e : Equiv.Perm (Fin n)) (s : Finset (Fin n))
    (x y : Space) (u : Signs n) :
    kernel p e s y (signed p u x) = ((∏ i ∈ s, weight p e x y u i : ℝ) : ℂ) := by
  simp only [kernel,at_signed,Complex.ofReal_prod,weight,parity,Complex.ofReal_div,
    Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_ofNat]

/-- Real positions impose no sign cost, even if the inverse distances
have mixed signs. There is no claim here about nonreal positions. -/
theorem real_range (hz : system p a z = 0) (real : RealPosition z)
    (e : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (y : Space) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ kernel p e s y z = (v : ℂ) := by
  obtain ⟨u,x,rfl⟩ := lift_of_real hz real
  exact ⟨_,prod_nonneg fun i _ => (weight_bounds p e x y u i).1,
    prod_le_one (fun i _ => (weight_bounds p e x y u i).1)
      (fun i _ => (weight_bounds p e x y u i).2),signed_value p e s x y u⟩

end
end Max.Hypotheses.PolyMax.ComplexDegree.Angular
