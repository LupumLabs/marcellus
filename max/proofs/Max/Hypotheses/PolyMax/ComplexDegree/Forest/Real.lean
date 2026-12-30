import Max.Hypotheses.PolyMax.ComplexDegree.Forest.Trace
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Split

/-! # Angular factors on arbitrary pairs of sites -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Forest

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Moments

open Lift Sheet

variable {n : ℕ} {ι : Type*} {q : Fin n → ℝ}

def detector (p : Fin n → Space) (a b : ι → Fin n) (s : Finset ι)
    (y : ι → Space) (z : Point n) :=
  kernel a b s (fun i => Angular.form (y i) (p (a i)) (p (b i))) z

def test (p : Fin n → Space) (a b : ι → Fin n) (x : Space) (y : ι → Space) (i : ι) :=
  Angular.cosine x (y i) (p (a i)) (p (b i))

def ask (a b : ι → Fin n) (v : Signs n) (i : ι) := polarity (v (a i)) * polarity (v (b i))

def weight (p : Fin n → Space) (a b : ι → Fin n) (x : Space)
    (y : ι → Space) (v : Signs n) (i : ι) := (1 + ask a b v i * test p a b x y i)/2

variable (p : Fin n → Space) (a b : ι → Fin n) (s : Finset ι)
  (x : Space) (y : ι → Space) (v : Signs n)

private theorem physical_edge (i : ι) :
    edge a b (fun j => Angular.form (y j) (p (a j)) (p (b j))) (physical p x) i =
      (test p a b x y i : ℂ) := by
  have spatial : physical p x ∘ Sum.inl = Distance.coords x := rfl
  simp only [edge,radii,spatial,physical_right,inv_inv]
  simpa only [test,dist_eq_norm] using Angular.form_ratio x (y i) (p (a i)) (p (b i))

theorem physical_value :
    detector p a b s y (physical p x) = ((∏ i ∈ s, (1 + test p a b x y i)/2 : ℝ) : ℂ) := by
  simp only [detector,kernel,physical_edge,Complex.ofReal_prod,Complex.ofReal_div,
    Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_ofNat]

private theorem signed_edge (i : ι) :
    edge a b (fun j => Angular.form (y j) (p (a j)) (p (b j))) (signed p v x) i =
      ((ask a b v i * test p a b x y i : ℝ) : ℂ) := by
  unfold ask
  push_cast
  rw [← physical_edge]
  have spatial : signed p v x ∘ Sum.inl = physical p x ∘ Sum.inl := rfl
  have rs : radii (signed p v x) = Path.flip v (radii (physical p x)) := radii_sign _ _
  simp only [edge,spatial,rs,Path.flip,polarity]
  cases v (a i) <;> cases v (b i) <;> simp [div_neg_eq_neg_div]

theorem signed_value :
    detector p a b s y (signed p v x) = ((∏ i ∈ s, weight p a b x y v i : ℝ) : ℂ) := by
  simp only [detector,kernel,signed_edge,Complex.ofReal_prod,weight,Complex.ofReal_div,
    Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_ofNat]

theorem ask_unit (i : ι) : ask a b v i = 1 ∨ ask a b v i = -1 := by
  cases ha : v (a i) <;> cases hb : v (b i) <;> norm_num [ask,ha,hb,polarity]

theorem weight_bounds (i : ι) :
    0 ≤ weight p a b x y v i ∧ weight p a b x y v i ≤ 1 := by
  have bound : |test p a b x y i| ≤ 1 := Angular.cosine_bounds ..
  obtain ⟨lo,hi⟩ := abs_le.mp bound
  unfold weight
  rcases ask_unit a b v i with h|h <;> rw [h] <;> constructor <;> linarith

theorem nonneg {p : Fin n → Space} {z : Point n} (hz : z ∈ Angular.realLifts p q) :
    0 ≤ (detector p a b s y z).re := by
  obtain ⟨hz,real⟩ := Angular.mem_realLifts.mp hz
  obtain ⟨u,w,rfl⟩ := lift_of_real hz.root real
  rw [signed_value,Complex.ofReal_re]
  exact prod_nonneg fun i _ => (weight_bounds _ _ _ _ _ _ i).1

end
end Max.Hypotheses.PolyMax.ComplexDegree.Forest
