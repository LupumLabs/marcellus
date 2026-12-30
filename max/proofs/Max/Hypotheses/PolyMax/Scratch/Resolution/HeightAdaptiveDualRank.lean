import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveDualBound
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSectionRank

/-! # A common signed witness against every proposed transverse fit

Use B lists of arbitrary functions on the retained rows. A valid fit
means each transverse monomial differs from a linear combination of
these functions by a multiplier costing at most one half. Coefficients
of the linear combination have no size restriction.

At a paid axial cutoff m, either the population is at most B(2m−1),
or a single bounded signed measure displays one transverse monomial
whose residual exceeds one half for every linear combination, tested
with the same axial powers of total order less than m. Exponents in
the multiplier test are not truncated.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveDualRank

open HeightAdaptiveShared HeightAdaptiveDualRows HeightAdaptiveDualBound
open HeightLaurentCost HeightLaurentRank BranchFlatMoment Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v x : ι → Space} {z u b : ι → ℝ}
  {m B n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {f : Fin B → ι → ℝ}

def row (v : ι → Space) (a d : ℕ) (i : ι) := v i 1^a * v i 2^d

def error (v : ι → Space) (f : Fin B → ι → ℝ) (a d : ℕ) (w : Fin B → ℝ) (i : ι) :=
  row v a d i - ∑ j, w j * f j i

def Fits (v : ι → Space) (z : ι → ℝ) (B : ℕ) :=
  ∃ f : Fin B → ι → ℝ, ∀ a d, ∃ w, Multiplier v z (error v f a d w) (1/2)

theorem readout (v : ι → Space) (z u g : ι → ℝ) (k l : ℕ) :
    moment v (fun i => u i * g i * z i^k) (Pi.single 0 l) =
      ∑ i, u i * z i^k * v i 0^l * g i := by
  simp only [moment,mon_single]
  exact sum_congr rfl fun _ _ => by ring

theorem exact (rel : ∃ κ : ℝ, ∀ i, z i * v i 0 = κ) (kill : Kills v z u m f)
    {k : ℕ} {d : Index} (low : k + d 0 < m) (w : Fin B → ℝ) :
    (∑ i, u i * z i^k * v i 0^(d 0) * error v f (d 1) (d 2) w i) =
      moment v (fun i => u i * z i^k) d := by
  obtain ⟨_,link⟩ := rel
  have zero : ∑ i, u i * z i^k * v i 0^(d 0) * ∑ j, w j * f j i = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    rw [← mul_zero (w j),← both link (kill j) (show k < m by omega)
      (show d 0 < m by omega),mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [error,mul_sub,sum_sub_distrib,zero,sub_zero,moment,mon,Fin.prod_univ_three,row]
  exact sum_congr rfl fun _ _ => by ring

variable [DecidableEq ι]

theorem obstruction (h : Chart p q x v z) (paid : Paid p q x v z b m)
    (f : Fin B → ι → ℝ) (many : B*width m < Fintype.card ι) :
    ∃ u, Kills v z u m f ∧ Test v z u 1 ∧ (∀ i, |u i| ≤ 2^72*b i) ∧
      ∃ k l a d : ℕ, k+l < m ∧ ∀ w : Fin B → ℝ,
        1/2 < |∑ i, u i * z i^k * v i 0^l * error v f a d w i| := by
  obtain ⟨weights,kill,test,le,k,d,lo,hi⟩ := witness h paid f many
  exact ⟨weights,kill,test,le,k,d 0,d 1,d 2,lo,fun w => by
    rw [exact h.link kill lo w]
    exact hi⟩

theorem rank (h : Chart p q x v z) (paid : Paid p q x v z b m) (fit : Fits v z B) :
    Fintype.card ι ≤ B*width m := by
  by_contra! many
  obtain ⟨g,all⟩ := fit
  obtain ⟨weights,_,test,_,k,l,a,d,_,bad⟩ := obstruction h paid g many
  obtain ⟨w,hc⟩ := all a d
  have le := hc.control zero_le_one test k (Pi.single 0 l)
  rw [readout,mul_one] at le
  exact (bad w).not_ge le

omit [DecidableEq ι] in
theorem direct {d : ℕ} (red : BranchSectionRank.Reduced v d) (z : ι → ℝ) :
    Fits v z (d^2) := by
  let E := finProdFinEquiv (m := d) (n := d)
  rw [sq]
  refine ⟨fun j => row v (E.symm j).1 (E.symm j).2,fun a b => ?_⟩
  obtain ⟨A,ha,C,hc,r,h⟩ := red a b
  let j := E (⟨A,ha⟩,⟨C,hc⟩)
  refine ⟨fun k => if j = k then r else 0, (HeightLaurentCost.lift h z).congr fun i => ?_⟩
  simp [error,row,ite_mul,j]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveDualRank
