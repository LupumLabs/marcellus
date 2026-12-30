import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCharge
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteStrip

/-! # Splitting the actual transfer into two output vectors

The first vector has a short inverse at depth L. The remainder can
use the full gain depth G. The test allows a different decomposition
for each sender. No alignment with a derivative eigenvector is assumed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteFast

open Electrostatics Conditioned Resolution.SplitScale JointWeakDeleteCertificate
open JointWeakDeleteSignal JointWeakDeleteStrip
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n G L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {x u v e : Space}
  {i j : Fin n}

def Fast (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (L : ℕ) (u : Space) :=
  ∃ y, fderiv ℝ (field p q) x y = u ∧ slope p q x * ‖y‖ ≤ 2^L * ‖u‖

def Plane (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (L : ℕ) (e : Space) :=
  ∀ u, ⟪u,e⟫ = 0 → Fast p q x L u

omit [NeZero n] in
theorem combine (fu : Fast p q x L u) (fv : Fast p q x G v) :
    ∃ y, fderiv ℝ (field p q) x y = u + v ∧
      slope p q x * ‖y‖ ≤ 2^L * ‖u‖ + 2^G * ‖v‖ := by
  obtain ⟨w,hw,low⟩ := fu
  obtain ⟨z,hz,high⟩ := fv
  have nn : 0 ≤ slope p q x := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨w+z,by rw [map_add,hw,hz],?_⟩
  exact (mul_le_mul_of_nonneg_left (norm_add_le w z) nn).trans
    ((mul_add ..).trans_le (add_le_add low high))

omit [NeZero n] in
theorem scale (u v : Space) (G L : ℕ) :
    2^(G+12) * ‖u+v‖ ≤ 2^(G+19) * (2^L * ‖u‖ + 2^G * ‖v‖) := by
  have one (w : Space) (k : ℕ) : ‖w‖ ≤ 2^k * ‖w‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num))
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
    ((norm_add_le _ _).trans (add_le_add (one _ _) (one _ _))) (norm_nonneg _) (by positivity)

theorem split (active : ∃ i, q i ≠ 0) (root : Nondegenerate p q x) (gain : Gain p q x G)
    (part : shift p q x j i = u + v) (fu : Fast p q x L u)
    (small : 2^(G+19) * (2^L * ‖u‖ + 2^G * ‖v‖) ≤ gap p x * slope p q x) :
    Checked p q i j x := by
  obtain ⟨z,hz⟩ := root.2.2 v
  obtain ⟨w,hw,le⟩ := combine fu (show Fast p q x G v from
    ⟨z,hz,(gain z).trans_eq (by rw [hz])⟩)
  refine Or.inl ⟨G,gain,⟨w,hw.trans part.symm,?_⟩,?_⟩
  · rw [reach,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (slope_pos active root.1.1)
    apply le_trans _ small
    apply le_trans _ (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ (2:ℝ)^(G+19)))
    rw [pow_add]
    exact le_of_eq (by ring)
  have h : signal p q i j x = ‖u+v‖ := (central ..).trans (congrArg norm part)
  rw [h]
  exact (scale u v G L).trans small

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteFast
