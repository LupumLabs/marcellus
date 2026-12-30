import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinAway
import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinBlock

/-! # Force and transverse gap of each physical cluster

A pair at opposite transverse offsets contributes a positive gap.
The other source is axial and contributes nothing to that gap.
Both formulas hold along the full rescaled chart.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinTriple

open Electrostatics TwinSites TwinLayout TwinRows TwinAway TwinModel TwinBlock ReplaySites

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val_two

variable {m k : ℕ} {s δ : ℝ} {g h : Fin m}

theorem dist_pos (h : Fin m) (s : ℝ) (d : 0 < δ) : 0 < sideDist h s δ := by
  unfold sideDist
  positivity

theorem square (h : Fin m) (s δ : ℝ) : sideDist h s δ ^ 2 = (s-center h)^2 + δ^2 :=
  Real.sq_sqrt (by positivity)

theorem distances (h : Fin m) (s : ℝ) (d : 0 < δ) :
    dist (point s) (triple δ h 1) = sideDist h s δ ∧
    dist (point s) (triple δ h 2) = sideDist h s δ := by
  constructor <;> apply (sq_eq_sq₀ dist_nonneg (dist_pos h s d).le).mp <;>
    rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three,square] <;>
    norm_num [triple,point,Real.dist_eq,sq_abs]

theorem pair (h : Fin m) (s q : ℝ) (d : 0 < δ) :
    Form (single (point s) (triple δ h 1) q + single (point s) (triple δ h 2) q)
      (q*(2*(s-center h)/sideDist h s δ^3)) (3*q*δ^2/sideDist h s δ^5) := by
  obtain ⟨l,r⟩ := distances h s d
  have a := dist_pos h s d
  constructor
  · simp only [Prod.fst_add,single,l,r]
    ext i
    fin_cases i <;> norm_num [point,triple]
    ring
  refine ⟨-4*q/sideDist h s δ^3 + 6*q*δ^2/sideDist h s δ^5,fun v => ?_⟩
  simp only [Prod.snd_add,Pi.add_apply,single,l,r]
  ext i
  fin_cases i <;> norm_num [diag,point,triple,PiLp.inner_apply,Fin.sum_univ_three] <;>
    field_simp <;> first | exact Or.inl trivial | (rw [square]; ring!)

def portion (k : ℕ) (h : Fin m) (s δ : ℝ) :=
  3*(δ^2*mass k h)*δ^2/sideDist h s δ^5

def cluster (k : ℕ) (h : Fin m) (s δ : ℝ) :=
  ∑ i : Fin 3, single (point s) (triple δ h i) (δ^2*mass k h)

theorem form (k : ℕ) (d : 0 < δ) (ne : offset h s δ ≠ 0) :
    Form (cluster k h s δ) (remote k h s δ) (portion k h s δ) := by
  have e : s-(center h-δ) = offset h s δ := by unfold offset; ring
  have t := (axial (δ^2*mass k h) (e.trans_ne ne)).add (pair h s (δ^2*mass k h) d)
  rw [e,zero_add,← mul_add] at t
  rw [cluster,Fin.sum_univ_three,add_assoc]
  exact t

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinTriple
