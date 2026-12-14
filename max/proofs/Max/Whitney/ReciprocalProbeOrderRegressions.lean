import Max.Whitney.ReciprocalProbeOrder
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Three rational orthogonal projectors in four real dimensions

The coordinates are the real and imaginary components of two complex amplitudes.
The three real planes correspond to the complex lines through (1,0), (1,1) and
(1,i). Returning to the first plane retains one eighth of the squared norm.
This fixed Euclidean projection control concerns an abstract target family.
-/

namespace Max.ReciprocalProbeOrder.ThreePlanes

open Max.RemeshingProjectionCycle (Projection wordMap loss word_loss)
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 4)

inductive Plane | base | diagonal | quadrature

/-- Rational matrices in the single fixed frame (Re x, Im x, Re y, Im y). -/
def matrix : Plane → Matrix (Fin 4) (Fin 4) ℚ
  | .base => !![1,0,0,0; 0,1,0,0; 0,0,0,0; 0,0,0,0]
  | .diagonal => !![1/2,0,1/2,0; 0,1/2,0,1/2; 1/2,0,1/2,0; 0,1/2,0,1/2]
  | .quadrature => !![1/2,0,0,1/2; 0,1/2,-1/2,0; 0,-1/2,1/2,0; 1/2,0,0,1/2]

def vec (a b c d : ℝ) : Space := !₂[a,b,c,d]

private theorem coordinates (s : Space) : ∃ a b c d, s=vec a b c d := by
  refine ⟨s 0,s 1,s 2,s 3,?_⟩
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

private def linear (p : Plane) : Space →ₗ[ℝ] Space :=
  ((matrix p).map (fun c : ℚ => (c : ℝ))).toEuclideanLin

private theorem linear_at (p : Plane) (s : Space) (i : Fin 4) :
    linear p s i=∑ j, (matrix p i j : ℝ)*s j := rfl

private theorem linear_vec (p : Plane) (a b c d : ℝ) : linear p (vec a b c d) =
    match p with
    | .base => vec a b 0 0
    | .diagonal => vec ((a+c)/2) ((b+d)/2) ((a+c)/2) ((b+d)/2)
    | .quadrature => vec ((a+d)/2) ((b-c)/2) ((c-b)/2) ((a+d)/2) := by
  cases p <;> apply PiLp.ext <;> intro i <;> fin_cases i <;>
    norm_num [linear_at,matrix,vec,Fin.sum_univ_four,Matrix.cons_val,
      Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

private theorem inner_vec (a b c d p q r s : ℝ) :
    ⟪vec a b c d,vec p q r s⟫_ℝ = a*p+b*q+c*r+d*s := by
  rw [PiLp.inner_apply,Fin.sum_univ_four]
  simp [vec,Matrix.cons_val_two,Matrix.cons_val_three]
  ring

private theorem norm_vec (a b c d : ℝ) : ‖vec a b c d‖^2=a^2+b^2+c^2+d^2 := by
  rw [← real_inner_self_eq_norm_sq,inner_vec]
  ring

/-- The full matrices are symmetric idempotents in the actual Euclidean metric. -/
def project (p : Plane) : Projection Space where
  toLinearMap := linear p
  symmetric := by
    intro s t
    obtain ⟨a,b,c,d,rfl⟩ := coordinates s
    obtain ⟨e,f,g,h,rfl⟩ := coordinates t
    cases p <;> simp only [linear_vec,inner_vec] <;> ring
  idempotent := by
    intro s
    obtain ⟨a,b,c,d,rfl⟩ := coordinates s
    cases p <;> simp only [linear_vec] <;> congr 1 <;> ring

private theorem project_vec (p : Plane) (a b c d : ℝ) : project p (vec a b c d) =
    match p with
    | .base => vec a b 0 0
    | .diagonal => vec ((a+c)/2) ((b+d)/2) ((a+c)/2) ((b+d)/2)
    | .quadrature => vec ((a+d)/2) ((b-c)/2) ((c-b)/2) ((a+d)/2) :=
  linear_vec p a b c d

/-- Chronological closed words use the same three target planes in opposite orders. -/
def word (reverseOrder : Bool) : List (Projection Space) :=
  if reverseOrder then [project .base,project .quadrature,project .diagonal,project .base]
  else [project .base,project .diagonal,project .quadrature,project .base]

/-- From every base-plane state, the returns are multiplication by (1−i)/4 and (1+i)/4. -/
theorem return_maps (a b : ℝ) :
    wordMap (word false) (vec a b 0 0)=vec ((a+b)/4) ((b-a)/4) 0 0 ∧
    wordMap (word true) (vec a b 0 0)=vec ((a-b)/4) ((a+b)/4) 0 0 := by
  simp [word,project_vec]
  constructor <;> congr 1 <;> ring

/-- Squared energy after each changed target, including the final return. -/
def energies (p q : Projection Space) (s : Space) : ℝ × ℝ × ℝ :=
  (‖p s‖^2,‖q (p s)‖^2,‖project .base (q (p s))‖^2)

/-- The complete per-stage energy receipt of either word on any base source.
The initial and final base projections are the same in both words. -/
theorem full_energy_receipt (s : Space) (source : project .base s=s) :
    energies (project .diagonal) (project .quadrature) s=(‖s‖^2/2,‖s‖^2/4,‖s‖^2/8) ∧
    energies (project .quadrature) (project .diagonal) s=(‖s‖^2/2,‖s‖^2/4,‖s‖^2/8) := by
  obtain ⟨a,b,c,d,rfl⟩ := coordinates s
  rw [← source,project_vec]
  simp [energies,project_vec,norm_vec]
  split_ands <;> ring

/-- Identical source and kick, then an identical next projection. Squared energies
separate at 5/8 versus 13/8. The next projection's half-residual losses separate
at 5/32 versus 13/32 under the existing remesh ledger convention. -/
theorem common_kick :
    let x := vec 1 0 0 0
    let u := vec 0 1 0 0
    let f := wordMap (word false) x + u
    let r := wordMap (word true) x + u
    ‖f‖^2=5/8 ∧ ‖r‖^2=13/8 ∧ loss [project .diagonal] f=5/32 ∧
      loss [project .diagonal] r=13/32 := by
  dsimp only
  rw [(return_maps 1 0).1,(return_maps 1 0).2]
  have add (a b : ℝ) : vec a b 0 0+vec 0 1 0 0=vec a (b+1) 0 0 := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [vec,Matrix.cons_val_two,Matrix.cons_val_three]
  rw [add,add]
  have charge (a b : ℝ) : loss [project .diagonal] (vec a b 0 0)=(a^2+b^2)/4 := by
    have h := word_loss [project .diagonal] (vec a b 0 0)
    simp [project_vec,norm_vec] at h
    linarith
  norm_num [norm_vec,charge]

end
end Max.ReciprocalProbeOrder.ThreePlanes
