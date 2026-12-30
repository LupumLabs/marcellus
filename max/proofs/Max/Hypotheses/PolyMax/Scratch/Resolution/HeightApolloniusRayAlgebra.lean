import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaPrice
import Max.Hypotheses.PolyMax.SignSpread.EventPhysical

/-! # Physical field and spatial derivative as radical expressions

A single positive product of fifth powers of distances clears the
field and its spatial derivative at every off-site observation.
The derivative is taken before clearing. No assumption on the
charge signs, distinctness of sites or transverse gain enters here.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayAlgebra

open Electrostatics SignSpread.EventModel SignSpread.EventPhysical
open HeightApolloniusFormula HeightApolloniusFormulaGuard Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

def mass (p : Fin n → Space) (x : Space) := ∏ i, dist x (p i)^5

def part (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) :=
  q i * ∏ j ∈ univ.erase i, dist x (p j)^5

def value (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin 3) (x : Space) :=
  ∑ i, part p q i x * (dist x (p i)^2 * (x-p i) j)

def jac (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  Matrix.of fun j l : Fin 3 => ∑ i, part p q i x * tidal x (p i) j l

theorem pos (off : Off p x) : 0 < mass p x :=
  Finset.prod_pos fun j _ => pow_pos (dist_pos.mpr (off j)) _

theorem row (off : Off p x) (q : Fin n → ℝ) (i : Fin n) :
    part p q i x = mass p x * (q i * exactInput p x i) := by
  have h := dist_ne_zero.mpr (off i)
  rw [part,mass,exactInput,← mul_prod_erase univ (fun j => dist x (p j)^5) (mem_univ i)]
  field_simp

theorem field_eq (off : Off p x) (q : Fin n → ℝ) (j : Fin 3) :
    value p q j x = mass p x * field p q x j := by
  rw [value,field,WithLp.ofLp_sum,Finset.sum_apply,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  have h := dist_ne_zero.mpr (off i)
  rw [row off,exactInput,PiLp.smul_apply,smul_eq_mul,weight]
  field_simp

theorem jac_eq (off : Off p x) (q : Fin n → ℝ) :
    jac p q x = mass p x • coeff p q x := by
  ext j l
  rw [jac,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,entries off,Finset.mul_sum]
  exact sum_congr rfl fun i _ => by rw [row off,mul_assoc]

theorem part_cost (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) :
    Built p (5*n) (part p q i) := by
  have h := HeightApolloniusFormula.prod (r := p) (d := 5) (univ.erase i)
    (F := fun j t => dist t (p j)^5) fun j _ => (Built.radius j).power 5
  have sz : (univ.erase i).card ≤ n := by simp
  exact (h.scale (q i)).raise (by omega)

theorem value_cost (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin 3) :
    Built p (5*n+3) (value p q j) :=
  HeightApolloniusFormula.sum univ fun i _ =>
    (part_cost p q i).mul ((squared (p i)).mul (translated (p i) j))

theorem jac_cost (p : Fin n → Space) (q : Fin n → ℝ) (j l : Fin 3) :
    Built p (5*n+2) (fun x => jac p q x j l) := by
  simp only [jac,Matrix.of_apply]
  apply HeightApolloniusFormula.sum univ
  intro i _
  exact (part_cost p q i).mul (((squared (p i)).mul (Built.const _)).sub
    (((translated (p i) j).scale 3).mul (translated (p i) l)))

theorem det_cost (p : Fin n → Space) (q : Fin n → ℝ) :
    Built p (15*n+6) (fun x => (jac p q x).det) := by
  have term (a b c d i j : Fin 3) :=
    (((jac_cost p q a b).mul (jac_cost p q c d)).mul (jac_cost p q i j)).raise
      (show 5*n+2+(5*n+2)+(5*n+2) ≤ 15*n+6 by omega)
  simp only [Matrix.det_fin_three]
  exact ((((term 0 0 1 1 2 2).sub (term 0 0 1 2 2 1)).sub
    (term 0 1 1 0 2 2)).add (term 0 1 1 2 2 0) |>.add (term 0 2 1 0 2 1)).sub
    (term 0 2 1 1 2 0)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayAlgebra
