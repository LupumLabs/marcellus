import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPowerArea
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThresholdDomain

/-! # Polynomial tests linear in one physical field coordinate

Both coefficients can grow with the degree of the observations.
After removing the sites, each test is analytic and is a sum of
n+1 positive-base terms. This includes a purely polynomial wall
and a comparison of a rational signed moment with the field.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWall

open Electrostatics JointPolynomial JointProbe JointBlocks JointPower JointLimited
open Resolution Resolution.HeightApolloniusJet RaySurface RayAtlas RayIntegral
open Set Filter Topology MeasureTheory MvPolynomial
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

abbrev Wall := Poly × Poly

variable {n D : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {w : Wall}

def value (p : Fin n → Space) (q : Fin n → ℝ) (w : Wall) (x : Space) :=
  read w.1 x + read w.2 x * field p q x 0

def Low (w : Wall) (D : ℕ) := w.1.totalDegree ≤ D ∧ w.2.totalDegree ≤ D

def a (p : Fin n → Space) (q : Fin n → ℝ) (w : Wall) : Option (Fin n) → Poly
  | none => w.1
  | some i => w.2 * (C (q i) * delta (p i) 0)

def b (p : Fin n → Space) : Option (Fin n) → Poly
  | none => 1
  | some i => square (p i)

def formula (p : Fin n → Space) (q : Fin n → ℝ) (low : Low w D) :
    System (Option (Fin n)) p (value p q w) (D+2) where
  a := a p q w
  b := b p
  e := fun _ => -(3:ℝ)/2
  lowA := by
    rintro (_ | i)
    · exact low.1.trans (by omega)
    apply (totalDegree_mul ..).trans
    apply Nat.add_le_add low.2
    apply (totalDegree_mul ..).trans
    rw [totalDegree_C,zero_add]
    exact (delta_degree ..).trans (by decide)
  lowB := by
    rintro (_ | i)
    · simp [b]
    exact (square_degree _).trans (by omega)
  pos := by
    rintro z h (_ | i)
    · simp [b]
    rw [b,radius]
    exact sq_pos_of_ne_zero (dist_ne_zero.mpr (h i))
  eq := by
    intro z _
    rw [Fintype.sum_option,value,field,WithLp.ofLp_sum,Finset.sum_apply,Finset.mul_sum]
    simp only [b,a,map_one,Real.one_rpow,mul_one,JointProbe.read,vec.symm_apply_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,map_mul,eval_C,radius,Curve.inverse_power (k := 3) dist_nonneg (by norm_num)]
    simp only [PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,weight,delta,map_sub,eval_X,eval_C]
    change _ * (q i / _ * (z 0 - p i 0)) = _
    ring

theorem analytic (p : Fin n → Space) (q : Fin n → ℝ) (w : Wall) :
    AnalyticOnNhd ℝ (value p q w) (range p)ᶜ := by
  intro x hx
  have off (i) : x ≠ p i := fun e => hx ⟨i,e.symm⟩
  have f : AnalyticAt ℝ (fun y => field p q y 0) x :=
    ((EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).analyticAt _).comp (analyticAt_field off q)
  have r (P : Poly) : AnalyticAt ℝ (read P) x :=
    (HeightApolloniusJet.smooth P _).analyticAt.comp (vec.symm.analyticAt _)
  exact (r _).add ((r _).mul f)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWall
