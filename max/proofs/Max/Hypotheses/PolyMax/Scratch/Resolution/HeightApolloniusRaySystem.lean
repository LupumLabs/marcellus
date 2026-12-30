import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayAlgebra
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayReach

/-! # Exact critical-ray equations on the positive sheet

Fixing a nonzero component of the target direction removes the
level variable. The four equations include the identically zero
projection at that component. Isolation on the whole target line
suffices without any assumption on derivatives of the determinant.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRaySystem

open Electrostatics Diagonal SignSpread.EventPhysical HeightApolloniusFormula
open HeightApolloniusRayAlgebra HeightApolloniusRayChart Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c x : Space} {k : Fin 3}

def test (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (k : Fin 3) :
    Option (Fin 3) → Space → ℝ
  | none => fun x => (jac p q x).det
  | some j => fun x => c k * value p q j x - c j * value p q k x

theorem cost (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (k : Fin 3) :
    ∀ i, Built p (15*n+6) (test p q c k i)
  | none => det_cost p q
  | some j =>
    (((value_cost p q j).scale (c k)).sub ((value_cost p q k).scale (c j))).raise (by omega)

theorem critical (off : Off p x) :
    test p q c k none x = 0 ↔ RayStrata.det p q x = 0 := by
  have nz := (pos off).ne'
  simp only [test]
  rw [jac_eq off,Matrix.det_smul,mul_eq_zero,or_iff_right (pow_ne_zero _ nz),
    coeff,LinearMap.det_toMatrix]
  rfl

theorem parallel (off : Off p x) (nz : c k ≠ 0) :
    (∀ j, test p q c k (some j) x = 0) ↔ Parallel c (field p q x) := by
  have h := (pos off).ne'
  have eq (j) : test p q c k (some j) x = 0 ↔
      field p q x j = (code c k (field p q x) • c) j := by
    simp only [test]
    rw [field_eq off,field_eq off,code,PiLp.smul_apply,smul_eq_mul]
    field_simp
    rw [mul_eq_zero,or_iff_right h,sub_eq_zero]
  simp only [eq]
  exact ⟨fun e => ⟨_, by ext j; exact e j⟩, fun a j => by rw [restore nz a]⟩

theorem zeros (off : Off p x) (nz : c k ≠ 0) :
    (∀ i, test p q c k i x = 0) ↔
      Parallel c (field p q x) ∧ RayStrata.det p q x = 0 := by
  rw [← parallel off nz,← critical (c := c) (k := k) off]
  exact ⟨fun h => ⟨fun j => h (some j),h none⟩,fun ⟨a,b⟩ i => by cases i <;> simp_all⟩

theorem isolate (hz : HeightApolloniusRayFiber.Isolated p q c x) (nz : c k ≠ 0) :
    HeightApolloniusFormulaCount.Isolated (test p q c k) x := by
  have off : Off p x := hz.1.1.1
  obtain ⟨r,_,eq⟩ := hz.1.2
  refine ⟨(zeros off nz).mpr ⟨⟨r,eq⟩,hz.1.1.2⟩,?_⟩
  filter_upwards [hz.2,HeightApolloniusFormulaDiff.near off] with y hy live hit
  exact (zeros live nz |>.mp hit).elim hy

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRaySystem
