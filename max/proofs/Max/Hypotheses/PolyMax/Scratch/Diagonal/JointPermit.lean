import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRouteCell
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRows

/-! # Pay once for endpoints and crossings on a common set of starts

Use half the allowance for singular endpoints, then half for regular
routes. Each singular location costs at most two starts. Every regular
crossing costs at most one. The old total loss n + 2J suffices even
if the regular heights are chosen after the assignment.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPermit

open Electrostatics RaySurface RayAngle JointUniversal JointRows JointRoute
open Set MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n d J : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {a : Plane}
  {G : Set Space} {T : Finset Space} {B : ℕ}

def Permit (p : Fin n → Space) (q : Fin n → ℝ) (G : Set Space) (d J : ℕ) (a : Plane) :=
  Serve p q G (J/2) a ∧ ¬∃ T : Finset Space, J/2 < (lost p q d a T).card

theorem cost (hq : ∀ i, q i ≠ 0)
    (base : (↑(J/2+1) : ℝ≥0∞) * volume {a ∈ RayBudget.square |
      ¬Serve p q G (J/2) a} ≤ B) (d : ℕ) :
    (↑(J+1) : ℝ≥0∞) * volume {a ∈ RayBudget.square | ¬Permit p q G d J a} ≤
      ↑(2 * (B + JointRoute.price n d)) := by
  let X := {a ∈ RayBudget.square | ¬Serve p q G (J/2) a}
  let Y := {a ∈ RayBudget.square | ∃ T : Finset Space, J/2 < (lost p q d a T).card}
  have sub : {a ∈ RayBudget.square | ¬Permit p q G d J a} ⊆ X ∪ Y := by
    rintro a ⟨ha,h⟩
    by_cases h' : Serve p q G (J/2) a
    · exact Or.inr ⟨ha,not_not.mp fun hn => h ⟨h',hn⟩⟩
    · exact Or.inl ⟨ha,h'⟩
  have h : (↑(J+1) : ℝ≥0∞) ≤ ↑(2*(J/2+1)) := Nat.cast_le.mpr (by omega)
  apply le_trans (mul_le_mul' h ((measure_mono sub).trans (measure_union_le X Y)))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add B,mul_assoc,mul_add (↑(J/2+1) : ℝ≥0∞)]
  exact mul_le_mul_right (add_le_add base (exception (p := p) hq d (J/2))) _

theorem place (perm : Permit p q G d J a) (reg : ∀ x ∈ T, Nondegenerate p q x) :
    ∃ U ⊆ T, ∃ g, T.card ≤ n + 2*J + U.card ∧ Placement p q a U g ∧
      (∀ x ∈ U, g x ∉ G) ∧ ∀ x ∈ U, stays p q d a x := by
  obtain ⟨V,sub,g,len,h,miss⟩ := JointRows.place perm.1 reg
  obtain ⟨U,uv,room,ok⟩ := JointRoute.restrict perm.2 V
  exact ⟨U,uv.trans sub,g,by omega,JointRows.restrict h uv,fun _ hx => miss _ (uv hx),ok⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPermit
