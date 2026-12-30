import Max.Hypotheses.PolyMax.Bidegree.Level
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Continuous extensions in two homogeneous blocks -/

namespace Max.Hypotheses.PolyMax.Sheet.Proper

open Filter Topology Bidegree

set_option autoImplicit false
noncomputable section

open scoped Pointwise

variable {α β ι : Type}

abbrev Blocks (α β : Type) := (ℝ × (α → ℝ)) × (ℝ × (β → ℝ))

def chart (z : Point α β) (a b : ℝ) : Blocks α β :=
  ((a,a • z.1),(b,b • z.2))

/-- A form on the affine chart has a continuous extension of the
prescribed bidegree to the compactifying coordinates, even with both blocks at infinity. -/
def Extends (f : Form α β) (d : Degree) : Prop :=
  ∃ F : Blocks α β → ℝ, Continuous F ∧
    ∀ z a b, F (chart z a b) = a ^ d.1 * b ^ d.2 * f z

namespace Extends

variable {f g : Form α β} {d e : Degree}

theorem constant (c : ℝ) (d : Degree) : Extends (fun _ : Point α β => c) d :=
  ⟨fun x => x.1.1 ^ d.1 * x.2.1 ^ d.2 * c,by fun_prop,fun _ _ _ => rfl⟩

theorem add (hf : Extends f d) (hg : Extends g d) : Extends (f+g) d := by
  obtain ⟨F,cf,hF⟩ := hf
  obtain ⟨G,cg,hG⟩ := hg
  refine ⟨_,cf.add cg,fun z a b => ?_⟩
  simp only [hF,hG,Pi.add_apply,mul_add]

theorem smul (c : ℝ) (hf : Extends f d) : Extends (c • f) d := by
  obtain ⟨F,cf,hF⟩ := hf
  refine ⟨fun x => c * F x,continuous_const.mul cf,fun z a b => ?_⟩
  simp only [hF,Pi.smul_apply,smul_eq_mul]
  exact mul_left_comm _ _ _

theorem mul (hf : Extends f d) (hg : Extends g e) : Extends (f*g) (d+e) := by
  obtain ⟨F,cf,hF⟩ := hf
  obtain ⟨G,cg,hG⟩ := hg
  refine ⟨_,cf.mul cg,fun z a b => ?_⟩
  simp only [hF,hG,Pi.mul_apply,Prod.fst_add,Prod.snd_add,pow_add]
  ring

private theorem linear_form {x : ι → Form α β} (hx : ∀ i, Extends (x i) d)
    (f) (hf : f ∈ linear x) : Extends f d := by
  obtain ⟨c,hc,g,hg,rfl⟩ := Submodule.mem_sup.mp hf
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp
    (show c ∈ Submodule.span ℝ {(1 : Form α β)} by rwa [← Submodule.one_eq_span])
  refine add (constant (a • (1 : ℝ)) d) ?_
  clear hf
  induction hg using Submodule.span_induction with
  | mem _ h => obtain ⟨i,rfl⟩ := h; exact hx i
  | zero => exact constant 0 d
  | add _ _ _ _ ha hb => exact ha.add hb
  | smul a _ _ h => exact h.smul a

private theorem power {x : ι → Form α β} (hx : ∀ i, Extends (x i) d)
    (n : ℕ) (f) (hf : f ∈ (linear x)^n) : Extends f (n • d) := by
  induction n generalizing f with
  | zero =>
    rw [pow_zero,Submodule.one_eq_span] at hf
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hf
    exact constant (a • (1 : ℝ)) _
  | succ n ih =>
    rw [pow_succ] at hf
    rw [succ_nsmul]
    refine Submodule.mul_induction_on hf ?_ fun _ _ a b => a.add b
    exact fun _ ha _ hb => (ih _ ha).mul (linear_form hx _ hb)

theorem of_level (hf : f ∈ level α β d) : Extends f d := by
  have l (i) : Extends (left i : Form α β) (1,0) := by
    refine ⟨fun x => x.1.2 i,by fun_prop,fun z a b => ?_⟩
    simp [chart,left]
  have r (i) : Extends (right i : Form α β) (0,1) := by
    refine ⟨fun x => x.2.2 i,by fun_prop,fun z a b => ?_⟩
    simp [chart,right]
  refine Submodule.mul_induction_on hf ?_ fun _ _ a b => a.add b
  intro g hg h hh
  have e : d.1 • ((1,0) : Degree) + d.2 • ((0,1) : Degree) = d := by ext <;> simp
  exact e ▸ (power l d.1 g hg).mul (power r d.2 h hh)

end Extends

end
end Max.Hypotheses.PolyMax.Sheet.Proper
