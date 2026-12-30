import Max.Hypotheses.PolyMax.Sheet.Monic.Degree
import Max.Hypotheses.PolyMax.Sheet.Monic.Graph

/-! # Clearing a polynomial on the relative lift

Every original factor of ratio degree one is replaced by a numerator.
The identity also holds where the common product vanishes.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Monic

open Bidegree (Degree linear left right)
open scoped Pointwise

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {j : Fin n} {p : Fin n → Space} {E : Finset (Fin n)} {t : ℝ}
    {d e : Degree} {a b : ℕ} {f g : Relative.Point j → ℝ}

private def Cleared (p : Fin n → Space) (E : Finset (Fin n)) (t : ℝ)
    (d : Degree) (b : ℕ) (f : Relative.Point j → ℝ) : Prop :=
  ∃ g ∈ block j E d, ∀ z, g (encode p j E t z) = product p t (encode p j E t z)^b * f z

private theorem Cleared.add (hf : Cleared p E t d b f) (hg : Cleared p E t d b g) :
    Cleared p E t d b (f+g) := by
  obtain ⟨F,hF,eqF⟩ := hf
  obtain ⟨G,hG,eqG⟩ := hg
  exact ⟨_, (block j E d).add_mem hF hG, fun z => by
    rw [Pi.add_apply,eqF,eqG,Pi.add_apply,mul_add]⟩

private theorem Cleared.smul (c : ℝ) (hf : Cleared p E t d b f) :
    Cleared p E t d b (c • f) := by
  obtain ⟨F,hF,eqF⟩ := hf
  exact ⟨_, (block j E d).smul_mem c hF, fun z => by
    rw [Pi.smul_apply,eqF,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]⟩

private theorem Cleared.mul (hf : Cleared p E t d a f) (hg : Cleared p E t e b g) :
    Cleared p E t (d+e) (a+b) (f*g) := by
  obtain ⟨F,hF,eqF⟩ := hf
  obtain ⟨G,hG,eqG⟩ := hg
  exact ⟨_, Bidegree.mul hF hG, fun z => by
    rw [Pi.mul_apply,eqF,eqG,Pi.mul_apply,pow_add,mul_mul_mul_comm]⟩

private theorem cleared_linear {ι : Type} {x : ι → Relative.Point j → ℝ}
    (one : Cleared p E t d b (1 : Relative.Point j → ℝ))
    (vars : ∀ i, Cleared p E t d b (x i)) (hf : f ∈ linear x) : Cleared p E t d b f := by
  obtain ⟨c,hc,g,hg,rfl⟩ := Submodule.mem_sup.mp hf
  obtain ⟨u,rfl⟩ := Submodule.mem_span_singleton.mp
    (show c ∈ Submodule.span ℝ {(1 : Relative.Point j → ℝ)} by rwa [← Submodule.one_eq_span])
  refine (one.smul u).add ?_
  clear hf
  induction hg using Submodule.span_induction with
  | mem _ h => obtain ⟨i,rfl⟩ := h; exact vars i
  | zero => simpa using one.smul 0
  | add _ _ _ _ hx hy => exact hx.add hy
  | smul u _ _ h => exact h.smul u

private theorem cleared_power {ι : Type} {x : ι → Relative.Point j → ℝ}
    (one : Cleared p E t d b (1 : Relative.Point j → ℝ))
    (vars : ∀ i, Cleared p E t d b (x i)) (k : ℕ) (hf : f ∈ linear x ^ k) :
    Cleared p E t (k • d) (k*b) f := by
  induction k generalizing f with
  | zero =>
    rw [pow_zero,Submodule.one_eq_span] at hf
    obtain ⟨u,rfl⟩ := Submodule.mem_span_singleton.mp hf
    rw [Nat.zero_mul]
    exact Cleared.smul u ⟨_,Bidegree.one _,fun z => by simp⟩
  | succ k ih =>
    rw [pow_succ] at hf
    rw [succ_nsmul,Nat.succ_mul]
    refine Submodule.mul_induction_on hf ?_ fun _ _ u v => u.add v
    exact fun _ hu _ hv => (ih hu).mul (cleared_linear one vars hv)

/-- A polynomial on the old variables transfers after multiplication
by one common product for each allowed ratio degree. -/
theorem transport {f : Relative.Point j → ℝ} {a b : ℕ} (p : Fin n → Space)
    (E : Finset (Fin n)) (t : ℝ)
    (hf : f ∈ Bidegree.level Relative.Spatial (Relative.Ratio j) (a,b)) :
    ∃ g ∈ block j E (a + b * Fintype.card (Ref j E), b), ∀ z : Relative.Point j,
      g (encode p j E t z) = product p t (encode p j E t z)^b * f z := by
  let r := Fintype.card (Ref j E)
  have lx : Cleared p E t (1,0) 0 (1 : Relative.Point j → ℝ) :=
    ⟨_,Bidegree.one _,fun z => by simp⟩
  have vx (i : Relative.Spatial) :
      Cleared p E t (1,0) 0 (left i : Relative.Point j → ℝ) :=
    ⟨_,Bidegree.left_mem (α := X j E) (.inl i),fun z => by simp [left,encode]⟩
  have ly : Cleared p E t (r,1) 1 (1 : Relative.Point j → ℝ) :=
    ⟨_,Bidegree.mono (a := (r,0)) (b := (r,1)) ⟨le_rfl,Nat.zero_le _⟩
      (product_mem (j := j) (E := E) (p := p) (t := t)),fun z => by simp⟩
  have vy (i : Relative.Ratio j) :
      Cleared p E t (r,1) 1 (right i : Relative.Point j → ℝ) := by
    refine ⟨_,numerator_mem (p := p) (t := t) i.val,fun z => ?_⟩
    simp only [numerator_encode,pow_one,Relative.v,dif_neg i.property]
    rfl
  change Cleared p E t (a+b*r,b) b f
  refine Submodule.mul_induction_on hf ?_ fun _ _ u v => u.add v
  intro u hu v hv
  have res := (cleared_power lx vx a hu).mul (cleared_power ly vy b hv)
  have d : a • ((1,0) : Degree) + b • ((r,1) : Degree) = (a+b*r,b) := by ext <;> simp
  simpa only [d,Nat.mul_zero,Nat.mul_one,Nat.zero_add] using res

end
end Max.Hypotheses.PolyMax.Sheet.Monic
