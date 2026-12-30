import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCompare

/-! # A finite list for a normalized approximation to the physical field

The approximation is P with an error G times E. It is the derivative
of E that must be controlled in the fixed test coordinates. Include
the scalar reading εG/P₀ as well as the two angular readings. This
keeps the change in the denominator even if its logarithmic derivative
in ordinary coordinates is very large.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointApprox

open Electrostatics JointProbe JointCompare MvPolynomial Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {ε : ℝ} {U V : JointProbe.Quotient}

structure Model (ι : Type) where
  P : Fin 3 → JointProbe.Quotient
  G : JointProbe.Quotient
  test : ι → JointProbe.Quotient

def Low (A : Model ι) (d : ℕ) :=
  (∀ i, JointProbe.Low (A.P i) d) ∧ JointProbe.Low A.G d ∧ ∀ j, JointProbe.Low (A.test j) d

structure Fits (A : Model ι) (ε : ℝ) (p : Fin n → Space) (q : Fin n → ℝ)
    (x : Space) (E : Fin 3 → Space → ℝ) : Prop where
  source : ∀ i, read (A.P i).den x ≠ 0
  scale : read A.G.den x ≠ 0
  tests : Active A.test x
  pos : 0 < ratio A.G x
  identity : ∀ i, ∀ᶠ z in 𝓝 x, field p q z i = ratio (A.P i) z + ratio A.G z * E i z
  smooth : ∀ i, DifferentiableAt ℝ (E i) x
  error : ∀ i, |E i x| ≤ ε
  bound : ∀ i v, |fderiv ℝ (E i) x v| ≤ ε * ∑ j, |fderiv ℝ (ratio (A.test j)) x v|

def divide (c : ℝ) (U V : JointProbe.Quotient) : JointProbe.Quotient :=
  ⟨C c * U.num * V.den,U.den * V.num⟩

theorem evaluate (c : ℝ) (U V : JointProbe.Quotient) (x : Space) :
    ratio (divide c U V) x = c * ratio U x / ratio V x := by
  simp only [ratio,JointProbe.read,divide,map_mul,eval_C,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem legal (c : ℝ) (u : read U.den x ≠ 0) (v : ratio V x ≠ 0) :
    read (divide c U V).den x ≠ 0 := by
  have nv : read V.num x ≠ 0 := fun h => v (by rw [ratio,h,zero_div])
  simpa only [JointProbe.read,divide,map_mul] using mul_ne_zero u nv

theorem degree (c : ℝ) (u : JointProbe.Low U d) (v : JointProbe.Low V d) :
    JointProbe.Low (divide c U V) (d+d) := by
  refine ⟨(totalDegree_mul ..).trans (Nat.add_le_add ?_ v.2),
    (totalDegree_mul ..).trans (Nat.add_le_add u.2 v.1)⟩
  exact (totalDegree_mul ..).trans (by rw [totalDegree_C,zero_add]; exact u.1)

def head (A : Model ι) (ε : ℝ) (i : Fin 3) :=
  if i = 0 then divide ε A.G (A.P 0) else divide 1 (A.P i) (A.P 0)

def menu (A : Model ι) (ε : ℝ) := Sum.elim (head A ε) A.test

omit [Fintype ι] in
theorem cost {A : Model ι} (h : Low A d) (ε : ℝ) (j : Fin 3 ⊕ ι) :
    JointProbe.Low (menu A ε j) (d+d) := by
  rcases j with i|k
  · change JointProbe.Low (head _ _ _) _
    unfold head
    split
    · exact degree _ h.2.1 (h.1 _)
    exact degree _ (h.1 _) (h.1 _)
  exact ⟨(h.2.2 k).1.trans (Nat.le_add_right ..),(h.2.2 k).2.trans (Nat.le_add_right ..)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointApprox
