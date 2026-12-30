import Max.Hypotheses.PolyMax.Bidegree.Kernel
import Max.Hypotheses.PolyMax.Bidegree.Signature.Kernel

/-! # One deformation for the rank and both signs -/

namespace Max.Hypotheses.PolyMax.Bidegree.Signature

open Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Filter Topology

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {D : α ⊕ β → Degree} {H : Form α β} {e : Degree}
    {F U W : Point α β → α ⊕ β → ℝ}

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem rows (degF : ∀ i, (fun z => F z i) ∈ level α β (D i))
    (degU : ∀ i, (fun z => U z i) ∈ level α β (D i))
    (degW : ∀ i, (fun z => W z i) ∈ level α β (D i)) (t : ℝ) :
    ∀ i, (fun z => (F z + t • U z + t^2 • W z) i) ∈ level α β (D i) :=
  fun i => (level α β (D i)).add_mem
    ((level α β (D i)).add_mem (degF i) ((level α β (D i)).smul_mem t (degU i)))
    ((level α β (D i)).smul_mem (t^2) (degW i))

private theorem matrix (degF : ∀ i, (fun z => F z i) ∈ level α β (D i))
    (degU : ∀ i, (fun z => U z i) ∈ level α β (D i))
    (degW : ∀ i, (fun z => W z i) ∈ level α β (D i))
    (t : ℝ) (x : Point α β) :
    jacobian (fun z => F z + t • U z + t^2 • W z) x =
      jacobian F x + t • jacobian U x + t^2 • jacobian W x := by
  have diff {L : Point α β → α ⊕ β → ℝ} (deg : ∀ i, (fun z => L z i) ∈ level α β (D i)) :
      DifferentiableAt ℝ L x :=
    differentiableAt_pi.mpr fun i => ((smooth (deg i)).differentiable one_ne_zero) x
  have a := diff degF
  have b := diff degU
  have c := diff degW
  ext i j
  change jacobian (F + t • U + t^2 • W) x i j = _
  rw [jacobian_apply,fderiv_add (a.add (b.const_smul t)) (c.const_smul (t^2)),
    fderiv_add a (b.const_smul t),fderiv_const_smul b,fderiv_const_smul c]
  rfl

open Polynomial in
private theorem polynomial (a : ℝ) (A B C' : Matrix (α ⊕ β) (α ⊕ β) ℝ) :
    ∃ p : Polynomial ℝ, ∀ t : ℝ, ((1-t)*a+t) * (A + t • B + t^2 • C').det = p.eval t := by
  let Q := Matrix.of fun i j => C (A i j) + X * C (B i j) + X^2 * C (C' i j)
  refine ⟨((1-X)*C a + X)*Q.det,fun t => ?_⟩
  have eq : (evalRingHom t).mapMatrix Q = A + t • B + t^2 • C' := by
    ext i j
    change Polynomial.eval t (C _ + X * C _ + X^2 * C _) = _
    simp
    ring
  have det : Polynomial.eval t Q.det = (A + t • B + t^2 • C').det :=
    ((evalRingHom t).map_det Q).trans (congrArg Matrix.det eq)
  rw [Polynomial.eval_mul,det]
  simp

/-- Interpolate the weight toward one. The same kernel witnesses the
diagonal identity for every parameter and is polynomial in the parameter
at every pair of grid nodes. -/
theorem family (degF : ∀ i, (fun z => F z i) ∈ level α β (D i))
    (degU : ∀ i, (fun z => U z i) ∈ level α β (D i))
    (degW : ∀ i, (fun z => W z i) ∈ level α β (D i)) (degH : H ∈ level α β e) :
    let L := fun (t : ℝ) z => F z + t • U z + t^2 • W z
    ∃ K : ℝ → Kernel α β,
      (∀ x y, ∃ p : Polynomial ℝ, ∀ t, K t x y = p.eval t) ∧
      (∀ t, PairBound (Fintype.card α,Fintype.card β) (e + ∑ i, D i) (K t)) ∧
      (∀ t x y, L t x = 0 → L t y = 0 → x ≠ y → K t x y = 0) ∧
      ∀ t x, K t x x = ((1-t)*H x+t) * (jacobian (L t) x).det := by
  intro L
  obtain ⟨A,a,a',ha⟩ := divided (F := F) degF
  obtain ⟨B,b,b',hb⟩ := divided (F := U) degU
  obtain ⟨C,c,c',hc⟩ := divided (F := W) degW
  let R := fun (t : ℝ) x y => A x y + t • B x y + t^2 • C x y
  refine ⟨fun t x y => ((1-t)*H x+t) * (R t x y).det,fun _ _ => polynomial _ _ _ _,?_,?_,?_⟩
  · intro t
    have hh : (fun z => (1-t)*H z+t) ∈ level α β e :=
      (level α β e).add_mem ((level α β e).smul_mem (1-t) degH) (constant t e)
    have w : PairBound 0 e (fun u (_ : Point α β) => (1-t)*H u+t) := by
      simpa only [Pi.one_apply,mul_one] using
        PairBound.pure (cost := 0) (total := e) hh (one 0) (by simp)
    have hr (i j) : PairBound (varDegree j) (D i) (fun u v => R t u v i j) :=
      ((ha i j).add ((hb i j).smul t)).add ((hc i j).smul (t^2))
    have prod := w.mul (PairBound.det hr)
    rw [zero_add,sum_varDegree] at prod
    exact prod
  · intro t x y hx hy ne
    refine mul_eq_zero_of_right _ (by_contra fun hn => ne (coord_ext ?_))
    let v (j : α ⊕ β) := coord j x - coord j y
    have eq : (R t x y).mulVec v = 0 := by
      unfold R
      rw [Matrix.add_mulVec,Matrix.add_mulVec,
        Matrix.smul_mulVec,Matrix.smul_mulVec]
      ext i
      change (∑ j, A x y i j * (coord j x - coord j y)) +
        t * (∑ j, B x y i j * (coord j x - coord j y)) +
        t^2 * (∑ j, C x y i j * (coord j x - coord j y)) = 0
      rw [a,b,c]
      have h : L t x i - L t y i = 0 := by rw [hx,hy]; exact sub_self _
      simp only [L,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h
      linarith only [h]
    exact fun i => sub_eq_zero.mp (congrFun (Matrix.eq_zero_of_mulVec_eq_zero hn eq) i)
  intro t x
  simp only [R,a',b',c',L,matrix degF degU degW]

end
end Max.Hypotheses.PolyMax.Bidegree.Signature
