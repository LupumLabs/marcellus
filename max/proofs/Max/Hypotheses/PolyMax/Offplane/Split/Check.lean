import Max.Hypotheses.PolyMax.Offplane.Split.Derivatives
import Max.Hypotheses.PolyMax.Offplane.Split.Peak

/-! # A rational certificate for opposite planar maxima

The check uses two stationarity equations and the leading principal
minors of the negative planar Hessian at each observation. The sign,
metric and incidence conditions concern the same finite indexed family.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Split.Check

open Chart Derivatives Peak
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Point} {q r s : Fin n → ℚ} {x y : Point} {k l : Fin n}

def test (p : Fin n → Point) (q : Fin n → ℚ) (x : Point) (r : Fin n → ℚ) : Prop :=
  Lengths p x r ∧ gx p q x r = 0 ∧ gy p q x r = 0 ∧
    xx p q x r < 0 ∧ xy p q x r ^ 2 < xx p q x r * yy p q x r

private theorem binary {a b c u v : ℝ} (ha : a < 0) (det : b ^ 2 < a * c)
    (ne : u ≠ 0 ∨ v ≠ 0) : a * u ^ 2 + b * (2*u*v) + c * v ^ 2 < 0 := by
  by_cases h : v = 0
  · rw [h]
    have hn := ne.resolve_right (not_not.mpr h)
    simpa using mul_neg_of_neg_of_pos ha (sq_pos_of_ne_zero hn)
  have pos := mul_pos (sub_pos.mpr det) (sq_pos_of_ne_zero h)
  have id : a * (a * u ^ 2 + b * (2*u*v) + c * v ^ 2) =
      (a*u+b*v)^2 + (a*c-b^2)*v^2 := by ring
  exact neg_of_mul_pos_right ((add_pos_of_nonneg_of_pos (sq_nonneg _) pos).trans_eq id.symm)
    ha.le

theorem sound (h : test p q x r) :
    Maximum (sites p) (charges q) normal 0 (embed x) := by
  obtain ⟨distances,g,h,d,e⟩ := h
  refine maximum unit (fun i => flat (p i)) (flat x) (equilibrium distances g h) ?_
  intro u hu ne
  rw [hessian q distances hu]
  apply binary (by exact_mod_cast d) (by exact_mod_cast e)
  rw [vertical] at hu
  by_contra! z
  apply ne
  ext i
  fin_cases i
  exacts [z.1,z.2,hu]

def pair (p : Fin n → Point) (q : Fin n → ℚ) (k l : Fin n)
    (x y : Point) (r s : Fin n → ℚ) : Prop :=
  (∀ i j, p i = p j → i = j) ∧ k ≠ l ∧ q k < 0 ∧ q l < 0 ∧
  (∀ i, i ≠ k → i ≠ l → 0 < q i) ∧
  0 < Chart.side (p k) (p l) x ∧ Chart.side (p k) (p l) y < 0 ∧
    test p q x r ∧ test p q y s

/-- A physical realization with exactly two negative labels. The line
and its two strict sides are specified by a nonzero tangent vector. -/
structure SplitPair (P : Fin n → Space) (Q : Fin n → ℝ) (k l : Fin n)
    (v e X Y : Space) : Prop where
  inj : Function.Injective P
  distinct : k ≠ l
  first : Q k < 0
  second : Q l < 0
  rest : ∀ i, i ≠ k → i ≠ l → 0 < Q i
  unit : ‖v‖ = 1
  level : ∀ i, ⟪v,P i⟫ = 0
  tangent : ⟪v,e⟫ = 0
  perpendicular : ⟪e,P l - P k⟫ = 0
  nonzero : e ≠ 0
  above : 0 < ⟪e,X - P k⟫
  below : ⟪e,Y - P k⟫ < 0
  left : Maximum P Q v 0 X
  right : Maximum P Q v 0 Y

theorem verify (h : pair p q k l x y r s) :
    SplitPair (sites p) (charges q) k l normal (transverse (p k) (p l)) (embed x) (embed y) := by
  obtain ⟨inj,ne,a,b,pos,lx,ly,sx,sy⟩ := h
  have up : 0 < ⟪transverse (p k) (p l),embed x - embed (p k)⟫ := by
    rw [orientation]
    exact_mod_cast lx
  have dn : ⟪transverse (p k) (p l),embed y - embed (p k)⟫ < 0 := by
    rw [orientation]
    exact_mod_cast ly
  refine ⟨injective.comp (fun {_ _} => inj _ _),ne,?_,?_,?_,unit,fun i => flat (p i),
    flat _,perp _ _,?_,up,dn,sound sx,sound sy⟩
  · unfold charges
    exact_mod_cast a
  · unfold charges
    exact_mod_cast b
  · intro i ik il
    unfold charges
    exact_mod_cast pos i ik il
  exact fun eq => by simp [eq] at up

end
end Max.Hypotheses.PolyMax.Offplane.Split.Check
