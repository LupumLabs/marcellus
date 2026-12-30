import Max.Hypotheses.PolyMax.Bidegree.Complex.Extension
import Max.Hypotheses.PolyMax.Bidegree.Signature.Rank

/-! # The real grid evaluates complex polynomials

Extend each cardinal basis function to the complex space. Evaluating these
extensions gives a weight vector on the original real grid. By uniqueness of
extension, every row evaluates correctly, including products that fit the box.
-/

namespace Max.Hypotheses.PolyMax.Bidegree

open ComplexRoots Signature Module

set_option autoImplicit false

noncomputable section

namespace Complexification

variable {α β : Type} [Finite α] [Finite β] {h : Degree}

private theorem cardinal (G : Grid α β h) (i : G.I) :
    ∃ f ∈ level α β h, ∀ x, (f x : ℂ) = G.atom x i := by
  classical
  let f := (evalEquiv ℝ (level α β h)).symm (G.basis.coord i)
  have atNode (j) : f.val (G.node j) = if j = i then 1 else 0 := by
    rw [← G.apply]
    simp [f, Finsupp.single_apply, eq_comm]
  refine ⟨f.val, f.property, fun x => ?_⟩
  rw [← G.test_atom x f.property]
  simp [Grid.test, atNode, apply_ite Complex.ofReal]

/-- The evaluation vectors on the real grid extend polynomially to the
complex space, even if the grid has more coordinates than the argument. -/
theorem grid_extension (G : Grid α β h) :
    ∃ a : Vec (α ⊕ β) → G.Weight, (∀ i, CPoly (fun z => a z i)) ∧
      ∀ x, a (embed x) = G.atom x := by
  choose f hf eq using cardinal G
  choose p hp atReal using fun i => exists_extension (hf i)
  exact ⟨fun z i => p i z, hp, fun x => funext fun i => (atReal i x).trans (eq i x)⟩

variable {G : Grid α β h} {a : Vec (α ⊕ β) → G.Weight}

omit [Finite α] [Finite β] in
theorem test_extension (pol : ∀ i, CPoly (fun z => a z i))
    (atReal : ∀ x, a (embed x) = G.atom x) {f : Form α β} (hf : f ∈ level α β h)
    {p : Vec (α ⊕ β) → ℂ} (hp : CPoly p) (eq : ∀ x, p (embed x) = f x)
    (z : Vec (α ⊕ β)) : G.test (a z) f = p z := by
  have poly : CPoly (fun y => G.test (a y) f) :=
    CPoly.sum Finset.univ (u := fun i y => a y i * (f (G.node i) : ℂ))
      (fun i _ => (pol i).mul (CPoly.const _))
  exact congrFun (ext poly hp fun x => by rw [atReal, G.test_atom x hf, eq]) z

omit [Finite α] [Finite β] in
theorem character (pol : ∀ i, CPoly (fun z => a z i))
    (atReal : ∀ x, a (embed x) = G.atom x) (z : Vec (α ⊕ β)) :
    Character G (a z) where
  unit := test_extension pol atReal (one _) (CPoly.const 1) (by simp) z
  prod d e le f hf g hg := by
    obtain ⟨p, hp, ep⟩ := exists_extension hf
    obtain ⟨q, hq, eq⟩ := exists_extension hg
    rw [test_extension pol atReal (mono (left_le_add.trans le) hf) hp ep z,
        test_extension pol atReal (mono (right_le_add.trans le) hg) hq eq z]
    exact test_extension pol atReal (mono le (mul hf hg)) (hp.mul hq)
      (fun x => by simp [ep, eq]) z

omit [Finite α] [Finite β] in
theorem injective (pol : ∀ i, CPoly (fun z => a z i))
    (atReal : ∀ x, a (embed x) = G.atom x) (large : (1,1) ≤ h) : Function.Injective a := by
  have lo : ((1,0) : Degree) ≤ h := le_trans (by decide : ((1,0) : Degree) ≤ (1,1)) large
  have hi : ((0,1) : Degree) ≤ h := le_trans (by decide : ((0,1) : Degree) ≤ (1,1)) large
  intro z w eq
  funext j
  cases j with
  | inl i =>
    have eval := test_extension pol atReal (mono lo (left_mem i))
      (CPoly.coord (.inl i)) (fun _ => rfl)
    exact (eval z).symm.trans ((congrArg (fun b => G.test b (left i)) eq).trans (eval w))
  | inr i =>
    have eval := test_extension pol atReal (mono hi (right_mem i))
      (CPoly.coord (.inr i)) (fun _ => rfl)
    exact (eval z).symm.trans ((congrArg (fun b => G.test b (right i)) eq).trans (eval w))

end Complexification

open Complexification

/-- A sufficiently high real reduction bounds the number of complex zeros
of any polynomial extension. The zeros need only be distinct. -/
theorem Signature.Spans.complex_card {α β ι J : Type} [Finite α] [Finite β] [Fintype J]
    {D : ι → Degree} {F : Vec (α ⊕ β) → Vec ι} {f : Point α β → ι → ℝ}
    {z : J → Vec (α ⊕ β)} {h : Degree} {k : ℕ} (red : Spans D f h k)
    (deg : ∀ i, (fun x => f x i) ∈ level α β (D i)) (large : (1,1) ≤ h)
    (high : (Fintype.card J, Fintype.card J) ≤ h) (fits : ∀ i, D i ≤ h)
    (pol : ∀ i, CPoly (fun z => F z i)) (atReal : ∀ x i, F (embed x) i = f x i)
    (inj : Function.Injective z) (roots : ∀ j, F (z j) = 0) :
    Fintype.card J ≤ k := by
  obtain ⟨G⟩ := Grid.exists_grid α β h
  obtain ⟨a, ap, ae⟩ := grid_extension G
  refine red.card deg high le_rfl ((injective ap ae large).comp inj)
    (fun j => ⟨character ap ae _, fun i => ?_⟩)
  exact (test_extension ap ae (mono (fits i) (deg i)) (pol i) (fun x => atReal x i)
    (z j)).trans (congrFun (roots j) i)

end

end Max.Hypotheses.PolyMax.Bidegree
