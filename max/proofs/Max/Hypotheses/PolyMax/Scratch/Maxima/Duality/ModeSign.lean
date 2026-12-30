import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeBasis
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeMatrix

/-! # A determinant criterion on six positions

Supply two observations, two marks and two test positions. Compute the
determinant of the eight corner columns followed by the two source columns.
If nonzero, replace each of the last two columns in turn by the paired
round target. At least one replacement must have opposite sign to the
original determinant. This is equivalent to S1. No strengths, coefficients,
dual variables or quantifiers over the continuum of sources remain in a
single test. Rational input positions with rational distances suffice.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeSign

open Jet Rank Cone Exclusion DependExact DependGeneric DependGrid DependOpen
open ConverseSigned ModeCone ModeMatrix Module

set_option autoImplicit false
noncomputable section

variable {a b x y : V} {p : Fin 2 → V}

def columns (a b x y : V) (p : Fin 2 → V) : I → Two :=
  Sum.elim (rows x y a b) (fun i => source x y (p i))

/-- Invertibility of the matrix built from an independent projected pair. -/
theorem independent (h : Full a b x y)
    (li : LinearIndependent ℝ (fun i => reduce a b x y (source x y (p i)))) :
    LinearIndependent ℝ (columns a b x y p) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c eq i
  rw [Fintype.sum_sum_type] at eq
  let T := reduce a b x y
  have zero (j : Fin 8) : T (columns a b x y p (.inl j)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Set.mem_range_self j))
  have hq := congrArg T eq
  simp only [map_add,map_sum,map_smul,zero,smul_zero,Finset.sum_const_zero,zero_add,map_zero] at hq
  have r := Fintype.linearIndependent_iff.mp li (fun j => c (.inr j)) hq
  rcases i with j | j
  · simp only [r,zero_smul,Finset.sum_const_zero,add_zero] at eq
    exact Fintype.linearIndependent_iff.mp h (fun j => c (.inl j)) eq j
  exact r j

/-- A failed sign test is an obstruction to a certificate at the given points. -/
theorem fails (ab : a ≠ b) (opp : Opposite a b x y)
    (away : ∀ i, p i ≠ x ∧ p i ≠ y)
    (bad : Bad (columns a b x y p) ModeExact.target) : Failure a b x y := by
  refine ⟨ab,opp,?_⟩
  rintro ⟨L,cert⟩
  obtain ⟨c,pos,eq⟩ := solution bad
  rw [Fintype.sum_sum_type] at eq
  apply impossible (p := p) (w := fun i => c (.inr i)) (s := Finset.univ) opp cert
    (fun i _ => away i) (fun i _ => pos i) (J := ModeExact.target)
    (dominant_of_max max_round) (dominant_of_max max_round)
  exact (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
    ⟨fun j => c (.inl j),eq_sub_iff_add_eq.mpr eq⟩

/-- At full rank a failure always gives a bad determinant. The two positive
columns are independent in the quotient even when one coefficient vanishes. -/
theorem witness (f : Failure a b x y) (hf : Full a b x y)
    (hx : Grid x) (hy : Grid y) (ha : Good x y a) (hb : Good x y b) :
    ∃ p : Fin 2 → V, (∀ i, p i ≠ x ∧ p i ≠ y ∧ Good x y (p i)) ∧
      Bad (columns a b x y p) ModeExact.target := by
  letI : IsClosed ((corner x y a b) : Set Two) := (corner x y a b).closed_of_finiteDimensional
  obtain ⟨z,w,li,pos,e⟩ := ModeBasis.pair (dimension hf)
    (ConverseCone.universal _ (total f hx hy ha hb)) (reduce a b x y ModeExact.target)
  let p := fun i => (z i).val.val
  have mem : ModeExact.target - ∑ i, w i • source x y (p i) ∈ corner x y a b := by
    apply (Submodule.Quotient.eq _).mp
    change reduce a b x y ModeExact.target = reduce a b x y _
    rw [map_sum]
    simp only [map_smul]
    exact e.symm
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp mem
  refine ⟨p,fun i => ⟨(z i).val.property.1,(z i).val.property.2,(z i).property⟩,?_⟩
  apply bad_of_solution (c := Sum.elim c w) (independent hf li) _ pos
  rw [Fintype.sum_sum_type]
  exact eq_sub_iff_add_eq.mp hc

/-- The open three-determinant sign condition on six rational positions. -/
def Signs : Prop :=
  ∀ a b x y : V, a ≠ b → Opposite a b x y → Grid x → Grid y → Good x y a → Good x y b →
    ∀ p : Fin 2 → V, (∀ i, p i ≠ x ∧ p i ≠ y ∧ Good x y (p i)) →
      ¬Bad (columns a b x y p) ModeExact.target

theorem sign_iff : Separates ↔ Signs := by
  constructor
  · intro h a b x y ab opp _ _ _ _ p off bad
    exact (fails ab opp (fun i => ⟨(off i).1,(off i).2.1⟩) bad).fail (h _ _ _ _ ab opp)
  intro h
  by_contra no
  obtain ⟨a,b,x,y,f,hx,hy,ha,hb,hf⟩ := DependStable.rational_full no
  obtain ⟨p,off,det⟩ := witness f hf hx hy ha hb
  exact h a b x y f.ne f.opp hx hy ha hb p off det

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeSign
