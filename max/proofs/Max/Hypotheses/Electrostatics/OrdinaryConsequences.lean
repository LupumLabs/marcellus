import Max.Hypotheses.Electrostatics.MirrorSupport
import Max.Hypotheses.Electrostatics.Ordinary
import Max.Hypotheses.Electrostatics.SevenZero
import Mathlib.Topology.Separation.Connected

/-! # Transferring exceptional bounds to all equilibria

Finitely many extra points preserve infinitude on any prescribed set.
On a connected set of equilibria the potential and the weight sum are
both constant. If the set contains two distinct points, the weight sum
must vanish everywhere on it.
-/

namespace Max.Hypotheses.Electrostatics.Ordinary

open Kelvin

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {S : Set V}

theorem infinite_iff (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (S : Set V) :
    {x | x ∈ S ∧ Equilibrium p q x}.Infinite ↔ {x | x ∈ S ∧ Exceptional p q x}.Infinite := by
  constructor
  · intro inf
    apply (inf.sdiff (finite_nonexceptional hp hq)).mono
    rintro x ⟨⟨hx, he⟩, out⟩
    exact ⟨hx, he, by_contra fun h => out ⟨he, h⟩⟩
  exact fun inf => inf.mono fun _ h => ⟨h.1, h.2.1⟩

theorem infinite_all_iff (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    {x | Equilibrium p q x}.Infinite ↔ {x | Exceptional p q x}.Infinite := by
  simpa using infinite_iff hp hq Set.univ

theorem finite_same_sign [Nonempty ι] (hp : Function.Injective p)
    (sign : (∀ i, 0 < q i) ∨ (∀ i, q i < 0)) : {x | Equilibrium p q x}.Finite := by
  have hq (i) : q i ≠ 0 := sign.elim (fun h => (h i).ne') (fun h => (h i).ne)
  apply (finite_nonexceptional hp hq).subset
  intro x hx
  change Equilibrium p q x at hx
  refine ⟨hx, ?_⟩
  rcases sign with h | h
  · exact fun hz => not_exceptional_of_pos h x ⟨hx, hz⟩
  exact (Finset.sum_neg (fun i _ => div_neg_of_neg_of_pos (h i)
    (pow_pos (dist_pos.mpr (hx.1 i)) 3)) Finset.univ_nonempty).ne

omit [InnerProductSpace ℝ V] in
private theorem constant_image (hc : IsPreconnected S) {f : V → ℝ} (h : ContinuousOn f S)
    (fin : (f '' S).Finite) : (f '' S).Subsingleton :=
  Set.not_nontrivial_iff.mp fun many => (hc.image f h).infinite_of_nontrivial many fin

/-- No parametrization or regularity is needed. -/
theorem connected (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (hc : IsPreconnected S) (many : S.Nontrivial) (he : ∀ x ∈ S, Equilibrium p q x) :
    ∃ C, ∀ x ∈ S, Exceptional p q x ∧ potential p q x = C := by
  let f (x) := ∑ i, weight p q x i
  have cf : ContinuousOn f S := by
    apply continuousOn_finsetSum
    intro i _
    exact continuousOn_const.div ((continuous_id.dist continuous_const).pow 3).continuousOn
      (fun x hx => pow_ne_zero 3 (dist_ne_zero.mpr ((he x hx).1 i)))
  have cu : ContinuousOn (potential p q) S := by
    apply continuousOn_finsetSum
    intro i _
    exact continuousOn_const.div (continuous_id.dist continuous_const).continuousOn
      (fun x hx => dist_ne_zero.mpr ((he x hx).1 i))
  have ff : (f '' S).Finite := by
    apply (((finite_nonexceptional hp hq).image f).insert 0).subset
    rintro _ ⟨x, hx, rfl⟩
    by_cases hz : f x = 0
    · exact Or.inl hz
    exact Or.inr ⟨x, ⟨he x hx, hz⟩, rfl⟩
  have fu : (potential p q '' S).Finite :=
    (finite_critical_values p q).subset (Set.image_mono he)
  obtain ⟨x, hx, ex⟩ := ((infinite_iff hp hq S).mp
    ((hc.infinite_of_nontrivial many).mono fun y hy => ⟨hy, he y hy⟩)).nonempty
  refine ⟨potential p q x, fun y hy => ⟨⟨he y hy, ?_⟩, ?_⟩⟩
  · exact (constant_image hc cf ff ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩).trans ex.2
  exact constant_image hc cu fu ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩

section Minimum

open MirrorArc MirrorArc.Example
attribute [local simp] Matrix.cons_val_two

/-- Six sites are necessary and sufficient in full affine dimension three. -/
theorem minimum :
    IsLeast {n : ℕ | ∃ (ι : Type) (_ : Fintype ι) (p : ι → Point) (q : ι → ℝ),
      Fintype.card ι = n ∧ Function.Injective p ∧ (∀ i, q i ≠ 0) ∧
      affineSpan ℝ (Set.range p) = ⊤ ∧ Set.Infinite {u | Equilibrium p q u}} 6 := by
  constructor
  · have pos (i) : 0 < z i := by fin_cases i <;> norm_num [z]
    have area : (x 1 - x 0) * (y 2 - y 0) ≠ (x 2 - x 0) * (y 1 - y 0) := by norm_num [x, y]
    obtain ⟨inj, span, unit⟩ := support x y z pos area
    have inf := MirrorArc.infinite x y z pos (by norm_num [z])
      (by intro i; fin_cases i <;> norm_num [x, y, z]) area
    refine ⟨Fin 3 ⊕ Fin 3, inferInstance, _, signs, by simp, inj, ?_, span,
      inf.mono fun _ h => h.1⟩
    intro i h
    simpa [h] using unit i
  · rintro _ ⟨ι, inst, p, q, rfl, hp, hq, span, inf⟩
    exact lower_bound hp hq span ((infinite_all_iff hp hq).mp inf)

end Minimum

theorem line (hS : IsLine S) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (inf : {x | x ∈ S ∧ Equilibrium p q x}.Infinite) :
    ∀ x ∈ S, Exceptional p q x ∧ potential p q x = 0 :=
  hS.whole hp hq ((infinite_iff hp hq S).mp inf)

theorem circle (hS : IsCircle S) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (inf : {x | x ∈ S ∧ Equilibrium p q x}.Infinite) :
    ∀ x ∈ S, Exceptional p q x :=
  hS.whole hp hq ((infinite_iff hp hq S).mp inf)

theorem eight_le (shape : IsLine S ∨ IsCircle S) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (span : affineSpan ℝ (Set.range p) = ⊤)
    (inf : {x | x ∈ S ∧ Equilibrium p q x}.Infinite) : 8 ≤ Fintype.card ι := by
  have hits := (infinite_iff hp hq S).mp inf
  exact shape.elim (fun h => h.eight_le hp hq span hits) (fun h => h.eight_le hp hq span hits)

/-- A single nonzero value on the circle suffices. -/
theorem eleven_le (hS : IsCircle S) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (span : affineSpan ℝ (Set.range p) = ⊤)
    (inf : {x | x ∈ S ∧ Equilibrium p q x}.Infinite)
    {x : V} (hx : x ∈ S) (nz : potential p q x ≠ 0) : 11 ≤ Fintype.card ι :=
  hS.eleven_le hp hq span ((infinite_iff hp hq S).mp inf) (circle hS hp hq inf x hx) nz

variable [FiniteDimensional ℝ V]

theorem seven_cospherical (size : Fintype.card ι = 7)
    (dim : Module.finrank ℝ V = 3) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (span : affineSpan ℝ (Set.range p) = ⊤) {c : V} (hc : Center p c) :
    {x | Equilibrium p q x}.Finite := by
  rw [← Set.not_infinite, infinite_all_iff hp hq]
  exact (seven_cospherical_finite size dim hp hq span hc).not_infinite

theorem seven_zero (size : Fintype.card ι = 7)
    (dim : Module.finrank ℝ V = 3) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (span : affineSpan ℝ (Set.range p) = ⊤) :
    {x | Equilibrium p q x ∧ potential p q x = 0}.Finite := by
  rw [← Set.not_infinite]
  intro inf
  apply (seven_zero_finite size dim hp hq span).not_infinite
  exact ((infinite_iff hp hq {x | potential p q x = 0}).mp
    (inf.mono fun _ h => h.symm)).mono fun _ h => h.symm

theorem seven_connected (size : Fintype.card ι = 7)
    (dim : Module.finrank ℝ V = 3) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (span : affineSpan ℝ (Set.range p) = ⊤) (hc : IsPreconnected S) (many : S.Nontrivial)
    (he : ∀ x ∈ S, Equilibrium p q x) :
    ∃ C, C ≠ 0 ∧ ∀ x ∈ S, Exceptional p q x ∧ potential p q x = C := by
  obtain ⟨C, h⟩ := connected hp hq hc many he
  refine ⟨C, ?_, h⟩
  rintro rfl
  exact hc.infinite_of_nontrivial many ((seven_zero_finite size dim hp hq span).subset h)

end
end Max.Hypotheses.Electrostatics.Ordinary
