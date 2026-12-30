import Max.Hypotheses.PolyMax.MarkedSite.Resonance.Graph

/-! # Charge tests for lines and circles, in original coordinates -/

namespace Max.Hypotheses.PolyMax.MarkedSite

open Electrostatics Electrostatics.Kelvin Electrostatics.SevenSystem EuclideanGeometry Set

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ}
  {L : ℝ} {A : Finset ι} {B : Finset (Option ι)}

namespace Resonance

/-- A real charge test independent of every individual choice of sign.
Callers supply the four-site cardinality separately. -/
structure Quartet (p : ι → Space) (q : ι → ℝ) (A : Finset ι) : Prop where
  relation : ∃ b ∈ zeroRelations p, ∀ i, b i ≠ 0 ↔ i ∈ A
  cubic : ∀ b ∈ zeroRelations p, (∀ i, i ∉ A → b i = 0) → ∑ i, root (q i ^ 2 * b i) = 0

/-- Necessary conditions on a circle at any potential level. For a
four-site circle the complex balance reduces to the real quartet test. -/
structure Circle (p : ι → Space) (q : ι → ℝ) (A : Finset ι) : Prop where
  four : 4 ≤ A.card
  circle : Concyclic (p '' (A : Set ι))
  balance : ∃ w ∈ relations p, (∀ i, w i ≠ 0 ↔ i ∈ A) ∧
    ∃ z : ι → ℂ, (∀ i, z i ^ 3 = (q i : ℂ) ^ 2 * w i) ∧ ∑ i, z i = 0
  quartet : A.card = 4 → Quartet p q A

/-- A three-site line at nonzero level fixes the square of the level.
Callers supply the three-site cardinality separately. -/
structure Triple (p : ι → Space) (q : ι → ℝ) (L : ℝ) (A : Finset ι) : Prop where
  relation : ∃ b : ι → ℝ, Relation p b ∧ (∀ i, b i ≠ 0 ↔ i ∈ A) ∧ second p b ≠ 0
  cubic : ∀ b : ι → ℝ, Relation p b → (∀ i, i ∉ A → b i = 0) →
    (∑ i, root (q i ^ 2 * b i)) ^ 3 = L ^ 2 * second p b

/-- The square of the level is independent of the chosen relation. -/
theorem Triple.unique (h : Triple p q L A) {M : ℝ} (k : Triple p q M A) :
    L ^ 2 = M ^ 2 := by
  obtain ⟨b,hb,sup,ne⟩ := h.relation
  have sub (i) (out : i ∉ A) : b i = 0 := by_contra fun nz => out ((sup i).mp nz)
  exact mul_right_cancel₀ ne ((h.cubic _ hb sub).symm.trans (k.cubic _ hb sub))

theorem Section.triple (h : Section p q L B) (mark : none ∈ B)
    (size : B.eraseNone.card = 3) : Triple p q L B.eraseNone := by
  rw [Finset.card_eraseNone_of_mem mark] at size
  have card : B.card = 4 := by omega
  obtain ⟨b,hb,sup,ne⟩ := h.real_support card
  exact ⟨⟨b,hb,sup,ne.mpr mark⟩,fun b hb sub => h.cubic card b hb sub
    (fun miss => False.elim (miss mark))⟩

theorem Section.off (h : Section p q L B) (out : none ∉ B) : Circle p q B.eraseNone := by
  have size := Finset.card_eraseNone_of_not_mem out
  refine ⟨size.symm ▸ h.four,h.circle out,?_,fun card => ?_⟩
  · obtain ⟨w,hw,sup,z,cube,sum⟩ := h.balance
    have zero : w none = 0 := by_contra fun nz => out ((sup none).mp nz)
    have hz : z none = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 3)
      rw [cube,zero,mul_zero]
    refine ⟨w ∘ some,?_,fun i => (sup _).trans Finset.mem_eraseNone.symm,z ∘ some,
      fun i => cube (some i),?_⟩
    · constructor
      · refine ⟨hw.1.1,fun x => ?_⟩
        simpa only [Function.comp_apply,zero,Complex.zero_re,zero_add] using hw.1.2 x
      · refine ⟨hw.2.1,fun x => ?_⟩
        simpa only [Function.comp_apply,zero,Complex.zero_im,zero_add] using hw.2.2 x
    · rw [Fintype.sum_option,hz,zero_add] at sum
      exact sum
  have four := size.symm.trans card
  obtain ⟨b,hb,sup,mom⟩ := h.real_support four
  have zz : second p b = 0 := by_contra fun nz => out (mom.mp nz)
  refine ⟨⟨b,⟨mem_moments.mpr hb,fun x => (second_eq hb x).trans zz⟩,sup⟩,?_⟩
  intro u hu sub
  apply eq_zero_of_pow_eq_zero (n := 3)
  exact (h.cubic four u (mem_moments.mp hu.1) sub (fun _ => second_zero hu)).trans
    (by rw [second_zero hu,mul_zero])

/-- A line at infinity must cover all the sites on no compatible
circle. For exactly three points it also fixes the level up to sign. -/
theorem line_and_circles (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (ne : L ≠ 0) (inf : {x | Equilibrium p q x ∧ potential p q x = L}.Infinite) :
    ∃ A : Finset ι, 3 ≤ A.card ∧ Collinear ℝ (p '' (A : Set ι)) ∧
      (A.card = 3 → Triple p q L A) ∧ ∀ i ∉ A, ∃ C, i ∈ C ∧ Circle p q C := by
  obtain ⟨B,hB,mark,miss⟩ := (graph_cover hp hq ne inf).split none
  refine ⟨B.eraseNone,?_,hB.line mark,hB.triple mark,fun i hi => ?_⟩
  · rw [Finset.card_eraseNone_of_mem mark]
    have := hB.four
    omega
  obtain ⟨C,hC,hit,out⟩ := miss (some i) (mt Finset.mem_eraseNone.mpr hi)
  exact ⟨C.eraseNone,Finset.mem_eraseNone.mpr hit,hC.off out⟩

end Resonance

open Resonance

theorem ChargedRound.quartet (h : ChargedRound p q A) (hp : Function.Injective p)
    (size : A.card = 4) : Quartet p q A :=
  ⟨h.real_relation hp size,fun _ => h.cube_sum hp size⟩

/-- On a four-site maximal section, the real relation criterion
is both necessary and sufficient for complex charge compatibility.
It is only necessary for an infinite family of equilibria. -/
theorem charged_iff_quartet (hp : Function.Injective p) (size : A.card = 4)
    (shape : Round p A) (maximal : ∀ B, A ⊆ B → Round p B → B = A) :
    ChargedRound p q A ↔ Quartet p q A := by
  refine ⟨fun h => h.quartet hp size,fun h => ?_⟩
  obtain ⟨b,hb,sup⟩ := h.relation
  have sub (i) (out : i ∉ A) : b i = 0 := by_contra fun nz => out ((sup i).mp nz)
  refine ⟨size.ge,shape,maximal,_,complexify_real hb,fun i => by simp [sup i],
    fun i => (root (q i ^ 2 * b i) : ℂ),fun i => ?_,?_⟩
  · rw [← Complex.ofReal_pow,root_cube,Complex.ofReal_mul,Complex.ofReal_pow]
  rw [← Complex.ofReal_sum,h.cubic _ hb sub,Complex.ofReal_zero]

/-- At zero potential the real test applies equally to a line or a circle. -/
theorem zero_resonance (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (inf : {x | Equilibrium p q x ∧ potential p q x = 0}.Infinite) (j : ι) :
    ∃ A, j ∈ A ∧ ChargedRound p q A ∧ (A.card = 4 → Quartet p q A) := by
  obtain ⟨A,hA,hj⟩ := charged_round hp hq inf j
  exact ⟨A,hj,hA,hA.quartet hp⟩

end
end Max.Hypotheses.PolyMax.MarkedSite
