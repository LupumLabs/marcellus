import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeGrid

/-! # A six-point rational alternative for S1

The marked sites and observations are the first four positions. At most two
additional sites have positive strengths. The remaining unknowns are the eight
signed corner coefficients. This is a test in the jet space, not a claim that
two physical positive sites would suffice for the original problem.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeExact

open Jet Rank Cone Exclusion DependGrid DependOpen DependGeneric DependExact
open ConverseSigned DependWeights ModeCone ModeGrid Finset Module

set_option autoImplicit false
noncomputable section

variable {a b x y : V} {s : Finset (Site x y)}

def joint (a b x y : V) (s : Finset (Site x y)) : (Fin 8 ⊕ ↥s) → Two :=
  Sum.elim (rows x y a b) (fun z => atomAt z.val)

/-- Projecting away the first block proves independence of the joint family. -/
theorem independent (hf : Full a b x y) (h : LinearIndepOn ℝ (project a b x y) s) :
    LinearIndependent ℝ (joint a b x y s) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c eq i
  rw [Fintype.sum_sum_type] at eq
  let T := reduce a b x y
  have zero (j : Fin 8) : T (joint a b x y s (.inl j)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Set.mem_range_self j))
  have hq := congrArg T eq
  simp only [map_add,map_sum,map_smul,zero,smul_zero,sum_const_zero,zero_add,map_zero] at hq
  have hi : LinearIndependent ℝ (fun j : s => project a b x y j.val) := h
  have r := Fintype.linearIndependent_iff.mp hi (fun j => c (.inr j)) hq
  rcases i with j | j
  · simp only [r,zero_smul,sum_const_zero,add_zero] at eq
    exact Fintype.linearIndependent_iff.mp hf (fun j => c (.inl j)) eq j
  exact r j

def target : Two := (roundJet,roundJet)

/-- Exact signed adjustment. The support really avoids the marks, the
coefficients are rational and the number of additional sites may be zero. -/
def Fit (a b x y : V) : Prop :=
  ∃ (s : Finset (Site x y)) (c : Fin 8 → ℝ) (w : Site x y → ℝ),
    s.card ≤ 2 ∧ (∀ j, c j ∈ K) ∧
    (∀ i ∈ s, i.val.val ≠ a ∧ i.val.val ≠ b ∧ 0 < w i ∧ w i ∈ K) ∧
    (∑ j, c j • rows x y a b j) + (∑ i ∈ s, w i • atomAt i) = target

theorem fit (f : Failure a b x y) (hf : Full a b x y) (hx : Grid x) (hy : Grid y)
    (ha : Good x y a) (hb : Good x y b) : Fit a b x y := by
  obtain ⟨s,w,bd,ind,pos,mem⟩ := ModeCone.realize f hf hx hy ha hb target
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp mem
  have eq := eq_sub_iff_add_eq.mp hc
  let v : (Fin 8 ⊕ ↥s) → ℝ := Sum.elim c (fun z => w z.val)
  have e : ∑ j, v j • joint a b x y s j = target := by
    rw [Fintype.sum_sum_type]
    rw [← s.sum_attach] at eq
    exact eq
  have g : LinearIndependent ℝ (joint a b x y s) := independent hf ind
  have rat (i) : RationalJet (joint a b x y s i) := by
    rcases i with j | z
    · exact rows_rat hx hy ha hb j
    exact source_rat hx hy z.val.property
  have li : LinearIndepOn ℝ (joint a b x y s) (univ : Finset (Fin 8 ⊕ ↥s)) := by
    rw [coe_univ, linearIndepOn_univ_iff]
    exact g
  have all := rational_weights li rat round_rat e
  refine ⟨s,c,w,bd,fun j => all (.inl j) (mem_univ _),?_,eq⟩
  intro i hi
  have nz := ind.ne_zero hi
  exact ⟨fun e => nz (mark_zero (Or.inl e)), fun e => nz (mark_zero (Or.inr e)),pos i hi,
    all (.inr ⟨i,hi⟩) (mem_univ _)⟩

/-- Failure at the very same locations follows from a fit, without rank assumptions. -/
theorem failure (ne : a ≠ b) (opp : Opposite a b x y) (h : Fit a b x y) : Failure a b x y := by
  obtain ⟨s,c,w,_,_,h,eq⟩ := h
  refine ⟨ne,opp,?_⟩
  rintro ⟨L,cert⟩
  apply impossible (p := fun i : Site x y => i.val.val) (w := w) (s := s)
    opp cert (fun i _ => i.val.property) (fun i hi => (h i hi).2.2.1.le)
    (J := target) (dominant_of_max max_round) (dominant_of_max max_round)
  exact (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨c,eq_sub_iff_add_eq.mpr eq⟩

/-- An open exclusion problem on at most six rational positions.
All distances used in the jets are rational. The two observation points
need not have rational distance from each other. -/
def Six : Prop :=
  ∀ a b x y : V, a ≠ b → Opposite a b x y → Full a b x y → Grid x → Grid y →
    Good x y a → Good x y b → ¬Fit a b x y

theorem six_iff : Separates ↔ Six := by
  constructor
  · intro h a b x y ab opp _ _ _ _ _ fit'
    exact (failure ab opp fit').fail (h _ _ _ _ ab opp)
  intro h
  by_contra no
  obtain ⟨a,b,x,y,f,hx,hy,ha,hb,hf⟩ := DependStable.rational_full no
  exact h a b x y f.ne f.opp hf hx hy ha hb (fit f hf hx hy ha hb)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeExact
