import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependWeights

/-! # Exact rational counterexamples suffice for S1

At a rational failed pair with rational marked distances we can restrict
the conic hull to actual positions with rational coordinates and rational
distances to both observations. Every such generator has rational entries.
The target consists of two gradients zero and two plane Hessians equal to −I.
The independent conic representation gives rational strengths on at most ten
distinct labels, including the two compulsory negative marks.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependExact

open Jet Cone Exclusion DependGrid DependOpen DependWeights ConverseCone
open ConverseSigned ConverseSparse Finset Module

set_option autoImplicit false
noncomputable section

variable {a b x y : V}

/-- A rational source away from the observations with both distances rational. -/
abbrev Site (x y : V) := {z : Position x y // Good x y z.val}

def column (a b x y : V) (z : Site x y) := generator a b x y z.val

theorem rational_column (hx : Grid x) (hy : Grid y) (z : Site x y) :
    RationalJet (column a b x y z) :=
  (source_rat hx hy z.property).scale (polarity_mem _ _ _)

/-- The reduced sign tests are exact. In using density, the source sign is
tested off the marks first and then extended at each of the two marks. -/
theorem complete (f : Failure a b x y) (hx : Grid x) (hy : Grid y)
    (ha : Good x y a) (hb : Good x y b)
    (L : Dual ℝ Two) (h : ∀ z, 0 ≤ L (column a b x y z)) : L = 0 := by
  by_contra ne
  obtain ⟨xy,ax,ay,bx,by'⟩ := distinct f.opp
  have left : L (source x y a) ≤ 0 := by
    simpa [column, generator, polarity] using h ⟨⟨a,ax,ay⟩,ha⟩
  have right : L (source x y b) ≤ 0 := by
    simpa [column, generator, polarity] using h ⟨⟨b,bx,by'⟩,hb⟩
  apply f.fail
  refine ⟨L,ne,left,right,?_⟩
  intro p px py pa pb
  have c := ((LinearMap.toContinuousLinearMap L).continuous.continuousAt.comp
    (Limits.continuous_source px py)).tendsto
  have near := (mem_closure_iff_frequently.mp (good_dense hx hy xy p)).and_eventually
    (((continuousAt_id.eventually_ne px).and (continuousAt_id.eventually_ne py)).and
      ((continuousAt_id.eventually_ne pa).and (continuousAt_id.eventually_ne pb)))
  refine le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds c (near.mono ?_)
  rintro z ⟨good,away,za,zb⟩
  change z ≠ a at za
  change z ≠ b at zb
  change 0 ≤ L (source x y z)
  simpa [column,generator,polarity,za,zb] using h ⟨⟨z,away⟩,good⟩

/-- A round witness with rational observations, sites, distances and charges.
The number n counts both marks. The observation separation is unrestricted. -/
def Realized (a b x y : V) : Prop :=
  Grid x ∧ Grid y ∧ ∃ (n : ℕ) (_ : n ≤ 10) (p : Fin n → V) (q : Fin n → ℝ) (k l : Fin n),
    Signed a b x y p q ∧ p k = a ∧ p l = b ∧
    (∀ i, Good x y (p i) ∧ q i ∈ K) ∧
    load p x q = roundJet ∧ load p y q = roundJet

theorem realize (f : Failure a b x y) (hx : Grid x) (hy : Grid y)
    (ha : Good x y a) (hb : Good x y b) : Realized a b x y := by
  obtain ⟨s,w,card,indep,hw,eq⟩ :=
    sparse (universal _ (complete f hx hy ha hb) (roundJet, roundJet))
  have weights := rational_weights indep (rational_column hx hy) round_rat eq
  let e := (Fintype.equivFin (↥s)).symm
  let P (i) := (e i).val.val.val
  let Q (i) := w (e i).val * polarity a b (P i)
  have sites : Signed a b x y P Q := by
    refine ⟨Subtype.val_injective.comp (Subtype.val_injective.comp
      (Subtype.val_injective.comp e.injective)), fun i => (e i).val.val.property.1,
      fun i => (e i).val.val.property.2, ?_, ?_⟩
    · intro i hit
      simpa [Q,polarity,hit] using hw _ (e i).property
    intro i an bn
    simpa [Q,polarity,an,bn] using hw _ (e i).property
  have paired_eqn : paired P x y Q = (roundJet, roundJet) := by
    rw [paired_eq]
    rw [← s.sum_attach] at eq
    change ∑ i, (w (e i).val * polarity a b (e i).val.val.val) •
      source x y (e i).val.val.val = _
    simp only [mul_smul]
    exact (e.sum_comp (fun z => w z.val • column a b x y z.val)).trans eq
  have crit : load P x Q = roundJet := congrArg Prod.fst paired_eqn
  have dom : Dominant (load P x Q) := crit.symm ▸ dominant_of_max max_round
  obtain ⟨⟨k,hk⟩,⟨l,hl⟩⟩ := marks f.opp sites dom.2
  exact ⟨hx,hy,_,by simpa only [Fintype.card_coe,dim_two] using card,P,Q,k,l,sites,hk,hl,
    fun i => ⟨(e i).val.property,K.mul_mem (weights _ (e i).property) (polarity_mem _ _ _)⟩,
    crit,congrArg Prod.snd paired_eqn⟩

theorem forget (h : Realized a b x y) : RoundPair a b x y := by
  obtain ⟨_,_,n,bound,p,q,k,l,signs,hk,hl,_,cx,cy⟩ := h
  exact ⟨n,bound,p,q,k,l,signs,hk,hl,cx,cy⟩

/-- S1 restricted to rational round witnesses. This is an open statement. -/
def RationalExclusion : Prop :=
  ∀ a b x y : V, a ≠ b → Opposite a b x y → ¬Realized a b x y

/-- The universal separator problem has an exact rational witness on failure. -/
theorem rational_iff : Separates ↔ RationalExclusion := by
  constructor
  · intro sep a b x y ab opp h
    exact (alternative opp).mpr (forget h) (sep _ _ _ _ ab opp)
  intro h
  by_contra bad
  obtain ⟨a,b,x,y,f,hx,hy,ha,hb⟩ := rational_failure bad
  exact h a b x y f.ne f.opp (realize f hx hy ha hb)

theorem eight_iff_rational : Converse.Eight ↔ RationalExclusion :=
  Converse.separates_iff_eight.symm.trans rational_iff

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependExact
