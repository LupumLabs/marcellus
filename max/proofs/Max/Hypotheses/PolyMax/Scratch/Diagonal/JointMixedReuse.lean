import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedGroupPrice

/-! # The endpoint incidences still needing payment

Count an incidence (i,x) only once, regardless of the number of
four-tuples, rows or subfamilies witnessing it. After the polynomial
removals, at most three donors can remain uncharged at any start.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedReuse

open Electrostatics JointWeakDeleteGeneric JointWeakDeleteTips JointMixedStar
open JointMixedNetwork JointMixedMate JointMixedMinority JointMixedColumns
open JointMixedScales JointMixedScaleBudget JointMixedGroup JointMixedGroupPrice
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n m R : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {j i : Fin n}
  {T U : Finset Space} {F : Finset (Edge n)} {d : Donors n} {x y : Space}

theorem four (size : 3 < (donors T x F).card) (mem : i ∈ donors T x F) :
    ∃ d, d 0 = i ∧ applies T F d x := by
  let S := donors T x F
  have le : Fintype.card (Fin 4) ≤ Fintype.card S := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact size
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le le
  let e := Equiv.swap (v 0) (⟨i,mem⟩ : S)
  let f (s) := e (v s)
  refine ⟨fun s => (f s).val,?_,fun _ _ h => v.injective (e.injective (Subtype.ext h)),
    fun s => (f s).property⟩
  simp [f,e]

theorem double (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T) :
    2*F.card = ∑ x ∈ T, (donors T x F).card := by
  have two (e : Edge n) (he : e ∈ F) : 2 = (T.filter fun x => atRoot T x e).card := by
    obtain ⟨mem,mix⟩ := JointMixedNetwork.member.mp (sub he)
    have d : Directed q e.1 j := ⟨(Finset.mem_erase.mp mem).1,big _⟩
    obtain ⟨x,hx,y,hy,g,eq⟩ := (JointMixedMinority.member r d).mp mix
    have low : ({x,y} : Finset Space) ⊆ T.filter (fun z => atRoot T z e) := by
      intro z hz
      rw [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact Finset.mem_filter.mpr ⟨hx,Finset.mem_filter.mpr
          ⟨hx,eq.symm ▸ JointMixedLocus.seated g.1 _ _⟩⟩
      exact Finset.mem_filter.mpr ⟨hy,Finset.mem_filter.mpr
        ⟨hy,eq.symm ▸ ((JointMixedComponent.link r d).mp g).2.2.2⟩⟩
    have back : T.filter (fun z => atRoot T z e) ⊆ ({x,y} : Finset Space) := by
      intro z hz
      have hc := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).2).2
      rw [Finset.mem_insert,Finset.mem_singleton]
      exact JointMixedComponent.singleton r d g (eq ▸ hc)
    rw [Finset.Subset.antisymm back low]
    simp [JointMixedComponent.distinct g]
  have sum := Finset.sum_congr rfl two
  rw [Finset.sum_const,smul_eq_mul,mul_comm] at sum
  apply sum.trans
  simp_rw [JointMixedNetwork.distinct sub,Finset.card_filter]
  exact Finset.sum_comm

variable [NeZero n]

def players (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (R : ℕ) (x : Space) :=
  (senders j).filter fun i => ∃ (F : Finset (Edge n)) (d : Donors n) (U : Finset Space),
    d 0 = i ∧ R*n^32 < U.card ∧ AtScales p q j T (senders j) 0 (tests n 18) F ∧
      Rows p q j T F d x U

def count (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space) (R : ℕ) :=
  ∑ x ∈ T, (players p q j T R x).card

theorem heavy (h : Rich p q j T 0 m R F) (size : 3 < (donors T x F).card) :
    donors T x F ⊆ players p q j T R x := by
  intro i hi
  obtain ⟨d,eq,all⟩ := four size hi
  obtain ⟨U,large,rows⟩ := h.abundant x d all
  refine Finset.mem_filter.mpr ⟨?_,F,d,U,eq,large,h.family.toAtScales,rows⟩
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
  exact (Finset.mem_sigma.mp (h.family.mixed (Finset.mem_filter.mp he).1)).1

theorem actual (hi : i ∈ players p q j T R x) :
    i ∈ donors T x (pool p q j T) := by
  obtain ⟨_,F,d,U,rfl,_,h,g⟩ := Finset.mem_filter.mp hi
  exact Finset.image_subset_image (Finset.filter_subset_filter _
    (h.mixed.trans (JointMixedScales.sub (Finset.Subset.refl _)))) ((g.active x g.anchor).2 0)

theorem lower (r : Ready p q) (big : Hub q j) (T : Finset Space) (R : ℕ) :
    count p q j T R ≤ 2*(pool p q j T).card := by
  rw [double r big (Finset.Subset.refl _)]
  exact Finset.sum_le_sum fun _ _ => Finset.card_le_card fun _ hi => actual hi

theorem bound (r : Ready p q) (big : Hub q j) (h : Rich p q j T 0 m R F) :
    2*F.card ≤ 3*T.card + count p q j T R := by
  apply (double r big (h.family.mixed.trans (JointMixedScales.sub (Finset.Subset.refl _)))).le.trans
  have each (x) (_ : x ∈ T) :
      (donors T x F).card ≤ 3 + (players p q j T R x).card := by
    rcases le_or_gt (donors T x F).card 3 with low|high
    · omega
    exact (Finset.card_le_card (heavy h high)).trans (Nat.le_add_left ..)
  apply (Finset.sum_le_sum each).trans_eq
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_comm]
  rfl

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedReuse
