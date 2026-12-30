import Max.Hypotheses.PolyMax.Sheet.Selective.Arc
import Max.Hypotheses.PolyMax.Realization.Arcs
import Max.Hypotheses.PolyMax.Realization.Regular
import Max.Hypotheses.PolyMax.Realization.Support

/-! # Vanishing polynomial moments with a unique signing up to reversal

Subtract two pole rules on perpendicular meridians. A transverse dipole
test forces a constant sign on each arc. The common axial moment couples
the two constants. Independent avoidance of the finitely many competing
masses deals with infinity.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Selective

open Electrostatics Realization Modes Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {N m n D : ℕ} {b : ℝ}

/-- The two constant signings retain the original field up to a global sign. -/
def Mixed (s : Signs N) : Prop := ¬ ∃ c, ∀ i, s i = c

/-- The test functions include all height powers and the transformed
height powers under inversion about a point on the common axis. -/
def Cancels (p : Fin N → Space) (w : Fin N → ℝ) (D : ℕ) : Prop :=
  ∀ f ∈ SpherePolynomial.affine Space, ∀ g ∈ SpherePolynomial.affine Space,
    ∀ k ≤ D, ∑ i, w i * (f (p i)^(D-k) * g (p i)^k) = 0

/-- Every other signing has nonzero mass and a nonzero dipole component. -/
def Selects (p : Fin N → Space) (w : Fin N → ℝ) : Prop :=
  ∀ s : Signs N, Mixed s →
    (∑ i, charges w s i) ≠ 0 ∧ ∃ j, (∑ i, charges w s i * p i j) ≠ 0

variable (E : Label m ⊕ Label n ≃ Fin N) (L : Arc D m 0 b) (R : Arc D n 2 b)

private def sites := Sum.elim L.p R.p ∘ E.symm
private def rule := Sum.elim L.w (-R.w) ∘ E.symm

private theorem left (i : Label m) :
    sites E L R (E (.inl i)) = L.p i ∧ rule E L R (E (.inl i)) = L.w i := by
  simp [sites,rule]

private theorem right (i : Label n) :
    sites E L R (E (.inr i)) = R.p i ∧ rule E L R (E (.inr i)) = -R.w i := by
  simp [sites,rule]

private theorem joined (f : Fin N → ℝ) :
    ∑ i, f i = (∑ i, f (E (.inl i))) + ∑ i, f (E (.inr i)) := by
  rw [← E.sum_comp f, Fintype.sum_sum_type]

private theorem silent : Cancels (sites E L R) (rule E L R) D := by
  intro f hf g hg k hk
  rw [joined E]
  simp only [(left E L R _).1, (right E L R _).1, (left E L R _).2, (right E L R _).2,
    neg_mul, sum_neg_distrib, L.moment _ hf _ hg k hk, R.moment _ hf _ hg k hk, add_neg_cancel]

private theorem amount_const {ι : Type*} [Fintype ι] {w : ι → ℝ} (mass : ∑ i, w i = 1)
    {s : ι → Bool} {c : Bool} (same : ∀ i, s i = c) : amount w s = polarity c := by
  simp [amount,same,← mul_sum,mass]

private theorem select
    (avoid : ∀ s, amount L.w s ∈ Set.range polarity → ∀ i, s i = s none)
    (avoid' : ∀ s, amount R.w s ∈ Set.range (amount L.w) → ∀ i, s i = s none) :
    Selects (sites E L R) (rule E L R) := by
  intro s mixed
  let u (i) := s (E (.inl i))
  let v (i) := s (E (.inr i))
  have disagree (hu : ∀ i, u i = u none) (hv : ∀ i, v i = v none) :
      polarity (u none) ≠ polarity (v none) := by
    intro eq
    have same : v none = u none := by
      cases h : v none <;> cases h' : u none <;> first | rfl | norm_num [h,h',polarity] at eq
    apply mixed
    refine ⟨u none,fun i => ?_⟩
    obtain ⟨i | i,rfl⟩ := E.surjective i
    · exact hu i
    · exact (hv i).trans same
  have balance (f : Space → ℝ) :
      (∑ i, charges (rule E L R) s i * f (sites E L R i)) =
      (∑ i, polarity (u i) * L.w i * f (L.p i)) -
        ∑ i, polarity (v i) * R.w i * f (R.p i) := by
    rw [joined E,sub_eq_add_neg]
    simp only [charges,(left E L R _).1, (right E L R _).1, (left E L R _).2,
      (right E L R _).2, mul_neg, neg_mul, sum_neg_distrib,u,v]
  constructor
  · intro zero
    have same : amount L.w u = amount R.w v := by
      apply sub_eq_zero.mp
      simpa only [amount, mul_one] using (balance (fun _ => 1)).symm.trans
        (by simpa only [mul_one] using zero)
    have hv := avoid' v ⟨u,same⟩
    have hv' := amount_const R.mass hv
    have hu := avoid u ⟨v none,hv'.symm.trans same.symm⟩
    exact disagree hu hv ((amount_const L.mass hu).symm.trans (same.trans hv'))
  · by_contra! zero
    have side (j : Fin 3) :
        (∑ i, polarity (u i) * L.w i * L.p i j) =
        ∑ i, polarity (v i) * R.w i * R.p i j :=
      sub_eq_zero.mp ((balance (fun p => p j)).symm.trans (zero j))
    have hu := L.transverse u (by
      simpa only [fun i => R.flat i 0 (by decide) (by decide), mul_zero, sum_const_zero]
        using side 0)
    have hv := R.transverse v (by
      simpa only [fun i => L.flat i 2 (by decide) (by decide), mul_zero, sum_const_zero]
        using (side 2).symm)
    exact disagree hu hv (by
      simpa only [hu,hv,mul_assoc,← mul_sum,L.axis,R.axis,mul_one] using side 1)

private theorem many {ι : Type*} [Fintype ι] {p : Fin N → Space} {j : Fin 3}
    {g : ι → Fin N} (inj : Function.Injective g) (zero : ∀ i, p (g i) j = 0) :
    Fintype.card ι ≤ Fintype.card {l // p l j = 0} :=
  Fintype.card_le_of_injective (fun i => (⟨g i,zero i⟩ : {l // p l j = 0}))
    (fun _ _ h => inj (congrArg Subtype.val h))

private theorem geometry (pos : 1 ≤ D) (ml : 2*D ≤ m) (nr : 2*D ≤ n) :
    RationalSites (sites E L R) ∧ (∀ i, b < sites E L R i 1) ∧
      (∀ i, sites E L R i 0 = 0 ∨ sites E L R i 2 = 0) ∧
      (∀ i, rule E L R i ≠ 0) ∧ Covered (sites E L R) D := by
  let p := sites E L R
  have l (i) : p (E (.inl i)) = L.p i := (left _ _ _ _).1
  have r (i) : p (E (.inr i)) = R.p i := (right _ _ _ _).1
  have lz (i) : L.p i 2 = 0 := L.flat i _ (by decide) (by decide)
  have rz (i) : R.p i 0 = 0 := R.flat i _ (by decide) (by decide)
  have each (i) : ‖p i‖ = 1 ∧ b < p i 1 ∧ (p i 0 = 0 ∨ p i 2 = 0) ∧
      rule E L R i ≠ 0 ∧ ∃ v : Fin 3 → ℚ, ∀ k, (v k : ℝ) = p i k := by
    obtain ⟨i | i,rfl⟩ := E.surjective i
    · rw [l,(left E L R _).2]
      exact ⟨L.unit i,L.cap i,Or.inr (lz i),L.nonzero i,L.rational i⟩
    · rw [r,(right E L R _).2]
      exact ⟨R.unit i,R.cap i,Or.inl (rz i),neg_ne_zero.mpr (R.nonzero i),R.rational i⟩
  choose v hv using fun i => (each i).2.2.2.2
  refine ⟨⟨?_,fun i => (each i).1,?_,⟨v,hv⟩⟩, fun i => (each i).2.1,
    fun i => (each i).2.2.1, fun i => (each i).2.2.2.1, ?_⟩
  · exact (L.inj.sumElim R.inj fun i j h =>
      (L.pos i).ne' (by rw [h,rz])).comp E.symm.injective
  · intro plane
    obtain ⟨a,ha,c,level⟩ := Planar.normal plane
    have h (i) : ⟪a,p i⟫ = c := level _ (Set.mem_range_self i)
    obtain ⟨a1,a0⟩ := circle_normal_zero (by decide) L.inj L.unit L.flat
      (by simp [Label]; omega) (fun i => by rw [← l i,h])
    obtain ⟨_,a2⟩ := circle_normal_zero (by decide) R.inj R.unit R.flat
      (by simp [Label]; omega) (fun i => by rw [← r i,h])
    have zero : a = 0 := by ext i; fin_cases i <;> assumption
    simp [zero] at ha
  · intro k hk
    have bound := (mem_Icc.mp hk).2
    by_cases even : Even k
    · rw [if_pos even]
      refine le_trans ?_ (many (E.injective.comp Sum.inl_injective) ?_)
      · simp [Label]; omega
      · intro i
        rw [Function.comp_apply,(left _ _ _ _).1,lz]
    rw [if_neg even]
    refine le_trans ?_ (many (E.injective.comp Sum.inr_injective) ?_)
    · simp [Label]; omega
    · intro i
      rw [Function.comp_apply,(right _ _ _ _).1,rz]

/-- One fixed rational support works at all scales. The background
annihilates all products of at most D affine factors of the indicated
form, while every nonconstant sign change has nonzero mass and dipole. -/
theorem support (pos : 1 ≤ D) (size : 4*D+2 ≤ N) (cap : b < 1) :
    ∃ (p : Fin N → Space) (w : Fin N → ℝ), RationalSites p ∧ (∀ i, b < p i 1) ∧
      (∀ i, p i 0 = 0 ∨ p i 2 = 0) ∧ (∀ i, w i ≠ 0) ∧ Covered p D ∧
      Cancels p w D ∧ Selects p w := by
  let m := 2*D
  let n := N - (m+2)
  have hm : 2*D ≤ m := le_rfl
  have hn : 2*D ≤ n := by unfold n m; omega
  obtain ⟨L,avoid⟩ := arc (by decide : (1 : Fin 3) ≠ 0) hm pos cap (Set.finite_range polarity)
  obtain ⟨R,avoid'⟩ := arc (by decide : (1 : Fin 3) ≠ 2) hn pos cap
    (Set.finite_range (amount L.w))
  let e : Label m ⊕ Label n ≃ Fin N :=
    Fintype.equivFinOfCardEq (by simp [Label]; omega)
  obtain ⟨rat,high,flat,nz,cover⟩ := geometry e L R pos hm hn
  exact ⟨_,_,rat,high,flat,nz,cover,silent e L R,select e L R avoid avoid'⟩

end
end Max.Hypotheses.PolyMax.Sheet.Selective
