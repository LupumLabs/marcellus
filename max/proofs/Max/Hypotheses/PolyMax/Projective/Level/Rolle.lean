import Max.Hypotheses.PolyMax.Projective.Level.Reach

/-! # A level of the top coefficient is counted by the turns

A turn is a polynomial with a tangent direction of unit drift of the missing row
whose coefficient of degree 2a+1 vanishes. Take a nonzero exponent. At an
interior parameter of a branch the coefficient of degree 2a+1 has a derivative in
the missing row, the coefficient of degree 2a+1 of such a tangent direction. By
Rolle's theorem two points of a branch with the same coefficient of degree 2a+1
have a turn strictly between them.

Take increasing nodes, nonzero coefficients and exponent at least one, and
finitely many polynomials with the first 2a+1 rows, without shared root and with
the same coefficient of degree 2a+1. Those from which no branch leads to another
one are counted by `apart_bound`. From each of the others a branch leads to a
next one, with a turn strictly between, and these turns are distinct. This is
`turn_bound`.
-/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Level

open Filter Topology Finset Polynomial

set_option autoImplicit false
noncomputable section

section Turn

variable {n a : ℕ} {t c : Fin n → ℝ} {α : ℝ} {γ : ℝ → Fin (2*a+2) → ℝ}

/-- Q has a tangent direction with unit drift of the missing row whose coefficient
of degree 2a+1 vanishes. -/
def Turn (t c : Fin n → ℝ) (α : ℝ) (a : ℕ) (Q : ℝ[X]) : Prop :=
  ∃ P, Tangent t c α a Q P ∧ drift t c α Q P (2*a+1) = 1 ∧ P.coeff (2*a+1) = 0

/-- For a nonzero exponent, at a parameter in the interior of its domain the
coefficient of degree 2a+1 along a branch has a derivative in the missing row. It is
the coefficient of degree 2a+1 of a tangent direction with unit drift of the missing
row. -/
theorem Branch.coeff_hasDerivAt {I : Set ℝ} (h : Branch t c α a I γ) (hα : α ≠ 0) {s : ℝ}
    (int : I ∈ 𝓝 s) :
    ∃ P, Tangent t c α a (poly a (γ s)) P ∧ drift t c α (poly a (γ s)) P (2*a+1) = 1 ∧
      HasDerivAt (fun r => (poly a (γ r)).coeff (2*a+1)) (P.coeff (2*a+1)) s := by
  obtain ⟨v,dγ,tan,one⟩ := h.velocity hα int
  refine ⟨_,tan,one,?_⟩
  have last := (hasDerivAt_pi.mp dγ (Fin.last (2*a+1))).congr_deriv
    (lower_coeff v (Fin.last (2*a+1))).symm
  exact last.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r => coeff_poly (γ r) (Fin.last (2*a+1)))

/-- For a nonzero exponent, a branch over a closed interval of positive length whose
polynomials at the two ends have the same coefficient of degree 2a+1 has a turn at a
parameter strictly between the ends. -/
theorem Branch.turn {x y : ℝ} (h : Branch t c α a (Set.Icc x y) γ) (hα : α ≠ 0) (lt : x < y)
    (same : (poly a (γ x)).coeff (2*a+1) = (poly a (γ y)).coeff (2*a+1)) :
    ∃ s ∈ Set.Ioo x y, Turn t c α a (poly a (γ s)) := by
  let f := fun s => (poly a (γ s)).coeff (2*a+1)
  have speed (s) (hs : s ∈ Set.Ioo x y) := h.coeff_hasDerivAt hα (Icc_mem_nhds hs.1 hs.2)
  have diff (s) (hs : s ∈ Set.Ioo x y) : HasDerivAt f (deriv f s) s := by
    obtain ⟨P,-,-,dP⟩ := speed s hs
    exact dP.differentiableAt.hasDerivAt
  have cont : ContinuousOn f (Set.Icc x y) := by
    have eq : f = fun s => γ s (Fin.last (2*a+1)) :=
      funext fun s => coeff_poly (γ s) (Fin.last (2*a+1))
    rw [eq]
    exact (continuous_apply (Fin.last (2*a+1))).comp_continuousOn h.1
  obtain ⟨s,hs,zero⟩ := exists_hasDerivAt_eq_zero lt cont same diff
  obtain ⟨P,tan,one,dP⟩ := speed s hs
  exact ⟨s,hs,P,tan,one,dP.deriv.symm.trans zero⟩

end Turn

variable {n a : ℕ} {t c : Fin (n+1) → ℝ} {α : ℝ}

/-- For n+1 increasing nodes, nonzero coefficients and exponent at least one, the
polynomials with the first 2a+1 rows, without shared root and with a prescribed
coefficient of degree 2a+1 number at most C(v,a+1) (1 + (n+1) n^(a+1) + (a+1) C(w,a+1))
plus the number of turns without shared root. Here v and w are half the number of
sign changes, rounded up and down. -/
theorem turn_bound (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (ha : 1 ≤ α) (a : ℕ) (A : ℝ) :
    {Q ∈ Phase.rows t c α (a+1) (2*a+1) | Free t c α Q ∧ Q.coeff (2*a+1) = A}.encard ≤
      ((((changes c + 1)/2).choose (a+1) *
        (1 + (n+1)*n^(a+1) + (a+1)*(budget c).choose (a+1)) : ℕ) : ℕ∞) +
      {Q ∈ Phase.rows t c α (a+1) (2*a+1) | Free t c α Q ∧ Turn t c α a Q}.encard := by
  classical
  have hα : α ≠ 0 := (zero_lt_one.trans_le ha).ne'
  by_cases fin : {Q ∈ Phase.rows t c α (a+1) (2*a+1) | Free t c α Q ∧ Turn t c α a Q}.Finite
  swap
  · rw [Set.Infinite.encard_eq fin,add_top]
    exact le_top
  rw [fin.encard_eq_coe_toFinset_card,← Nat.cast_add]
  refine encard_of_samples fun Z sub => ?_
  let Last : ℝ[X] → Prop := fun Q => ∀ Q' ∈ Z, Joined t c α a Q Q' → Q' = Q
  have lasts := apart_bound ht nz ha (Z.filter Last)
    (fun Q hQ => ⟨(sub Q (mem_filter.mp hQ).1).1,(sub Q (mem_filter.mp hQ).1).2.1⟩)
    fun Q hQ Q' hQ' j => ((mem_filter.mp hQ).2 Q' (mem_filter.mp hQ').1 j).symm
  have next (Q) (hQ : Q ∈ Z.filter fun Q => ¬Last Q) : ∃ P ∈ fin.toFinset, ∃ γ e,
      Branch t c α a (Set.Icc (top t c α a Q) e) γ ∧ poly a (γ (top t c α a Q)) = Q ∧
      poly a (γ (top t c α a P)) = P ∧ top t c α a Q < top t c α a P ∧ top t c α a P < e ∧
      ∀ Q' ∈ Z, Joined t c α a Q Q' → Q' ≠ Q → e ≤ top t c α a Q' := by
    obtain ⟨mem,more⟩ := mem_filter.mp hQ
    have ne : (Z.filter fun Q' => Joined t c α a Q Q' ∧ Q' ≠ Q).Nonempty := by
      by_contra none
      refine more fun Q' hQ' j => ?_
      by_contra ne
      exact none ⟨Q',mem_filter.mpr ⟨hQ',j,ne⟩⟩
    obtain ⟨Q₁,m₁,least⟩ := exists_min_image _ (top t c α a) ne
    obtain ⟨hZ,⟨le,γ,br,start,stop⟩,other⟩ := mem_filter.mp m₁
    have lt : top t c α a Q < top t c α a Q₁ :=
      lt_of_le_of_ne le fun eq => other (by rw [← stop,← eq,start])
    have same : (poly a (γ (top t c α a Q))).coeff (2*a+1) =
        (poly a (γ (top t c α a Q₁))).coeff (2*a+1) := by
      rw [start,stop,(sub Q mem).2.2,(sub Q₁ hZ).2.2]
    obtain ⟨s,hs,turn⟩ := br.turn hα lt same
    obtain ⟨lvl,free⟩ := br.2 s (Set.Ioo_subset_Icc_self hs)
    refine ⟨poly a (γ s),fin.mem_toFinset.mpr ⟨lvl.1,free,turn⟩,γ,top t c α a Q₁,br,start,?_,
      ?_,?_,fun Q' hQ' j ne => least Q' (mem_filter.mpr ⟨hQ',j,ne⟩)⟩
    · rw [lvl.2]
    · rw [lvl.2]
      exact hs.1
    · rw [lvl.2]
      exact hs.2
  choose! w hw using next
  have key (Q₁) (h₁ : Q₁ ∈ Z.filter fun Q => ¬Last Q) (Q₂) (h₂ : Q₂ ∈ Z.filter fun Q => ¬Last Q)
      (le : top t c α a Q₁ ≤ top t c α a Q₂) (eq : w Q₁ = w Q₂) : Q₁ = Q₂ := by
    by_contra ne
    obtain ⟨-,γ₁,e₁,b₁,s₁,p₁,-,u₁,least⟩ := hw Q₁ h₁
    obtain ⟨-,γ₂,e₂,b₂,s₂,p₂,l₂,u₂,-⟩ := hw Q₂ h₂
    rw [← eq] at p₂ l₂ u₂
    have agree := (b₁.mono (Set.Icc_subset_Icc le u₁.le)).unique
      (b₂.mono (Set.Icc_subset_Icc_right u₂.le)) hα isPreconnected_Icc
      (Set.right_mem_Icc.mpr l₂.le) (poly_injective a (p₁.trans p₂.symm))
    have joined : Joined t c α a Q₁ Q₂ :=
      ⟨le,γ₁,b₁.mono (Set.Icc_subset_Icc_right (l₂.le.trans u₁.le)),s₁,by
        rw [agree (Set.left_mem_Icc.mpr l₂.le)]
        exact s₂⟩
    have far := least Q₂ (mem_filter.mp h₂).1 joined (Ne.symm ne)
    linarith
  have inj : Set.InjOn w (Z.filter fun Q => ¬Last Q) := fun Q₁ h₁ Q₂ h₂ eq => by
    rcases le_total (top t c α a Q₁) (top t c α a Q₂) with le | le
    · exact key Q₁ h₁ Q₂ h₂ le eq
    · exact (key Q₂ h₂ Q₁ h₁ le eq.symm).symm
  have turns := card_le_card_of_injOn w (fun Q hQ => (hw Q hQ).1) inj
  rw [← card_filter_add_card_filter_not Last]
  exact add_le_add lasts turns

end
end Max.Hypotheses.PolyMax.Projective.Moments.Level
