import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusPattern
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCoprime

/-! # Where a cleared law has a zero denominator

Away from the reference sites a vanishing denominator forces its
numerator to vanish. When each pair is relatively prime the mixed
two-equation count pays this exceptional set even if it contains
ordinary folds or isolated degenerate equilibria. No cancellation
of a common factor on the observed sample is permitted.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusMissing

open HeightApolloniusOrientation HeightApolloniusCoprime HeightApolloniusThin
open HeightApolloniusRestriction HeightApolloniusJet Set

set_option autoImplicit false
noncomputable section

variable {n b d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {F : Frame n b d} {S : Set Space} {L : Finset (Fin n)} {P Q : Poly}

def Primitive (F : Frame n b d) := ∀ i, IsRelPrime (F.num i) (F.den i)

theorem common (ev : Population p q L S) (h : IsRelPrime P Q) (dp : P.totalDegree ≤ d)
    (dq : Q.totalDegree ≤ d) (atS : ∀ y ∈ S, read y P = 0 ∧ read y Q = 0) :
    S.encard ≤ price d n L.card := by
  rcases S.eq_empty_or_nonempty with empty | ⟨x,hx⟩
  · simp [empty]
  have left : P ≠ 0 := by
    intro e
    have u := h (show Q ∣ P by rw [e]; exact dvd_zero _) dvd_rfl
    exact (u.map (read x)).ne_zero (atS x hx).2
  have right : Q ≠ 0 := by
    intro e
    have u := h dvd_rfl (show P ∣ Q by rw [e]; exact dvd_zero _)
    exact (u.map (read x)).ne_zero (atS x hx).1
  exact HeightApolloniusCoprime.mixed ⟨left,dp,fun _ hy => (atS _ hy).1⟩
    ⟨right,dq,fun _ hy => (atS _ hy).2⟩ h ev

theorem vanishing {y : Space} (law : Law F p y) (away : y ∉ Set.range F.ref)
    (i : Fin n) (bad : read y (F.den i) = 0) : read y (F.num i) = 0 := by
  have ne : mass F i y ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ =>
    dist_ne_zero.mpr fun eq => away ⟨j,eq.symm⟩
  have e := (law i).symm
  rw [bad,zero_mul,zero_pow (by decide : 2 ≠ 0),sq_eq_zero_iff] at e
  exact (mul_eq_zero.mp e).resolve_right ne

theorem references (F : Frame n b d) : (Set.range F.ref).encard ≤ b := by
  classical
  let U := Finset.univ.image F.ref
  have sub : Set.range F.ref ⊆ (U : Set Space) := by
    rintro _ ⟨j,rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have size : U.card ≤ b := Finset.card_image_le.trans (by simp)
  exact (encard_mono sub).trans (by rw [encard_coe_eq_coe_finsetCard]; exact_mod_cast size)

theorem missing (ev : Population p q L S) (red : Primitive F)
    (law : ∀ y ∈ S, Law F p y) :
    (S \ {y | Live F y}).encard ≤ (↑(b+n*price d n L.card) : ℕ∞) := by
  let T := (S \ {y | Live F y}) \ Set.range F.ref
  have cap : T.encard ≤ (↑(n*price d n L.card) : ℕ∞) := by
    rw (occs := .pos [1]) [← Fintype.card_fin n]
    rw [← Finset.card_univ]
    refine HeightApolloniusAtlas.combine Finset.univ
      (fun i => {y | read y (F.den i) = 0}) ?_ ?_
    · intro y hy
      have bad : ¬ Live F y := hy.1.2
      unfold Live at bad
      push Not at bad
      obtain ⟨i,h⟩ := bad
      exact ⟨i,Finset.mem_univ _,h⟩
    intro i _
    exact common (fun y hy => ev y hy.1.1.1) (red i) (F.left i) (F.right i)
      (fun y hy => ⟨vanishing (law y hy.1.1.1) hy.1.2 i hy.2,hy.2⟩)
  have sub : S \ {y | Live F y} ⊆ Set.range F.ref ∪ T := by
    intro y hy
    exact or_iff_not_imp_left.mpr fun h => ⟨hy,h⟩
  rw [Nat.cast_add]
  exact (encard_mono sub).trans ((encard_union_le ..).trans (add_le_add (references F) cap))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusMissing
