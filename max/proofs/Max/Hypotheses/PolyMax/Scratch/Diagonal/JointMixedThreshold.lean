import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedPrecision

/-! # The three physical failure modes on the surviving mixed components

The test is existential over actual folds. Its failure applies at
every fold and in every spectral frame there. Precision m measures
the three physical factors. It costs depth 10m + 86 in the joint
force and determinant test.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedThreshold

open Electrostatics Conditioned Resolution.SplitScale SignSpread FoldSpectral FoldDetRate
open JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeleteMerge JointWeakDeleteSpine
open JointMixedMinority JointMixedComponent JointMixedRegions JointMixedChecks JointMixedResolved
open JointMixedCrowded JointPolynomialPrice
open scoped Classical RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n m L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {i j : Fin n} {T : Finset Space} {C : Block} {w : ℝ × Space}

def Pass (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (C : Block) (m : ℕ) :=
  ∃ w ∈ C, w ∈ singular p q (merge q i j) ∧ ∃ E,
    Frame (fderiv ℝ (field p (load q (merge q i j) w.1)) w.2) E ∧
      Checks p (load q (merge q i j) w.1) (merge q i j - q) w.2 (E 1) (2^m)

def passing (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (T : Finset Space) (m : ℕ) :=
  (mixed p q i j T).filter fun C => Pass p q i j C m

theorem finite (r : Ready p q) (d : Directed q i j) (hc : C ∈ mixed p q i j T) :
    ∃ m, Pass p q i j C m := by
  obtain ⟨w,hw,s,_⟩ := fold r d hc
  obtain ⟨E,h⟩ := JointMixedChecks.frame s
  obtain ⟨m,g⟩ := JointMixedPrecision.finite r d s h
  exact ⟨m,w,hw,s,E,h,g⟩

theorem resolve (r : Ready p q) (d : Directed q i j) (cost : 10*m+86 ≤ L) :
    passing p q i j T m ⊆ resolved p q i j L T := by
  intro C hc
  obtain ⟨mix,w,hw,s,E,h,g⟩ := Finset.mem_filter.mp hc
  exact Finset.mem_filter.mpr ⟨mix,w,hw,s,5*m+16,by omega,
    JointMixedPhysical.controlled s (active (r.prepared.active i) d.ne) h g⟩

theorem price :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n},
      Ready p q → Directed q i j → ∀ (T : Finset Space) (m : ℕ),
      (passing p q i j T m).card ≤ K*n*(m+1)^3 := by
  obtain ⟨K,pay⟩ := JointMixedResolved.count
  refine ⟨K*87^3,?_⟩
  intro n _ p q i j r d T m
  calc
    _ ≤ (resolved p q i j (10*m+86) T).card := Finset.card_le_card (resolve r d le_rfl)
    _ ≤ K*n*(10*m+86+1)^3 := pay (r.prepared.active i) d _ _
    _ ≤ K*n*(87*(m+1))^3 := by gcongr; omega
    _ = _ := by ring

theorem paid (r : Ready p q) (d : Directed q i j) (cost : 10*m+86 ≤ linear n) :
    passing p q i j T m ⊆ removed p q i j T :=
  (resolve r d cost).trans (JointMixedResolved.paid r d)

def Weak (p : Fin n → Space) (a b : Fin n → ℝ) (x e : Space) (m : ℕ) :=
  2^m * |⟪e,field p b x⟫| < JointMixedChecks.size p b x ∨
    2^m * ‖fderiv ℝ (field p a) x‖ < slope p a x ∨
    2^m * gap p x * |cubic p a x e| < slope p a x

theorem weak (bad : ¬ Pass p q i j C m) (hw : w ∈ C)
    (s : w ∈ singular p q (merge q i j)) {E : Axes}
    (h : Frame (fderiv ℝ (field p (load q (merge q i j) w.1)) w.2) E) :
    Weak p (load q (merge q i j) w.1) (merge q i j - q) w.2 (E 1) m := by
  by_contra fail
  unfold Weak at fail
  push Not at fail
  exact bad ⟨w,hw,s,E,h,fail.1,fail.2.1,fail.2.2⟩

theorem remaining (r : Ready p q) (d : Directed q i j) (hc : C ∈ crowded p q i j T)
    (cost : 10*m+86 ≤ linear n) (hw : w ∈ C) (s : w ∈ singular p q (merge q i j)) {E : Axes}
    (h : Frame (fderiv ℝ (field p (load q (merge q i j) w.1)) w.2) E) :
    Weak p (load q (merge q i j) w.1) (merge q i j - q) w.2 (E 1) m :=
  weak (fun good => (Finset.mem_sdiff.mp (paid r d cost (Finset.mem_filter.mpr
    ⟨JointMixedCrowded.sub hc,good⟩))).2 hc) hw s h

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedThreshold
