import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayCut
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayAmount
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusDemandBits

/-! # Missing denominators for the bias-ray count

The irreducible obstruction charged here is a common zero of two
relatively prime spatial polynomials. A zero of a used reference
factor is paid directly as one of the b reference positions.
This charge is independent of the number of signed chambers.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayMissing

open HeightApolloniusRayGraph HeightApolloniusCoprime HeightApolloniusOrientation
open HeightApolloniusMissing HeightApolloniusRestriction HeightApolloniusJet Set

set_option autoImplicit false
noncomputable section

variable {n b d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c : Space}
  {F : Frame n b d} {S : Set Space} {P Q : Poly}

def fee (n d : ℕ) := HeightApolloniusThin.folds (degree d) n

def bound (n b d : ℕ) := HeightApolloniusRayAmount.price n b d + (b + n*fee n d)

theorem common (ne : c ≠ 0) (ev : ∀ y ∈ S, Cut p q c y) (h : IsRelPrime P Q)
    (dp : P.totalDegree ≤ d) (dq : Q.totalDegree ≤ d)
    (atS : ∀ y ∈ S, read y P = 0 ∧ read y Q = 0) :
    S.encard ≤ fee n d := by
  rcases S.eq_empty_or_nonempty with empty | ⟨x,hx⟩
  · simp [empty]
  have left : P ≠ 0 := by
    intro e
    exact ((h (show Q ∣ P by rw [e]; exact dvd_zero _) dvd_rfl).map (read x)).ne_zero
      (atS x hx).2
  have right : Q ≠ 0 := by
    intro e
    exact ((h dvd_rfl (show P ∣ Q by rw [e]; exact dvd_zero _)).map (read x)).ne_zero
      (atS x hx).1
  exact HeightApolloniusRayCut.pair ⟨left,dp,fun _ hy => (atS _ hy).1⟩
    ⟨right,dq,fun _ hy => (atS _ hy).2⟩ h ne ev

theorem missing (ne : c ≠ 0) (ev : ∀ y ∈ S, Cut p q c y) (red : Primitive F)
    (law : ∀ y ∈ S, Law F p y) :
    (S \ {y | Live F y}).encard ≤ (↑(b+n*fee n d) : ℕ∞) := by
  let T := (S \ {y | Live F y}) \ Set.range F.ref
  have cap : T.encard ≤ (↑(n*fee n d) : ℕ∞) := by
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
    exact common ne (fun y hy => ev y hy.1.1.1) (red i) (F.left i) (F.right i)
      (fun y hy => ⟨vanishing (law y hy.1.1.1) hy.1.2 i hy.2,hy.2⟩)
  have sub : S \ {y | Live F y} ⊆ Set.range F.ref ∪ T := fun _ hy =>
    or_iff_not_imp_left.mpr fun h => ⟨hy,h⟩
  rw [Nat.cast_add]
  exact (encard_mono sub).trans ((encard_union_le ..).trans (add_le_add (references F) cap))

theorem count (ne : c ≠ 0) (ev : ∀ y ∈ S, Cut p q c y) (law : ∀ y ∈ S, Law F p y)
    (ok : Primitive F ∨ ∀ y ∈ S, Live F y) : S.encard ≤ bound n b d := by
  have left := HeightApolloniusRayAmount.isolated (S := S ∩ {y | Live F y}) ne
    (fun y hy => (ev y hy.1).1) (fun y hy => hy.2) (fun y hy => law y hy.1)
  have right : (S \ {y | Live F y}).encard ≤ (↑(b+n*fee n d) : ℕ∞) := by
    rcases ok with red|live
    · exact missing ne ev red law
    rw [sdiff_eq_empty.mpr (show S ⊆ {y | Live F y} from fun _ h => live _ h)]
    simp
  rw [bound,Nat.cast_add]
  exact (encard_mono (inter_union_sdiff S {y | Live F y}).symm.subset).trans
    ((encard_union_le ..).trans (add_le_add left right))

theorem finite {T : Finset Space} (ne : c ≠ 0) (ev : ∀ y ∈ T, Cut p q c y)
    (ok : HeightApolloniusDemandBits.Valid F p T) : T.card ≤ bound n b d := by
  simpa using count (S := (T : Set Space)) (F := F) ne ev ok.1 ok.2

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayMissing
