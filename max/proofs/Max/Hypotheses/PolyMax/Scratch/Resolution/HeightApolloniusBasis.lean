import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRelax

/-! # One frame and a simultaneous independence certificate

The number b counts the dimension of the binary quotient by all
degree-d, K-exception relations on the selected observations. The
frame has exactly b radii and uses the original labels. Every
nonempty support among those b labels refuses every original test,
even if it chooses its own exceptional observations. The refusal is
about degree-d identities on this sample. It leaves the
unrestricted function field of a surface open.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBasis

open HeightApolloniusBinary HeightApolloniusPivot HeightApolloniusRelax
open HeightApolloniusOrientation HeightApolloniusJet HeightApolloniusRestriction
open Submodule

set_option autoImplicit false
noncomputable section

variable {n d K : ℕ} {p : Fin n → Space} {S : Set Space} {U : Finset (Fin n)}

def degree (n d : ℕ) := n*(d+2*n)+2*n

def Independent (p : Fin n → Space) (S : Set Space) (d K : ℕ) (U : Finset (Fin n)) :=
  ∀ V ⊆ U, V.Nonempty → ¬Valid p S d K (mark V)

theorem free (h : Free (laws p S d K) U) : Independent p S d K U := by
  intro V sub live law
  exact live.ne_empty (h _ sub (subset_span law))

theorem test (h : Independent p S d K U) {V : Finset (Fin n)} (sub : V ⊆ U)
    (live : V.Nonempty) {T : Set Space} (ss : T ⊆ S) (few : (S \ T).encard ≤ K)
    {P Q : Poly} (a : P.totalDegree ≤ d) (b : Q.totalDegree ≤ d)
    (guard : ∀ y ∈ T, read y Q ≠ 0) :
    ∃ y ∈ T, (read y P)^2 ≠ (read y Q)^2 * product p V y := by
  by_contra! eq
  refine h V sub live ⟨T,ss,few,P,Q,a,b,guard,?_⟩
  rw [HeightApolloniusBinary.read]
  exact eq

theorem independent (p : Fin n → Space) (S : Set Space) (d K : ℕ) :
    ∃ U : Finset (Fin n), U.card = rank p S d K ∧ Independent p S d K U := by
  obtain ⟨u,ref⟩ := exists_refs (laws p S d K)
  exact ⟨_,by rw [Finset.card_image_of_injective _ ref.inj,Finset.card_univ,Fintype.card_fin,rank],
    free ref.free⟩

theorem build (off : ∀ x ∈ S, ∀ i, x ≠ p i) (d K : ℕ) :
    let b := rank p S d K
    ∃ (u : Fin b → Fin n) (F : Frame n b (degree n d)) (T : Set Space),
      Function.Injective u ∧ Independent p S d K (Finset.univ.image u) ∧
      F.ref = p ∘ u ∧ T ⊆ S ∧ (S \ T).encard ≤ (↑(n*K) : ℕ∞) ∧
      ∀ y ∈ T, Live F y ∧ Law F p y := by
  obtain ⟨u,ref⟩ := exists_refs (laws p S d K)
  obtain ⟨T,sub,small,all⟩ := common off d K
  obtain ⟨F,eq,ok⟩ := HeightApolloniusBinaryFrame.frame (fun y h => off y (sub h)) ref all
  exact ⟨u,F,T,ref.inj,free ref.free,eq,sub,small,ok⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBasis
