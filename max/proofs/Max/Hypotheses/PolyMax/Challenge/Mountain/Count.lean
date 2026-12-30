import Max.Hypotheses.PolyMax.Challenge.Mountain.Connection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Counting peaks by possible merges

Choose one edge between peak representatives at every possible binary
merge. The edge differences determine a function on the peaks up to a
constant, by the common-boundary theorem. This gives the count even if
several merges occur at the same level.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Mountain

open Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {X : Type*} [TopologicalSpace X] {f : X → ℝ} {P Y : Finset X} {x : X}

omit [TopologicalSpace X] in
private theorem pair [Nonempty X] (s : Finset X) (small : s.card ≤ 2) :
    ∃ a b : X, (s.card ≤ 1 → a = b) ∧ ∀ u ∈ s, u = a ∨ u = b := by
  classical
  by_cases one : s.card ≤ 1
  · obtain ⟨a,sub⟩ := Finset.card_le_one_iff_subset_singleton.mp one
    exact ⟨a,a,fun _ => rfl,fun u hu => Or.inl (Finset.mem_singleton.mp (sub hu))⟩
  obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp (show s.card = 2 by omega)
  exact ⟨a,b,fun h => (one h).elim,by simp⟩

private theorem local_data (H : Peaks f P) (x : X)
    (few : x ∉ P → Pieces f x 1 ∨ x ∈ Y ∧ Pieces f x 2) :
    ∃ s : Finset X, s.card ≤ 2 ∧ (x ∉ Y → s.card ≤ 1) ∧
      ∀ᶠ y in 𝓝 x, f x < f y → ∃ a ∈ s, y ∈ branch f (f x) a := by
  by_cases peak : x ∈ P
  · refine ⟨∅,by simp,by simp,?_⟩
    filter_upwards [H.peak x peak] with y hy gt
    exact (gt.not_ge hy).elim
  have shrink {k : ℕ} (h : Pieces f x k) :
      ∃ s : Finset X, s.card ≤ k ∧ ∀ᶠ y in 𝓝 x,
        f x < f y → ∃ a ∈ s, y ∈ branch f (f x) a := by
    simpa only [Pieces,PiecesIn,mem_univ,true_and,branch] using h
  rcases few peak with h|⟨hy,h⟩
  · obtain ⟨s,le,near⟩ := shrink h
    exact ⟨s,by omega,fun _ => le,near⟩
  obtain ⟨s,le,near⟩ := shrink h
  exact ⟨s,le,fun ne => (ne hy).elim,near⟩

variable [LocallyConnectedSpace X] [CompactSpace X]

private theorem links (H : Peaks f P) (Y : Finset X)
    (few : ∀ x ∉ P, Pieces f x 1 ∨ x ∈ Y ∧ Pieces f x 2) (x : X) :
    ∃ a b : P, (x ∉ Y → a = b) ∧ ∀ p : P, x ∈ closure (branch f (f x) p) →
      (a:X) ∈ branch f (f x) p ∨ (b:X) ∈ branch f (f x) p := by
  letI : Nonempty X := ⟨x⟩
  obtain ⟨s,le,one,near⟩ := local_data H x (few x)
  obtain ⟨u,v,eq,points⟩ := pair s le
  have rep (w : X) : ∃ a : P, f x < f w → w ∈ branch f (f x) a := by
    by_cases hi : f x < f w
    · obtain ⟨a,ha⟩ := H.representative hi
      exact ⟨a,fun _ => ha⟩
    obtain ⟨p,hp⟩ := H.exists
    exact ⟨⟨p,hp⟩,fun gt => (hi gt).elim⟩
  choose a ha using rep
  refine ⟨a u,a v,fun hy => congrArg a (eq (one hy)),fun p hp => ?_⟩
  obtain ⟨y,h,loc⟩ := ((mem_closure_iff_frequently.mp hp).and_eventually near).exists
  obtain ⟨w,hw,yw⟩ := loc (above h)
  have aw := ha w (base_above yw)
  have same : (a w : X) ∈ branch f (f x) p := by
    rw [coincide h,← coincide yw,← coincide aw]
    exact mem_branch (base_above aw)
  rcases points w hw with rfl|rfl
  · exact Or.inl same
  exact Or.inr same

private def differences (a b : X → P) (Y : Finset X) (p : P) :
    (P → ℝ) →ₗ[ℝ] (Y → ℝ) × ℝ where
  toFun g := (fun y => g (a y) - g (b y), g p)
  map_add' g h := by ext <;> simp; abel
  map_smul' c g := by ext <;> simp [mul_sub]

/-- The zeroth Morse inequality with only local upper-branch hypotheses. -/
theorem Peaks.bound [T2Space X] [ConnectedSpace X] (H : Peaks f P) (Y : Finset X)
    (few : ∀ x ∉ P, Pieces f x 1 ∨ x ∈ Y ∧ Pieces f x 2) :
    P.card ≤ Y.card + 1 := by
  classical
  choose a b eq link using links H Y few
  obtain ⟨p,hp⟩ := H.exists
  let v : P := ⟨p,hp⟩
  have inj : Function.Injective (differences a b Y v) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro g zero
    have agree (x : X) : g (a x) = g (b x) := by
      by_cases hx : x ∈ Y
      · exact sub_eq_zero.mp (congrFun (congrArg Prod.fst zero) ⟨x,hx⟩)
      rw [eq _ hx]
    let A : Set P := {p | g p = 0}
    have base : v ∈ A := congrArg Prod.snd zero
    funext w
    change g w = 0
    by_contra miss
    obtain ⟨x,separate,i,hi,j,hj,ci,cj⟩ := H.contact A ⟨v,base⟩ ⟨w,miss⟩
    have good (u : P) (hu : (u:X) ∈ branch f (f x) i) : u ∈ A :=
      by_contradiction fun bad => separate i hi u bad hu
    have bad (u : P) (hu : (u:X) ∈ branch f (f x) j) : u ∉ A := by
      intro ok
      apply separate u ok j hj
      rw [← coincide hu]
      exact mem_branch (base_above hu)
    have ga : g (a x) = 0 := (link x i ci).elim (good _) fun h => (agree x).trans (good _ h)
    exact (link x j cj).elim (fun h => bad _ h ga)
      fun h => bad _ h ((agree x).symm.trans ga)
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  simpa only [Module.finrank_pi,Module.finrank_prod,Module.finrank_self,Fintype.card_coe] using dim

end
end Max.Hypotheses.PolyMax.Challenge.Mountain
