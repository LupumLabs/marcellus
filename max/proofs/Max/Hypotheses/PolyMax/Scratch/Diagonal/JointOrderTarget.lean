import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderRows

/-! # The original maximizer, with one family and its two reuse charges

Take the witness, floor, common receiver and bearing before any
comparison. Keep every occurrence of a root in the same retained T.
No assumption on other choices of families or packings is needed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderTarget

open Electrostatics Challenge Level RaySurface SignSpread Filter
open JointWeakDeleteGeneric JointWeakFloor JointMixedKept JointMixedStar JointMixedNetwork
open JointMixedNetworkPrice JointCycleStar JointOrderFamily JointOrderReuse
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {m M k R a J K A B d : ℕ}

def Choice (m M k R a J K : ℕ) [NeZero m]
    (check : (Fin (m+1) → Space) → (Fin (m+1) → ℝ) → Fin (m+1) →
      Finset Space → Finset (Edge (m+1)) → Prop) : Prop :=
  ∃ (p : Fin (m+1) → Space) (q : Fin (m+1) → ℝ) (z : Fin (maxCount (m+1)) → Space)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin (m+1)) (u : Plane) (r : Ready p q)
    (big : Hub q j), DeleteStart.Full p q ∧ Floor p q τ ∧ Cheap s τ u ∧
      ∃ (P : Books r big (J*(m+1)^7)), ∃ F, Prepared P (kept s τ 8 u) M k R a 2 K F ∧
        check p q j (kept s τ 8 u) F

theorem available (M k R J : ℕ) :
    ∃ K : ℕ, ∀ m : ℕ, ∀ [NeZero m], 4 ≤ m+1 → ∀ a,
      Choice m M k R a J K (fun _ _ _ _ _ => True) := by
  obtain ⟨K,h⟩ := prepare M k R 2 J
  refine ⟨K,?_⟩
  intro m _ hn a
  obtain ⟨p,q,z,s,τ,j,u,r,f,g,b,o⟩ := JointMixedScaleTarget.witness (m+1) hn
  let P := books r b (J*(m+1)^7)
  obtain ⟨F,hf⟩ := h P (kept s τ 8 u) a
  exact ⟨p,q,z,s,τ,j,u,r,b,f,g,o,P,F,hf,trivial⟩

def Target (M k R a J K A B d : ℕ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], Choice m M k R a J K fun p q j T F =>
    bill p q j T F ≤ A*maxCount (m+1) + B*(m+1)^d

theorem packed (h : Target M k R a J K A B d) :
    JointCycleStarTarget.Target M k R a J K (A+3) B d := by
  filter_upwards [h] with m ok
  intro _
  obtain ⟨p,q,z,s,τ,j,u,r,b,f,g,o,P,F,hf,le⟩ := ok
  refine ⟨p,q,z,s,τ,j,u,r,b,f,g,o,F,hf.large,P,?_⟩
  rw [hf.present,add_mul]
  have high := kept_le s τ u
  have cmp := (JointOrderReuse.compare r b hf.large.1.sub).2
  omega

theorem donor (h : Target M k R a J K A B d) :
    ∃ C, JointMixedOne.Target 8 ((A+6)/2+1) C (max d (56+a)) :=
  JointCycleStarTarget.donor (packed h)

theorem degree (h : Target M k R a J K A B d) :
    ∃ C : ℕ, IsolatedBound (fun n => C * n^(max (max d (56+a)) (A+106))) :=
  JointCycleStarTarget.degree (packed h)

theorem polynomial (h : Target M k R a J K A B d) : PolynomialMaxwell := by
  obtain ⟨C,le⟩ := degree h
  exact ⟨C,max (max d (56+a)) (A+106),le⟩

/-- If the polynomial bound fails, the bill is large on every such
family on every admissible full witness at the indicated sizes. -/
theorem forced (no : ¬PolynomialMaxwell) (M k R a J A B d : ℕ) :
    ∃ K, ∃ᶠ m : ℕ in atTop, ∃ _inst : NeZero m,
      Choice m M k R a J K (fun _ _ _ _ _ => True) ∧
      ¬ Choice m M k R a J K (fun p q j T F =>
        bill p q j T F ≤ A*maxCount (m+1)+B*(m+1)^d) := by
  obtain ⟨K,ok⟩ := available M k R J
  have fail : ¬Target M k R a J K A B d := fun h => no (polynomial h)
  unfold Target at fail
  push Not at fail
  refine ⟨K,?_⟩
  apply (fail.and_eventually (eventually_ge_atTop 3)).mono
  rintro m ⟨⟨inst,h⟩,large⟩
  exact ⟨inst,ok m (by omega) a,h⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderTarget
