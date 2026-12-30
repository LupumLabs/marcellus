import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryFrame

/-! # Square laws permitted to miss different sets of observations

Each binary generator may choose its own exception set of cardinality
at most K. A basis uses at most n such generators, so all its binary
consequences hold on a single domain after deleting at most nK points.
This argument makes no spatial or countability assumption on the sample.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRelax

open HeightApolloniusBinary HeightApolloniusPivot HeightApolloniusCombine
open HeightApolloniusJet HeightApolloniusRestriction Module Submodule Set

set_option autoImplicit false
noncomputable section

variable {n d e K L : ℕ} {p : Fin n → Space} {S T : Set Space} {w : Bits n}

def Valid (p : Fin n → Space) (S : Set Space) (d K : ℕ) (w : Bits n) :=
  ∃ T ⊆ S, (S \ T).encard ≤ K ∧ Resolved p T d w

def laws (p : Fin n → Space) (S : Set Space) (d K : ℕ) :=
  span (ZMod 2) {w | Valid p S d K w}

def rank (p : Fin n → Space) (S : Set Space) (d K : ℕ) := width (laws p S d K)

theorem ceiling (p : Fin n → Space) (S : Set Space) (d K : ℕ) : rank p S d K ≤ n :=
  (Nat.le_add_right ..).trans_eq (balance (laws p S d K))

theorem restrict (h : Resolved p S d w) (sub : T ⊆ S) : Resolved p T d w := by
  obtain ⟨P,Q,a⟩ := h
  exact ⟨P,Q,a.num,a.den,fun _ h => a.live _ (sub h),fun _ h => a.holds _ (sub h)⟩

theorem mono (h : Valid p S d K w) (sub : T ⊆ S) (de : d ≤ e) (kl : K ≤ L) :
    Valid p T e L w := by
  obtain ⟨U,_,small,test⟩ := h
  refine ⟨T ∩ U,inter_subset_left,?_,raise (restrict test inter_subset_right) de⟩
  have le : T \ (T ∩ U) ⊆ S \ U := fun _ h => ⟨sub h.1,fun a => h.2 ⟨h.1,a⟩⟩
  exact (encard_mono le).trans (small.trans (Nat.cast_le.mpr kl))

theorem compare (p : Fin n → Space) (sub : T ⊆ S) (de : d ≤ e) (kl : K ≤ L) :
    rank p T e L ≤ rank p S d K := by
  have inc : laws p S d K ≤ laws p T e L :=
    span_mono fun _ h => mono h sub de kl
  have le := Submodule.finrank_mono inc
  have a := balance (laws p T e L)
  have b := balance (laws p S d K)
  unfold rank
  omega

theorem common (off : ∀ x ∈ S, ∀ i, x ≠ p i) (d K : ℕ) :
    ∃ T ⊆ S, (S \ T).encard ≤ (↑(n*K) : ℕ∞) ∧
      ∀ w ∈ laws p S d K, Resolved p T (n*(d+2*n)) w := by
  classical
  obtain ⟨B,size,sub,rep⟩ := generators {w | Valid p S d K w}
  have sel : ∀ w ∈ B, ∃ U ⊆ S, (S \ U).encard ≤ K ∧ Resolved p U d w := sub
  choose! U _ loss test using sel
  let T := {x ∈ S | ∀ w ∈ B, x ∈ U w}
  have inc : T ⊆ S := fun _ h => h.1
  refine ⟨T,inc,?_,?_⟩
  · refine le_trans ?_ (Nat.cast_le.mpr (Nat.mul_le_mul_right K size))
    refine HeightApolloniusAtlas.combine B (fun w => S \ U w) ?_ ?_
    · intro y hy
      have bad : ¬∀ w ∈ B, y ∈ U w := fun h => hy.2 ⟨hy.1,h⟩
      push Not at bad
      obtain ⟨w,hw,no⟩ := bad
      exact ⟨w,hw,hy.1,no⟩
    exact fun w hw => (encard_mono inter_subset_right).trans (loss _ hw)
  intro w hw
  obtain ⟨D,inB,eq⟩ := rep w hw
  rw [← eq]
  exact raise (combine (fun x hx => off x (inc hx)) D fun v hv =>
    restrict (test v (inB hv)) (fun _ h => h.2 v (inB hv)))
    (Nat.mul_le_mul_right _ ((Finset.card_le_card inB).trans size))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRelax
