import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderFour

/-! # One large family surviving ordering, packing and all prescribed rounds

Charge extremal starts uniformly, then take the requested rounds on
a subset of the returned physical edges. This lets the four-donor
rows themselves use only surviving, ordered comparisons. Neither
the receiver nor the set T changes at any of these steps.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderFamily

open JointWeakDeleteGeneric JointMixedStar JointMixedNetwork JointMixedMinority
open JointCycleStar JointCycleStarTarget JointOrderStar JointOrderFour Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m M k R a H J K : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {j : Fin n} {T : Finset Space} {F : Finset (Edge n)}

def conflict (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m : ℕ) (x : Space) :=
  ∃ d y B, Shared p q j T F d x y ∧ Covers p q j d x y B ∧ ¬Flat p q x m B

def charged (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m : ℕ) :=
  F.filter fun e => ∃ x ∈ starts T e.2, conflict p q j T F m x

/-- Pay even edges of other donors at a conflicting start. This does
not charge once for each quadruple witnessing the conflict. -/
theorem pay (H : ℕ) :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {j : Fin n} {T : Finset Space} {F : Finset (Edge n)},
      Ready p q → Hub q j → F ⊆ pool p q j T →
      (charged p q j T F (H*n^17)).card ≤ K*n^55 := by
  obtain ⟨D,bound⟩ := JointOrderStar.price H
  refine ⟨D,?_⟩
  intro n _ p q j T F r big sub
  refine le_trans (card_le_card ?_) (bound r big sub)
  intro e he
  obtain ⟨mem,x,hx,d,y,B,h,cover,no⟩ := mem_filter.mp he
  exact mem_sdiff.mpr ⟨mem,fun keep => no
    (collapse r big sub h ((mem_filter.mp keep).2 x hx) cover)⟩

theorem rounds (M k R : ℕ) :
    ∃ D : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {j : Fin n} {T : Finset Space} {G : Finset (Edge n)},
      Ready p q → Hub q j → G ⊆ pool p q j T → ∀ a : ℕ,
      ∃ F ⊆ G, JointSliceRounds.Chain p q j T M k R (n^a) F ∧
        G.card ≤ F.card + D*n^(56+a) := by
  obtain ⟨D,h⟩ := JointSliceRounds.price M k R
  refine ⟨2*D,?_⟩
  intro n _ p q j T G r big sub a
  obtain ⟨F,small,chain,price⟩ := h r big sub (n^a)
  refine ⟨F,small,chain,price.trans (Nat.add_le_add_left ?_ _)⟩
  calc
    _ ≤ (2*n^a)*D*n^56 := by
      have := pow_pos (NeZero.pos n) a
      gcongr
      omega
    _ = _ := by rw [pow_add]; ring

structure Prepared {m : ℕ} [NeZero m] {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ}
    {j : Fin (m+1)} {r : Ready p q} {big : Hub q j} {L : ℕ} (P : Books r big L)
    (T : Finset Space) (M k R a H K : ℕ) (F : Finset (Edge (m+1))) : Prop where
  large : Large p q j T M k R a K F
  good : Good p q j T (H*(m+1)^17) F
  present : packed P F = F

theorem prepare (M k R H J : ℕ) :
    ∃ K : ℕ, ∀ {m : ℕ} [NeZero m] {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ}
      {j : Fin (m+1)} {r : Ready p q} {big : Hub q j} (P : Books r big (J*(m+1)^7))
      (T : Finset Space) (a : ℕ), ∃ F, Prepared P T M k R a H K F := by
  obtain ⟨D,goal⟩ := rounds M k R
  obtain ⟨C,cost⟩ := JointCycleStar.cost J 7
  obtain ⟨W,test⟩ := JointOrderStar.price H
  refine ⟨D+C+W,?_⟩
  intro m _ p q j r big P T a
  let U := pool p q j T
  let V := trim p q j T (H*(m+1)^17) U
  have vu : V ⊆ U := filter_subset ..
  have cap : (U \ V).card ≤ W*(m+1)^55 := test r big (Subset.refl U)
  have fees : (V \ packed P V).card ≤ C*(m+1)^51 := (charge P vu).trans (cost P)
  obtain ⟨F,sub,chain,pay⟩ := goal r big ((packed_sub P V).trans vu) a
  refine ⟨F,⟨chain,?_⟩,(clean p q j T _ U).restrict (sub.trans (packed_sub P V)),?_⟩
  · have up : C*(m+1)^51 ≤ C*(m+1)^(56+a) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    have high : W*(m+1)^55 ≤ W*(m+1)^(56+a) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    have e := card_sdiff_add_card_eq_card vu
    have f := card_sdiff_add_card_eq_card (packed_sub P V)
    change U.card ≤ _
    rw [add_mul,add_mul]
    omega
  exact filter_true_of_mem fun _ he => (mem_filter.mp (sub he)).2

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderFamily
