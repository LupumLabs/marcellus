import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSlicePhysical

/-! # All-time spatial crowding after a polynomial debit

Use any subfamily of the original mixed components of a single directed
transfer. Charge a component once if it passes the determinant test or
has a single sparse observation, including the initial time.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceCost

open Set JointWeakDeleteGeneric JointWeakDeleteTips JointMixedMinority JointMixedRegions
  JointMixedRegularPrice JointSlicePhysical
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n L k : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {T : Finset Space} {F : Finset Block}

def Dense (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (L k : ℕ)
    (F : Finset Block) (C : Block) :=
  ¬ Exposed p q i j (L+10) C ∧ ∀ w ∈ C, k < number p q i j L F w

def failing (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (L k : ℕ)
    (F : Finset Block) :=
  F.filter fun C => ¬ Dense p q i j L k F C

omit [NeZero n] in
private theorem absorb (K L : ℕ) :
    K*n*(L+1)^3 ≤ K*n^3*(L+1)^9 :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 3 ≠ 0) _))
    (Nat.pow_le_pow_right (by omega) (by decide))

theorem cost :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
      {T : Finset Space} {F : Finset Block},
      Ready p q → Directed q i j → F ⊆ mixed p q i j T → ∀ L k : ℕ, 0 < k →
      (failing p q i j L k F).card ≤ K*n^3*(L+1)^9*k := by
  obtain ⟨H,see⟩ := JointMixedRegularPrice.count
  obtain ⟨A,first⟩ := starting
  obtain ⟨B,later⟩ := moving
  refine ⟨H*11^3 + A + B,?_⟩
  intro n _ p q i j T F r d sub L k hk
  let low (C : Block) (w : ℝ × Space) := w ∈ C ∧ number p q i j L F w ≤ k
  let U := F.filter fun C => ¬ Exposed p q i j (L+10) C ∧ ∃ x, low C (0,x)
  let V := F.filter fun C => ¬ Exposed p q i j (L+10) C ∧ ∃ w : ℝ × Space, 0 < w.1 ∧ low C w
  have su : U ⊆ F := Finset.filter_subset ..
  have sv : V ⊆ F := Finset.filter_subset ..
  have cover : failing p q i j L k F ⊆ exposed p q i j (L+10) T ∪ U ∪ V := by
    intro C hc
    obtain ⟨mem,bad⟩ := Finset.mem_filter.mp hc
    by_cases vis : Exposed p q i j (L+10) C
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨sub mem,vis⟩))
    have miss : ¬ ∀ w ∈ C, k < number p q i j L F w := fun h => bad ⟨vis,h⟩
    push Not at miss
    obtain ⟨⟨s,x⟩,hw,small⟩ := miss
    have nonneg : 0 ≤ s := ((data r d (sub mem)).2.2.2 _ hw).1.1
    rcases nonneg.eq_or_lt with e|pos
    · subst s
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨mem,vis,x,hw,small⟩))
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem,vis,(s,x),pos,hw,small⟩)
  have pc : (exposed p q i j (L+10) T).card ≤ H*11^3*n^3*(L+1)^9*k := by
    calc
      _ ≤ H*n*(L+10+1)^3 := see r d _ _
      _ ≤ H*n*(11*(L+1))^3 := by gcongr; omega
      _ = H*11^3*n*(L+1)^3 := by ring
      _ ≤ _ := (absorb (n := n) _ _).trans (Nat.le_mul_of_pos_right _ hk)
  have pu : U.card ≤ A*n^3*(L+1)^9*k := by
    refine (first r d (su.trans sub) (fun _ h => (Finset.mem_filter.mp h).2.1) ?_).trans
      (Nat.mul_le_mul_right k (absorb (n := n) _ _))
    intro C hc
    obtain ⟨x,hx,b⟩ := (Finset.mem_filter.mp hc).2.2
    exact ⟨x,hx,(JointSliceCharge.mono su _ _ _).trans b⟩
  have pv : V.card ≤ B*n^3*(L+1)^9*k := by
    apply later r d (sv.trans sub) (fun _ h => (Finset.mem_filter.mp h).2.1)
    intro C hc
    obtain ⟨w,pos,hw,b⟩ := (Finset.mem_filter.mp hc).2.2
    exact ⟨w,hw,pos,(JointSliceCharge.mono sv _ _ _).trans b⟩
  calc
    _ ≤ _ := Finset.card_le_card cover
    _ ≤ _ := Finset.card_union_le ..
    _ ≤ _ := Nat.add_le_add ((Finset.card_union_le ..).trans (Nat.add_le_add pc pu)) pv
    _ = _ := by ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceCost
