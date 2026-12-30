import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchMenu

/-! # Count every start with an affordable leading column

Fix the pool size first. The successful tickets give one
regular array on h+4 sites and an injection of distinct original
starts. In particular, for fixed h and b this is a direct
polynomial population estimate without an occupancy assumption.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchRoll

open Electrostatics Challenge JointWeakDeleteGeneric JointMixedNetwork JointMixedStar
open JointOrderStar JointBatchProbe JointBatchGrid JointBatchTrim JointBatchTune
open JointBatchMenu JointBatchThrough JointBatchLimit JointBatchSupport
open JointBatchResponse Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m b h : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
  {x : Space} {T X : Finset Space} {F : Finset (Edge n)} {V : Finset ↥(senders j)}

def rows (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m b h : ℕ) :=
  T.filter (covers p q j T F m b h)

theorem protect :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
      {T X : Finset Space} {F : Finset (Edge n)} {m b h : ℕ},
      Ready p q → Hub q j → F ⊆ pool p q j T → Good p q j T m F → h+4 < n →
      X.Nonempty → X ⊆ rows p q j T F m b h →
      ∃ (e : Fin (h+4) ↪ Fin n) (v : Fin (h+4) → ℝ) (U : Finset Space),
        JointWeakDeleteIndex.Regular (p ∘ e) v ∧ U ⊆ X ∧
          X.card ≤ budget n b h * (U.card + K*n^2*(bits m b n+1)^3) ∧
          ∃ f : U → Space, Function.Injective f ∧ (∀ x, Nondegenerate (p ∘ e) v (f x)) ∧
            ∀ x z, Reach p q (pad e v) x.val z ↔ z = f x := by
  obtain ⟨K,pay⟩ := JointBatchPay.common
  refine ⟨K,?_⟩
  intro n _ p q j T X F m b h r big sub good hn ne inc
  obtain ⟨I,Q,num,zero,le⟩ := JointBatchMenu.choose r big sub good hn
    (inc.trans (filter_subset _ _)) ne (fun _ hx => (mem_filter.mp (inc hx)).2)
  have full := pay r big (by omega) (by omega) zero (bits m b n) T X
    (inc.trans (filter_subset _ _))
  rw [num] at full
  obtain ⟨e,v,U,_,reg,keep,price,ok⟩ := full
  exact ⟨e,v,U,reg,keep.trans (filter_subset _ _),le.trans (Nat.mul_le_mul_left _ price),ok⟩

theorem count :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
      {T : Finset Space} {F : Finset (Edge n)} {m b h : ℕ},
      Ready p q → Hub q j → F ⊆ pool p q j T → Good p q j T m F → h+4 < n →
      (rows p q j T F m b h).card ≤
        budget n b h * (maxCount (h+4) + K*n^2*(bits m b n+1)^3) := by
  obtain ⟨K,pay⟩ := JointBatchPay.price
  refine ⟨K,?_⟩
  intro n _ p q j T F m b h r big sub good hn
  let X := rows p q j T F m b h
  rcases X.eq_empty_or_nonempty with empty|ne
  · change X.card ≤ _
    rw [empty,card_empty]
    exact Nat.zero_le _
  obtain ⟨I,Q,num,zero,le⟩ := JointBatchMenu.choose r big sub good hn
    (show X ⊆ T from filter_subset _ _) ne (fun _ hx => (mem_filter.mp hx).2)
  have cap := pay r big (by omega) (by omega) zero (bits m b n) X
  rw [num] at cap
  exact le.trans (Nat.mul_le_mul_left _ cap)

theorem polynomial (h : ℕ) :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
      {T : Finset Space} {F : Finset (Edge n)} {b : ℕ},
      Ready p q → Hub q j → F ⊆ pool p q j T → Good p q j T (2*n^17) F → h+4 < n →
      b ≤ n^17 → (rows p q j T F (2*n^17) b h).card ≤ K * 4^b * n^(h+56) := by
  obtain ⟨K,pay⟩ := count
  refine ⟨37*(maxCount (h+4)+K*15^3),?_⟩
  intro n _ p q j T F b r big sub good hn small
  have le := (Nat.choose_le_pow (n-1) h).trans (Nat.pow_le_pow_left (Nat.sub_le n 1) _)
  have cost : bits (2*n^17) b n+1 ≤ 15*n^17 := by
    have := Nat.le_self_pow (by decide : 17 ≠ 0) n
    unfold bits
    omega
  have extra : maxCount (h+4) ≤ maxCount (h+4)*n^53 :=
    Nat.le_mul_of_pos_right _ (pow_pos (NeZero.pos n) _)
  refine (pay r big sub good hn).trans ?_
  calc
    _ ≤ n^h * (37 * 4^b * n^3) * (maxCount (h+4)*n^53+K*n^2*(15*n^17)^3) := by
      unfold budget
      gcongr
    _ = _ := by rw [pow_add]; ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchRoll
