import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseColumn

/-! # Concentration on one donor from a population of comparisons

Choose any nonempty set of candidate senders. At each original
start allow the anchor, its sampled point and the agreeing subset
to change. Sum failures over starts and then select one sender,
including its own credit in the same inequality. Each failure
costs strictly more than one unit, so H+1 units pay at most H.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseAverage

open Electrostatics Challenge JointWeakDeleteGeneric JointWeakDeleteTips
open JointMixedStar JointMixedNetwork JointMixedMinority JointMixedMate JointOrderStar
open JointBridgeEnd JointBridgeRequest Finset
open JointDoseInventory JointCycleEnds JointCyclePairing JointCycleInventory
open JointOrderReuse JointBridgeSection JointDoseForce JointDoseMargin
open SignSpread.EventModel JointMixedLocus
open JointDosePopulation
open JointDoseColumn
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j l : Fin n}
  {T : Finset Space} {F : Finset (Edge n)} {x y u v : Space}
  {k : Axis} {w : JointMixedSliceMap.Point}
  {S V : Finset ↥(senders j)} {H N : ℕ}

def unpaid (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m : ℕ) (S : Finset ↥(senders j)) (x : Space) :=
  S.filter fun l => x ∉ saved p q j T F m l.val

def Price (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m : ℕ) (S : Finset ↥(senders j)) (x : Space) (c : ℕ) :=
  S.card ≤ c ∨
    ∃ u v, (x = u ∨ x = v) ∧ ∃ i ∈ users p q j T F u v, ∃ k,
      ∃ w ∈ component p q i j u, ∃ V ⊆ S, ∃ H, (S \ V).card + H ≤ c ∧
        (∀ l ∈ V, Agree p q i l.val j u k m) ∧
        Affordable V (fun l => capacity p q l.val j k w.2) (demand p q k w.2) (H+1)

theorem local_price {c : ℕ} (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (test : Price p q j T F m S x c) :
    (unpaid p q j T F m S x).card ≤ c := by
  rcases test with low|⟨u,v,eq,i,hi,k,w,hw,V,inc,H,low,agree,pay⟩
  · exact (card_le_card (filter_subset ..)).trans low
  let D := unpaid p q j T F m S x
  have charge : (D ∩ V).card ≤ H := by
    refine sharp pay (fun _ _ => abs_nonneg _) inter_subset_right ?_
    intro l hl
    obtain ⟨miss,yes⟩ := mem_inter.mp hl
    by_contra! bad
    have both := saves r big sub good hi l.property (agree l yes) ⟨w,hw,bad⟩
    exact (mem_filter.mp miss).2 (eq.elim (fun e => e.symm ▸ both.1)
      (fun e => e.symm ▸ both.2))
  have bound : (D \ V).card ≤ (S \ V).card :=
    card_le_card (sdiff_subset_sdiff (filter_subset ..) Subset.rfl)
  rw [← card_sdiff_add_card_inter D V]
  exact (Nat.add_le_add bound charge).trans low

theorem total (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m : ℕ) (S : Finset ↥(senders j)) :
    ∑ l ∈ S, (T.card - (saved p q j T F m l.val).card) =
      ∑ x ∈ T, (unpaid p q j T F m S x).card := by
  have eq (l : ↥(senders j)) :
      T.card - (saved p q j T F m l.val).card =
        ∑ x ∈ T, if x ∉ saved p q j T F m l.val then 1 else 0 := by
    rw [← card_filter,← card_sdiff_of_subset (JointDoseInventory.kept ..)]
    congr 1
    ext x
    simp
  simp_rw [eq,unpaid,card_filter]
  exact sum_comm

theorem select_by_count (nonempty : S.Nonempty)
    (b : ↥(senders j) → ℕ) (c : Space → ℕ)
    (test : ∀ x ∈ T, (unpaid p q j T F m S x).card ≤ c x)
    (budget : n*(∑ x ∈ T, c x) ≤ S.card*N + n*(2*∑ l ∈ S, b l)) :
    ∃ l ∈ S, n*(T.card - (saved p q j T F m l.val).card - 2*b l) ≤ N := by
  have cap := sum_le_sum test
  rw [← total] at cap
  by_contra! fail
  have bad (l) (hl : l ∈ S) :
      N + n*(2*b l) < n*(T.card - (saved p q j T F m l.val).card) := by
    have h := fail l hl
    rw [Nat.mul_sub] at h
    omega
  have strict := sum_lt_sum_of_nonempty nonempty bad
  rw [sum_add_distrib,sum_const,smul_eq_mul,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum] at strict
  exact strict.not_ge ((Nat.mul_le_mul_left n cap).trans budget)

theorem select (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (nonempty : S.Nonempty)
    (b : ↥(senders j) → ℕ) (c : Space → ℕ) (test : ∀ x ∈ T, Price p q j T F m S x (c x))
    (budget : n*(∑ x ∈ T, c x) ≤ S.card*N + n*(2*∑ l ∈ S, b l)) :
    ∃ l ∈ S, n*(T.card - (saved p q j T F m l.val).card - 2*b l) ≤ N :=
  select_by_count nonempty b c (fun x hx => local_price r big sub good (test x hx)) budget

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseAverage
