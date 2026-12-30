import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderSides

/-! # Two different sources of donor excess on the same physical family

Group by the actual opposite root. Every group pays for its donors
beyond three. Cap the rest at three per group and leave six per
start. The remaining capped charge is covered entirely by mates
with no visible donor. The common-mate charge includes all donors,
even when the visible test sees only some of them.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderReuse

open JointWeakDeleteGeneric JointMixedNetwork JointMixedStar JointMixedMate
open JointMixedGroupPrice JointOrderStar JointOrderSides JointSliceExcess Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m R : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {j i : Fin n}
  {T : Finset Space} {F : Finset (Edge n)} {x y : Space}

def users (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (x y : Space) :=
  (donors T x F).filter fun i => mate p q i j x = y

theorem reverse (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T) :
    users p q j T F x y = users p q j T F y x := by
  have back {u v} {a : Fin n} (ha : a ∈ users p q j T F u v) : a ∈ users p q j T F v u := by
    obtain ⟨mem,rfl⟩ := mem_filter.mp ha
    have h := used r big sub mem
    exact mem_filter.mpr ⟨h.2.2.1,h.2.2.2.1⟩
  exact Subset.antisymm (fun _ => back) (fun _ => back)

def shared (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (x : Space) :=
  ∑ y ∈ T, ((users p q j T F x y).card - 3)

def capped (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (x : Space) :=
  ∑ y ∈ T, min 3 (users p q j T F x y).card

def diverse (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (x : Space) := capped p q j T F x - 6

def bill (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) :=
  ∑ x ∈ T, (shared p q j T F x + diverse p q j T F x)

theorem split (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T) (x : Space) :
    (donors T x F).card = shared p q j T F x + capped p q j T F x := by
  have map : Set.MapsTo (fun i => mate p q i j x) ↑(donors T x F) ↑T :=
    fun _ h => (used r big sub h).2.1
  rw [card_eq_sum_card_fiberwise map,shared,capped,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  unfold users
  omega

theorem compare (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T) :
    bill p q j T F ≤ excess T F ∧ excess T F ≤ bill p q j T F + 3*T.card := by
  constructor
  · refine sum_le_sum fun x _ => ?_
    by_cases high : 0 < shared p q j T F x
    · have cap : 3 ≤ capped p q j T F x := by
        unfold shared at high
        obtain ⟨y,hy,pos⟩ := exists_ne_zero_of_sum_ne_zero high.ne'
        refine le_trans ?_ (single_le_sum (f := fun y => min 3 (users p q j T F x y).card)
          (fun _ _ => Nat.zero_le _) hy)
        omega
      rw [split r big sub,diverse]
      omega
    rw [split r big sub,diverse]
    omega
  have e : 3*T.card = ∑ _x ∈ T, 3 := by rw [sum_const,smul_eq_mul,mul_comm]
  rw [e,bill,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [split r big sub,diverse]
  omega

variable [NeZero n]

def unseen (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (x : Space) :=
  (T \ neighbors p q j T F x).filter fun y => (users p q j T F x y).Nonempty

theorem invisible (hy : y ∈ unseen p q j T F x) (hi : i ∈ users p q j T F x y) :
    i ∈ shadow p q j T F x := by
  obtain ⟨mem,rfl⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem,fun seen => (mem_sdiff.mp (mem_filter.mp hy).1).2
    (mem_image_of_mem _ (mem_filter.mpr ⟨mem,seen⟩))⟩

theorem different (r : Ready p q) (big : Hub q j) (h : Rich p q j T 0 m R F)
    (good : Good p q j T (2*n^17) F) (x : Space) :
    diverse p q j T F x ≤ ∑ y ∈ unseen p q j T F x, min 3 (users p q j T F x y).card ∧
    (∑ y ∈ unseen p q j T F x, min 3 (users p q j T F x y).card) ≤
      min (3*(unseen p q j T F x).card) (shadow p q j T F x).card := by
  let f (y : Space) := min 3 (users p q j T F x y).card
  let S := neighbors p q j T F x
  let U := unseen p q j T F x
  have bound (A : Finset Space) : A.sum f ≤ 3*A.card := by
    simpa only [smul_eq_mul,mul_comm] using
      sum_le_card_nsmul A f 3 (fun _ _ => min_le_left ..)
  have sub : S ⊆ T := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact (used r big h.family.mixed (mem_filter.mp ha).1).2.1
  constructor
  · have cut : U.sum f = (T \ S).sum f := by
      apply sum_subset (filter_subset ..)
      intro y hy no
      have empty : ¬(users p q j T F x y).Nonempty :=
        fun ne => no (mem_filter.mpr ⟨hy,ne⟩)
      simp [not_nonempty_iff_eq_empty.mp empty]
    have pay : S.sum f ≤ 3*2 := (bound _).trans (Nat.mul_le_mul_left _ (two r big h good x))
    change T.sum f - 6 ≤ U.sum f
    rw [cut,← sum_sdiff sub]
    exact Nat.sub_le_iff_le_add.mpr (Nat.add_le_add_left pay _)
  apply le_min (bound U)
  refine le_trans (sum_le_sum (fun y (_ : y ∈ U) => min_le_right 3
    (users p q j T F x y).card)) ?_
  unfold users
  rw [sum_card_fiberwise_eq_card_filter]
  apply card_le_card
  intro a ha
  obtain ⟨mem,hy⟩ := mem_filter.mp ha
  exact invisible hy (mem_filter.mpr ⟨mem,rfl⟩)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderReuse
