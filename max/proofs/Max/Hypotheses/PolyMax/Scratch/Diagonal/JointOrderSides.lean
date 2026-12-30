import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderPivot

/-! # At most two distinct visible mates at one start

The rounds already force the required small spatial determinant.
No lower bound on the strength or duration of a transfer is used.
The pivot is common to every donor at x, including donors that
become visible via different initial coordinates.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderSides

open Electrostatics Conditioned SignSpread.EventModel JointWeakDeleteGeneric JointWeakDeleteTips
open JointWeakDeleteMerge JointWeakDeleteSpine JointMixedNetwork JointMixedStar JointMixedMate
open JointMixedLocus JointMixedScaleBudget JointMixedGroupPrice JointMixedLinear
open JointMixedRegularTest JointOrderScale JointOrderStar JointOrderSpread Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m R : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {T : Finset Space} {F : Finset (Edge n)} {x : Space}

def Bright (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) (i : Fin n) :=
  ∃ k, Visible p q (merge q i j) k (n^17) x

def light (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (x : Space) :=
  (donors T x F).filter (Bright p q j x)

def shadow (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (x : Space) :=
  (donors T x F).filter fun i => ¬Bright p q j x i

def neighbors (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (x : Space) :=
  (light p q j T F x).image fun i => mate p q i j x

omit [NeZero n] in
theorem direction (big : Hub q j) (sub : F ⊆ pool p q j T) (hi : i ∈ donors T x F) :
    Directed q i j := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  exact ⟨(mem_erase.mp (JointMixedNetwork.member.mp (sub (mem_filter.mp he).1)).1).1,big _⟩

theorem response (off : ∀ l, x ≠ p l) (sp : 0 < slope p q x) (i j : Fin n) (k : Axis) (l : ℕ) :
    Visible p q (merge q i j) k l x ↔ tol l * slope p q x^2 ≤
      |read (J p q x) k (JointOrderCharge.vector p q i j x)| := by
  rw [Visible,JointOrderCharge.test off,abs_mul,abs_of_pos sp,← read_eq,
    show tol l * slope p q x ^ 3 = slope p q x * (tol l * slope p q x ^ 2) by ring,
    mul_le_mul_iff_right₀ sp]

theorem quiet (r : Ready p q) (big : Hub q j) (h : Rich p q j T 0 m R F)
    (hi : i ∈ donors T x F) :
    Equilibrium p q x ∧ |(J p q x).det| < tol (10*n^18+86) * slope p q x^3 := by
  have sub : F ⊆ pool p q j T := h.family.mixed
  have u := used r big sub hi
  have root := (ends r (direction big sub hi) u.1).1
  refine ⟨root,?_⟩
  have no := h.family.quiet _ u.2.2.2.2 _ (includes n (le_refl 18)) (by
    exact pow_pos (NeZero.pos n) _)
  rw [J,JointMixedJacobian.exact_det root.1]
  by_contra! high
  refine no (Or.inl ⟨(0,x),seated root _ _,?_⟩)
  simpa [Clear,load,probe] using high

theorem pivot (r : Ready p q) (big : Hub q j) (h : Rich p q j T 0 m R F) (x : Space) :
    ∃ k, ∀ i ∈ light p q j T F x, Visible p q (merge q i j) k (2*n^17) x := by
  rcases (light p q j T F x).eq_empty_or_nonempty with empty|⟨i,hi⟩
  · exact ⟨0,by simp [empty]⟩
  obtain ⟨root,low⟩ := quiet r big h (mem_filter.mp hi).1
  have sp := slope_pos ⟨i,r.prepared.active i⟩ root.1
  have small : 2*n^17+6 ≤ 10*n^18+86 := by
    have := Nat.pow_le_pow_right (NeZero.pos n) (by decide : 17 ≤ 18)
    omega
  have low' := low.le.trans (mul_le_mul_of_nonneg_right (JointOrderPivot.mono small)
    (pow_pos sp 3).le)
  have pos' := mul_pos (pos (n^17)) (pow_pos sp 2)
  obtain ⟨k,hk⟩ := JointOrderPivot.common (fun i => JointOrderCharge.vector p q i j x)
    (JointMixedLinear.size root.1 q) (fun _ => JointOrderCharge.size ..) pos'
    (JointOrderPivot.fee sp low')
  refine ⟨k,?_⟩
  intro a ha
  obtain ⟨_,l,hl⟩ := mem_filter.mp ha
  rw [response root.1 sp] at hl ⊢
  refine le_trans ?_ (hk a l hl)
  have le : n^17+1 ≤ 2*n^17 := by have := pow_pos (NeZero.pos n) 17; omega
  refine (mul_le_mul_of_nonneg_right (JointOrderPivot.mono le) (sq_nonneg _)).trans_eq ?_
  rw [JointOrderPivot.half]
  ring

theorem two (r : Ready p q) (big : Hub q j) (h : Rich p q j T 0 m R F)
    (good : Good p q j T (2*n^17) F) (x : Space) :
    (neighbors p q j T F x).card ≤ 2 := by
  obtain ⟨k,seen⟩ := pivot r big h x
  have sub : F ⊆ pool p q j T := h.family.mixed
  let side (y : Space) := decide (x k < y k)
  have one : Set.InjOn side (neighbors p q j T F x) := by
    intro y hy z hz e
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    have ua := (mem_filter.mp ha).1
    have ub := (mem_filter.mp hb).1
    obtain ⟨tx,out⟩ := good.start ua
    exact JointOrderMates.neighbor r (direction big sub ua) (direction big sub ub)
      (used r big sub ua).1 (used r big sub ub).1 tx out (seen a ha) (seen b hb)
      (by simpa only [side,decide_eq_decide] using e)
  rw [← card_image_iff.mpr one]
  exact (card_le_univ _).trans_eq Fintype.card_bool

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderSides
