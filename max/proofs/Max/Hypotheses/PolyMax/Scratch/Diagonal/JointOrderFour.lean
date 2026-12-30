import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderSpread

/-! # Four real donors sharing two original roots

For an ordered pair x,y the required coordinate signs depend only
on x,y and the sign at x. If the four signed dipoles generate these
three test vectors with coefficient cost B, sharing the mate forces
the sum of squares of all nine entries of the original derivative
to be at most 6 B 2^(-m) times the squared unsigned slope.

The alternatives are simultaneous over the entire star. The same
charge covers all possible choices of four donors at a bad start.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderFour

open Electrostatics Conditioned SignSpread.EventModel JointWeakDeleteGeneric JointWeakDeleteTips
open JointWeakDeleteMerge JointWeakDeletePairs JointMixedStar JointMixedNetwork JointMixedColumns
open JointMixedMate JointMixedLocus JointMixedLinear JointOrderStar JointOrderScale
open JointMixedRegularTest JointOrderSpread
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n} {d : Donors n}
  {x y : Space} {T : Finset Space} {F : Finset (Edge n)} {B : ℝ}

def Shared (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (d : Donors n) (x y : Space) :=
  applies T F d x ∧ ∀ a, mate p q (d a) j x = y

theorem Shared.physical (h : Shared p q j T F d x y) (r : Ready p q) (big : Hub q j)
    (sub : F ⊆ pool p q j T) (a : Fin 4) :
    Directed q (d a) j ∧ Paired p q (d a) j x y ∧ x ∈ T ∧ y ∈ T ∧
      (⟨d a,component p q (d a) j x⟩ : Edge n) ∈ F := by
  have active := h.1.2 a
  have use := used r big sub active
  dsimp only at use
  rw [h.2 a] at use
  have mem := use.2.2.2.2
  have hi := (JointMixedNetwork.member.mp (sub mem)).1
  obtain ⟨e,he,_⟩ := Finset.mem_image.mp active
  exact ⟨⟨(Finset.mem_erase.mp hi).1,big _⟩,use.1,
    (Finset.mem_filter.mp (Finset.mem_filter.mp he).2).1,use.2.1,mem⟩

theorem Shared.reverse (h : Shared p q j T F d x y) (r : Ready p q) (big : Hub q j)
    (sub : F ⊆ pool p q j T) : Shared p q j T F d y x := by
  have back (a) : d a ∈ donors T y F ∧ mate p q (d a) j y = x := by
    have u := used r big sub (h.1.2 a)
    dsimp only at u
    rw [h.2 a] at u
    exact ⟨u.2.2.1,u.2.2.2.1⟩
  exact ⟨⟨h.1.1,fun a => (back a).1⟩,fun a => (back a).2⟩

variable [NeZero n]

def directions (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (d : Donors n) (x : Space) :=
  fun a => JointOrderCharge.vector p q (d a) j x

def facing (p : Fin n → Space) (q : Fin n → ℝ) (x y : Space) (k : Axis) :=
  (x k - y k) * jac p q x

def Covers (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (d : Donors n)
    (x y : Space) (B : ℝ) :=
  ∀ k, Represents (directions p q j d x) B (target (facing p q x y k) k)

def Flat (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (m : ℕ) (B : ℝ) :=
  energy (J p q x) ≤ 6*B*tol m*slope p q x^2

theorem covers (s : Surrounds (directions p q j d x) B) (y : Space) :
    Covers p q j d x y B := by
  intro k
  unfold target
  split
  · exact (s k).1
  exact (s k).2

theorem oriented (r : Ready p q) (di : Directed q i j) (pair : Paired p q i j x y)
    (tx : x ∈ T) (out : x ∉ bad p q j T m) (k : Axis) :
    let u := JointOrderCharge.vector p q i j x
    tol m * slope p q x^2 ≤ |read (J p q x) k u| →
      0 < facing p q x y k * read (J p q x) k u := by
  have off := (ends r di pair).1.1
  have sp := slope_pos ⟨i,r.prepared.active i⟩ off
  intro u high
  have vis : Visible p q (merge q i j) k m x := by
    rw [Visible,JointOrderCharge.test off,abs_mul,abs_of_pos sp,← read_eq]
    exact le_trans (le_of_eq (by ring : tol m * slope p q x ^ 3 =
      slope p q x * (tol m * slope p q x ^ 2))) (mul_le_mul_of_nonneg_left high sp.le)
  have pos := (JointOrderMates.single r di pair tx out vis).2
  rw [JointOrderSign.Aligned,JointOrderCharge.test off,mul_left_comm] at pos
  rw [read_eq]
  exact pos_of_mul_pos_right pos sp.le

theorem collapse (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (h : Shared p q j T F d x y) (out : x ∉ bad p q j T m)
    (cover : Covers p q j d x y B) : Flat p q x m B := by
  obtain ⟨d0,p0,_,_,_⟩ := h.physical r big sub 0
  have off := (ends r d0 p0).1.1
  have signs (k a) := oriented r (h.physical r big sub a).1 (h.physical r big sub a).2.1
    (h.physical r big sub a).2.2.1 out k
  exact (cone off _ cover (mul_nonneg (pos m).le (sq_nonneg (slope p q x))) signs).trans_eq
    (by ring)

theorem necessary (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (h : Shared p q j T F d x y) :
    (Covers p q j d x y B → Flat p q x m B) ∧ (Covers p q j d y x B → Flat p q y m B) := by
  have rev := h.reverse r big sub
  exact ⟨collapse r big sub h (good.start (h.1.2 0)).2,
    collapse r big sub rev (good.start (rev.1.2 0)).2⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderFour
