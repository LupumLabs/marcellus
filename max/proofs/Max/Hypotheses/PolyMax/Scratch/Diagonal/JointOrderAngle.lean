import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderChord

/-! # An angular restriction on reuse with no spanning hypothesis

At an ordered pair x,y, every actual user must pass the chord test.
The orientation reverses together with the chord at the other end.
The estimate is effective when the length in units of the site gap
and the detector tolerance are small compared with Jacobian energy
in units of the squared unsigned slope.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderAngle

open Electrostatics Conditioned SignSpread.EventModel Resolution.SplitScale
open JointMixedSliceMap JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeletePairs
open JointMixedNetwork JointMixedStar JointMixedMate JointMixedLinear JointMixedRegularTest
open JointOrderStar JointOrderSpread JointOrderFour JointOrderChord JointOrderReuse
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {T : Finset Space} {F : Finset (Edge n)} {x y v : Space}

omit [NeZero n] in
private theorem coordinate {a b c t D : ℝ} (nn : 0 ≤ D) (hi : |a| ≤ t)
    (pos : D ≤ |b| → 0 < (a*c)*b) :
    -(D*t) ≤ (if 0 < c then (1:ℝ) else -1) * (a*b) := by
  have tp := (abs_nonneg _).trans hi
  rcases le_or_gt D |b| with high|low
  · have h : 0 < c*(a*b) := (pos high).trans_eq (by ring)
    refine (neg_nonpos.mpr (mul_nonneg nn tp)).trans ?_
    split
    · rename_i hp
      rw [one_mul]
      exact (pos_of_mul_pos_right h hp.le).le
    rename_i hp
    rw [neg_one_mul,neg_nonneg]
    exact le_of_not_gt fun gt => h.not_ge (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hp) gt.le)
  have e : |a*b| ≤ D*t := by
    rw [abs_mul,mul_comm]
    exact mul_le_mul low.le hi (abs_nonneg _) nn
  split
  · simpa using (abs_le.mp e).1
  simpa using neg_le_neg (abs_le.mp e).2

theorem projection (r : Ready p q) (di : Directed q i j) (pair : Paired p q i j x y)
    (tx : x ∈ T) (out : x ∉ bad p q j T m) :
    let V := JointOrderCharge.vector p q i j x;
    -(3 * tol m * slope p q x^2 * dist x y) ≤
      orientation p q x * ∑ k, (x-y) k * read (J p q x) k V := by
  intro V
  have one (k : Axis) := coordinate
    (mul_nonneg (pos m).le (sq_nonneg (slope p q x)))
    (show |x k - y k| ≤ dist x y from (coord_le k (x-y)).trans_eq (dist_eq_norm x y).symm)
    (c := jac p q x) (b := read (J p q x) k V) (oriented r di pair tx out k)
  rw [orientation,Finset.mul_sum,Fin.sum_univ_three]
  simp only [PiLp.sub_apply]
  linarith only [one 0,one 1,one 2]

def Allowed (p : Fin n → Space) (q : Fin n → ℝ) (x y : Space) (m : ℕ) (v : Space) :=
  energy (J p q x) * (orientation p q x * ⟪x-y,v⟫) ≤
    (4096 * (dist x y / gap p x) + 6 * tol m) * slope p q x^2 * dist x y

theorem necessary (r : Ready p q) (di : Directed q i j) (pair : Paired p q i j x y)
    (tx : x ∈ T) (out : x ∉ bad p q j T m) :
    Allowed p q x y m (JointOrderCharge.vector p q i j x) := by
  have rx := (ends r di pair).1
  have ry := (ends r di (JointMixedMate.reverse pair)).1
  let V := JointOrderCharge.vector p q i j x
  let D := fderiv ℝ (field p q) x
  let e := orientation p q x
  have a : e * ⟪D (x-y),D V⟫ ≤ 2048 * (dist x y / gap p x) * slope p q x^2 * dist x y := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,unit,one_mul]
    exact estimate rx ry (JointOrderCharge.size ..)
  have b := projection r di pair tx out
  have c := congrArg (fun u : ℝ => e * u) (adjugate rx.1 q (x-y) V)
  change -(3 * tol m * slope p q x^2 * dist x y) ≤
    e * ∑ k, (x-y) k * read (J p q x) k V at b
  change energy (J p q x) * (e * ⟪x-y,V⟫) ≤ _
  dsimp only [D] at a
  dsimp only at c
  linarith only [a,b,c]

def eligible (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x y : Space) (m : ℕ) :=
  (senders j).filter fun i =>
    Allowed p q x y m (JointOrderCharge.vector p q i j x) ∧
    Allowed p q y x m (JointOrderCharge.vector p q i j y)

theorem symmetric (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x y : Space) (m : ℕ) :
    eligible p q j x y m = eligible p q j y x m := by
  simp only [eligible,and_comm]

theorem both (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (x y : Space) :
    users p q j T F x y ⊆ eligible p q j x y m := by
  intro a ha
  obtain ⟨mem,rfl⟩ := Finset.mem_filter.mp ha
  have h := used r big sub mem
  have dir := JointOrderSides.direction big sub mem
  obtain ⟨tx,out⟩ := good.start mem
  obtain ⟨ty,away⟩ := good.start h.2.2.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨dir.ne,Finset.mem_univ _⟩,
    necessary r dir h.1 tx out,necessary r dir (JointMixedMate.reverse h.1) ty away⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderAngle
