import Mhd.Kyp.Hall.Locality.PhysicalAffineKernel

/-!
# Polynomials for even and odd displacements

In the squared frequency y, even displacements give A and odd ones
give √y B. One application of the centered difference advances the
even correlation, and one more advances the odd correlation.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
noncomputable section

open Matrix Mhd.HallCycle RadiusBound Polynomial
open scoped Fin.CommRing

variable {m : ℕ} [NeZero (2*m)]

private def hops : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1,1)
  | n+1 =>
    let (a,b) := hops n
    let c := a - 2*X*b
    (c,b + 2*c)

def even (n : ℕ) := (hops n).1
def odd (n : ℕ) := (hops n).2

private theorem even_step (n : ℕ) : even (n+1) = even n - 2*X*odd n := rfl
private theorem odd_step (n : ℕ) : odd (n+1) = odd n + 2*even (n+1) := rfl

theorem degree (n : ℕ) : (even n).natDegree ≤ n ∧ (odd n).natDegree ≤ n := by
  induction n with
  | zero => simp [even,odd,hops]
  | succ n ih =>
    have e : (even (n+1)).natDegree ≤ n+1 := by
      rw [even_step]
      refine (natDegree_sub_le _ _).trans (max_le (by omega) ?_)
      rw [mul_assoc]
      exact (natDegree_C_mul_le (2:ℝ) _).trans
        (natDegree_mul_le.trans (by rw [natDegree_X]; omega))
    refine ⟨e,?_⟩
    rw [odd_step]
    exact (natDegree_add_le _ _).trans
      (max_le (by omega) ((natDegree_C_mul_le (2:ℝ) _).trans e))

private def corr (x y : Field m) (t : Site m) := x ⬝ᵥ shift y t

private theorem flip (x y : Field m) (t : Site m) : corr x y (-t) = corr y x t := by
  rw [corr,corr,dotProduct_comm]
  symm
  refine Fintype.sum_equiv (Equiv.addRight t) _ _ (fun j => ?_)
  simp [shift]

private theorem skew (w : Waves m) (i : Site m) (hi : w.s i ≠ 0) (t : Site m) :
    corr (w.f i) (w.g i) (-t) = -corr (w.f i) (w.g i) t ∧
    corr (w.g i) (w.g i) t = corr (w.f i) (w.f i) t := by
  have sc (a : ℝ) (x : Field m) : shift (a • x) t = a • shift x t := rfl
  have h := C_skew (w.f i) (shift (w.f i) t)
  have g := C_skew (w.f i) (shift (w.g i) t)
  rw [flip]
  unfold corr
  simp only [← shift_C,w.forward,w.backward,sc,dotProduct_smul,smul_dotProduct,smul_eq_mul] at h g
  constructor <;> apply mul_left_cancel₀ hi <;> linarith only [h,g]

private theorem diff (x y : Field m) (t : Site m) :
    corr x y (t+1) - corr x y (t-1) = 2*corr x (Cycle.C y) t := by
  have e : shift y (t+1) - shift y (t-1) = (2:ℝ) • shift (Cycle.C y) t := by
    funext j
    simp [shift,Cycle.C,← add_assoc,← add_sub_assoc]
    ring
  rw [corr,corr,corr,← dotProduct_sub,e,dotProduct_smul,smul_eq_mul]

private theorem steps (w : Waves m) (i t : Site m) :
    corr (w.f i) (w.f i) (t+1) - corr (w.f i) (w.f i) (t-1) =
      -2*w.s i*corr (w.f i) (w.g i) t ∧
    corr (w.f i) (w.g i) (t+1) - corr (w.f i) (w.g i) (t-1) =
      2*w.s i*corr (w.f i) (w.f i) t := by
  have sc (a : ℝ) (x y : Field m) : corr x (a • y) t = a*corr x y t := by
    rw [corr,show shift (a • y) t = a • shift y t from rfl,dotProduct_smul]
    rfl
  rw [diff,diff,w.forward,w.backward,sc,sc]
  constructor <;> ring

private theorem values (w : Waves m) (i : Site m) (hi : w.s i ≠ 0) (n : ℕ) :
    corr (w.f i) (w.f i) (↑(2*n)) = (even n).eval (w.s i^2) ∧
    corr (w.f i) (w.g i) (↑(2*n+1)) = w.s i * (odd n).eval (w.s i^2) := by
  induction n with
  | zero =>
    have h := (steps w i 0).2
    have e : corr (w.f i) (w.f i) 0 = 1 := by
      rw [corr,show shift (w.f i) 0 = w.f i by ext; simp [shift],w.magnetic,if_pos rfl]
    rw [zero_add,zero_sub,(skew w i hi 1).1,e] at h
    simp [even,odd,hops,e]
    linarith
  | succ n ih =>
    have a := (steps w i (↑(2*n+1))).1
    have b := (steps w i (↑(2*(n+1)))).2
    rw [show (↑(2*n+1) : Site m)+1 = ↑(2*(n+1)) by push_cast; ring,
      show (↑(2*n+1) : Site m)-1 = ↑(2*n) by push_cast; ring,ih.1,ih.2] at a
    rw [show (↑(2*(n+1)) : Site m)+1 = ↑(2*(n+1)+1) by push_cast; ring,
      show (↑(2*(n+1)) : Site m)-1 = ↑(2*n+1) by push_cast; ring,ih.2] at b
    have e : corr (w.f i) (w.f i) (↑(2*(n+1))) = (even (n+1)).eval (w.s i^2) := by
      rw [even_step,eval_sub,eval_mul,eval_mul,eval_X,eval_ofNat]
      linarith only [a]
    refine ⟨e,?_⟩
    rw [e] at b
    rw [odd_step,eval_add,eval_mul,eval_ofNat]
    linarith only [b]

def dist (t : Site m) := min t.val (2*m-t.val)

def orient (t : Site m) : ℝ := if t.val ≤ m then 1 else -1

theorem dist_eq (a b : Fin 4) (t : Site m) :
    dist t = distance (m := m) (a,0) (b,t) := by simp [distance,dist]

omit [NeZero (2*m)] in
theorem dist_mod (t : Site m) : dist t % 2 = t.val % 2 := by unfold dist; omega

private theorem direct (t : Site m) (h : t.val ≤ m) : (↑(dist t) : Site m) = t := by
  rw [dist,min_eq_left (by omega)]
  simp

private theorem reverse (t : Site m) (h : ¬t.val ≤ m) : -(↑(dist t) : Site m) = t := by
  rw [dist,min_eq_right (by omega),neg_eq_iff_eq_neg]
  apply Fin.ext
  simp only [Fin.val_neg,Fin.val_natCast]
  rw [Nat.mod_eq_of_lt (show 2*m-t.val < 2*m by omega)]
  split_ifs <;> simp_all

theorem even_value (w : Waves m) (i : Site m) (hi : w.s i ≠ 0) (t : Site m)
    (ht : dist t % 2 = 0) :
    w.f i ⬝ᵥ shift (w.f i) t = (even (dist t/2)).eval (w.s i^2) ∧
    w.g i ⬝ᵥ shift (w.g i) t = (even (dist t/2)).eval (w.s i^2) := by
  have e := (values w i hi (dist t/2)).1
  rw [show 2*(dist t/2) = dist t by omega] at e
  change corr _ _ _ = _ ∧ corr _ _ _ = _
  rw [(skew w i hi t).2,and_self]
  by_cases h : t.val ≤ m
  · rwa [direct t h] at e
  rw [← flip,← neg_eq_iff_eq_neg.mp (reverse t h)]
  simpa using e

theorem odd_value (w : Waves m) (i : Site m) (hi : w.s i ≠ 0) (t : Site m)
    (ht : dist t % 2 = 1) :
    w.f i ⬝ᵥ shift (w.g i) t = orient t * (w.s i * (odd (dist t/2)).eval (w.s i^2)) := by
  have e := (values w i hi (dist t/2)).2
  rw [show 2*(dist t/2)+1 = dist t by omega] at e
  change corr _ _ _ = _
  unfold orient
  split
  · next h => rw [direct t h] at e; simpa using e
  next h =>
    have p := (skew w i hi (↑(dist t))).1
    rw [reverse t h,e] at p
    simpa using p

end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
