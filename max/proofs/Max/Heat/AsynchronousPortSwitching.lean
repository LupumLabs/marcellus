import Max.Heat.AsynchronousPortMotif
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! # Correctors across changes of normalized clock geometry

A step maps the fast line amplitudes at one macro cut into the actual coordinate space
at the next cut. Its norm should be the registered normalized line norm, or one uniformly
equivalent to it. The forcing is the first-order physical forcing evaluated on the slow
state; the abstract statements also apply to more general forcing. They do not identify
that larger class with the compatible LC histories.
-/

namespace Max.AsynchronousPortSwitching

open scoped BigOperators
open Matrix

section Switched

variable {X : ℕ → Type*} [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)]

/-- A corrector lives at each actual cut. Its one-step mismatch is computed *after* transport. -/
def mismatch (M : ∀ n, X n →ₗ[ℝ] X (n+1)) (f : ∀ n, X (n+1))
    (z : ∀ n, X n) (n : ℕ) : X (n+1) := M n (z n) + f n - z (n+1)

/-- The error after subtracting a scaled corrector follows the same frozen transport. -/
theorem corrected_step {M : ∀ n, X n →ₗ[ℝ] X (n+1)} {w z : ∀ n, X n}
    {f r : ∀ n, X (n+1)} {h : ℝ} {n : ℕ}
    (step : w (n+1) = M n (w n) + h • f n + r n) :
    w (n+1) - h • z (n+1) =
      M n (w n-h • z n) + h • mismatch M f z n + r n := by
  rw [step, mismatch, map_sub, map_smul, smul_sub, smul_add]
  abel

private theorem discrete_bound (a d : ℕ → ℝ) {q : ℝ} (hq : 1 ≤ q) (N : ℕ)
    (hd : ∀ n < N, 0 ≤ d n) (step : ∀ n < N, a (n+1) ≤ q*a n+d n) :
    a N ≤ q^N*(a 0+∑ n ∈ Finset.range N, d n) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hN := ih (fun n hn => hd n (Nat.lt_succ_of_lt hn))
      (fun n hn => step n (Nat.lt_succ_of_lt hn))
    have hq0 : 0 ≤ q := zero_le_one.trans hq
    have h1 : 1 ≤ q^(N+1) := one_le_pow₀ hq
    have hl := mul_le_mul_of_nonneg_left hN hq0
    have hlast := mul_le_mul_of_nonneg_right h1 (hd N (Nat.lt_succ_self N))
    rw [Finset.sum_range_succ,pow_succ] at *
    nlinarith [step N (Nat.lt_succ_self N)]

/-- Finite run bound including the first-order perturbation of the frozen fast return.
The only switch cost is the sum of the actual transported corrector mismatches. -/
theorem switched_corrector_bound {M : ∀ n, X n →ₗ[ℝ] X (n+1)} {w z : ∀ n, X n}
    {f r : ∀ n, X (n+1)} {h K B R A V T : ℝ} {N : ℕ}
    (hh : 0 ≤ h) (hK : 0 ≤ K) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (time : N*h ≤ T) (start : ‖w 0-h • z 0‖ ≤ h*A)
    (bank : ∀ n ≤ N, ‖z n‖ ≤ B)
    (contract : ∀ n < N, ∀ v : X n, ‖M n v‖ ≤ ‖v‖)
    (step : ∀ n < N, w (n+1) = M n (w n) + h • f n + r n)
    (remainder : ∀ n < N, ‖r n‖ ≤ h*K*‖w n‖ + h^2*R)
    (variation : (∑ n ∈ Finset.range N, ‖mismatch M f z n‖) ≤ V) :
    ‖w N‖ ≤ h * (B+Real.exp (K*T)*(A+V+T*(K*B+R))) := by
  let a : ℕ → ℝ := fun n => ‖w n-h • z n‖
  let D := K*B+R
  let d : ℕ → ℝ := fun n => h*‖mismatch M f z n‖ + h^2*D
  have hD : 0 ≤ D := add_nonneg (mul_nonneg hK hB) hR
  have hz (n : ℕ) (hn : n ≤ N) : ‖w n‖ ≤ a n+h*B := by
    calc
      ‖w n‖ = ‖(w n-h • z n) + h • z n‖ := by rw [sub_add_cancel]
      _ ≤ a n + ‖h • z n‖ := norm_add_le _ _
      _ ≤ a n + h*B := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (bank n hn) hh) _
  have hq : 1 ≤ 1+h*K := by have := mul_nonneg hh hK; linarith
  have hrec (n : ℕ) (hn : n < N) : a (n+1) ≤ (1+h*K)*a n + d n := by
    calc
      a (n+1) = ‖M n (w n-h • z n) + h • mismatch M f z n + r n‖ := by
        dsimp [a]; rw [corrected_step (step n hn)]
      _ ≤ (‖M n (w n-h • z n)‖+‖h • mismatch M f z n‖) + ‖r n‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ (a n+h*‖mismatch M f z n‖) + (h*K*(a n+h*B)+h^2*R) := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hh]
        exact add_le_add (add_le_add_left (contract n hn _) _)
          ((remainder n hn).trans (add_le_add_left
            (mul_le_mul_of_nonneg_left (hz n hn.le) (mul_nonneg hh hK)) _))
      _ = _ := by dsimp [d,D]; ring
  have hfin := discrete_bound a d hq N (fun n _ => by dsimp [d]; positivity) hrec
  have hexp : (1+h*K)^N ≤ Real.exp (K*T) := by
    calc
      _ ≤ (Real.exp (h*K))^N := pow_le_pow_left₀ (zero_le_one.trans hq)
        (by simpa [add_comm] using Real.add_one_le_exp (h*K)) N
      _ = Real.exp (K*(N*h)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left time hK)
  have hsum : a 0 + ∑ n ∈ Finset.range N, d n ≤ h*(A+V+T*D) := by
    simp only [d, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    have hstart : a 0 ≤ h*A := start
    have hs := mul_le_mul_of_nonneg_left variation hh
    have ht := mul_le_mul_of_nonneg_right time (mul_nonneg hh hD)
    nlinarith
  have hn : 0 ≤ a 0+∑ n ∈ Finset.range N, d n :=
    add_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun n _ => by dsimp [d]; positivity))
  have hout := hfin.trans (mul_le_mul hexp hsum hn (Real.exp_pos _).le)
  calc
    ‖w N‖ ≤ a N+h*B := hz N le_rfl
    _ ≤ Real.exp (K*T)*(h*(A+V+T*D))+h*B := add_le_add_left hout _
    _ = _ := by dsimp [D]; ring

/-- Starting at zero, an exact propagated response is the corrector for *every* forcing history.
Its boundedness supplies a signed alternative to summing individual motif changes. -/
def response (M : ∀ n, X n →ₗ[ℝ] X (n+1)) (f : ∀ n, X (n+1)) : (n : ℕ) → X n
  | 0 => 0
  | n+1 => M n (response M f n) + f n

@[simp] theorem response_mismatch (M : ∀ n, X n →ₗ[ℝ] X (n+1)) (f : ∀ n, X (n+1)) (n : ℕ) :
    mismatch M f (response M f) n = 0 := by simp [mismatch,response]

/-- Homogeneous propagation through a window of actual clock changes. -/
def propagate (M : ∀ n, X n →ₗ[ℝ] X (n+1)) (p : ℕ) (x : X p) : (k : ℕ) → X (p+k)
  | 0 => x
  | k+1 => M (p+k) (propagate M p x k)

@[simp] theorem propagate_zero (M : ∀ n, X n →ₗ[ℝ] X (n+1)) (p k : ℕ) :
    propagate M p 0 k = 0 := by induction k with
  | zero => rfl
  | succ k ih => simp [propagate, ih]

/-- Bounded forcing contributes at most kF on any homogeneous nonexpansive k-step window. -/
theorem response_window_error (M : ∀ n, X n →ₗ[ℝ] X (n+1)) (f : ∀ n, X (n+1))
    {F : ℝ} (contract : ∀ n (v : X n), ‖M n v‖ ≤ ‖v‖) (force : ∀ n, ‖f n‖ ≤ F)
    (p k : ℕ) :
    ‖response M f (p+k) - propagate M p (response M f p) k‖ ≤ k*F := by
  induction k with
  | zero => simp [propagate]
  | succ k ih =>
    change ‖(M (p+k) (response M f (p+k)) + f (p+k)) -
        M (p+k) (propagate M p (response M f p) k)‖ ≤ (↑(k+1):ℝ)*F
    rw [show ∀ a b c : X (p+k+1), a+b-c = (a-c)+b by intros; abel, ← map_sub]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ (k:ℝ)*F + F := add_le_add ((contract _ _).trans ih) (force _)
      _ = _ := by push_cast; ring

/-- A jointly contractive window bounds the *signed* response to every bounded forcing,
under arbitrary changes of letter, with no variation bound on the sequence of frozen
stationary correctors. It is enough to test admissible windows. -/
theorem response_bound_of_window (M : ∀ n, X n →ₗ[ℝ] X (n+1)) (f : ∀ n, X (n+1))
    {F q : ℝ} {k : ℕ} (hk : 0 < k) (hF : 0 ≤ F) (hq : 0 ≤ q) (hlt : q < 1)
    (contract : ∀ n (v : X n), ‖M n v‖ ≤ ‖v‖) (force : ∀ n, ‖f n‖ ≤ F)
    (window : ∀ p (v : X p), ‖propagate M p v k‖ ≤ q*‖v‖) (n : ℕ) :
    ‖response M f n‖ ≤ k*F/(1-q) := by
  let B := (k:ℝ)*F/(1-q)
  have hd : 0 < 1-q := sub_pos.mpr hlt
  have hB : 0 ≤ B := div_nonneg (by positivity) hd.le
  have balance : q*B+(k:ℝ)*F = B := by dsimp [B]; field_simp; ring
  change ‖response M f n‖ ≤ B
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < k
    · have bound (j : ℕ) : ‖response M f j‖ ≤ (j:ℝ)*F := by
        induction j with
        | zero => simp [response]
        | succ j hj =>
          change ‖M j (response M f j) + f j‖ ≤ (↑(j+1):ℝ)*F
          have h := (norm_add_le _ _).trans (add_le_add ((contract _ _).trans hj) (force j))
          simpa [Nat.cast_succ,add_mul] using h
      exact (bound n).trans ((mul_le_mul_of_nonneg_right
        (show (n:ℝ) ≤ (k:ℝ) by exact_mod_cast hsmall.le) hF).trans
        (by linarith [mul_nonneg hq hB]))
    · obtain ⟨p,rfl⟩ : ∃ p, n=p+k := ⟨n-k,by omega⟩
      have he := response_window_error M f contract force p k
      have hp := ih p (by omega)
      have hw := (window p (response M f p)).trans (mul_le_mul_of_nonneg_left hp hq)
      calc
        ‖response M f (p+k)‖ ≤ ‖response M f (p+k)-propagate M p (response M f p) k‖ +
            ‖propagate M p (response M f p) k‖ := norm_le_norm_sub_add _ _
        _ ≤ (k:ℝ)*F+q*B := add_le_add he hw
        _ = B := by linarith

/-- Direct finite-replay variant: each measured departure from frozen transport is O(h).
A contractive window absorbs these signed departures; no second-order Taylor coefficient
or stationary-corrector computation is needed. Outside the admitted prefix the proof
extends only the forcing, by zero. -/
theorem window_innovation_bound (M : ∀ n, X n →ₗ[ℝ] X (n+1)) (w : ∀ n, X n)
    {h F A q : ℝ} {k N : ℕ} (hh : 0 ≤ h) (hF : 0 ≤ F) (hk : 0 < k)
    (hq : 0 ≤ q) (hlt : q < 1) (start : ‖w 0‖ ≤ h*A)
    (contract : ∀ n (v : X n), ‖M n v‖ ≤ ‖v‖)
    (window : ∀ p (v : X p), ‖propagate M p v k‖ ≤ q*‖v‖)
    (innov : ∀ n < N, ‖w (n+1)-M n (w n)‖ ≤ h*F) :
    ‖w N‖ ≤ h*(A+k*F/(1-q)) := by
  let f (n : ℕ) : X (n+1) := if n<N then w (n+1)-M n (w n) else 0
  have hf (n : ℕ) : ‖f n‖ ≤ h*F := by
    by_cases hn : n<N
    · simpa [f,hn] using innov n hn
    · simpa [f,hn] using mul_nonneg hh hF
  have er (n : ℕ) (hn : n ≤ N) : ‖w n-response M f n‖ ≤ ‖w 0‖ := by
    induction n with
    | zero => simp [response]
    | succ n ih =>
      have hj : n<N := by omega
      change ‖w (n+1) - (M n (response M f n) + f n)‖ ≤ _
      rw [show f n = w (n+1) - M n (w n) by simp [f,hj]]
      have he : w (n+1) - (M n (response M f n) + (w (n+1)-M n (w n))) =
          M n (w n-response M f n) := by rw [map_sub]; abel
      exact he ▸ (contract n _).trans (ih hj.le)
  have hb := response_bound_of_window M f hk (mul_nonneg hh hF) hq hlt contract hf window N
  calc
    _ ≤ _ := norm_le_norm_sub_add (w N) (response M f N)
    _ ≤ h*A+(k:ℝ)*(h*F)/(1-q) := add_le_add ((er N le_rfl).trans start) hb
    _ = _ := by ring

/-- An O(h) pointwise packet bound implies the target duration-weighted error sum O(h²).
The observation adapter must bind each stored packet to its own measured duration. -/
theorem duration_packet_sum {ι : Type*} (s : Finset ι) (duration error : ι → ℝ)
    {h D T : ℝ} (weight : ∀ i ∈ s, 0 ≤ duration i)
    (amplitude : ∀ i ∈ s, |error i| ≤ h*D) (horizon : ∑ i ∈ s, duration i ≤ T) :
    ∑ i ∈ s, duration i*(error i)^2 ≤ T*(h*D)^2 := by
  calc
    _ ≤ ∑ i ∈ s, duration i*(h*D)^2 := Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (by simpa only [sq_abs] using
        (pow_le_pow_left₀ (abs_nonneg (error i)) (amplitude i hi) 2)) (weight i hi)
    _ = _ := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right horizon (sq_nonneg _)

end Switched

section Plane

/-- Rational diagnostic. Each letter is a two-dimensional partial isometry for one
Euclidean energy. Neither its geometry nor its forcing has been identified with an LC port. -/
inductive Letter | left | right | reverseRight
  deriving DecidableEq

def transfer : Letter → ℚ × ℚ → ℚ × ℚ
  | .left, x => (x.2,0)
  | .right, x => (0,x.1)
  | .reverseRight, x => (0,-x.1)

def squareEnergy (x : ℚ × ℚ) := x.1^2 + x.2^2

theorem letter_nonexpansive (j : Letter) (x : ℚ × ℚ) :
    squareEnergy (transfer j x) ≤ squareEnergy x := by
  cases j <;> simp [squareEnergy,transfer,sq_nonneg]

theorem letter_square_zero (j : Letter) (x : ℚ × ℚ) :
    transfer j (transfer j x) = 0 := by cases j <;> simp [transfer]

/-- Both compositions certify that each frozen corrector equation has a unique solution.
The inverse is I+M. -/
theorem letter_difference_inverse (j : Letter) (x : ℚ × ℚ) :
    (x + transfer j x) - transfer j (x + transfer j x) = x ∧
      (x - transfer j x) + transfer j (x - transfer j x) = x := by
  obtain ⟨a,b⟩ := x
  cases j <;> constructor <;> apply Prod.ext <;> simp [transfer]

def driven (h : ℚ) (j : Letter) (x : ℚ × ℚ) : ℚ × ℚ := transfer j x + (h,0)

def pump (h : ℚ) (x : ℚ × ℚ) := driven h .right (driven h .left x)
def hold (h : ℚ) (x : ℚ × ℚ) := driven h .reverseRight (driven h .left x)

theorem pump_formula (h : ℚ) (x : ℚ × ℚ) : pump h x = (h,x.2+h) := by
  ext <;> simp [pump,driven,transfer]

theorem hold_formula (h : ℚ) (x : ℚ × ℚ) : hold h x = (h,-(x.2+h)) := by
  ext <;> simp [hold,driven,transfer]

/-- Every pair after the first also has small homogeneous energy defect. The first
letter discards the transverse component h, and the second discards zero. Including
the duration h gives h³ per pair, while the observed amplitude can stay of order √h. -/
theorem pair_energy_defect (h y : ℚ) (reverse : Bool) :
    let z := (h,y)
    let a := driven h .left z
    let j := if reverse then Letter.reverseRight else Letter.right
    squareEnergy z - squareEnergy (transfer .left z) +
      (squareEnergy a-squareEnergy (transfer j a)) = h^2 := by
  cases reverse <;> simp [driven,transfer,squareEnergy]
  ring

/-- From compatible zero fast history, alternating two nilpotent letters resonates
with one *constant* first-order forcing. -/
theorem pumped_observation (h : ℚ) (n : ℕ) :
    (((pump h)^[n]) 0).2 = n*h := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pump_formula]
    simpa [Nat.cast_succ,add_mul] using congrArg (· + h) ih

/-- Once the amplitude is built, two reverse pairs preserve it at every fourth step. -/
theorem hold_two (h : ℚ) (x : ℚ × ℚ) : hold h (hold h x) = (h,x.2) := by
  rw [hold_formula,hold_formula]
  simp

theorem held_observation (h : ℚ) (n m : ℕ) :
    (((fun x => hold h (hold h x))^[m]) (((pump h)^[n]) 0)).2 = n*h := by
  induction m with
  | zero => simpa using pumped_observation h n
  | succ m ih => rw [Function.iterate_succ_apply',hold_two]; exact ih

/-- With h=1/n², n pump pairs followed by n² double-hold blocks fit in time at most 6.
One duration-h observation per double-hold already contributes exactly h, exceeding any
uniform O(h²) packet-sum claim. The observed credit h|w|² is exactly h² at these cuts. -/
theorem held_packet_sum (n : ℕ) (hn : 0 < n) :
    let h : ℚ := 1/(n:ℚ)^2
    let read := fun m => (((fun x => hold h (hold h x))^[m]) (((pump h)^[n]) 0)).2
    ((2*n+4*n^2:ℕ):ℚ)*h ≤ 6 ∧
      (∑ m ∈ Finset.range (n^2), h*(read m)^2) = h ∧
      (∀ m, h*(read m)^2=h^2) := by
  dsimp only
  simp only [held_observation,Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  have hn0 : (n:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hn1 : 1 ≤ (n:ℚ) := by exact_mod_cast hn
  constructor
  · rw [mul_one_div, div_le_iff₀ (sq_pos_of_ne_zero hn0)]
    nlinarith [mul_nonneg (show 0 ≤ (n:ℚ) by positivity) (sub_nonneg.mpr hn1)]
  · constructor
    · field_simp
    · intro m
      field_simp

end Plane

section TwoClocks

local notation "RMat" => Matrix (Fin 5) (Fin 5) ℚ

/-- Split the baseline capacitor cell [0,1] at 1/2, leaving the rest of the macro
unchanged. The new reflected amplitudes on [0,1/2], [1/2,1] are respectively -L₀
and -(L₀+L₁)/2. The inductor cell [7/4,11/4] samples one quarter C₁, one half of
the first new reflection and one quarter of the second. The final inductor cell
[11/4,3] sees only the second reflection. All five cut intervals match the baseline.
Times in this definition are normalized by h. -/
def splitCapReturn : RMat :=
  let first : Fin 5 → ℚ := ![0,0,-1,0,0]
  let second : Fin 5 → ℚ := ![0,0,-1/2,-1/2,0]
  let oldC : Fin 5 → ℚ := ![0,1,0,0,0]
  fun i j => if i = 3 then (oldC j + 2*first j + second j)/4
    else if i = 4 then second j else AsynchronousPortMotif.M0 i j

/-- Fraction of the receiving interval [a,b] covered by the source cell [l,u]
after the normalized delay of two. All uses below have strictly positive b-a. -/
def overlapFraction (a b l u : ℚ) : ℚ :=
  max 0 (min (b-2) u - max (a-2) l) / (b-a)

/-- Independent duration-mean replay of all five output rows for the split clock.
The old registers correspond in order to C[-2,-1], C[-1,0], L[-2,-5/4],
L[-5/4,-1/4], L[-1/4,0]. Old L₀ is already clipped at the initial cut. -/
def splitCapReplay : RMat :=
  let e (i : Fin 5) (j : Fin 5) : ℚ := if i=j then 1 else 0
  let fromL (a b : ℚ) (j : Fin 5) :=
    -(overlapFraction a b (-2) (-5/4)*e 2 j + overlapFraction a b (-5/4) (-1/4)*e 3 j +
      overlapFraction a b (-1/4) 0*e 4 j)
  let fromC (a b : ℚ) (j : Fin 5) := overlapFraction a b (-2) (-1)*e 0 j +
    overlapFraction a b (-1) 0*e 1 j
  let mixed (a b : ℚ) (j : Fin 5) := fromC a b j +
    overlapFraction a b 0 (1/2)*fromL 0 (1/2) j +
    overlapFraction a b (1/2) 1*fromL (1/2) 1 j
  fun i j => ![fromL 1 2 j,
    -(overlapFraction 2 3 0 (3/4)*fromC 0 (3/4) j +
      overlapFraction 2 3 (3/4) (7/4)*fromC (3/4) (7/4) j),
    fromC (3/4) (7/4) j, mixed (7/4) (11/4) j, mixed (11/4) 3 j] i

theorem splitCap_geometry : splitCapReplay = splitCapReturn := by decide +kernel

def clockReturn (split : Bool) : RMat :=
  if split then splitCapReturn else AsynchronousPortMotif.M0

def rowMass (M : RMat) (i : Fin 5) := ∑ j, |M i j|

theorem clock_one_bound : ∀ a i, rowMass (clockReturn a) i ≤ 1 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
/-- The induced maximum-row norm is strictly contractive for all 16 words, including
both mixed orderings. No stationary corrector needs to agree across these switches. -/
theorem clock_four_bound : ∀ a b c d i,
    rowMass ((clockReturn d * clockReturn c) * (clockReturn b * clockReturn a)) i
      ≤ (2035:ℚ)/2048 := by decide +kernel

abbrev PortLine := Fin 5 → ℝ

/-- The exact rational return acts on arbitrary real physical amplitudes. -/
noncomputable def realAction (m : RMat) : PortLine →ₗ[ℝ] PortLine :=
  (m.map (Rat.castHom ℝ)).mulVecLin

theorem realAction_mul (a b : RMat) (x : PortLine) :
    realAction (a*b) x = realAction a (realAction b x) := by
  change ((a*b).map (Rat.castHom ℝ)) *ᵥ x = (a.map (Rat.castHom ℝ)) *ᵥ
    ((b.map (Rat.castHom ℝ)) *ᵥ x)
  rw [Matrix.map_mul (f := Rat.castHom ℝ), Matrix.mulVec_mulVec]

private theorem action_bound (m : RMat) {q : ℚ} (hq : 0 ≤ q)
    (bound : ∀ i, rowMass m i ≤ q) (x : PortLine) :
    ‖realAction m x‖ ≤ (q:ℝ)*‖x‖ := by
  have hq' : (0:ℝ) ≤ q := by exact_mod_cast hq
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hq' (norm_nonneg x))).2
  intro i
  have hr : (∑ j, |(m i j:ℝ)|) ≤ (q:ℝ) := by
    exact_mod_cast (show ∑ j, |m i j| ≤ q from bound i)
  change |∑ j, (m i j:ℝ)*x j| ≤ _
  calc
    _ ≤ ∑ j, |(m i j:ℝ)*x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |(m i j:ℝ)| * ‖x‖ := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (abs_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hr (norm_nonneg x)

noncomputable def clockAction (word : ℕ → Bool) (n : ℕ) := realAction (clockReturn (word n))

theorem clock_contraction (word : ℕ → Bool) (p : ℕ) (x : PortLine) :
    ‖clockAction word p x‖ ≤ ‖x‖ := by
  simpa [clockAction] using action_bound _ (q:=1) (by norm_num) (clock_one_bound (word p)) x

theorem clock_window (word : ℕ → Bool) (p : ℕ) (x : PortLine) :
    ‖propagate (X:=fun _ => PortLine) (clockAction word) p x 4‖ ≤
      (2035/2048:ℝ)*‖x‖ := by
  let a := clockReturn (word p)
  let b := clockReturn (word (p+1))
  let c := clockReturn (word (p+2))
  let d := clockReturn (word (p+3))
  have h := action_bound ((d*c)*(b*a)) (q := 2035/2048) (by norm_num)
    (clock_four_bound _ _ _ _) x
  simpa only [propagate, Nat.add_zero,clockAction,a,b,c,d, realAction_mul,
    Rat.cast_div, Rat.cast_ofNat] using h

/-- Uniform signed first-order response bound for any switching word on these two
common-cut clocks. 8192/13 is 4/(1-2035/2048); it is a sufficient bound. -/
theorem two_clock_response_bound (word : ℕ → Bool) (f : ℕ → PortLine) {F : ℝ}
    (hF : 0 ≤ F) (force : ∀ n, ‖f n‖ ≤ F) (n : ℕ) :
    ‖response (X:=fun _ => PortLine) (clockAction word) f n‖ ≤ (8192/13:ℝ)*F := by
  have h := response_bound_of_window (X:=fun _ => PortLine) (clockAction word) f
    (k:=4) (q:=2035/2048) (by decide) hF (by norm_num) (by norm_num)
    (clock_contraction word) force (clock_window word) n
  convert h using 1
  norm_num
  ring

/-- Fast-amplitude conclusion for the perturbed physical form on the two-clock language.
A bounded slow state times the first derivative supplies F; a Taylor remainder bound supplies
K and R. These are obligations of the midpoint dynamics adapter for the requested horizon. -/
theorem two_clock_fast_bound (word : ℕ → Bool) (w f r : ℕ → PortLine)
    {h F K R A T : ℝ} {N : ℕ} (hh : 0 ≤ h) (hF : 0 ≤ F) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (time : N*h ≤ T) (start : ‖w 0‖ ≤ h*A) (force : ∀ n, ‖f n‖ ≤ F)
    (step : ∀ n < N, w (n+1) = clockAction word n (w n) + h • f n + r n)
    (remainder : ∀ n < N, ‖r n‖ ≤ h*K*‖w n‖ + h^2*R) :
    let B := (8192/13:ℝ)*F
    ‖w N‖ ≤ h*(B+Real.exp (K*T)*(A+T*(K*B+R))) := by
  let z := response (X:=fun _ => PortLine) (clockAction word) f
  apply le_trans (switched_corrector_bound (X:=fun _ => PortLine) (M:=clockAction word)
    (w:=w) (z:=z) (f:=f) (r:=r) (B:=8192/13*F) (V:=0)
    hh hK hR (by positivity) time (by simpa [z,response] using start)
    (fun n _ => two_clock_response_bound word f hF force n)
    (fun n _ => clock_contraction word n) step remainder (by simp [z]))
  simp

/-- Bind every emitted packet to its owning macro index. A bounded finite-stage readout,
with its own O(h) local error E, gives the duration-weighted estimate for either port.
Here J selects any packet set within the admitted horizon. -/
theorem two_clock_packet_sum {ι : Type*} (J : Finset ι) (duration error : ι → ℝ)
    (owner : ι → ℕ) (word : ℕ → Bool) (w f r : ℕ → PortLine)
    {h F K R A T G E : ℝ} {N : ℕ} (hh : 0 ≤ h) (hF : 0 ≤ F) (hK : 0 ≤ K)
    (hR : 0 ≤ R) (hG : 0 ≤ G) (time : N*h ≤ T) (start : ‖w 0‖ ≤ h*A)
    (force : ∀ n, ‖f n‖ ≤ F)
    (step : ∀ n < N, w (n+1) = clockAction word n (w n) + h • f n + r n)
    (remainder : ∀ n < N, ‖r n‖ ≤ h*K*‖w n‖ + h^2*R)
    (index : ∀ i ∈ J, owner i ≤ N) (weight : ∀ i ∈ J, 0 ≤ duration i)
    (horizon : ∑ i ∈ J, duration i ≤ T)
    (observe : ∀ i ∈ J, |error i| ≤ G*‖w (owner i)‖+h*E) :
    let B := (8192/13:ℝ)*F
    let S := B+Real.exp (K*T)*(A+T*(K*B+R))
    ∑ i ∈ J, duration i*(error i)^2 ≤ T*(h*(G*S+E))^2 := by
  dsimp only
  apply duration_packet_sum J duration error weight _ horizon
  intro i hi
  have hn := index i hi
  have ht := (mul_le_mul_of_nonneg_right (show (owner i:ℝ) ≤ (N:ℝ) by exact_mod_cast hn) hh).trans time
  have hb := two_clock_fast_bound word w f r hh hF hK hR ht start force
    (fun n hj => step n (hj.trans_le hn)) (fun n hj => remainder n (hj.trans_le hn))
  exact (observe i hi).trans ((add_le_add_left (mul_le_mul_of_nonneg_left hb hG) _).trans_eq (by ring))

/-- First slow-column forcing used by an independent rational midpoint-derivative
replay of both clocks. This theorem is algebraic in the supplied column. -/
noncomputable def firstStateForcing : PortLine := ![-3/2,-29/32,1/4,-3/4,-11/8]

/-- The same forcing column has incompatible stationary correctors for the two clock
letters, even though their arbitrary switching admits the uniform window bound. -/
theorem no_shared_stationary_corrector (z : PortLine)
    (baseline : z-realAction AsynchronousPortMotif.M0 z = firstStateForcing)
    (split : z-realAction splitCapReturn z = firstStateForcing) : False := by
  have a0 := congrFun baseline 0
  have a1 := congrFun baseline 1
  have a2 := congrFun baseline (Fin.succ (Fin.succ 0))
  have a3 := congrFun baseline (Fin.succ (Fin.succ (Fin.succ 0)))
  have a4 := congrFun baseline (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))
  have b4 := congrFun split (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))
  norm_num [firstStateForcing,realAction,splitCapReturn,AsynchronousPortMotif.M0,
    Matrix.mulVec,dotProduct,Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_four, Matrix.vecHead,
    Matrix.vecTail, show (Fin.succ (2:Fin 3)).succ = (4:Fin 5) by decide,
    show (4:Fin 5) ≠ 3 by decide] at a0 a1 a2 a3 a4 b4
  linarith

section RefinedFirstCell

/-- If a partition of [0,1] has a cell straddling 3/4, u and v are the distances
from that break to its two ends. Aligned cells use u=v=0. The receiving mean transfers
the same integral uv/(u+v) in both directions across the break. -/
noncomputable def crossingLeak (u v : ℝ) : ℝ := u*v/(u+v)

theorem crossingLeak_bounds {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 3/4)
    (hv : 0 ≤ v) (hv' : v ≤ 1/4) :
    0 ≤ crossingLeak u v ∧ crossingLeak u v ≤ 3/16 := by
  unfold crossingLeak
  refine ⟨div_nonneg (mul_nonneg hu hv) (add_nonneg hu hv), ?_⟩
  by_cases h : u+v=0
  · norm_num [h]
  · apply (div_le_iff₀ (lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm h))).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') hv, mul_nonneg (sub_nonneg.mpr hv') hu]

/-- Propagate in matrix multiplication order: the head of a list acts last. -/
private def matRun {V α : Type*} [AddCommMonoid V] [Module ℝ V] (A : α → V →ₗ[ℝ] V) :
    List α → V → V
  | [], x => x
  | a::rest,x => A a (matRun A rest x)

private noncomputable def blend {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E : Bool → V →ₗ[ℝ] V) (t : ℝ) : V →ₗ[ℝ] V := (1-t) • E false + t • E true

/-- Endpoint words certify all independent convex interpolations, one scalar per letter. -/
private theorem convex_word_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E : Bool → V →ₗ[ℝ] V) (x : V) (word : List ℝ) (L : V →ₗ[ℝ] V) (D : ℝ)
    (valid : ∀ t ∈ word, 0 ≤ t ∧ t ≤ 1)
    (vertices : ∀ b : List Bool, b.length=word.length → ‖L (matRun E b x)‖ ≤ D) :
    ‖L (matRun (blend E) word x)‖ ≤ D := by
  induction word generalizing L with
  | nil => exact vertices [] rfl
  | cons t rest ih =>
    have ht := valid t (by simp)
    have hv (a) (ha : a ∈ rest) := valid a (List.mem_cons_of_mem t ha)
    have he (b : Bool) : ‖(L.comp (E b)) (matRun (blend E) rest x)‖ ≤ D := by
      apply ih _ hv
      intro bs hbs
      exact vertices (b::bs) (by simp [hbs])
    change ‖L ((1-t) • E false (matRun (blend E) rest x) + t • E true (matRun (blend E) rest x))‖ ≤ D
    rw [map_add,map_smul,map_smul]
    calc
      _ ≤ _ := norm_add_le _ _
      _ = (1-t)*‖(L.comp (E false)) (matRun (blend E) rest x)‖ +
          t*‖(L.comp (E true)) (matRun (blend E) rest x)‖ := by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]; rfl
      _ ≤ (1-t)*D+t*D := add_le_add (mul_le_mul_of_nonneg_left (he false) (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left (he true) ht.1)
      _ = D := by ring

/-- Fully aligned endpoint. The pre-break first capacitor row reflects -L₀, and the
post-break row reflects -L₁. The original unsplit return is the other endpoint. -/
def alignedReturn : RMat := fun i j =>
  if i = 3 then (![0,1/4,-3/4,0,0] : Fin 5 → ℚ) j
  else if i = 4 then (![0,0,0,-1,0] : Fin 5 → ℚ) j else AsynchronousPortMotif.M0 i j

def extremeReturn (coarse : Bool) := if coarse then AsynchronousPortMotif.M0 else alignedReturn

-- Each word is a separate chronological five-macro window.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem extreme_five_bound : ∀ a b c d e i,
    rowMass (((extremeReturn e * extremeReturn d) * extremeReturn c) *
      (extremeReturn b * extremeReturn a)) i ≤ (7967:ℚ)/8192 := by decide +kernel

theorem extreme_one_bound : ∀ a i, rowMass (extremeReturn a) i ≤ 1 := by decide +kernel

/-- θ=16t/3, where t is the crossing leak. A different real θ is permitted at each cut. -/
noncomputable def refinedAction (θ : ℕ → ℝ) (n : ℕ) : PortLine →ₗ[ℝ] PortLine :=
  blend (fun b => realAction (extremeReturn b)) (θ n)

theorem refined_one_bound (θ : ℕ → ℝ) (valid : ∀ n, 0 ≤ θ n ∧ θ n ≤ 1)
    (p : ℕ) (x : PortLine) : ‖refinedAction θ p x‖ ≤ ‖x‖ := by
  apply convex_word_bound (fun b => realAction (extremeReturn b)) x [θ p] LinearMap.id ‖x‖
  · simpa using valid p
  · intro b hb
    rcases b with _|⟨v,tail⟩
    · simp at hb
    · have ht : tail = [] := by simpa using hb
      subst tail
      simpa [matRun] using action_bound _ (q:=1) (by norm_num) (extreme_one_bound v) x

theorem refined_five_window (θ : ℕ → ℝ) (valid : ∀ n, 0 ≤ θ n ∧ θ n ≤ 1)
    (p : ℕ) (x : PortLine) :
    ‖propagate (X:=fun _ => PortLine) (refinedAction θ) p x 5‖ ≤ (7967/8192:ℝ)*‖x‖ := by
  let ts := [θ (p+4),θ (p+3),θ (p+2),θ (p+1),θ p]
  apply convex_word_bound (fun b => realAction (extremeReturn b)) x ts LinearMap.id _
  · intro t h
    simp only [ts,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> exact valid _
  · intro bs hlen
    rcases bs with _|⟨e,bs⟩
    · simp [ts] at hlen
    rcases bs with _|⟨d,bs⟩
    · simp [ts] at hlen
    rcases bs with _|⟨c,bs⟩
    · simp [ts] at hlen
    rcases bs with _|⟨b,bs⟩
    · simp [ts] at hlen
    rcases bs with _|⟨a,bs⟩
    · simp [ts] at hlen
    have he : bs = [] := by simpa [ts] using hlen
    subst bs
    have h := action_bound _ (q:=7967/8192) (by norm_num) (extreme_five_bound a b c d e) x
    simpa only [matRun,LinearMap.id_apply,realAction_mul,Rat.cast_div,Rat.cast_ofNat] using h

/-- All time-varying first-cell interpolants have uniformly bounded signed forced response. -/
theorem refined_response_bound (θ : ℕ → ℝ) (valid : ∀ n, 0 ≤ θ n ∧ θ n ≤ 1)
    (f : ℕ → PortLine) {F : ℝ} (hF : 0 ≤ F) (force : ∀ n, ‖f n‖ ≤ F) (n : ℕ) :
    ‖response (X:=fun _ => PortLine) (refinedAction θ) f n‖ ≤ (8192/45:ℝ)*F := by
  have h := response_bound_of_window (X:=fun _ => PortLine) (refinedAction θ) f
    (k:=5) (q:=7967/8192) (by decide) hF (by norm_num) (by norm_num)
    (refined_one_bound θ valid) force (refined_five_window θ valid) n
  convert h using 1
  norm_num
  ring

/-- Summing the mixing contributions of arbitrary subcells does not weaken the endpoint
margin. This argument even allows more than one mixed cell. The bound is the tangent
inequality 16uv/(u+v) ≤ u+9v, whose slack numerator is (u-3v)². -/
theorem partition_leak_bounds {ι : Type*} (J : Finset ι) (u v : ι → ℝ)
    (parts : ∀ i ∈ J, 0 ≤ u i ∧ 0 ≤ v i ∧ 0 < u i+v i)
    (left : ∑ i ∈ J, u i = 3/4) (right : ∑ i ∈ J, v i = 1/4) :
    0 ≤ ∑ i ∈ J, crossingLeak (u i) (v i) ∧
      (∑ i ∈ J, crossingLeak (u i) (v i)) ≤ 3/16 := by
  have hrow (i) (hi : i ∈ J) : crossingLeak (u i) (v i) ≤ (u i+9*v i)/16 := by
    apply (div_le_iff₀ (parts i hi).2.2).2
    nlinarith [sq_nonneg (u i-3*v i)]
  constructor
  · exact Finset.sum_nonneg fun i hi => div_nonneg (mul_nonneg (parts i hi).1 (parts i hi).2.1)
      (parts i hi).2.2.le
  · calc
      _ ≤ _ := Finset.sum_le_sum hrow
      _ = 3/16 := by rw [← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,left,right]; norm_num

/-- The reflected amplitude on a first-cell subinterval is the signed duration mean of
the two old inductor packets that it intersects. -/
noncomputable def subcellReflection (u v l₀ l₁ : ℝ) := -(u*l₀+v*l₁)/(u+v)

/-- Exact integrated reflected outputs seen on each side of the normalized 3/4 break. -/
theorem partition_reflections {ι : Type*} (J : Finset ι) (u v : ι → ℝ)
    (positive : ∀ i ∈ J, 0 < u i+v i)
    (left : ∑ i ∈ J, u i = 3/4) (right : ∑ i ∈ J, v i = 1/4) (l₀ l₁ : ℝ) :
    let t := ∑ i ∈ J, crossingLeak (u i) (v i)
    (∑ i ∈ J, u i*subcellReflection (u i) (v i) l₀ l₁) = -(3/4-t)*l₀-t*l₁ ∧
    (∑ i ∈ J, v i*subcellReflection (u i) (v i) l₀ l₁) = -t*l₀-(1/4-t)*l₁ := by
  have hleft (i) (hi : i ∈ J) : u i*subcellReflection (u i) (v i) l₀ l₁ =
      -(u i*l₀)+crossingLeak (u i) (v i)*(l₀-l₁) := by
    unfold subcellReflection crossingLeak
    field_simp [(positive i hi).ne']; ring
  have hright (i) (hi : i ∈ J) : v i*subcellReflection (u i) (v i) l₀ l₁ =
      -(v i*l₁)+crossingLeak (u i) (v i)*(l₁-l₀) := by
    unfold subcellReflection crossingLeak
    field_simp [(positive i hi).ne']; ring
  constructor
  · rw [Finset.sum_congr rfl hleft, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ←Finset.sum_mul,←Finset.sum_mul,left]
    ring
  · rw [Finset.sum_congr rfl hright, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ←Finset.sum_mul,←Finset.sum_mul,right]
    ring

/-- Replay from arbitrary finite subcells. The first three retained rows are untouched.
The fourth receives 1/4 of the old C₁ followed by the pre-break reflected integral. The
fifth receives four times the post-break integral because its own duration is 1/4. -/
noncomputable def partitionReplay {ι : Type*} (J : Finset ι) (u v : ι → ℝ) (x : PortLine) :
    PortLine :=
  let old := realAction AsynchronousPortMotif.M0 x
  let b := fun i => subcellReflection (u i) (v i) (x 2) (x 3)
  ![old 0,old 1,old 2,x 1/4+∑ i ∈ J, u i*b i,4*(∑ i ∈ J, v i*b i)]

/-- Every actual clipped partition yields precisely one convex blend of the two extreme
clock returns. Nonnegative overlap lengths and their totals are the replay certificate. -/
theorem partitionReplay_eq {ι : Type*} (J : Finset ι) (u v : ι → ℝ)
    (parts : ∀ i ∈ J, 0 ≤ u i ∧ 0 ≤ v i ∧ 0 < u i+v i)
    (left : ∑ i ∈ J, u i = 3/4) (right : ∑ i ∈ J, v i = 1/4) (x : PortLine) :
    let θ := (16/3)*(∑ i ∈ J, crossingLeak (u i) (v i))
    (0 ≤ θ ∧ θ ≤ 1) ∧ partitionReplay J u v x = refinedAction (fun _ => θ) 0 x := by
  obtain ⟨hlo,hhi⟩ := partition_leak_bounds J u v parts left right
  obtain ⟨hL,hR⟩ := partition_reflections J u v (fun i hi => (parts i hi).2.2) left right (x 2) (x 3)
  constructor
  · constructor <;> linarith
  · funext i
    fin_cases i <;>
      simp [partitionReplay,refinedAction,blend,extremeReturn,alignedReturn,realAction,
        AsynchronousPortMotif.M0, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,hL,hR] <;> ring


/-- The amplitude estimate for all independently refined first cells, including O(h)
fast feedback and O(h²) additive local error. The data F, K and R must bound the actual
slow forcing and remainder uniformly over the accepted family. -/
theorem refined_fast_bound (θ : ℕ → ℝ) (valid : ∀ n, 0 ≤ θ n ∧ θ n ≤ 1)
    (w f r : ℕ → PortLine) {h F K R A T : ℝ} {N : ℕ}
    (hh : 0 ≤ h) (hF : 0 ≤ F) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (time : N*h ≤ T) (start : ‖w 0‖ ≤ h*A) (force : ∀ n, ‖f n‖ ≤ F)
    (step : ∀ n < N, w (n+1) = refinedAction θ n (w n) + h • f n + r n)
    (remainder : ∀ n < N, ‖r n‖ ≤ h*K*‖w n‖ + h^2*R) :
    let B := (8192/45:ℝ)*F
    ‖w N‖ ≤ h*(B+Real.exp (K*T)*(A+T*(K*B+R))) := by
  let z := response (X:=fun _ => PortLine) (refinedAction θ) f
  apply le_trans (switched_corrector_bound (X:=fun _ => PortLine) (M:=refinedAction θ)
    (w:=w) (z:=z) (f:=f) (r:=r) (B:=8192/45*F) (V:=0)
    hh hK hR (by positivity) time (by simpa [z,response] using start)
    (fun n _ => refined_response_bound θ valid f hF force n)
    (fun n _ => refined_one_bound θ valid n) step remainder (by simp [z]))
  simp

/-- Observable test for any finite family of first-cell subdivisions. It requires an O(h)
departure of each real macro update from its exact frozen return, and the stage readout
bound for the selected packets. The constant is independent of the number of macros. -/
theorem refined_packet_sum {ι : Type*} (J : Finset ι) (duration error : ι → ℝ)
    (owner : ι → ℕ) (θ : ℕ → ℝ) (valid : ∀ n, 0 ≤ θ n ∧ θ n ≤ 1) (w : ℕ → PortLine)
    {h F A T G E : ℝ} {N : ℕ} (hh : 0 ≤ h) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (start : ‖w 0‖ ≤ h*A)
    (innov : ∀ n < N, ‖w (n+1)-refinedAction θ n (w n)‖ ≤ h*F)
    (index : ∀ i ∈ J, owner i ≤ N) (weight : ∀ i ∈ J, 0 ≤ duration i)
    (horizon : ∑ i ∈ J, duration i ≤ T)
    (observe : ∀ i ∈ J, |error i| ≤ G*‖w (owner i)‖+h*E) :
    ∑ i ∈ J, duration i*(error i)^2 ≤ T*(h*(G*(A+(8192/45:ℝ)*F)+E))^2 := by
  apply duration_packet_sum J duration error weight _ horizon
  intro i hi
  have hw := window_innovation_bound (X:=fun _ => PortLine) (refinedAction θ) w
    (k:=5) (q:=7967/8192) hh hF (by decide) (by norm_num) (by norm_num) start
    (refined_one_bound θ valid) (refined_five_window θ valid)
    (fun n (hn : n < owner i) => innov n (hn.trans_le (index i hi)))
  have hs : ‖w (owner i)‖ ≤ h*(A+8192/45*F) := by
    have hc : (↑(5:ℕ):ℝ)*F/(1-7967/8192) = (8192/45)*F := by push_cast; ring
    simpa only [hc] using hw
  exact (observe i hi).trans ((add_le_add_left (mul_le_mul_of_nonneg_left hs hG) _).trans_eq (by ring))

/-- Local finite-h midpoint control. With t=hℓ/2 the capacitor outgoing correction
and the state increment share the same departure d. The inductor outgoing row has
the opposite sign. The bound carries the cell duration ℓ, so fragment counts need
not be used when these local departures are summed. Propagation and the full packet
observation bound across a physical execution remain separate obligations. -/
theorem midpoint_cell_departure {t a y A Y : ℝ} (ht : 0 ≤ t) (ha : |a| ≤ A) (hy : |y| ≤ Y) :
    let d := t/(1+t)*(2*a-y)
    (y-(1-t)*a)/(1+t) = (y-a)+d ∧
    ((1-t)*y+4*t*a)/(1+t) = y+2*d ∧ |d| ≤ t*(2*A+Y) := by
  have hd : 0 < 1+t := by linarith
  constructor
  · field_simp [hd.ne']
    ring
  constructor
  · field_simp [hd.ne']
    ring
  · rw [abs_mul,abs_of_nonneg (div_nonneg ht hd.le)]
    have hc : t/(1+t) ≤ t := (div_le_iff₀ hd).2 (by nlinarith [sq_nonneg t])
    have hb : |2*a-y| ≤ 2*A+Y := by
      calc
        _ ≤ |2*a|+|y| := abs_sub _ _
        _ ≤ _ := by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; linarith
    exact mul_le_mul hc hb (abs_nonneg _) ht

end RefinedFirstCell

end TwoClocks

end Max.AsynchronousPortSwitching
