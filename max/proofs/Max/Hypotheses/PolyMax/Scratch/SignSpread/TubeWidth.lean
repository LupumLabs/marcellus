import Max.Hypotheses.PolyMax.Scratch.SignSpread.TubeWords
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Allocate precision among simultaneous reversals

Put h = 1 + floor(log₂ n). A set of r labels is affordable if
r h ≤ e + h. For r positive this leaves b = floor((e+h)/r) − h
and we use 2^b bits at each of its r endpoints. For single labels
this is the full 2^e bits. The price includes every subset of labels
and every occupied word at that precision.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TubeWidth

open Finset

set_option autoImplicit false
noncomputable section


variable {n C e r : ℕ}

def width (n : ℕ) := Nat.log 2 n + 1

def Fits (n e r : ℕ) : Prop := r*width n ≤ e+width n

def share (n e r : ℕ) := (e+width n)/r - width n

theorem single (n e : ℕ) : Fits n e 1 ∧ share n e 1 = e := by
  simp [Fits,share]

theorem fit (a : Fits n e r) : (width n + share n e r)*r ≤ e+width n := by
  rcases eq_zero_or_pos r with rfl|pos
  · simp
  have low : width n ≤ (e+width n)/r :=
    (Nat.le_div_iff_mul_le pos).mpr ((Nat.mul_comm _ _).le.trans a)
  unfold share
  rw [Nat.add_sub_of_le low]
  exact Nat.div_mul_le_self _ _

theorem each (hn : 0 < n) (big : 8*C ≤ n) (a : Fits n e r) :
    (C*n*((2:ℕ)^share n e r+1)^3 * n)^r ≤ 8*n^3*(2^e)^3 := by
  let b := share n e r
  have pos : 1 ≤ (2:ℕ)^b := Nat.one_le_two_pow
  have h : (2:ℕ)^b+1 ≤ 2*2^b := by omega
  have small : n ≤ (2:ℕ)^width n := (Nat.lt_pow_succ_log_self (by decide) _).le
  have large : (2:ℕ)^width n ≤ 2*n := by
    rw [width,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hn.ne')
  have one : C*n*((2:ℕ)^b+1)^3 * n ≤ (2^(width n+b))^3 := by
    calc
      _ ≤ C*n*(2*2^b)^3*n := by gcongr
      _ = (8*C)*n^2*(2^b)^3 := by ring
      _ ≤ n*n^2*(2^b)^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ big)
      _ = (n*2^b)^3 := by ring
      _ ≤ _ := by rw [pow_add]; gcongr
  calc
    _ ≤ ((2^(width n+b))^3)^r := Nat.pow_le_pow_left one r
    _ = (2^((width n+b)*r))^3 := by
      rw [pow_mul _ (width n+b) r,← pow_mul (2^(width n+b)) 3,
        ← pow_mul (2^(width n+b)) r 3,Nat.mul_comm 3]
    _ ≤ (2^(e+width n))^3 :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (fit a)) _
    _ ≤ (2^e*(2*n))^3 := by rw [pow_add]; gcongr
    _ = _ := by ring

open scoped Classical

def subsets (L : Finset (Fin n)) (e : ℕ) :=
  TubeWords.family L ((range (n+1)).filter (Fits n e))

theorem member {S L : Finset (Fin n)} :
    S ∈ subsets L e ↔ S ⊆ L ∧ Fits n e S.card := by
  have le := (card_le_univ S).trans_eq (Fintype.card_fin _)
  simp [subsets,TubeWords.member,show S.card < n+1 by omega]

variable {X Y : Type*} {L : Finset (Fin n)} {T : Finset X}

theorem price (hn : 0 < n) (big : 8*C ≤ n) (f : ℕ → Fin n → X → Y)
    (all : ∀ B, ∀ i ∈ L, (T.image (f B i)).card ≤ C*n*(B+1)^3) (e : ℕ) :
    (Retain.codes (fun S => TubeWords.word (f (2^share n e S.card)) S)
      (subsets L e) T).card ≤ 16*n^4*(2^e)^3 := by
  let R := (range (n+1)).filter (Fits n e)
  have le := (card_le_univ L).trans_eq (Fintype.card_fin _)
  have pay := TubeWords.price (R := R) le (fun r => f (2^share n e r))
    (fun r => C*n*(2^share n e r+1)^3) (fun _ _ => all _)
    (fun _ hr => each hn big (mem_filter.mp hr).2)
  have card : R.card ≤ 2*n := (card_filter_le ..).trans
    ((card_range _).le.trans (by omega))
  exact pay.trans ((Nat.mul_le_mul_right _ card).trans_eq (by ring))

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TubeWidth
