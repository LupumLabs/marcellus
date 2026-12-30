import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCarry

/-! # A first-arrival criterion for the polynomial bound

Count spatial locations of simple singularities that are actually
the first obstruction from an old regular observation. Only one
directed transfer of one full array is tested at each size. A
singular position can carry at most two starts, and the unique
removed site accounts for at most one further loss.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePolynomialReach

open Electrostatics Challenge SignSpread
open JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeleteStops
open JointWeakDeletePolynomialStep

set_option autoImplicit false
noncomputable section

variable {n C a L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}

def Site (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (y : Space) :=
  ∃ t, Reached p q i j (t,y)

theorem number (r : Ready p q) (d : Directed q i j) :
    {y | Site p q i j y}.encard = (events r d).card := by
  have set : {y | Site p q i j y} =
      Prod.snd '' (events r d : Set (unitInterval × Space)) := by
    ext y
    constructor
    · rintro ⟨t,hit⟩
      exact ⟨_,(mem r d).mpr hit,rfl⟩
    · rintro ⟨⟨t,z⟩,hit,rfl⟩
      exact ⟨t,(mem r d).mp hit⟩
  rw [set,(places r d).encard_image,Set.encard_coe_eq_coe_finsetCard]

def Test (n L : ℕ) :=
  ∃ (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n),
    Ready p q ∧ DeleteStart.Full p q ∧ Directed q i j ∧ {y | Site p q i j y}.encard ≤ L

/-- Open. Only the reached locations for one actual edge enter the hypothesis. -/
def Criterion (C a : ℕ) := ∀ n, 4 ≤ n → Test n (C * n^a)

theorem pay {B : ℕ} (h : Test n L) (allow : 2*L+1 ≤ B) : Paid n B := by
  obtain ⟨p,q,i,j,r,full,d,cap⟩ := h
  rw [number r d,ENat.coe_le_coe] at cap
  cases n with
  | zero => exact Fin.elim0 i
  | succ m => exact ⟨p,q,i,j,r,full,d,JointWeakDeleteCarry.bill r d (by omega)⟩

theorem recurrence (hn : 4 ≤ n) (h : Test n L) :
    maxCount n ≤ maxCount (n-1) + 2*L + 1 := by
  rw [Nat.add_assoc]
  exact step (by omega) (pay h le_rfl)

theorem budget (h : Criterion C a) : Budget (2*C+1) a := by
  intro n hn
  apply pay (h n hn)
  rw [Nat.add_mul,one_mul,Nat.mul_assoc]
  exact Nat.add_le_add_left (Nat.one_le_pow a n (by omega)) _

theorem isolated (h : Criterion C a) :
    IsolatedBound (fun n => (maxCount 3 + (2*C+1)) * n^(a+1)) :=
  polynomial (budget h)

theorem sufficient (h : Criterion C a) : PolynomialMaxwell := maxwell (budget h)

theorem forced (hn : 4 ≤ n) (r : Ready p q) (full : DeleteStart.Full p q)
    (d : Directed q i j) :
    2 ≤ {y | Site p q i j y}.encard ∧
      maxCount n ≤ maxCount (n-1) + 2 * (events r d).card + 1 := by
  cases n with
  | zero => omega
  | succ m =>
    have h := (JointWeakDeleteCarry.necessary hn r full d).2
    rw [number r d,Nat.succ_sub_one]
    exact ⟨by exact_mod_cast h.1,h.2⟩

theorem record (hn : 4 ≤ n) (jump : DeleteRate.Jump n a) (r : Ready p q)
    (full : DeleteStart.Full p q) (d : Directed q i j) :
    maxCount n < 4*a*(2*(events r d).card+1) :=
  jump.2.trans_le (Nat.mul_le_mul_left _ (by have := (forced hn r full d).2; omega))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePolynomialReach
