import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneBatch
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneCommon

/-! # Few starts can individually refuse few mergers

Fix an offered map, with any number of shared recipients. A row
refuses a column if its displacement bill exceeds 1/(2dk) of
that row's total budget. At a record of order d the rows refusing
at most a 1/(8d) fraction occupy less than 2^(-k) of the maximum,
provided that the offer contains at least 4dk labels. The surviving
rows all use one reduced physical array, chosen by k applications of
the common-column lemma.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSparse

open Electrostatics Challenge Resolution.SplitScale RayPruneArray RayPruneOffer
open RayPruneBatch RayPruneRecord RayPrunePlan JointWeakDeleteClaim Finset
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n d k r : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {f : Fin n → Fin n} {D U : Finset (Fin n)} {S : Finset Space}
  {L : Space → ℕ} {x : Space}

def bad (p : Fin n → Space) (q : Fin n → ℝ) (f : Fin n → Fin n) (L : Space → ℕ)
    (r : ℕ) (i : Fin n) (x : Space) :=
  allowance p q x (L x) < r * raw p q f i x

def sparse (p : Fin n → Space) (q : Fin n → ℝ) (f : Fin n → Fin n) (L : Space → ℕ)
    (D : Finset (Fin n)) (d k : ℕ) (x : Space) :=
  8*d*(refused D (bad p q f L (2*d*k)) x).card ≤ D.card

theorem paid (len : U.card = r) (rp : 0 < r) (ok : ∀ i ∈ U, ¬ bad p q f L r i x) :
    RayPrunePlan.total p (plan q (assign f U)) x ≤ allowance p q x (L x) := by
  rw [spent]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr rp : (0:ℝ) < r)
  rw [mul_sum]
  refine (sum_le_sum (s := U) (g := fun _ => allowance p q x (L x))
    (fun i hi => le_of_not_gt (ok i hi))).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,len]

theorem select (hd : 0 < d) (hk : 0 < k) (many : 4*d*k ≤ D.card)
    (active : ∃ i, q i ≠ 0) (ok : ∀ x ∈ S, Equilibrium p q x ∧ Gain p q x (L x))
    (safe : Safe f D) (small : ∀ x ∈ S, sparse p q f L D d k x) :
    ∃ U ⊆ D, U.card = 2*d*k ∧ ∃ T ⊆ S, S.card ≤ 2^k*T.card ∧
      let ρ := assign f U
      (keep ρ).card + 2*d*k = n ∧
      ∃ y : T → Space, Function.Injective y ∧ ∀ i,
        Nondegenerate (restrict ρ p) (restrict ρ (merged q ρ)) (y i) ∧
        Owns p q i.val (y i) := by
  have room : 2*(2*d*k) ≤ D.card := by rw [← mul_assoc,← mul_assoc]; exact many
  obtain ⟨U,sub,len,T,old,size,refuse⟩ := RayPruneBatch.iterate (by omega : 0 < 2*d) room
    (bad p q f L (2*d*k)) (fun x hx => by rw [← mul_assoc]; exact small x hx)
  refine ⟨U,sub,len,T,old,size,len ▸ saved safe sub,assignment ?_⟩
  intro x hx
  obtain ⟨root,gain⟩ := ok x (old hx)
  exact ⟨root,cert active root gain (paid len (by positivity) fun i hi => refuse i hi x hx)⟩

theorem penalty (hd : 0 < d) (hk : 0 < k) (many : 4*d*k ≤ D.card)
    (a : Record n d) (active : ∃ i, q i ≠ 0)
    (ok : ∀ x ∈ S, Equilibrium p q x ∧ Gain p q x (L x))
    (safe : Safe f D) (small : ∀ x ∈ S, sparse p q f L D d k x) :
    2^k * S.card < maxCount n := by
  obtain ⟨U,_,_,T,_,size,len,y,inj,reg⟩ := select hd hk many active ok safe small
  have pos : 0 < 2*d*k := by positivity
  have high := RayPruneInjection.cap (r := 2*d*k) a (live (assign f U))
    (by omega) (by omega) (P := restrict (assign f U) p)
    (Q := restrict (assign f U) (merged q (assign f U))) ⟨y,inj,fun i => (reg i).1⟩
  have bits : 2*d*k/d = k+k := by
    rw [show 2*d*k = (k+k)*d by ring,Nat.mul_div_cancel _ hd]
  rw [bits,pow_add,mul_assoc] at high
  exact (Nat.mul_le_mul_left _ size).trans_lt high

theorem count (hd : 0 < d) (hk : 0 < k) (many : 4*d*k ≤ D.card)
    (a : Record n d) (active : ∃ i, q i ≠ 0)
    (ok : ∀ x ∈ S, Equilibrium p q x ∧ Gain p q x (L x)) (safe : Safe f D) :
    2^k * (S.filter (sparse p q f L D d k)).card < maxCount n :=
  penalty hd hk many a active (fun _ hx => ok _ (mem_filter.mp hx).1)
    safe (fun _ hx => (mem_filter.mp hx).2)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSparse
