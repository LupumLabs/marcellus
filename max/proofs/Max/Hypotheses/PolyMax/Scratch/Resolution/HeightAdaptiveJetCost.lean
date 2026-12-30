import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetCount
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusReal

/-! # One price per certified chart

Each chart has one physical centre, frame, radius r, axial scale η,
and first-n scalar moment test at 192r. The same witness works for
all rows and all precision levels. Its price is (2k−1)² at order k.
On the ball of radius rη/(6·2^(2^G+1)) the remaining axial cost is
at most 2^(t−G+6) for a determinant floor 2^(−(2^t+6n+12)).
G = 0 gives radius rη/24. Shrinking ordinary radii by a constant
factor does not remove the dependence on the bit budget.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveJetCost

open Electrostatics LiftProject BranchJetFit BranchJetFrame BranchFormShear
open BranchJetResultant BranchJetChart Finset

set_option autoImplicit false
noncomputable section

variable {n G t k : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c : Space} {r M η B : ℝ} {F : Frame} {P : Form} {T : Finset Space}

def precision (n t : ℕ) := 2^t+6*n+12

def lists (G t : ℕ) := 2^(t-G+6)

def Inside (c : Space) (r η : ℝ) (G : ℕ) (x : Space) :=
  (2:ℝ)^(2^G+1:ℕ) * dist c x ≤ radius η r

theorem ordinary (c : Space) (r η : ℝ) (x : Space) :
    Inside c r η 0 x ↔ dist c x ≤ r*η/24 := by
  unfold Inside radius
  norm_num
  constructor <;> intro h <;> linarith

omit [NeZero n] in
theorem room (base : Nat.clog 2 n ≤ t) (small : G ≤ t) :
    precision n t+22+(3*t+9) ≤ (2^G+1)*lists G t := by
  have low : n ≤ 2^t := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp base
  have a := Nat.lt_two_pow_self (n := t)
  have eq : 2^G * lists G t = 2^t * 64 := by
    rw [lists,← pow_add,show G+(t-G+6) = t+6 by omega,pow_add]
    norm_num
  unfold precision
  rw [add_mul,eq]
  omega

omit [NeZero n] in
theorem width_le (base : Nat.clog 2 n ≤ t) (order : k < n) :
    (width k)^2*lists G t+1 ≤ 2^(3*t+9) := by
  have low : n ≤ 2^t := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp base
  have w : width k ≤ 2^(t+1) := by unfold width; rw [pow_succ]; omega
  apply Nat.succ_le_of_lt
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left w 2)).trans_lt
  rw [lists,← pow_mul,← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem cost (h : Witness p q c r M η k F P B)
    (roots : ∀ x ∈ T, Equilibrium p q x)
    (close : ∀ x ∈ T, Inside c r η G x)
    (low : ∀ x ∈ T, 1 ≤ (2:ℝ)^precision n t * |relative p q x|)
    (base : Nat.clog 2 n ≤ t) (small : G ≤ t) :
    T.card ≤ (width k)^2*lists G t := by
  by_contra! many
  obtain ⟨U,sub,size⟩ := exists_subset_card_eq (Nat.succ_le_of_lt many)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
  have live := HeightAnnulusReal.live (low x (sub hx))
  have bound := BranchJetCount.selected live h (fun x hx => roots x (sub hx))
    (fun x hx => close x (sub hx)) (fun x hx => low x (sub hx))
    (size.trans_le (width_le base h.order)) (room base small)
  exact Nat.not_succ_le_self _ (size ▸ bound)

/-- The recorded data of one shared physical certificate. -/
structure Packet (p : Fin n → Space) (q : Fin n → ℝ) where
  centre : Space
  scale : ℝ
  bound : ℝ
  axial : ℝ
  order : ℕ
  frame : Frame
  form : Form
  price : ℝ
  valid : Witness p q centre scale bound axial order frame form price

def Packet.covers (z : Packet p q) (G : ℕ) := Inside z.centre z.scale z.axial G

def Packet.weight (z : Packet p q) := (width z.order)^2

theorem Packet.limit (z : Packet p q) : z.weight ≤ (2*n)^2 :=
  Nat.pow_le_pow_left (by unfold width; have := z.valid.order; omega) 2

theorem cover {ι : Type} [Fintype ι] (z : ι → Packet p q)
    (roots : ∀ x ∈ T, Equilibrium p q x)
    (hit : ∀ x ∈ T, ∃ i, (z i).covers G x)
    (low : ∀ x ∈ T, 1 ≤ (2:ℝ)^precision n t * |relative p q x|)
    (base : Nat.clog 2 n ≤ t) (small : G ≤ t) :
    T.card ≤ (∑ i, (z i).weight) * lists G t := by
  classical
  let V (i : ι) := T.filter ((z i).covers G)
  have sub : T ⊆ univ.biUnion V := by
    intro x hx
    obtain ⟨i,hi⟩ := hit x hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hx,hi⟩⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  rw [sum_mul]
  exact sum_le_sum fun i _ => cost (z i).valid
    (fun x hx => roots x (mem_filter.mp hx).1) (fun _ hx => (mem_filter.mp hx).2)
    (fun x hx => low x (mem_filter.mp hx).1) base small

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveJetCost
