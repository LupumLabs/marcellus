import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSupply

/-! # Many expensive labels at almost every start of a rate record

Fix any directed map without loops on the labels, including any
nearest-neighbor rule with all ties resolved once. At order d, put
k = floor(n/(12d)). Fewer than 2^(-k) of all original starts can
refuse at most n/(24d) columns, even with row-dependent gains.
The map is selected before the rows to retain. Every column's
test uses the original charge and the actual endpoint distances.

A sufficient condition for subexponential growth is to find such a
fraction of inexpensive rows, using just one map at one maximizing
sample per large jump. This geometric condition remains open.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPrune

open Electrostatics Resolution.SplitScale Challenge SignSpread Filter
open RayPruneRecord RayPruneBatch RayPruneSparse RayPruneSupply Finset
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {f : Fin n → Fin n} {S : Finset Space} {L : Space → ℕ}

def rounds (n d : ℕ) := n / (12*d)

def easy (p : Fin n → Space) (q : Fin n → ℝ) (f : Fin n → Fin n)
    (L : Space → ℕ) (d : ℕ) (S : Finset Space) :=
  S.filter fun x =>
    24*d*(refused univ (bad p q f L (2*d*rounds n d)) x).card ≤ n

theorem count (hd : 0 < d) (hn : 12*d ≤ n) (a : Record n d) (active : ∃ i, q i ≠ 0)
    (ok : ∀ x ∈ S, Equilibrium p q x ∧ Gain p q x (L x)) (loop : ∀ i, f i ≠ i) :
    2^(rounds n d) * (easy p q f L d S).card < maxCount n := by
  obtain ⟨D,safe,big⟩ := supply loop
  have kp : 0 < rounds n d := Nat.div_pos hn (by omega)
  have room : 4*d*rounds n d ≤ D.card := by
    have le : 12*d*rounds n d ≤ n := Nat.mul_div_le _ _
    rw [show 12*d = 3*(4*d) by omega,mul_assoc] at le
    omega
  apply penalty hd kp room a active (fun _ hx => ok _ (mem_filter.mp hx).1) safe
  intro x hx
  let b := bad p q f L (2*d*rounds n d)
  have lim : 24*d*(refused univ b x).card ≤ n := (mem_filter.mp hx).2
  have le := Nat.mul_le_mul_left (8*d) (card_le_card
    (show refused D b x ⊆ refused univ b x from filter_subset_filter _ (subset_univ _)))
  rw [show 24*d = 3*(8*d) by omega,mul_assoc] at lim
  exact le.trans (by omega)

theorem records (failure : ¬Rate.Subexp) :
    ∃ d : ℕ, 0 < d ∧ ∃ᶠ n in atTop, ∃ _ : NeZero n,
      Record n d ∧ DeleteRate.Jump n d ∧
      ∃ (p : Fin n → Space) (q : Fin n → ℝ) (S : Finset Space),
        Prepared.Data p q ∧ DeleteStart.Full p q ∧ S.card = maxCount n ∧
        (∀ x ∈ S, Nondegenerate p q x) ∧
        ∀ (f : Fin n → Fin n) (L : Space → ℕ), (∀ i, f i ≠ i) →
          (∀ x ∈ S, Gain p q x (L x)) →
            2^(rounds n d) * (easy p q f L d S).card < S.card := by
  obtain ⟨d,hd,many⟩ := frequent failure
  refine ⟨d,hd,(many.and_eventually (eventually_ge_atTop (12*d))).mono ?_⟩
  rintro n ⟨a,hn⟩
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨p,q,S,data,full,size,reg⟩ := DeleteStart.realize (by omega : 4 ≤ n)
  refine ⟨inferInstance,a,RayPruneRate.jump (by omega) a,p,q,S,data,full,size,reg,?_⟩
  intro f L loop gain
  rw [size]
  exact count hd hn a ⟨0,data.active 0⟩ (fun x hx => ⟨(reg x hx).1,gain x hx⟩) loop

theorem sufficient (cheap : ∀ d : ℕ, 0 < d → ∀ᶠ n in atTop, ∀ [NeZero n],
    DeleteRate.Jump n d → ∃ (p : Fin n → Space) (q : Fin n → ℝ) (S : Finset Space),
      (∃ i, q i ≠ 0) ∧ S.card = maxCount n ∧
      ∃ (f : Fin n → Fin n) (L : Space → ℕ), (∀ i, f i ≠ i) ∧
        (∀ x ∈ S, Equilibrium p q x ∧ Gain p q x (L x)) ∧
        S.card ≤ 2^(rounds n d) * (easy p q f L d S).card) : Rate.Subexp := by
  apply RayPruneRecord.criterion.mp
  intro d hd
  filter_upwards [cheap d hd,eventually_ge_atTop (12*d)] with n step hn
  letI : NeZero n := ⟨by omega⟩
  intro a
  obtain ⟨p,q,S,on,size,f,L,loop,ok,high⟩ := step (RayPruneRate.jump (by omega) a)
  exact (count hd hn a on ok loop).not_ge (size.symm.trans_le high)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPrune
