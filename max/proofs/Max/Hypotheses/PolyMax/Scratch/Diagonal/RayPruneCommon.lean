import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneOffer

/-! # One many-label deletion on the original positions

The columns are selected only once. Every surviving row has a
regular root of the very same reduced field, strictly closest to
its original equilibrium. At a growth record of parameter d any
d-column deletion must lose more than half the original sample.
This charges the sum of capped prices over every offered family.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneCommon

open Electrostatics Resolution.SplitScale Challenge SignSpread Filter
open RayPruneArray RayPruneChoice RayPruneOffer JointWeakDeleteClaim RayPruneRecord

set_option autoImplicit false
noncomputable section

variable {n d r : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {f : Fin n → Fin n} {D U : Finset (Fin n)} {S : Finset Space} {L : Space → ℕ}

def budget (p : Fin n → Space) (q : Fin n → ℝ) (f : Fin n → Fin n) (L : Space → ℕ)
    (D : Finset (Fin n)) (S : Finset Space) :=
  ∑ i ∈ D, ∑ x ∈ S, price p q f L i x

theorem select (active : ∃ i, q i ≠ 0) (ok : ∀ x ∈ S, Equilibrium p q x ∧ Gain p q x (L x))
    (safe : Safe f D) (many : r ≤ D.card) :
    ∃ U ⊆ D, U.card = r ∧ ∃ T ⊆ S,
      (D.card:ℝ) * S.card ≤ (D.card:ℝ)*T.card + r * budget p q f L D S ∧
      let ρ := assign f U
      (keep ρ).card + r = n ∧
      ∃ y : T → Space, Function.Injective y ∧ ∀ i,
        Nondegenerate (restrict ρ p) (restrict ρ (merged q ρ)) (y i) ∧
        Owns p q i.val (y i) := by
  obtain ⟨U,sub,size,bound⟩ := common many S _ (nn p q f L)
  refine ⟨U,sub,size,kept S U (price p q f L),Finset.filter_subset ..,?_,
    size ▸ saved safe sub,assigned active ok f U⟩
  simpa only [Nat.cast_mul,budget] using bound

theorem saves {α : ℝ} (active : ∃ i, q i ≠ 0)
    (ok : ∀ x ∈ S, Equilibrium p q x ∧ Gain p q x (L x))
    (safe : Safe f D) (many : r ≤ D.card) (dp : 0 < D.card)
    (fee : r * budget p q f L D S ≤ (1-α) * D.card * S.card) :
    RayPruneInjection.Saves S n r α := by
  obtain ⟨U,_,_,T,sub,le,size,y,inj,h⟩ := select active ok safe many
  refine ⟨T,sub,?_,_,live (assign f U),size.le,_,_,y,inj,fun i => (h i).1⟩
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr dp : (0:ℝ) < D.card)
  linarith only [fee,le]

theorem expensive (hd : 0 < d) (a : Record n d) (size : S.card = maxCount n)
    (active : ∃ i, q i ≠ 0) (ok : ∀ x ∈ S, Equilibrium p q x ∧ Gain p q x (L x))
    (safe : Safe f D) (many : d ≤ D.card) :
    (D.card:ℝ)*S.card < 2*d*budget p q f L D S := by
  by_contra! bad
  have preserved := saves (α := 1/2) active ok safe many (hd.trans_le many)
    (by linarith only [bad])
  have strict := RayPruneInjection.obstruction a hd size preserved
  rw [Nat.div_self hd] at strict
  norm_num at strict

theorem sufficient (cheap : ∀ d : ℕ, 0 < d → ∀ᶠ n in atTop, ∀ [NeZero n],
    DeleteRate.Jump n d → ∀ (p : Fin n → Space) (q : Fin n → ℝ) (S : Finset Space),
    Prepared.Data p q → DeleteStart.Full p q → S.card = maxCount n →
    (∀ x ∈ S, Nondegenerate p q x) →
    ∃ (L : Space → ℕ) (D : Finset (Fin n)) (f : Fin n → Fin n),
      (∀ x ∈ S, Gain p q x (L x)) ∧ Safe f D ∧ d ≤ D.card ∧
      2*d*budget p q f L D S ≤ (D.card:ℝ)*S.card) : Rate.Subexp := by
  apply RayPruneRecord.criterion.mp
  intro d hd
  filter_upwards [cheap d hd,eventually_ge_atTop 4] with n step hn
  letI : NeZero n := ⟨by omega⟩
  intro a
  obtain ⟨p,q,S,data,full,len,roots⟩ := DeleteStart.realize hn
  obtain ⟨L,D,f,gain,safe,many,cost⟩ :=
    step (RayPruneRate.jump (by omega) a) p q S data full len roots
  exact cost.not_gt (expensive hd a len ⟨0,data.active 0⟩
    (fun x hx => ⟨(roots x hx).1,gain x hx⟩) safe many)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneCommon
