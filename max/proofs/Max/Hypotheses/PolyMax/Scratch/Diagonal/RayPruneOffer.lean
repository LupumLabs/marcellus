import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneChoice

/-! # Target map and row price for a simultaneous deletion

All offered labels have a specified recipient outside the whole
offer. Several may use the same recipient. Every subset can thus
be sent at once and saves exactly its own size. Each edge price
is clipped at one before averaging, so a single expensive transfer
cannot swamp the other rows.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneOffer

open Electrostatics Resolution.SplitScale RayPruneArray RayPrunePlan RayPruneChoice
open JointWeakDeleteClaim Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {f : Fin n → Fin n} {D U : Finset (Fin n)} {S : Finset Space}

def Safe (f : Fin n → Fin n) (D : Finset (Fin n)) := ∀ i ∈ D, f i ∉ D

def assign (f : Fin n → Fin n) (U : Finset (Fin n)) (i : Fin n) :=
  if i ∈ U then f i else i

theorem remaining (safe : Safe f D) (sub : U ⊆ D) :
    keep (assign f U) = univ \ U := by
  ext i
  rw [keep,mem_sdiff,mem_image]
  constructor
  · rintro ⟨j,_,rfl⟩
    refine ⟨mem_univ _,?_⟩
    rw [assign]
    split
    · exact fun h => safe j (sub (by assumption)) (sub h)
    assumption
  rintro ⟨_,out⟩
  exact ⟨i,mem_univ _,if_neg out⟩

theorem saved (safe : Safe f D) (sub : U ⊆ D) :
    (keep (assign f U)).card + U.card = n := by
  rw [remaining safe sub,card_sdiff_of_subset (subset_univ U),Nat.sub_add_cancel
    (card_le_card (subset_univ U)),card_univ,Fintype.card_fin]

def raw (p : Fin n → Space) (q : Fin n → ℝ) (f : Fin n → Fin n) (i : Fin n) (x : Space) :=
  RayPruneEdge.fee (q i) x (p (f i)) (p i)

theorem spent (p : Fin n → Space) (q : Fin n → ℝ) (f : Fin n → Fin n)
    (U : Finset (Fin n)) (x : Space) :
    RayPrunePlan.total p (plan q (assign f U)) x = ∑ i ∈ U, raw p q f i x := by
  refine Eq.trans (sum_subset (subset_univ U) (fun i _ out => ?_)).symm ?_
  · simp [edge,plan,assign,out,RayPruneEdge.fee,RaySignedPair.size]
    exact (div_nonneg (abs_nonneg _) (sq_nonneg _))
  refine sum_congr rfl fun i hi => ?_
  simp only [edge,plan,assign,if_pos hi,id_eq,raw]

variable [NeZero n] {L : Space → ℕ} {x : Space}

def price (p : Fin n → Space) (q : Fin n → ℝ) (f : Fin n → Fin n) (L : Space → ℕ)
    (i : Fin n) (x : Space) :=
  min 1 (raw p q f i x / allowance p q x (L x))

theorem nn (p : Fin n → Space) (q : Fin n → ℝ) (f : Fin n → Fin n) (L : Space → ℕ)
    (i : Fin n) (x : Space) : 0 ≤ price p q f L i x := by
  have g : 0 ≤ gap p x := le_inf' univ_nonempty _ fun _ _ => dist_nonneg
  have s : 0 ≤ Conditioned.slope p q x := sum_nonneg fun _ _ => by positivity
  exact le_min zero_le_one (div_nonneg (RayPruneEdge.nonneg ..)
    (mul_nonneg (mul_nonneg (by positivity) g) s))

theorem purchase (active : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (gain : Gain p q x (L x)) (cheap : (∑ i ∈ U, price p q f L i x) < 1) :
    Claimed p q (merged q (assign f U)) x := by
  apply cert active root gain
  rw [spent]
  have pos := positive active root.1 (L x)
  have eq : ∑ i ∈ U, price p q f L i x = (∑ i ∈ U, raw p q f i x) /
      allowance p q x (L x) := by
    rw [sum_div]
    apply sum_congr rfl
    intro i hi
    have sm := (single_le_sum (f := fun j => price p q f L j x)
      (fun j _ => nn p q f L j x) hi).trans_lt cheap
    rcases min_choice 1 (raw p q f i x / allowance p q x (L x)) with eq|eq
    · exact (sm.ne eq).elim
    exact eq
  rw [eq] at cheap
  exact (div_lt_one pos).mp cheap |>.le

theorem assigned (active : ∃ i, q i ≠ 0)
    (ok : ∀ x ∈ S, Equilibrium p q x ∧ Gain p q x (L x))
    (f : Fin n → Fin n) (U : Finset (Fin n)) :
    let T := kept S U (price p q f L)
    let ρ := assign f U
    ∃ y : T → Space, Function.Injective y ∧
      ∀ i, Nondegenerate (restrict ρ p) (restrict ρ (merged q ρ)) (y i) ∧
        Owns p q i.val (y i) := by
  apply assignment
  intro x hx
  obtain ⟨old,small⟩ := mem_filter.mp hx
  exact ⟨(ok x old).1,purchase active (ok x old).1 (ok x old).2 small⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneOffer
