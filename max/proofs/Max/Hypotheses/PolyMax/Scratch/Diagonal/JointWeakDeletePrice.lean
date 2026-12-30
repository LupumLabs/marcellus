import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteContact

/-! # Unsigned bill on the exact moving components of one merge

One common generic shortened input arbitrarily close to the exact
deposit has at least m − 2k − 1 distinct regular equilibria. Here m
is the whole old regular inventory and k the contact capacity through
the unmodified moving fields. If at most one pair is possible the
bill is at most three. The gain of five therefore forces at least two
pairs on every directed edge of a full maximizing array.

This does not infer regularity at the unperturbed endpoint or attach
a unique old root to a new survivor. Vanishing poles are explicitly
allowed on the moving contacts.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePrice

open Electrostatics Challenge SignSpread Filter Topology
open JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeleteFamily JointWeakDeleteIndex
open JointWeakDeleteContact

set_option autoImplicit false
noncomputable section

variable {n m d : ℕ} {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ} {i j : Fin (m+1)}

theorem witness (hm : 0 < m) (hp : Function.Injective p) (active : ∀ k, q k ≠ 0)
    (mass : (∑ k, q k) ≠ 0) (r : Regular p q) (dir : Directed q i j) :
    ∃ᶠ B in 𝓝 (drop p (merge q i j) i), Chamber.AllGood (Height.parameters B.1 B.2) ∧
      (∀ z ∈ all B.1 B.2, Nondegenerate B.1 B.2 z) ∧
      (all p q).card ≤ (all B.1 B.2).card + 2 * capacity p q i j + 1 := by
  obtain ⟨u,big,keep⟩ := fine p q i j (all p q)
  refine (JointWeakDeleteQuota.nearby hm hp active mass r dir big).mono ?_
  rintro B ⟨ok,a,fit,_,paid⟩
  have bound := toll hp active r dir fit keep
  refine ⟨ok,fun z hz => ok.good.regular z (mem_all.mp hz).1,?_⟩
  omega

theorem one (hm : 0 < m) (hp : Function.Injective p) (active : ∀ k, q k ≠ 0)
    (mass : (∑ k, q k) ≠ 0) (r : Regular p q) (dir : Directed q i j)
    (few : capacity p q i j ≤ 1) :
    ∃ᶠ B in 𝓝 (drop p (merge q i j) i), Chamber.AllGood (Height.parameters B.1 B.2) ∧
      ∃ y : Fin ((all p q).card - 3) → Space, Function.Injective y ∧
        ∀ a, Nondegenerate B.1 B.2 (y a) := by
  refine (witness hm hp active mass r dir).mono ?_
  rintro B ⟨ok,good,paid⟩
  have enough : (all p q).card - 3 ≤ (all B.1 B.2).card := by omega
  let f := (all B.1 B.2).equivFin.symm
  let g := Fin.castLEEmb enough
  exact ⟨ok,fun a => (f (g a)).val,Subtype.val_injective.comp
    (f.injective.comp g.injective),fun a => good _ (f (g a)).property⟩

section Full

variable {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}

theorem bill (hn : 2 ≤ n) (hp : Function.Injective p) (active : ∀ k, q k ≠ 0)
    (mass : (∑ k, q k) ≠ 0) (r : Regular p q) (dir : Directed q i j) :
    (all p q).card ≤ maxCount (n-1) + 2 * capacity p q i j + 1 := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨B,ok,_,paid⟩ := (witness (by omega : 0 < m) hp active mass r dir).exists
    have hi := JointWeakDeleteDebit.limit (p := B.1) (q := B.2)
      ok.good.injective ok.good.active
    rw [Nat.succ_sub_one]
    omega

theorem forced (hn : 4 ≤ n) (hp : Function.Injective p) (active : ∀ k, q k ≠ 0)
    (r : Regular p q) (full : DeleteStart.Full p q) (dir : Directed q i j) :
    2 ≤ capacity p q i j ∧ maxCount n ≤ maxCount (n-1) + 2 * capacity p q i j + 1 := by
  have low : 2 ≤ n := by omega
  have paid := bill low hp active (JointWeakDeleteMaximum.live low hp active full) r dir
  have eq : (all p q).card = maxCount n :=
    (Set.ncard_eq_toFinset_card _ (isolated_equilibria_finite p q).1).symm.trans full
  rw [eq] at paid
  exact ⟨by have := JointWeakDeleteMaximum.five hn; omega,paid⟩

theorem record (hn : 4 ≤ n) (jump : DeleteRate.Jump n d)
    (hp : Function.Injective p) (active : ∀ a, q a ≠ 0)
    (r : Regular p q) (full : DeleteStart.Full p q) (dir : Directed q i j) :
    maxCount n < 4*d*(2*capacity p q i j+1) :=
  jump.2.trans_le (Nat.mul_le_mul_left _ (by have h := (forced hn hp active r full dir).2; omega))

end Full

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePrice
