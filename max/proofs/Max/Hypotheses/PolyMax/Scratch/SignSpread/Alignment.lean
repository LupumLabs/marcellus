import Max.Hypotheses.PolyMax.Scratch.SignSpread.Local
import Max.Hypotheses.PolyMax.Scratch.SignSpread.Obstacle
import Max.Hypotheses.PolyMax.Resolution.BranchDichotomy

/-! # A common geometric and continuation obstruction

Excess over any fixed exponential rate forces a single real configuration
with many regular roots in one component. Each selected root is exceptional
for the spectral test at exponentially many bits. From that same root each
of the same linearly many individual reversals leads to a singular limit,
a site contact or a neutral escape.

This gives an equivalent exclusion problem. None of the three alternatives
is assumed rare. The component is defined by relative field size.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Alignment

open Filter Electrostatics Challenge Chamber Height Cube Physical

set_option autoImplicit false
noncomputable section

open Resolution.BranchDichotomy Resolution.BranchPhysical Obstacle Rates

variable {n d j : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {T : Finset Space}

def accuracy (j : ℕ) := 2^(j-4)

theorem fine (hj : 8 ≤ j) : 2*accuracy j + 4*accuracy j + 86 ≤ 2^j := by
  have pos : 2^4 ≤ (2:ℕ)^(j-4) := Nat.pow_le_pow_right (by decide) (by omega)
  conv => rhs; rw [← Nat.sub_add_cancel (by omega : 4 ≤ j),pow_add]
  unfold accuracy
  omega

theorem exceptional [NeZero n] (live : ∃ i, q i ≠ 0) (hj : 8 ≤ j)
    (large : 2^j < T.card) (together : Local.Together p q T j)
    (roots : ∀ x ∈ T, Equilibrium p q x) {x : Space} (hx : x ∈ T) :
    Exceptional p q x (accuracy j) (accuracy j) := by
  have sub : (T : Set Space) ⊆ cluster p q x j :=
    fun y hy => ⟨together x hx y hy,roots y hy⟩
  have size : 2 < T.card := by
    have lo := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j by omega)
    omega
  refine triple live (roots x hx) (fine hj) (lt_of_lt_of_le ?_ (Set.encard_mono sub))
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast size

def Limit (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (L : Vertex n) : Prop :=
  ∃ h : Nondegenerate p q x, ∀ i ∈ L, Singular h i ∨ Collision h i ∨ Infinity h i

def Witness (n d : ℕ) : Prop :=
  ∃ hn : 0 < n, letI : NeZero n := ⟨hn.ne'⟩
    ∃ (p : Fin n → Space) (q : Fin n → ℝ) (L : Vertex n) (T : Finset Space),
      Function.Injective p ∧ (∀ i, q i ≠ 0) ∧ L.card = labels n d ∧
      2^depth n d < T.card ∧ Local.Together p q T (depth n d) ∧
      ∀ x ∈ T, Exceptional p q x (accuracy (depth n d)) (accuracy (depth n d)) ∧
        Limit p q x L

theorem necessary (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, 2^(n/d) < maxCount n → Witness n d := by
  filter_upwards [Local.necessary hd,eventually_ge_atTop (8*(64*d))] with n test big
  intro high
  obtain ⟨hn,a,b,inst,s,L,T,_,len,_,pop,block,together⟩ := test high
  letI : NeZero n := ⟨hn.ne'⟩
  have good := inst.regular (mask s)
  have deep : 8 ≤ depth n d := (Nat.le_div_iff_mul_le (by omega : 0 < 64*d)).mpr big
  refine ⟨hn,latticeSite ∘ b,change (fun i => (a i : ℝ)) s,L,T,good.injective,good.active,
    len,pop,together,?_⟩
  intro x hx
  refine ⟨exceptional ⟨0,good.active 0⟩ deep pop together
    (fun y hy => (block y hy).1.1) hx,(block x hx).1,?_⟩
  exact fun i hi => (classify _ good.injective good.active i).mp ((block x hx).2 i hi)

theorem sufficient (h : Witness n d) : 2^depth n d < maxCount n := by
  obtain ⟨_,p,q,L,T,hp,hq,_,many,_,test⟩ := h
  have reg : ∀ x ∈ (T : Set Space), Nondegenerate p q x := fun x hx => (test x hx).2.choose
  have bd := (Set.encard_mono (le_isolated _ fun x hx =>
    mem_nondegenerate_iff.mpr (reg x hx))).trans (isolated_le_maxCount hp hq)
  rw [Set.encard_coe_eq_coe_finsetCard,ENat.coe_le_coe] at bd
  exact many.trans_le bd

/-- Exclude the simultaneous obstruction, over every rate denominator. -/
def Exclusion : Prop := ∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, ¬Witness n d

theorem criterion : Exclusion ↔ Rate.Subexp := by
  constructor
  · intro h d hd
    filter_upwards [h d hd,necessary hd] with n out test
    exact le_of_not_gt fun high => out (test high)
  intro h d hd
  filter_upwards [h (64*d) (by omega)] with n le
  exact fun bad => le.not_gt (sufficient bad)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Alignment
