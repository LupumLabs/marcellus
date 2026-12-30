import Max.Hypotheses.PolyMax.Scratch.SignSpread.Trim
import Max.Hypotheses.PolyMax.Scratch.SignSpread.Local

/-! # A common cluster of genuine singular exits

A count above a fixed exponential rate forces a real signing with one
exponentially crowded component. All selected starts meet singular
equilibria for the same linearly many individual charge reversals.
The boundary deletions are paid before extracting a component.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Rich

open Filter Electrostatics Challenge Chamber Height Cube Physical Rates Many FoldCap

set_option autoImplicit false
noncomputable section


variable {n d : ℕ}

theorem population (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, 2^(n/d) < maxCount n →
      ∃ (p : Fin n → Space) (q : Fin n → ℝ) (L : Vertex n) (T : Finset Space),
        Prepared.Data p q ∧ L.card = labels n d ∧ 2^(8*depth n d) < T.card ∧
        Block p q L T := by
  filter_upwards [Rate.cost hd,Rates.eventual 0 hd,eventually_ge_atTop 4]
    with n price rate hn
  intro high
  obtain ⟨lo,big,_,_⟩ := rate
  obtain ⟨a,b,inst⟩ := record (by omega : 0 < n)
  obtain ⟨s,_,large,fail⟩ := heavy (by omega : 0 < n) price.1 inst (price.2.trans_lt high)
  obtain ⟨r,w,g,counts,data⟩ := Prepared.prepare hn inst.regular s
  change count r w = Obstruction.population a b at counts
  rw [← counts] at large fail
  obtain ⟨L,T,len,_,fee,ok⟩ := Failure.common g (by omega) (Rates.scale hd lo)
    (Rates.small n d) fail
  refine ⟨r,change w s,L,T,data,len,?_,ok⟩
  exact Nat.lt_of_mul_lt_mul_left ((paid big).trans_lt (large.trans fee))

theorem room (C n e : ℕ) (he : 1 ≤ e) (hn : (C+2)*n ≤ 2^e) :
    C*n*(2^e+1)^3*2^e + 2*n ≤ 2^(8*e) := by
  have le := Rates.fit (C+2) n e he hn
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at le
  have grow : 2*n ≤ 2*n*(2^e+1)^3*2^e :=
    le_trans (Nat.le_mul_of_pos_right _ (show 0 < (2^e+1)^3 by positivity))
      (Nat.le_mul_of_pos_right _ (by positivity))
  omega

def Sample (n d : ℕ) : Prop :=
  ∃ hn : 0 < n, letI : NeZero n := ⟨hn.ne'⟩
    ∃ (p : Fin n → Space) (q : Fin n → ℝ) (L : Vertex n) (T : Finset Space),
      Prepared.Data p q ∧ L.card = labels n d ∧ 2^depth n d < T.card ∧
      Local.Together p q T (depth n d) ∧ Block p q L T ∧
      ∀ x ∈ T, ∀ i ∈ L, ∃ t, Hits p q i t x

theorem necessary (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, 2^(n/d) < maxCount n → Sample n d := by
  obtain ⟨C,select⟩ := Local.select
  filter_upwards [population hd,Rates.eventual (C+2) hd] with n get rates
  intro high
  obtain ⟨p,q,L,T,data,len,big,block⟩ := get high
  have hn : 0 < n := by have := rates.1; omega
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨U,sub,loss,all⟩ := Trim.rectangle data block
  have old : Block p q L U := fun _ hx => block _ (sub hx)
  have fit := (room C n _ rates.2.2.1 rates.2.2.2).trans_lt big
  have small : L.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  obtain ⟨A,inc,many,h,one⟩ :=
    select p ⟨0,data.active 0⟩ old (depth n d) (by omega)
  exact ⟨hn,p,q,L,A,data,len,many,one,h,fun x hx => all x (inc hx)⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Rich
