import Max.Hypotheses.PolyMax.Scratch.SignSpread.EndpointTest

/-! # Four freely chosen bits per reversal, fixed on a large common sample

Select the original roots by their entire label words. The record cap
has enough room to keep the full exponential reserve even after this
restriction. Bits can be read from the actual terminal position, whose
uniqueness determines a word before any components are selected.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.EndpointPalette

open Filter Electrostatics Challenge Chamber Height Cube Physical Rates Many FoldCap

set_option autoImplicit false
noncomputable section

open Finset EndMap
open scoped Classical

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {L : Vertex n}
  {i : Fin n} {t : unitInterval} {x z : Space}

theorem budget (hd : 0 < d) (room : bits d ≤ depth n d) :
    (2^bits d)^(labels n d+1) * (16^(labels n d) * 2^(8*depth n d)) ≤
      (2:ℕ)^(Rate.allowance n d) := by
  have b : 6 ≤ bits d := by
    by_contra! bad
    have le : Nat.clog 2 (32*d) ≤ 4 := by unfold bits at bad; omega
    have h := (Nat.le_pow_clog (by decide : 1 < 2) (32*d)).trans
      (Nat.pow_le_pow_right (by decide) le)
    norm_num at h
    omega
  have fee : 4*bits d * labels n d ≤ Rate.allowance n d := Nat.mul_div_le _ _
  rw [mul_assoc] at fee
  have low := Nat.mul_le_mul_right (labels n d) b
  rw [show (16:ℕ) = 2^4 from rfl,← pow_mul,← pow_mul,← pow_add,← pow_add,mul_add,mul_one]
  exact Nat.pow_le_pow_right (by decide) (by have := depth_le n d; omega)

abbrev Symbol (n : ℕ) := (Fin n → Space) → (Fin n → ℝ) → Fin n → Space → Fin 16

def read (tag : Symbol n) (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) :=
  if h : ∃ z, ∃ t, Ends p q i x t z then tag p q i h.choose else 0

theorem terminal (tag : Symbol n) (data : Prepared.Data p q) (a : Ends p q i x t z) :
    read tag p q i x = tag p q i z := by
  have h : ∃ z, ∃ t, Ends p q i x t z := ⟨z,t,a⟩
  rw [read,dif_pos h,(from_start data h.choose_spec.choose_spec a).2]

theorem population (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, 2^(n/d) < maxCount n → ∀ tag : Symbol n,
      ∃ (p : Fin n → Space) (q : Fin n → ℝ) (L : Vertex n) (T : Finset Space)
        (c : Fin n → Fin 16),
        Prepared.Data p q ∧ L.card = labels n d ∧ 2^(8*depth n d) < T.card ∧
        Block p q L T ∧ ∀ x ∈ T, ∀ i ∈ L, read tag p q i x = c i := by
  filter_upwards [Rate.cost hd,Rates.eventual 0 hd,eventually_ge_atTop 4,
    eventually_ge_atTop (bits d*(64*d))] with n price rate hn enough
  intro high tag
  obtain ⟨lo,big,_,_⟩ := rate
  obtain ⟨a,b,inst⟩ := record (by omega : 0 < n)
  obtain ⟨s,_,large,fail⟩ := heavy (by omega : 0 < n) price.1 inst (price.2.trans_lt high)
  obtain ⟨r,w,g,counts,data⟩ := Prepared.prepare hn inst.regular s
  change Physical.count r w = Obstruction.population a b at counts
  rw [← counts] at large fail
  obtain ⟨L,T,len,_,fee,ok⟩ := Failure.common g (by omega) (Rates.scale hd lo)
    (Rates.small n d) fail
  have room : bits d ≤ depth n d := (Nat.le_div_iff_mul_le (by omega : 0 < 64*d)).mpr enough
  have paid := Nat.lt_of_mul_lt_mul_left ((budget hd room).trans_lt (large.trans fee))
  let f : Space → (L → Fin 16) := fun x j => read tag r (change w s) j x
  have cap : (univ : Finset (L → Fin 16)).card * 2^(8*depth n d) < T.card := by
    simpa only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,len] using paid
  obtain ⟨word,_,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun x (_ : x ∈ T) => mem_univ (f x)) cap
  refine ⟨r,change w s,L,T.filter fun x => f x = word,
    fun i => if h : i ∈ L then word ⟨i,h⟩ else 0,data,len,many,
    fun x hx => ok _ (mem_filter.mp hx).1,?_⟩
  intro x hx i hi
  simp only [dif_pos hi]
  exact congrFun (mem_filter.mp hx).2 ⟨i,hi⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.EndpointPalette
