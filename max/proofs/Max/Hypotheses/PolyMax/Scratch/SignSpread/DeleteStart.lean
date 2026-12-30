import Max.Hypotheses.PolyMax.Scratch.SignSpread.DeleteRectangle

/-! # Early losses on the maximizing array itself

Take the original sign vertex of a maximum and move within its open
regular chamber. At a record jump one can choose the common label word
on this array, keeping only starts whose lifts fail to reach the field
with each chosen charge deleted. No signing average enters this step.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.DeleteStart

open Filter Finset Electrostatics Challenge Chamber Cube Physical Rates Many

set_option autoImplicit false
noncomputable section

open DeleteRate DeleteLift EndpointPalette
open scoped Classical

variable {n d : ℕ}

def Full (p : Fin n → Space) (q : Fin n → ℝ) : Prop :=
  (isolatedLocus p q).ncard = maxCount n

theorem realize (hn : 4 ≤ n) :
    ∃ (p : Fin n → Space) (q : Fin n → ℝ) (S : Finset Space),
      Prepared.Data p q ∧ Full p q ∧ S.card = maxCount n ∧
      ∀ x ∈ S, Nondegenerate p q x := by
  obtain ⟨a,b,inst⟩ := Physical.record (by omega : 0 < n)
  obtain ⟨p,q,g,counts,data⟩ := Prepared.prepare hn inst.regular ∅
  have m : Physical.count p q ∅ = maxCount n := (congrFun counts ∅).trans inst.initial
  refine ⟨p,change q ∅,Failure.sample p q ∅,data,m,(Failure.size ..).trans m,?_⟩
  exact fun x hx => (Failure.member g _ _).mp hx

theorem select (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, Jump n d → ∀ tag : Symbol n,
      ∃ (p : Fin n → Space) (q : Fin n → ℝ) (L : Vertex n) (T : Finset Space)
        (c : Fin n → Fin 16), Prepared.Data p q ∧ Full p q ∧ L.card = labels n d ∧
        2^(8*depth n d) < T.card ∧ Many.Block p q L T ∧
        (∀ x ∈ T, ∀ i ∈ L, read tag p q i x = c i) ∧
        ∀ x ∈ T, ∀ i ∈ L, ¬Survives p q i x := by
  filter_upwards [eventually_ge_atTop (4*d),eventually_ge_atTop (bits d*(64*d))]
    with n hn enough
  intro jump tag
  obtain ⟨p,q,S,data,full,size,reg⟩ := realize (by omega : 4 ≤ n)
  obtain ⟨L,T,len,_,fee,block,fail⟩ := DeleteRectangle.rectangle hd jump hn data size reg
  have room : bits d ≤ depth n d := (Nat.le_div_iff_mul_le (by omega : 0 < 64*d)).mpr enough
  have le : Rate.allowance n d ≤ n/d :=
    Nat.div_le_div_left (by omega : d ≤ 4*d) hd
  have tight := (Nat.pow_le_pow_right (by decide : 0 < 2) le).trans_lt jump.1
  have paid := Nat.lt_of_mul_lt_mul_left ((budget hd room).trans_lt (tight.trans fee))
  let f : Space → (L → Fin 16) := fun x j => read tag p q j x
  have cap : (univ : Finset (L → Fin 16)).card * 2^(8*depth n d) < T.card := by
    simpa only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,len] using paid
  obtain ⟨word,_,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun x (_ : x ∈ T) => mem_univ (f x)) cap
  refine ⟨p,q,L,T.filter fun x => f x = word,
    fun i => if h : i ∈ L then word ⟨i,h⟩ else 0,data,full,len,many,
    fun x hx => block _ (mem_filter.mp hx).1,?_,fun x hx => fail _ (mem_filter.mp hx).1⟩
  intro x hx i hi
  simp only [dif_pos hi]
  exact congrFun (mem_filter.mp hx).2 ⟨i,hi⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.DeleteStart
