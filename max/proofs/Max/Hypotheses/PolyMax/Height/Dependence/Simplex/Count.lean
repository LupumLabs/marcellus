import Max.Hypotheses.PolyMax.Height.Dependence.Box
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Nat.Choose.Bounds

/-! # Counting the top layers of an exponent simplex

Take exponent vectors in `m` variables of total degree at most `m*T`.
To describe the top `d` layers, record the total degree and omit one
coordinate. Divide each remaining entry by `T`. The quotients have sum
at most `m`, so their count costs at most `2^(2*m-1)` by stars and bars.
Only the remainders contribute a power of `T`, with exponent `m-1`.
-/

namespace Max.Hypotheses.PolyMax.Height.Dependence.Simplex

open Finset

set_option autoImplicit false
noncomputable section

variable (σ : Type) [Fintype σ] [DecidableEq σ]

/-- The input monomials of total degree at most `L`. -/
def rows (L : ℕ) : Finset (σ →₀ ℕ) := (range (L+1)).biUnion univ.finsuppAntidiag

variable {σ} {L T d : ℕ} {e : σ →₀ ℕ}

@[simp] theorem mem_rows : e ∈ rows σ L ↔ ∑ i, e i ≤ L := by
  simp [rows,mem_finsuppAntidiag,Nat.lt_succ_iff]

theorem card_rows_le (σ : Type) [Fintype σ] [DecidableEq σ] (L : ℕ) :
    (rows σ L).card ≤ (L+1) ^ Fintype.card σ := by
  have h (v : rows σ L) (i : σ) : v.val i < L+1 :=
    Nat.lt_succ_of_le ((single_le_sum (f := v.val) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans (mem_rows.mp v.2))
  let f (v : rows σ L) : Box σ (L+1) := fun i => ⟨v.val i,h v i⟩
  rw [← card_box,← Fintype.card_coe]
  exact Fintype.card_le_of_injective f fun _ _ eq =>
    Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun eq i))

private def pack (j : σ) (T : ℕ) (e : σ →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if i = j then
    Fintype.card σ - ∑ k ∈ univ.erase j, e k / T else e i / T)

private theorem packed (j : σ) (pos : 0 < T) (he : e ∈ rows σ (Fintype.card σ * T)) :
    pack j T e ∈ univ.finsuppAntidiag (Fintype.card σ) := by
  have low : ∑ k ∈ univ.erase j, e k / T ≤ Fintype.card σ := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [sum_mul]
    exact (sum_le_sum (fun k _ => Nat.div_mul_le_self (e k) T)).trans
      ((sum_le_sum_of_subset (subset_univ _)).trans (mem_rows.mp he))
  have h : ∑ k ∈ univ.erase j, pack j T e k = ∑ k ∈ univ.erase j, e k / T := by
    refine sum_congr rfl fun i hi => ?_
    simp [pack,(mem_erase.mp hi).1]
  rw [mem_finsuppAntidiag,← add_sum_erase _ _ (mem_univ j),h]
  exact ⟨by simpa [pack] using Nat.sub_add_cancel low,subset_univ _⟩

/-- The rows left over after shifting an equation of degree at most `d`. -/
theorem layer_bound (σ : Type) [Fintype σ] [DecidableEq σ]
    (hm : 0 < Fintype.card σ) (pos : 0 < T) (d : ℕ) :
    let m := Fintype.card σ
    (rows σ (m*T) \ rows σ (m*T-d)).card ≤ d * (2^(m+m-1) * T^(m-1)) := by
  let m := Fintype.card σ
  let S := rows σ (m*T) \ rows σ (m*T-d)
  let j := Classical.choice (Fintype.card_pos_iff.mp hm)
  let I := univ.erase j
  have range (e : S) : ∑ i, e.val i ≤ m*T ∧ m*T-d < ∑ i, e.val i := by
    simpa only [S,mem_sdiff,mem_rows,not_le] using e.2
  let level (e : S) : Fin d := ⟨m*T - ∑ i, e.val i,by have := range e; omega⟩
  let codes (e : S) : univ.finsuppAntidiag m :=
    ⟨pack j T e.val,packed j pos (mem_sdiff.mp e.2).1⟩
  let rem (e : S) (i : I) : Fin T := ⟨e.val i % T,Nat.mod_lt _ pos⟩
  let f (e : S) := (level e,codes e,rem e)
  have inj : Function.Injective f := by
    intro e e' eq
    obtain ⟨p,q,r⟩ : level e = level e' ∧ codes e = codes e' ∧ rem e = rem e' :=
      ⟨congrArg Prod.fst eq,congrArg (fun y => y.2.1) eq,congrArg (fun y => y.2.2) eq⟩
    have total : ∑ i, e.val i = ∑ i, e'.val i := by
      have cmp : m*T - ∑ i, e.val i = m*T - ∑ i, e'.val i := congrArg Fin.val p
      have a := range e
      have b := range e'
      omega
    have same (i) (h : i ∈ I) : e.val i = e'.val i := by
      have quot : e.val i / T = e'.val i / T := by
        have a : pack j T e.val i = pack j T e'.val i :=
          DFunLike.congr_fun (congrArg Subtype.val q) i
        simpa [pack,(mem_erase.mp h).1] using a
      have rest : e.val i % T = e'.val i % T := congrArg Fin.val (congrFun r ⟨i,h⟩)
      exact (Nat.mod_add_div (e.val i) T).symm.trans (by rw [quot,rest,Nat.mod_add_div])
    have eqSum := sum_congr (s₁ := I) rfl same
    apply Subtype.ext
    ext i
    by_cases hij : i = j
    · subst i
      rw [← sum_erase_add _ _ (mem_univ j),← sum_erase_add _ e'.val (mem_univ j),
        eqSum] at total
      exact Nat.add_left_cancel total
    exact same i (mem_erase.mpr ⟨hij,mem_univ _⟩)
  have bound := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,card_box,
    I,card_erase_of_mem (mem_univ j),card_univ,
    card_finsuppAntidiag_nat_eq_choose] at bound
  exact bound.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)))

end
end Max.Hypotheses.PolyMax.Height.Dependence.Simplex
