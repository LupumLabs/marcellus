import Max.Hypotheses.PolyMax.Challenge.Gluing.Exact
import Max.Hypotheses.PolyMax.Realization.Lattice

/-! # Closing the spectrum of regular counts under addition

The number of sites shifts by one. For a nonzero total charge the second
array can always be normalized to replace the first site of the first
array. Two positive arrays yield a positive array.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Gluing

open Electrostatics Realization

set_option autoImplicit false
noncomputable section

variable {n m k l : ℕ}

/-- Globally regular data of nonzero total strength with an exact count. -/
structure Sample (n k : ℕ) where
  p : Fin n → Space
  q : Fin n → ℝ
  inj : Function.Injective p
  active : ∀ i, q i ≠ 0
  net : ∑ i, q i ≠ 0
  reg : ∀ x, Equilibrium p q x → Nondegenerate p q x
  count : {x | Equilibrium p q x}.ncard = k

/-- A bijection of labels preserves the entire regular root set. -/
theorem relabel {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ι → Space} {q : ι → ℝ}
    (e : κ ≃ ι) (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    (∀ x, Equilibrium (p ∘ e) (q ∘ e) x → Nondegenerate (p ∘ e) (q ∘ e) x) ∧
      {x | Equilibrium (p ∘ e) (q ∘ e) x} = {x | Equilibrium p q x} := by
  have hf : field (p ∘ e) (q ∘ e) = field p q := funext fun x =>
    e.sum_comp (fun i => weight p q x i • (x - p i))
  have root (x) : Equilibrium (p ∘ e) (q ∘ e) x ↔ Equilibrium p q x := by
    unfold Equilibrium
    rw [hf]
    refine and_congr ⟨?_, fun h i => h (e i)⟩ Iff.rfl
    intro h i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact h j
  refine ⟨fun x hx => ⟨hx,?_⟩,Set.ext root⟩
  rw [hf]
  exact (reg x ((root x).mp hx)).2

namespace Sample

def Positive (A : Sample n k) := ∀ i, 0 < A.q i

theorem size (A : Sample n k) : 0 < n := by
  cases n with
  | zero => exact (A.net (by simp)).elim
  | succ => exact Nat.succ_pos _

private theorem pack {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ}
    (e : Fin n ≃ ι) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (net : ∑ i, q i ≠ 0) (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x)
    (card : {x | Equilibrium p q x}.ncard = k) :
    ∃ A : Sample n k, (∀ i, 0 < q i) → A.Positive := by
  obtain ⟨good,eq⟩ := relabel e reg
  exact ⟨⟨p ∘ e,q ∘ e,hp.comp e.injective,fun i => hq (e i),(e.sum_comp q).trans_ne net,
    good,by rw [eq,card]⟩,fun pos i => pos (e i)⟩

/-- The gluing parameter is chosen in the open regime of exact additivity. -/
theorem glue (A : Sample n k) (B : Sample m l) :
    ∃ C : Sample (n+m-1) (k+l), A.Positive → B.Positive → C.Positive := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ A.size).elim
  | succ n =>
    let s := A.q 0 / ∑ i, B.q i
    have nz : s ≠ 0 := div_ne_zero (A.active 0) B.net
    have total : ∑ i, (s • B.q) i = A.q 0 := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact div_mul_cancel₀ _ B.net
    have reg : ∀ x, Equilibrium B.p (s • B.q) x → Nondegenerate B.p (s • B.q) x := by
      simpa only [one_smul] using dilate_regular zero_lt_one nz B.reg
    have card : {x | Equilibrium B.p (s • B.q) x}.ncard = l := by
      simpa only [one_smul] using
        (dilate_count (p := B.p) (q := B.q) zero_lt_one nz).trans B.count
    have active (i) : (s • B.q) i ≠ 0 := mul_ne_zero nz (B.active i)
    obtain ⟨t,inj,good,_,count⟩ := (exact_count A.inj A.active B.inj active total
      (.inl A.net) A.reg reg).exists
    rw [A.count, card] at count
    rw [show n.succ + m - 1 = n + m by omega]
    obtain ⟨C,ok⟩ := pack finSumFinEquiv.symm inj (charge_active A.active active)
      ((charge_total total).trans_ne A.net) good count
    refine ⟨C,fun ha hb => ok ?_⟩
    haveI : NeZero m := ⟨B.size.ne'⟩
    have pos : 0 < s := div_pos (ha 0) (Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty)
    rintro (i|i)
    · exact ha i.succ
    · exact mul_pos pos (hb i)

end Sample

end
end Max.Hypotheses.PolyMax.Challenge.Gluing
