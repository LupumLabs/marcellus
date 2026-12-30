import Max.Hypotheses.PolyMax.Scratch.SignSpread.Loss
import Max.Hypotheses.PolyMax.Challenge.Height.Representative
import Max.Hypotheses.PolyMax.Challenge.Sheets.Budget

/-! # Sign changes on a single bounded integer maximizer

The vertex s changes exactly the labels in s relative to a fixed signed
array. We count the actual finite isolated locus. The chamber representative
can realize the maximum at the empty vertex with every signing regular.
The mean bound, in contrast, applies to arbitrary distinct positions and
a single nonzero anchored strength.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Physical

open Finset Electrostatics Challenge Chamber Height Cube

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

def mask (s : Vertex n) : Sheet.Signs n := fun i => decide (i ∉ s)

def change (q : Fin n → ℝ) (s : Vertex n) := Sheet.charges q (mask s)

theorem charge (q : Fin n → ℝ) (s : Vertex n) (i : Fin n) :
    change q s i = if i ∈ s then -q i else q i := by
  by_cases h : i ∈ s <;> simp [change,Sheet.charges,Sheet.polarity,mask,h]

theorem single (q : Fin n → ℝ) {s : Vertex n} {i : Fin n} (hi : i ∉ s) :
    change q (insert i s) = Function.update (change q s) i (-change q s i) := by
  funext j
  by_cases eq : j = i
  · subst j
    simp [charge,hi]
  simp [charge,eq]

theorem start (q : Fin n → ℝ) : change q ∅ = q := by
  ext i
  simp [charge]

def count (p : Fin n → Space) (q : Fin n → ℝ) (s : Vertex n) :=
  (isolatedLocus p (change q s)).ncard

theorem mask_equiv (n : ℕ) : Function.Bijective (@mask n) := by
  constructor
  · intro s t h
    ext i
    have e := congrFun h i
    simpa [mask] using e
  intro u
  refine ⟨univ.filter fun i => u i = false,?_⟩
  funext i
  cases e : u i <;> simp [mask,e]

theorem mean (hp : Function.Injective p) {i : Fin n} (hq : q i ≠ 0) :
    ∑ s, count p q s ≤ 2^n * (2*n^3) := by
  let c (v) := (isolatedLocus p (Sheet.charges q v)).ncard
  have eq : ∑ s, count p q s = ∑ v, c v :=
    (Equiv.ofBijective (@mask n) (mask_equiv n)).sum_comp c
  rw [eq]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8)
  refine (ComplexDegree.mean hp i hq).trans ?_
  rw [mul_assoc (2^n)]
  exact (Nat.mul_le_mul_left _ (Sheets.Budget.cubic n)).trans_eq (by ring)

theorem isolated_eq (h : Good (parameters p q)) :
    isolatedLocus p q = equilibria q p := by
  refine Set.Subset.antisymm (fun _ hx => mem_iff.mpr hx.1) ?_
  exact le_isolated _ fun x hx => ⟨hx,h.hessian x hx⟩

theorem roots (h : AllGood (parameters p q)) (s : Vertex n) :
    isolatedLocus p (change q s) = {x | Nondegenerate p (change q s) x} := by
  have g : Good (parameters p (change q s)) := h (mask s)
  rw [isolated_eq g]
  exact Set.ext fun x => ⟨fun hx => g.regular x (mem_iff.mp hx),fun hx => mem_iff.mpr hx.1⟩

/-- Height on all labels, all signings regular, and the very first count maximal. -/
structure Instance (a : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ) : Prop where
  strengths : ∀ i, (a i).natAbs ≤ budget n
  sites : ∀ i j, (b i j).natAbs ≤ budget n
  regular : AllGood (parameters (latticeSite ∘ b) (fun i => (a i : ℝ)))
  initial : count (latticeSite ∘ b) (fun i => (a i : ℝ)) ∅ = maxCount n

theorem record (hn : 0 < n) : ∃ a b, Instance (n := n) a b := by
  obtain ⟨p,bd,_,good,r⟩ := record_grid hn
  obtain ⟨a,b,ha,hb,g,same,_⟩ := integer_all (budget_pos n) bd good
  refine ⟨a,b,ha,hb,g,?_⟩
  rw [count,start,isolated_eq g.good,Set.ncard_def]
  have eq := congrFun same (fun _ => true)
  rw [spectrum_id,spectrum_id,charges_parameters,positions_parameters] at eq
  rw [eq.trans r,ENat.toNat_coe]

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Physical
