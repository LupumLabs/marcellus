import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoir
import Mathlib.Tactic.Linarith

/-! # Conic compression on a common subset of the physical labels

Whenever a positive support exceeds the number of measurements,
an outside column supplies a null direction through the coefficients
on a basis. Stop when the first label vanishes. Iteration preserves
every designated measurement simultaneously with nonnegative scale
factors. No independence assumptions are made on the observations.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirCone

open Finset RayPruneReservoirBasis RayPruneReservoirSpan
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {I D : Type} [Fintype I] [Fintype D] {X : I → D → ℝ}
  {T : Finset I} {w : I → ℝ}

theorem direction (X : I → D → ℝ) (many : Fintype.card D < T.card) :
    ∃ v : I → ℝ, (∃ i ∈ T, 0 < v i) ∧ (∀ j ∉ T, v j = 0) ∧
      ∀ r, ∑ j, v j * X j r = 0 := by
  obtain ⟨g,h⟩ := select X T
  have no : ¬T ⊆ pool g := fun h => ((size g).trans_lt many).not_ge (card_le_card h)
  obtain ⟨i,hi,out⟩ := Finset.not_subset.mp no
  obtain ⟨a,_,away,eq⟩ := RayPruneReservoirSpan.span h hi
  refine ⟨fun j => (if i = j then 1 else 0) - a j,⟨i,hi,by simp [away _ out]⟩,?_,?_⟩
  · intro j absent
    have ne : i ≠ j := fun e => absent (e ▸ hi)
    simp [ne,away j (fun mem => absent (subset h mem))]
  intro r
  simp [sub_mul,sum_sub_distrib,eq]

def live (w : I → ℝ) := univ.filter fun i => 0 < w i

theorem shorter (X : I → D → ℝ) (nn : ∀ i, 0 ≤ w i)
    (many : Fintype.card D < (live w).card) :
    ∃ u : I → ℝ, (∀ i, 0 ≤ u i) ∧ live u ⊂ live w ∧
      ∀ r, ∑ j, u j * X j r = ∑ j, w j * X j r := by
  obtain ⟨v,⟨i,_,vi⟩,away,eq⟩ := direction X many
  let P := univ.filter fun j => 0 < v j
  obtain ⟨a,ha,small⟩ := P.exists_min_image (fun j => w j / v j)
    ⟨i,mem_filter.mpr ⟨mem_univ _,vi⟩⟩
  have pos := (mem_filter.mp ha).2
  have inT : a ∈ live w := by
    by_contra no
    exact pos.ne' (away a no)
  let t := w a / v a
  let u (j) := w j - t * v j
  have lev : 0 ≤ t := div_nonneg (nn _) pos.le
  refine ⟨u,fun j => sub_nonneg.mpr ?_,⟨?_,?_⟩,fun r => ?_⟩
  · rcases lt_or_ge 0 (v j) with pv | pv
    · exact (le_div_iff₀ pv).mp (small _ (mem_filter.mpr ⟨mem_univ _,pv⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos lev pv).trans (nn _)
  · intro j mem
    by_contra miss
    have live' := (mem_filter.mp mem).2
    exact miss (mem_filter.mpr ⟨mem_univ _,by simpa [u,away j miss] using live'⟩)
  · intro h
    have hi : 0 < u a := (mem_filter.mp (h inT)).2
    simp [u,t,div_mul_cancel₀ _ pos.ne'] at hi
  simp only [u,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,eq,mul_zero,sub_zero]

theorem compress (X : I → D → ℝ) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (live w).card ≤ Fintype.card D ∧
      ∀ r, ∑ j, w j * X j r = ∑ j, X j r := by
  let Good (w : I → ℝ) := (∀ i, 0 ≤ w i) ∧ ∀ r, ∑ j, w j * X j r = ∑ j, X j r
  let A := univ.filter fun S : Finset I => ∃ w, Good w ∧ live w = S
  have one : Good (fun _ => 1) := by simp [Good]
  obtain ⟨S,mem,minimal⟩ := A.exists_min_image card
    ⟨_,mem_filter.mpr ⟨mem_univ _,_,one,rfl⟩⟩
  obtain ⟨w,⟨nn,eq⟩,rfl⟩ := (mem_filter.mp mem).2
  refine ⟨w,nn,?_,eq⟩
  by_contra! high
  obtain ⟨u,pos,lt,same⟩ := shorter X nn high
  have good : Good u := ⟨pos,fun r => (same r).trans (eq r)⟩
  exact (card_lt_card lt).not_ge (minimal _ (mem_filter.mpr ⟨mem_univ _,u,good,rfl⟩))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirCone
