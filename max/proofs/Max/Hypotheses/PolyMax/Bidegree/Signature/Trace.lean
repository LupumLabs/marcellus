import Max.Hypotheses.PolyMax.Bidegree.Signature.Positive
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Conjugate pairs and the positive index

Each nonreal pair supplies one positive direction irrespective of its
diagonal entry. Rescale a solution by a square root and add its conjugate.
For a positive real solution use twice the original evaluation. -/

namespace Max.Hypotheses.PolyMax.Bidegree.Signature

open Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset

variable {α β : Type} {h : Degree} {G : Grid α β h}
variable {ι : Type} {D : ι → Degree} {F : Point α β → ι → ℝ}
  {cost total d : Degree} {K : Kernel α β} {k m : ℕ} {a b : G.Weight}

/-- A complete finite family of solutions with diagonal kernel. -/
structure Diagonal (G : Grid α β h) (F : Point α β → ι → ℝ) (K : Kernel α β) (m : ℕ) :
    Prop where
  finite : {a | Solution G F a}.Finite
  size : {a | Solution G F a}.ncard = m
  off : ∀ a b, Solution G F a → Solution G F b → a ≠ b → G.pair K a b = 0
  nz : ∀ a, Solution G F a → G.pair K a a ≠ 0

private def trace (G : Grid α β h) (a : G.Weight) (c : ℂ) :=
  c • a + conj c • G.bar a

private theorem fixed (a : G.Weight) (c : ℂ) : G.bar (trace G a c) = trace G a c := by
  funext i
  simp [Grid.bar,trace,add_comm]

private theorem vanish (ha : Solution G F a) (c : ℂ)
    (deg : ∀ i, (fun z => F z i) ∈ level α β (D i))
    (i) (e) (le : D i + e ≤ h) (f) (hf : f ∈ level α β e) :
    G.test (trace G a c) ((fun z => F z i) * f) = 0 := by
  rw [trace,Grid.test_linear,Grid.bar_test,ha.annihilate deg i e le f hf]
  simp

namespace Diagonal

private theorem cross (s : Diagonal G F K m) (ha : Solution G F a) (hb : Solution G F b)
    (ne : a ≠ b) (nc : G.bar a ≠ b) (u v : ℂ) :
    G.pair K (trace G a u) (trace G b v) = 0 := by
  have flip : a ≠ G.bar b := fun eq => nc (by rw [eq,Grid.bar_bar])
  rw [trace,trace,Grid.pair_linear,Grid.linear_pair,Grid.linear_pair,
    G.bar_pair,s.off a b ha hb ne,s.off a (G.bar b) ha hb.conjugate flip,
    s.off (G.bar a) b ha.conjugate hb nc]
  simp

private theorem direction (s : Diagonal G F K m) (ha : Solution G F a)
    (pos : G.bar a = a → 0 < (G.pair K a a).re) :
    ∃ c, 0 < (G.pair K (trace G a c) (trace G a c)).re := by
  by_cases eq : G.bar a = a
  · refine ⟨1,?_⟩
    rw [trace,Grid.pair_linear,Grid.linear_pair,Grid.linear_pair,eq]
    simp
    linarith [pos eq]
  have ne := s.nz a ha
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (G.pair K a a)⁻¹ (by decide : 0 < 2)
  have val : c * (c * G.pair K a a) = 1 := by rw [← mul_assoc,← sq,hc,inv_mul_cancel₀ ne]
  refine ⟨c,?_⟩
  rw [trace,Grid.pair_linear,Grid.linear_pair,Grid.linear_pair,G.bar_pair,
    s.off a (G.bar a) ha ha.conjugate (Ne.symm eq),s.off (G.bar a) a ha.conjugate ha eq,
    mul_zero,mul_zero,add_zero,zero_add,val,← map_mul,← map_mul,val]
  norm_num

/-- A family of positive real solutions and at most one member of each
conjugate pair fits in the truncated budget. -/
theorem count (s : Diagonal G F K m)
    (deg : ∀ i, (fun z => F z i) ∈ level α β (D i))
    (red : Spans D F d k) (le : d ≤ h) (bound : PairBound cost total K)
    (split : ∀ a b : Degree, a+b+cost ≤ total → a ≤ d ∨ b ≤ d)
    (S : Finset G.Weight) (sol : ∀ a ∈ S, Solution G F a)
    (single : ∀ a ∈ S, ∀ b ∈ S, G.bar a = b → a = b)
    (pos : ∀ a ∈ S, G.bar a = a → 0 < (G.pair K a a).re) : S.card ≤ k := by
  choose c good using fun i : S => s.direction (sol i i.property) (pos i i.property)
  rw [← Fintype.card_coe]
  apply positive red bound split (fun i : S => trace G i.val (c i)) (fun _ => fixed _ _)
    (fun i j e he f hf => vanish (sol i i.property) _ deg j e (he.trans le) f hf) _ good
  exact fun i j ne => s.cross (sol i i.property) (sol j j.property)
    (fun eq => ne (Subtype.ext eq)) (fun eq => ne (Subtype.ext
      (single i i.property j j.property eq))) _ _

end Diagonal

end
end Max.Hypotheses.PolyMax.Bidegree.Signature
