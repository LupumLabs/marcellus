import Max.Hypotheses.PolyMax.Bidegree.Signature.Kernel

/-! # The positive index of a real kernel

A positive diagonal family of real weights is independent on the
low-degree test space. The weights may be sums of conjugate solutions. -/

namespace Max.Hypotheses.PolyMax.Bidegree.Signature

open Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset

variable {α β : Type} {h : Degree} {G : Grid α β h}
variable {ι J : Type} [Fintype J] {D : ι → Degree} {F : Point α β → ι → ℝ}
  {cost total d : Degree} {K : Kernel α β} {k : ℕ}

namespace Grid

theorem bar_test (G : Grid α β h) (a : G.Weight) (f : Form α β) :
    G.test (G.bar a) f = conj (G.test a f) := G.test_conj _ _

theorem test_linear (G : Grid α β h) (u v : ℂ) (a b : G.Weight) (f : Form α β) :
    G.test (u • a + v • b) f = u * G.test a f + v * G.test b f := by
  simp only [test,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

private def combine (G : Grid α β h) (u : J → G.Weight) (c : J → ℝ) : G.Weight :=
  fun i => ∑ j, (c j : ℂ) * u j i

private theorem test_combo (G : Grid α β h) (u : J → G.Weight) (c : J → ℝ) (f : Form α β) :
    G.test (G.combine u c) f = ∑ i, (c i : ℂ) * G.test (u i) f := by
  simp only [test,combine,LinearMap.coe_mk,AddHom.coe_mk,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

private theorem pair_combo (G : Grid α β h) (K : Kernel α β) (u : J → G.Weight) (c : J → ℝ) :
    G.pair K (G.combine u c) (G.combine u c) =
    ∑ i, ∑ j, (c i : ℂ) * c j * G.pair K (u i) (u j) := by
  simp only [pair,combine,sum_mul,mul_sum]
  let f (a b : G.I) (i j : J) :=
    (c i : ℂ) * u i a * (c j * u j b) * K (G.node a) (G.node b)
  have eq : (∑ a, ∑ b, ∑ j, ∑ i, f a b i j) =
      ∑ i, ∑ j, ∑ a, ∑ b, f a b i j := by
    calc
      _ = ∑ a, ∑ b, ∑ i, ∑ j, f a b i j :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
      _ = ∑ a, ∑ i, ∑ b, ∑ j, f a b i j := sum_congr rfl fun _ _ => sum_comm
      _ = ∑ i, ∑ a, ∑ b, ∑ j, f a b i j := sum_comm
      _ = ∑ i, ∑ a, ∑ j, ∑ b, f a b i j :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_congr rfl fun _ _ => sum_comm
  refine eq.trans ?_
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => by unfold f; ring

end Grid

/-- Low-degree reduction bounds the size of every positive family
annihilating the allowed multiples of the rows. -/
theorem positive (red : Spans D F d k) (bound : PairBound cost total K)
    (split : ∀ a b : Degree, a+b+cost ≤ total → a ≤ d ∨ b ≤ d)
    (u : J → G.Weight) (real : ∀ i, G.bar (u i) = u i)
    (zero : ∀ i j e, D j + e ≤ d → ∀ f ∈ level α β e,
      G.test (u i) ((fun z => F z j) * f) = 0)
    (off : ∀ i j, i ≠ j → G.pair K (u i) (u j) = 0)
    (pos : ∀ i, 0 < (G.pair K (u i) (u i)).re) : Fintype.card J ≤ k := by
  classical
  obtain ⟨N,card,red⟩ := red
  let v (i : J) (f : N) := (G.test (u i) f.val).re
  have independent : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c rel
    have van : level α β d ≤ LinearMap.ker (G.test (G.combine u c)) := by
      apply red
      · intro j e low f hf
        rw [LinearMap.mem_ker,Grid.test_combo]
        exact sum_eq_zero fun i _ => by rw [zero i j e low f hf,mul_zero]
      intro f hf
      rw [LinearMap.mem_ker,Grid.test_combo]
      apply Complex.ext
      · simpa [Finset.sum_apply,Pi.smul_apply,v] using congrFun rel (⟨f,hf⟩ : N)
      have im (i : J) : (G.test (u i) f).im = 0 := Complex.conj_eq_iff_im.mp
        (by rw [← G.bar_test,real i])
      simp [im]
    have eq := G.pair_zero bound split (G.combine u c) (fun _ hf => van hf)
    rw [Grid.pair_combo] at eq
    have sum : ∑ i, c i ^ 2 * (G.pair K (u i) (u i)).re = 0 := by
      have diag (i) : (∑ j, (c i : ℂ) * c j * G.pair K (u i) (u j)) =
          (c i : ℂ) * c i * G.pair K (u i) (u i) :=
        sum_eq_single_of_mem i (mem_univ _) fun j _ ne => by rw [off i j ne.symm,mul_zero]
      simp_rw [diag] at eq
      simpa [sq] using congrArg Complex.re eq
    intro i
    have nz := (sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (sq_nonneg _) (pos i).le).mp
      sum i (mem_univ _)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp nz).resolve_right (pos i).ne')
  have dim := independent.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_coe] at dim
  exact dim.trans card

end
end Max.Hypotheses.PolyMax.Bidegree.Signature
