import Max.Hypotheses.PolyMax.Bidegree.Signature.Pencil
import Max.Hypotheses.PolyMax.Bidegree.Signature.Character

/-! # Independence of evaluations above the interpolation degree

Multiply by one separating coordinate and subtract its value at one
index to remove that evaluation from a putative relation. -/

namespace Max.Hypotheses.PolyMax.Bidegree.Signature

open Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset

variable {α β : Type} {h : Degree} {G : Grid α β h}
variable {ι J : Type} {D : ι → Degree} {F : Point α β → ι → ℝ}
  {a : G.Weight} {d : Degree} {k : ℕ}

/-- Characters annihilating the grid samples of the rows. Interpreting
these as polynomial roots requires each row to lie in the grid's degree box. -/
structure Solution (G : Grid α β h) (F : Point α β → ι → ℝ) (a : G.Weight) : Prop
    extends Character G a where
  roots : ∀ i, G.test a (fun z => F z i) = 0

theorem Solution.conjugate (sol : Solution G F a) :
    Solution G F (fun i => conj (a i)) :=
  ⟨sol.toCharacter.conjugate,fun i => by rw [G.test_conj,sol.roots,map_zero]⟩

theorem Solution.annihilate (sol : Solution G F a)
    (deg : ∀ i, (fun z => F z i) ∈ level α β (D i))
    (i) (e) (le : D i + e ≤ h) (f) (hf : f ∈ level α β e) :
    G.test a ((fun z => F z i) * f) = 0 := by
  rw [sol.prod _ _ le _ (deg i) _ hf,sol.roots,zero_mul]

variable [Finite α] [Finite β] {u : J → G.Weight}

private theorem separate {b : G.Weight} (ha : Character G a) (hb : Character G b) (ne : a ≠ b) :
    ∃ f ∈ level α β (1,1), G.test a f ≠ G.test b f := by
  by_contra! no
  exact ne (ha.ext hb (fun i => no _ (mono (by decide : ((1,0) : Degree) ≤ (1,1)) (left_mem i)))
    (fun i => no _ (mono (by decide : ((0,1) : Degree) ≤ (1,1)) (right_mem i))))

private theorem isolate (inj : Function.Injective u) (ha : ∀ i, Character G (u i))
    (s : Finset J) (c : J → ℂ) (i : J) (hi : i ∈ s)
    (high : (s.card,s.card) ≤ h)
    (rel : ∀ f ∈ level α β (s.card,s.card), ∑ j ∈ s, c j * G.test (u j) f = 0) :
    c i = 0 := by
  classical
  by_cases singleton : ∀ j ∈ s, j = i
  · have r := rel _ (one _)
    rw [sum_eq_single_of_mem i hi (fun j hj hji => (hji (singleton j hj)).elim),
      (ha i).unit,mul_one] at r
    exact r
  push Not at singleton
  obtain ⟨j,hj,ne⟩ := singleton
  obtain ⟨g,hg,sep⟩ := separate (ha i) (ha j) (inj.ne ne.symm)
  let d : Degree := ((s.erase j).card,(s.erase j).card)
  have eq : (1,1) + d = (s.card,s.card) := by
    have size := card_erase_add_one hj
    apply Prod.ext <;> simp [d,add_comm,size]
  let b (l) := c l * (G.test (u l) g - G.test (u j) g)
  have step (f) (hf : f ∈ level α β d) :
      ∑ l ∈ s.erase j, b l * G.test (u l) f = 0 := by
    have remove := sum_erase_add s (fun l => b l * G.test (u l) f) hj
    rw [show b j = 0 by simp [b],zero_mul,add_zero] at remove
    rw [remove]
    have r := rel (g*f) (eq ▸ mul hg hf)
    have low : d ≤ (s.card,s.card) := right_le_add.trans_eq eq
    calc
      _ = ∑ l ∈ s, (c l * G.test (u l) (g*f) -
          G.test (u j) g * (c l * G.test (u l) f)) := by
        refine sum_congr rfl fun l _ => ?_
        rw [(ha l).prod _ _ (eq.le.trans high) _ hg _ hf]
        dsimp [b]; ring
      _ = 0 := by rw [sum_sub_distrib,← mul_sum,r,rel _ (mono low hf),mul_zero,sub_self]
  have le : d ≤ h := right_le_add.trans (eq.le.trans high)
  exact (mul_eq_zero.mp (isolate inj ha (s.erase j) b i (mem_erase.mpr ⟨ne.symm,hi⟩)
    le step)).resolve_right (sub_ne_zero.mpr sep)
termination_by s.card
decreasing_by classical exact card_erase_lt_of_mem hj

/-- A sufficiently high reduction counts every distinct character,
including those corresponding to nonreal points. -/
theorem Spans.card [Fintype J] (red : Spans D F d k)
    (deg : ∀ i, (fun z => F z i) ∈ level α β (D i))
    (size : (Fintype.card J,Fintype.card J) ≤ d) (le : d ≤ h)
    (inj : Function.Injective u) (roots : ∀ i, Solution G F (u i)) : Fintype.card J ≤ k := by
  classical
  obtain ⟨N,card,red⟩ := red
  let v (i : J) (f : N) := G.test (u i) f.val
  have independent : LinearIndependent ℂ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c rel i
    let L : Form α β →ₗ[ℝ] ℂ := ∑ j, c j • G.test (u j)
    have apply (f) : L f = ∑ j, c j * G.test (u j) f := by
      simp only [L,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    have zero : level α β d ≤ LinearMap.ker L := by
      apply red
      · intro j e low f hf
        rw [LinearMap.mem_ker,apply]
        exact sum_eq_zero fun a _ => by
          rw [(roots a).annihilate deg j e (low.trans le) f hf,mul_zero]
      intro f hf
      rw [LinearMap.mem_ker,apply]
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,v,Pi.zero_apply] using
        congrFun rel (⟨f,hf⟩ : N)
    rw [← card_univ] at size
    refine isolate inj (fun j => (roots j).toCharacter) univ c i (mem_univ i)
      (size.trans le) fun f hf => ?_
    rw [← apply]
    exact zero (mono size hf)
  have dim := independent.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_coe] at dim
  exact dim.trans card

end
end Max.Hypotheses.PolyMax.Bidegree.Signature
