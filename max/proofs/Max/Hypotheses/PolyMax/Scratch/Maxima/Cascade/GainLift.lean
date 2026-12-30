import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainSix

/-! # Simultaneous lifting of a finite model sample

Use strict nearest-point regions in scaled coordinates. The physical
positions all converge to the same equilibrium, so separating them
by ordinary fixed neighborhoods in physical space would fail.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainLift

open Electrostatics Filter Topology Scale Limit GainAxis
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {s a : Space} {c : ℝ}
  {J : Type*} [Finite J] {z : J → Space} {U : Set Space}

def Cell (z : J → Space) (i : J) (x : Space) : Prop :=
  ∀ j, j ≠ i → dist x (z i) < dist x (z j)

theorem cell (inj : Function.Injective z) (i : J) : ∀ᶠ x in 𝓝 (z i), Cell z i x := by
  refine eventually_all.mpr fun j => ?_
  by_cases e : j = i
  · exact Eventually.of_forall fun _ ne => (ne e).elim
  have hit : ∀ᶠ x in 𝓝 (z i), dist x (z i) < dist x (z j) :=
    (continuousAt_id.dist continuousAt_const).eventually_lt
      (continuousAt_id.dist continuousAt_const)
      (by simpa using dist_pos.mpr (inj.ne (Ne.symm e)))
  exact hit.mono fun _ h _ => h

theorem lift (root : Equilibrium p q s) (inj : Function.Injective z)
    (good : ∀ i, Good (linear p q s) a c (z i)) (hu : U ∈ 𝓝 s) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ y : J → Space, Function.Injective y ∧
      ∀ i, y i ∈ U ∧ Nondegenerate (Scale.insert p s a t) (load q c t) (y i) := by
  let D (t : ℝ) (x : Space) :=
    (linear (Scale.insert p s a t) (load q c t) (point s t x)).det
  have one (i : J) : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ x, (Cell z i x ∧ point s t x ∈ U ∧ D t x ≠ 0) ∧
      Equilibrium (Scale.insert p s a t) (load q c t) (point s t x) := by
    have g := good i
    apply persist (P := fun t x => Cell z i x ∧ point s t x ∈ U ∧ D t x ≠ 0)
      root g.off g.hit g.regular
    exact (tendsto_snd.eventually (cell inj i)).and (((location s _).eventually hu).and
      ((Limit.det g.off root.1 q c).eventually_ne g.regular))
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [pos,eventually_all.mpr one] with t ht ht'
  choose x h using ht'
  refine ⟨fun i => point s t (x i),?_,fun i =>
    ⟨(h i).1.2.1,(h i).2,bijective (h i).1.2.2⟩⟩
  intro i j eq
  have e : x i = x j := smul_right_injective Space ht.ne' (add_left_cancel eq)
  by_contra ne
  have lt := (h i).1.1 j (Ne.symm ne)
  rw [e] at lt
  exact lt.asymm ((h j).1.1 i ne)

theorem six (reg : Nondegenerate p q s) (nz : GainPencil.test (linear p q s) ≠ 0) :
    ∃ a c, c ≠ 0 ∧ ∀ U ∈ 𝓝 s, ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∃ y : Fin 6 → Space, Function.Injective y ∧
        ∀ i, y i ∈ U ∧ Nondegenerate (Scale.insert p s a t) (load q c t) (y i) := by
  obtain ⟨_,_,_,_,_,_,H⟩ := GainSpectrum.shape reg nz
  obtain ⟨a,c,hc,z,inj,good⟩ := GainSix.model_six H
  exact ⟨a,c,hc,fun _ hu => lift reg.1 inj good hu⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainLift
