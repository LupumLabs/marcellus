import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSpheroid

/-! # The two-focus loss cannot be covered by rational curves

A real rational parametrization has finite vertical fibers in its
first coordinate apart from at most one exceptional value. Thus even
a countable family of rational charts, with no uniform degree limit,
misses some points of the spheroid. This rules out a purely geometric
reduction to such charts from two independent square relations on an
arbitrary quadric. It gives no lower bound on equilibrium counts.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRefusal

open HeightApolloniusSpheroid Curve Set Cardinal Polynomial

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Countable ι]

theorem avoid {T : Set ℝ} (h : T.Countable) : ∃ a ∈ Icc (0:ℝ) 1, a ∉ T := by
  by_contra! bad
  exact (not_le_of_gt zero_lt_one) (Real.Icc_countable_iff.mp (h.mono bad))

theorem slice (a : Coordinates) (b : ℝ[X]) (u : ℝ)
    (hit : b ≠ 0 → b.eval u ≠ 0) (r : ℝ) (ne : r ≠ rational a b u 0) :
    {t | b.eval t ≠ 0 ∧ rational a b t 0 = r}.Finite := by
  by_contra inf
  have eq : a 0 = C r * b := by
    apply eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ inf
    intro t ht
    change (a 0).eval t = (C r*b).eval t
    obtain ⟨nz,hr⟩ := ht
    simp only [rational,PiLp.smul_apply,smul_eq_mul,path_apply] at hr
    rw [eval_mul,eval_C,← hr]
    field_simp
  obtain ⟨t,hn,_⟩ := Set.Infinite.nonempty inf
  have live := hit (fun z => hn (by rw [z,eval_zero]))
  apply ne
  simp only [rational,PiLp.smul_apply,smul_eq_mul,path_apply,eq,eval_mul,eval_C]
  field_simp

theorem projection (a : ι → Coordinates) (b : ι → ℝ[X]) :
    ∃ r ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) 1, ∀ y : Space, y 0 = r → y 1 = s →
      ∀ i, y ∉ chart (a i) (b i) := by
  classical
  have witness (i : ι) : ∃ u : ℝ, b i ≠ 0 → (b i).eval u ≠ 0 := by
    by_cases nz : b i = 0
    · exact ⟨0,fun bad => (bad nz).elim⟩
    by_contra! bad
    exact nz (Polynomial.funext fun t => (bad t).2.trans eval_zero.symm)
  choose u hu using witness
  obtain ⟨r,hr,miss⟩ := avoid (countable_range fun i => rational (a i) (b i) (u i) 0)
  have rare (i : ι) := slice (a i) (b i) (u i) (hu i) r (fun e => miss ⟨i,e.symm⟩)
  obtain ⟨s,hs,out⟩ := avoid (countable_iUnion fun i =>
    ((rare i).image (fun t => rational (a i) (b i) t 1)).countable)
  refine ⟨r,hr,s,hs,?_⟩
  rintro _ hy hz i ⟨t,ht,rfl⟩
  exact out (mem_iUnion.mpr ⟨i,t,⟨ht,hy⟩,hz⟩)

theorem escape (a : ι → Coordinates) (b : ι → ℝ[X]) :
    ∃ y ∈ shell, ∀ i, y ∉ chart (a i) (b i) := by
  obtain ⟨r,hr,s,hs,avoid⟩ := projection a b
  obtain ⟨y,hy,h,k⟩ := square r s hr hs
  exact ⟨y,hy,avoid y h k⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRefusal
