import Max.Hypotheses.PolyMax.Scratch.Diagonal.PoleRows

/-! # A necessary condition at every moving one-sign pole

At a chosen observation x, flip precisely label j in the column.
Suppose every row times a known divisor has a continuation value at
that signed column, while the divisor of the row x itself is zero.
When finitely many physical rows span all rows, the continuation of
this cleared diagonal must vanish. The exceptions of the finitely
many spanning rows are eliminated using continuity and an analytic
line through the pivot.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.PoleMotion

open Finset Signs Filter Topology
set_option autoImplicit false
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → Space}
  {F : Roots.Domain p → Roots.Domain p → ℝ} {k : ℕ}

def flip (j : I) (x : Space) : Point I := ⟨{j},x⟩

omit [Fintype I] in
theorem off (inj : Function.Injective p) {j : I} {v : Space} (hv : v ∈ Lines.directions p j)
    {t : ℝ} (ht : t ≠ 0) (i : I) : Lines.line p j v t ≠ p i := by
  by_cases e : i = j
  · subst i
    have vn : v ≠ 0 := fun eq => Set.mem_iInter.mp hv j
      (eq ▸ Submodule.zero_mem _)
    unfold Lines.line
    exact fun eq => smul_ne_zero ht vn (add_left_cancel (eq.trans (add_zero _).symm))
  exact Lines.avoids inj hv e t

/-- Zeros of the divisor on the flipped sheet cannot cover an open set.
One side of the line witnesses the other side by ordinary analyticity. -/
theorem avoid (inj : Function.Injective p) (j : I) {G : Point I → ℝ}
    (ad : Admits p G) (live : ∀ z : Roots.Domain p, G (physical z) ≠ 0)
    {R : Space → ℝ} (hc : ∀ x : Roots.Domain p, ContinuousAt R x.val)
    (test : ∀ x : Roots.Domain p, G (flip j x.val) ≠ 0 → R x.val = 0) :
    ∀ x : Roots.Domain p, R x.val = 0 := by
  intro x
  by_contra nz
  have close : ∀ᶠ v in 𝓝 (p j-x.val), R (p j-v) ≠ 0 := by
    have h : Tendsto (fun v => p j-v) (𝓝 (p j-x.val)) (𝓝 x.val) := by
      simpa using (tendsto_const_nhds (x := p j)).sub
        (tendsto_id (x := 𝓝 (p j-x.val)))
    exact h.eventually ((hc x).eventually_ne nz)
  obtain ⟨v,hv,here⟩ := (Lines.dense p j).inter_nhds_nonempty close
  have start : R (Lines.line p j v (-1)) ≠ 0 := by
    change R (p j-v) ≠ 0 at here
    simpa [Lines.line,sub_eq_add_neg] using here
  have good := off inj hv (by norm_num : (-1 : ℝ) ≠ 0)
  have line : Continuous (Lines.line p j v) := by unfold Lines.line; fun_prop
  have near : ∀ᶠ t in 𝓝 (-1:ℝ), R (Lines.line p j v t) ≠ 0 :=
    line.continuousAt.tendsto.eventually ((hc ⟨_,good⟩).eventually_ne start)
  have hol : AnalyticOnNhd ℝ (fun t => G (branch p ∅ j v t)) Set.univ :=
    fun t _ => ad.line ∅ j (notMem_empty _) v hv t
  have eq : (fun t => G (branch p ∅ j v t)) = fun _ => (0 : ℝ) := by
    apply hol.eq_of_eventuallyEq analyticOnNhd_const (z₀ := -1)
    filter_upwards [near,gt_mem_nhds (by norm_num : (-1:ℝ) < 0)] with t n ht
    have h := not_not.mp (mt (test ⟨_,off inj hv ht.ne⟩) n)
    simpa [branch,flip,ht] using h
  apply live ⟨_,off inj hv (by norm_num : (1:ℝ) ≠ 0)⟩
  simpa [physical,branch,show ¬ (1:ℝ) < 0 by norm_num] using congrFun eq 1

/-- The cleared row may be represented by a fraction whose denominator
depends on the desired column. Only the value at that column is needed. -/
theorem cancel (inj : Function.Injective p) (j : I) (fit : Separation.Fits k F)
    {D : Roots.Domain p → Point I → ℝ} (ad : ∀ x, Admits p (D x))
    (live : ∀ x y : Roots.Domain p, D x (physical y) ≠ 0)
    (hit : ∀ x : Roots.Domain p, D x (flip j x.val) = 0)
    {R : Space → Space → ℝ} (cont : ∀ x : Roots.Domain p,
      ContinuousAt (fun z => R z z) x.val)
    (extend : ∀ x y : Roots.Domain p, PoleRows.Value p (flip j y.val)
      (fun z => D x (physical z) * F x z) (R x.val y.val)) :
    ∀ x : Roots.Domain p, R x.val x.val = 0 := by
  obtain ⟨d,b,spans⟩ := PoleRows.rows fit
  apply avoid inj j (G := fun y => ∏ i, D (b i) y)
    (Signs.prod univ (fun i _ => ad (b i)))
    (fun z => prod_ne_zero_iff.mpr fun i _ => live (b i) z) cont
  intro x safe
  obtain ⟨c,eq⟩ := spans x
  have term (i : Fin d) := PoleRows.remove (ad (b i)) (prod_ne_zero_iff.mp safe i (mem_univ i))
    (extend (b i) x)
  have h := PoleRows.total univ (g := fun i z => c i * F (b i) z)
    (c := fun i => c i * (R (b i).val x.val / D (b i) (flip j x.val)))
    (fun i _ => PoleRows.mul (PoleRows.direct (Signs.const (c i))) (term i))
  simp_rw [← eq] at h
  have z := PoleRows.unique (extend x x) (PoleRows.mul (PoleRows.direct (ad x)) h)
  rwa [hit,zero_mul] at z

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.PoleMotion
