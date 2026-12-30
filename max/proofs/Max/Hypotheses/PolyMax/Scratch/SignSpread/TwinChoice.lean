import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinWindow

/-! # Simultaneously early turns with a strict order in every column

Every row and every column use the same two positive parameters. The
prescribed time budget can be arbitrarily small even after fixing the
numbers of rows and columns.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinChoice

open TwinJet TwinLayout TwinModel Filter Topology Set TwinHill TwinBox TwinWindow

set_option autoImplicit false
noncomputable section

variable {m k : ℕ} {r ε δ τ : ℝ} {g h : Fin m} {j : Fin k}

structure Ready (m k : ℕ) (τ r ε δ : ℝ) : Prop where
  ok : Uniform m k r
  wide : 0 < r
  lift : 0 < ε
  scale : 0 < δ
  narrow : δ < 1/4
  e : |ε| ≤ r
  d : |δ| ≤ r
  signs : ∀ g : Fin m, ∀ j : Fin k, Breaks (graph g j δ ε) r
  small : ∀ g : Fin m, ∀ j : Fin k, ∀ u ∈ Icc (-r) r, graph g j δ ε u < τ
  order : ∀ g h : Fin m, ∀ j : Fin k, level g j ε < level h j ε →
    ∀ u ∈ Icc (-r) r, graph g j δ ε u < graph h j δ ε 0

theorem below (p : Uniform m k r) (hr : 0 < r) (he : |ε| ≤ r)
    (lt : level g j ε < τ) :
    ∀ᶠ δ in 𝓝 (0:ℝ), ∀ u ∈ Icc (-r) r, graph g j δ ε u < τ := by
  refine tube fun u hu => ?_
  have a : ContinuousAt (fun x : ℝ × ℝ => graph g j x.1 ε x.2) (0,u) :=
    (p g j 0 ε u (small hr) he hu).smooth.continuousAt.comp
      (f := fun x : ℝ × ℝ => (x.1,ε,x.2))
      (show ContinuousAt (fun x : ℝ × ℝ => (x.1,ε,x.2)) (0,u) by fun_prop)
  exact a.eventually (gt_mem_nhds (((origin p hr he g j).top hu).trans_lt
    ((at_zero g j ε).trans_lt lt)))

theorem choose_anchor (p : Uniform m k r) (hr : 0 < r) (ht : 0 < τ) :
    ∃ ε > 0, |ε| ≤ r ∧ ∀ (g : Fin m) (j : Fin k),
      Breaks (graph g j 0 ε) r ∧ level g j ε < τ := by
  have a : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (g : Fin m) (j : Fin k),
      Breaks (graph g j 0 ε) r ∧ level g j ε < τ := by
    refine eventually_all.mpr fun g => eventually_all.mpr fun j => (ends p hr g j).and ?_
    have c : ContinuousAt (level g j) 0 := by unfold level; fun_prop
    exact (c.eventually (gt_mem_nhds (by simpa [level] using ht))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨ε,h,b,e⟩ := (a.and ((eventually_lt_nhds hr).filter_mono
    nhdsWithin_le_nhds |>.and self_mem_nhdsWithin)).exists
  exact ⟨ε,e,by rw [abs_of_pos e]; exact b.le,h⟩

theorem choose_scale (p : Uniform m k r) (hr : 0 < r) (ep : 0 < ε) (he : |ε| ≤ r)
    (good : ∀ (g : Fin m) (j : Fin k), Breaks (graph g j 0 ε) r ∧ level g j ε < τ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Ready m k τ r ε δ := by
  have a : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ g : Fin m, ∀ j : Fin k, Breaks (graph g j δ ε) r :=
    eventually_all.mpr fun g => eventually_all.mpr fun j => keep p hr he (good g j).1
  have b : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ g : Fin m, ∀ j : Fin k, ∀ u ∈ Icc (-r) r,
      graph g j δ ε u < τ :=
    eventually_all.mpr fun g => eventually_all.mpr fun j => below p hr he (good g j).2
  have c : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ g h : Fin m, ∀ j : Fin k, level g j ε < level h j ε →
      ∀ u ∈ Icc (-r) r, graph g j δ ε u < graph h j δ ε 0 :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      eventually_all.mpr fun lt => ordered p hr he lt
  rw [eventually_nhdsWithin_iff]
  filter_upwards [a,b,c,eventually_lt_nhds hr,
    eventually_lt_nhds (by norm_num : (0:ℝ) < 1/4)] with δ aa bb cc dd nn
  intro pos
  exact ⟨p,hr,ep,pos,nn,he,by rw [abs_of_pos pos]; exact dd.le,aa,bb,cc⟩

theorem choose (m k : ℕ) (ht : 0 < τ) :
    ∃ r ε δ, Ready m k τ r ε δ := by
  obtain ⟨r,hr,p⟩ := uniform m k
  obtain ⟨ε,ep,he,good⟩ := choose_anchor p hr ht
  exact ⟨r,ε,(choose_scale p hr ep he good).exists⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinChoice
