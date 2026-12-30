import Max.Hypotheses.PolyMax.Challenge.Gluing.Branches

/-! # Combining the two families of regular branches -/

namespace Max.Hypotheses.PolyMax.Challenge.Gluing

open Electrostatics Filter Topology

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin (n+1) → Space} {q : Fin (n+1) → ℝ}
  {b : Fin m → Space} {r : Fin m → ℝ} {t : ℝ} {x y : Space}

variable {I J : Type*} [Finite I] [Finite J]
  {a : I → Space} {c : J → Space} {g : I → ℝ → Space} {h : J → ℝ → Space}

/-- The two scales in physical coordinates. -/
def combine (p : Fin (n+1) → Space) (g : I → ℝ → Space) (h : J → ℝ → Space)
    (t : ℝ) : I ⊕ J → Space :=
  Sum.elim (fun i => g i t) (fun j => zoom p t (h j t))

theorem separate (hg : ∀ i, ContinuousAt (g i) 0) (hh : ∀ j, ContinuousAt (h j) 0)
    (agi : Function.Injective fun i => g i 0) (ahi : Function.Injective fun j => h j 0)
    (off : ∀ i, g i 0 ≠ p 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective (combine p g h t) := by
  have away : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, g i t ≠ zoom p t (h j t) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hc : ContinuousAt (fun t => zoom p t (h j t)) 0 :=
      continuousAt_const.add (continuousAt_id.smul (hh j))
    exact ((hg i).ne_iff_eventually_ne hc).mp (by simpa using off i)
  have inj := (eventually_injective_family hg agi).and (eventually_injective_family hh ahi)
  filter_upwards [(inj.and away).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hpos
  exact ht.1.1.sumElim ((zoom_injective p hpos).comp ht.1.2) ht.2

theorem place_injective (hp : Function.Injective p) (hb : Function.Injective b) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective (place p b t) :=
  separate (g := fun i _ => rest p i) (h := fun j _ => b j)
    (fun _ => continuousAt_const) (fun _ => continuousAt_const)
    (fun _ _ e => Fin.succ_injective _ (hp e)) hb (fun i => (anchor_away hp i).symm)

theorem branches (hp : Function.Injective p) (mass : ∑ i, r i = q 0)
    (ha : Function.Injective a) (hc : Function.Injective c)
    (old : ∀ i, Nondegenerate p q (a i)) (new : ∀ j, Nondegenerate b r (c j)) :
    ∃ (g : I → ℝ → Space) (h : J → ℝ → Space),
      (∀ i, Branch (fun t => field (place p b t) (charge q r)) (a i) (g i)) ∧
      (∀ j, Branch (micro p q b r) (c j) (h j)) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective (combine p g h t) ∧
        ∀ z, Nondegenerate (place p b t) (charge q r) (combine p g h t z) := by
  choose g outer go using fun i => outer_branch b mass (old i)
  choose h inner hi using fun j => inner_branch q hp (new j)
  have hg (i) := (outer i).start
  have hh (j) := (inner j).start
  have sep := separate (p := p) (fun i => (outer i).cont) (fun j => (inner j).cont)
    (by simpa only [hg] using ha) (by simpa only [hh] using hc)
    (fun i => by rw [hg]; exact (old i).1.1 0)
  refine ⟨g,h,outer,inner,?_⟩
  filter_upwards [sep,eventually_all.mpr go,eventually_all.mpr hi] with t ht ho hn
  exact ⟨ht,Sum.rec ho hn⟩

/-- Every selected regular root of either configuration persists.
No global regularity or exterior hypothesis is needed here. -/
theorem gain (hp : Function.Injective p) (hb : Function.Injective b) (mass : ∑ i, r i = q 0)
    (ha : Function.Injective a) (hc : Function.Injective c)
    (old : ∀ i, Nondegenerate p q (a i)) (new : ∀ j, Nondegenerate b r (c j)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective (place p b t) ∧
      ∃ z : I ⊕ J → Space, Function.Injective z ∧
        ∀ i, Nondegenerate (place p b t) (charge q r) (z i) := by
  obtain ⟨g,h,_,_,good⟩ := branches hp mass ha hc old new
  filter_upwards [place_injective hp hb,good] with t ht ht'
  exact ⟨ht,combine p g h t,ht'⟩

end
end Max.Hypotheses.PolyMax.Challenge.Gluing
