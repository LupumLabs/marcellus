import Max.Hypotheses.PolyMax.Challenge.Insertion.Branch

/-! # Adding a prescribed small charge in any open set

Keep all old sites and strengths. For every sufficiently small nonzero
new strength of either sign, an additional site can be chosen in any
prescribed nonempty open set. All final equilibria are regular, and the
count exceeds the number of old regular equilibria.
-/

namespace Max.Hypotheses.PolyMax.Challenge

open Electrostatics Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {a : Fin n → Space} {q : Fin n → ℝ} {U : Set Space}

private theorem field_witness (ha : Function.Injective a) (active : ∃ i, q i ≠ 0)
    (op : IsOpen U) (ne : U.Nonempty) :
    ∃ x ∈ U, (∀ i, x ≠ a i) ∧ field a q x ≠ 0 := by
  obtain ⟨u,hu⟩ := ne
  have avoid : ∀ᶠ y in 𝓝[≠] u, ∀ i, y ≠ a i := by
    refine eventually_all.mpr fun i => ?_
    by_cases hit : u = a i
    · rw [← hit]
      exact self_mem_nhdsWithin
    exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hit)
  obtain ⟨z,off,hz⟩ := (avoid.and
    ((show ∀ᶠ y in 𝓝 u, y ∈ U from op.mem_nhds hu).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨k,_,jet,_⟩ := exists_coulomb_jet_ne_zero ha active off
  by_contra! h
  have zero : field a q =ᶠ[𝓝 z] 0 := by
    filter_upwards [op.mem_nhds hz, eventually_all.mpr (fun i => isOpen_ne.mem_nhds (off i))]
      with y hy away using h y hy away
  apply jet
  rw [(zero.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_zero,Pi.zero_apply]

/-- The new strength can be prescribed, including its sign. The site is
the only position allowed to move in the final regularization. -/
theorem insertion (ha : Function.Injective a) (active : ∃ i, q i ≠ 0)
    (op : IsOpen U) (ne : U.Nonempty) :
    ∀ᶠ c : ℝ in 𝓝[≠] 0, ∃ b ∈ U, Function.Injective (Fin.cons b a : Fin (n+1) → Space) ∧
      (∀ y ∈ equilibria (Fin.cons c q) (Fin.cons b a),
        HasNondegenerateHessianAt (potential (Fin.cons c q) (Fin.cons b a)) y) ∧
      (nondegenerateEquilibria q a).encard + 1 ≤
        (equilibria (Fin.cons c q) (Fin.cons b a)).encard := by
  obtain ⟨x,hx,off,nz⟩ := field_witness ha active op ne
  have outside : x ∉ range a := by
    rintro ⟨i,hi⟩
    exact off i hi.symm
  have near := (op.inter (finite_range a).isClosed.isOpen_compl).mem_nhds
    (show x ∈ U ∩ (range a)ᶜ from ⟨hx,outside⟩)
  filter_upwards [(Insertion.added_limit nz).eventually near,Insertion.gain off nz,
    self_mem_nhdsWithin] with c hb gain (hc : c ≠ 0)
  let b := Insertion.added a q x c
  have inj : Function.Injective (Fin.cons b a : Fin (n+1) → Space) :=
    Fin.cons_injective_iff.mpr ⟨hb.2,ha⟩
  obtain ⟨r,hr,inside⟩ := Metric.isOpen_iff.mp op b hb.1
  have live : (Fin.cons c q : Fin (n+1) → ℝ) 0 ≠ 0 := by simpa using hc
  obtain ⟨s,distinct,close,fixed,regular,count⟩ := attain inj live hr
  have replace : (Fin.cons (s 0) a : Fin (n+1) → Space) = s := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero]
    · rw [Fin.cons_succ, fixed _ j.succ_ne_zero,Fin.cons_succ]
  refine ⟨s 0,inside (Metric.mem_ball.mpr (by simpa using close)),?_⟩
  rw [replace]
  exact ⟨distinct,regular,gain.trans count⟩

/-- R2.H1 from the open-math-agents reduction of the polynomial
Maxwell conjecture. Choose the open complement of the old affine span. -/
theorem extension :
    ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → Space),
      Function.Injective a → (∀ j, q j ≠ 0) →
      (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
      affineSpan ℝ (range a) ≠ ⊤ →
      ∀ k : ℕ, k ≤ (equilibria q a).encard →
        ∃ (b : Space) (p : Fin (n+1) → ℝ),
          b ∉ affineSpan ℝ (range a) ∧ (∀ j, p j ≠ 0) ∧
          (∀ x ∈ equilibria p (Fin.cons b a),
            HasNondegenerateHessianAt (potential p (Fin.cons b a)) x) ∧
          k ≤ (equilibria p (Fin.cons b a)).encard := by
  intro n hn q a ha hq regular proper k hk
  let D := affineSpan ℝ (range a)
  have op : IsOpen (D : Set Space)ᶜ := D.closed_of_finiteDimensional.isOpen_compl
  have ne : (D : Set Space)ᶜ.Nonempty := nonempty_compl.mpr fun eq =>
    proper (SetLike.coe_injective eq)
  have add := insertion ha ⟨⟨0,hn⟩,hq _⟩ op ne
  obtain ⟨c,(hc : c ≠ 0),b,hb,_,reg,count⟩ := ((eventually_mem_nhdsWithin).and add).exists
  refine ⟨b,Fin.cons c q,hb,?_,reg,?_⟩
  · rw [Fin.forall_fin_succ]
    exact ⟨by simpa using hc,fun j => by simpa using hq j⟩
  · have sub : equilibria q a ⊆ nondegenerateEquilibria q a := fun x hx => ⟨hx,regular x hx⟩
    rw [add_comm] at count
    exact hk.trans ((encard_mono sub).trans (le_add_self.trans count))

end
end Max.Hypotheses.PolyMax.Challenge
