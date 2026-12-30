import Max.Hypotheses.PolyMax.Challenge.Mountain.Basic
import Max.Hypotheses.PolyMax.Challenge.Mountain.Local.Paths
import Max.Hypotheses.PolyMax.Challenge.Mountain.Local.Spectrum

/-! # Local upper branches of the Coulomb potential

Away from the sites and the equilibria one ascending direction gives a
single upper component locally. At a regular equilibrium, positive
curvature gives two possible exits. For one sign of the potential these
exits are joined, since the signed Hessian has a positive plane.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Mountain

open Electrostatics Set Filter Topology Local
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {D : Set Space} {f : Space → ℝ} {x : Space}

/-- One direction of strict increase controls the local strict upper set. -/
theorem ascending (op : IsOpen D) (dom : x ∈ D) (sm : ContDiffAt ℝ 2 f x)
    {v : Space} (pos : 0 < fderiv ℝ f x v) :
    PiecesIn D f x 1 ∧ ∃ᶠ y in 𝓝 x, f x < f y := by
  obtain ⟨r,h⟩ := rays (op.mem_nhds dom) sm (isCompact_singleton (x := v))
    (Or.inl (by simpa using pos))
  have mem := mem_singleton v
  refine ⟨⟨{x + r • v},by simp,?_⟩, h.frequently mem pos.le⟩
  have cont : ContinuousAt (fun y => fderiv ℝ f y v) x :=
    (sm.continuousAt_fderiv (by decide)).clm_apply continuousAt_const
  filter_upwards [h.reach op mem pos.le,cont.eventually (lt_mem_nhds pos)] with y tip hy high
  exact ⟨_,Finset.mem_singleton_self _,tip high (le_of_lt hy)⟩

private theorem opposite (op : IsOpen D) (dom : x ∈ D) (sm : ContDiffAt ℝ 2 f x)
    (crit : fderiv ℝ f x = 0) {v : Space} (pos : 0 < curvature f x v) :
    PiecesIn D f x 2 ∧ ∃ᶠ y in 𝓝 x, f x < f y := by
  classical
  let K : Set Space := {v,-v}
  have good (w) (hw : w ∈ K) : 0 < curvature f x w := by
    rcases hw with rfl | h
    · exact pos
    rw [mem_singleton_iff.mp h]
    simpa [curvature] using pos
  obtain ⟨r,h⟩ := rays (op.mem_nhds dom) sm (K := K)
    (isCompact_singleton.insert v) (Or.inr good)
  have left : v ∈ K := by simp [K]
  have right : -v ∈ K := by simp [K]
  have init (w : Space) : 0 ≤ fderiv ℝ f x w := by simp [crit]
  refine ⟨⟨{x + r • v,x + r • (-v)},?_,?_⟩,h.frequently left (init _)⟩
  · exact (Finset.card_insert_le ..).trans (by simp)
  filter_upwards [h.reach op left (init _),h.reach op right (init _)] with y plus minus high
  rcases le_total 0 (fderiv ℝ f y v) with up | down
  · exact ⟨_,Finset.mem_insert_self ..,plus high up⟩
  exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
    minus high (by simpa using down)⟩

private theorem connected (op : IsOpen D) (dom : x ∈ D) (sm : ContDiffAt ℝ 2 f x)
    (crit : fderiv ℝ f x = 0) (curve : Arc (curvature f x)) : PiecesIn D f x 1 := by
  obtain ⟨K,v,compact,con,left,right,good⟩ := curve
  obtain ⟨r,h⟩ := rays (op.mem_nhds dom) sm compact (Or.inr good)
  have init (w : Space) : 0 ≤ fderiv ℝ f x w := by simp [crit]
  refine ⟨{x + r • v},by simp,?_⟩
  filter_upwards [h.reach op left (init _),h.reach op right (init _)] with y plus minus high
  refine ⟨_,Finset.mem_singleton_self _,?_⟩
  rcases le_total 0 (fderiv ℝ f y v) with up | down
  · exact plus high up
  change y ∈ connectedComponentIn (Local.high D f x) (x + r • v)
  rw [h.join con (fun w _ => init w) left right]
  exact minus high (by simpa using down)

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

private theorem smooth (q : Fin n → ℝ) (away : ∀ i, x ≠ p i) :
    ContDiffAt ℝ 2 (potential q p) x := by
  apply ContDiffAt.sum
  intro i _
  exact contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const (away i))
    (dist_ne_zero.mpr (away i))

/-- At a noncritical point off the sites the strict upper set approaches
the point through a single component. -/
theorem pieces_nonroot (off : x ∉ range p) (h : ¬ Equilibrium p q x) :
    PiecesIn (range p)ᶜ (potential q p) x 1 ∧
      ∃ᶠ y in 𝓝 x, potential q p x < potential q p y := by
  have away : ∀ i, x ≠ p i := fun i hi => off ⟨i,hi.symm⟩
  have ne : field p q x ≠ 0 := fun eq => h ⟨away,eq⟩
  apply ascending (finite_range p).isClosed.isOpen_compl off (smooth q away)
    (v := -field p q x)
  rw [fderiv_kelvin_potential away]
  simpa using (real_inner_self_pos.mpr ne)

/-- At a regular equilibrium there are at most two upper branches. The
upper branches for one of the two signs all lie in a single component. -/
theorem pieces_regular (h : Nondegenerate p q x) :
    (PiecesIn (range p)ᶜ (potential q p) x 2 ∧
      ∃ᶠ y in 𝓝 x, potential q p x < potential q p y) ∧
    (PiecesIn (range p)ᶜ (potential q p) x 1 ∨
      PiecesIn (range p)ᶜ (-(potential q p)) x 1) := by
  have op := (finite_range p).isClosed.isOpen_compl
  have dom : x ∈ (range p)ᶜ := fun ⟨i,hi⟩ => h.1.1 i hi.symm
  have sm := smooth q h.1.1
  have crit : fderiv ℝ (potential q p) x = 0 := by
    rw [fderiv_kelvin_potential h.1.1, h.1.2, map_zero, neg_zero]
  obtain ⟨⟨v,hv⟩,arc⟩ := directions h
  exact ⟨opposite op dom sm crit hv,arc.imp (connected op dom sm crit)
    (connected op dom sm.neg (by rw [fderiv_neg,crit,neg_zero]))⟩

end
end Max.Hypotheses.PolyMax.Challenge.Mountain
