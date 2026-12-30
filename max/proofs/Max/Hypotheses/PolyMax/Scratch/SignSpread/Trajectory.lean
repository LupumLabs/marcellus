import Max.Hypotheses.PolyMax.Scratch.SignSpread.PolarIntersection
import Max.Hypotheses.PolyMax.Scratch.SignSpread.Terminal

/-! # Separation of the observed regular branches in physical space

For each start and selected label the path exists for every earlier
time. Any positive-time interior observation determines the starting
root, label and time. No such observation is a starting equilibrium
or a terminal fold, even for another label. Distinct branches can
still have the same terminal fold on one charge line.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Trajectory

open Set Electrostatics Transport Graph Component FoldCap FoldWindow Polar

set_option autoImplicit false
noncomputable section


variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {x y z : Space} {s t : unitInterval}

def Visit (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n)
    (x : Space) (t : unitInterval) (z : Space) :=
  0 < t ∧ ∃ h : Nondegenerate p q x, (t,z) ∈ arc h i

theorem domain (h : Hits p q i t x) (pos : 0 < s) :
    (∃! z, Visit p q i x s z) ↔ s < t := by
  obtain ⟨reg,y,e,lim⟩ := h
  change _ ↔ s ∈ Iio t
  rw [← Terminal.times reg e lim]
  constructor
  · rintro ⟨z,⟨_,_,w,hw,eq⟩,_⟩
    exact ⟨w,hw,congrArg Prod.fst eq⟩
  rintro ⟨w,hw,rfl⟩
  refine ⟨w.val.2,⟨pos,reg,w,hw,rfl⟩,?_⟩
  rintro u ⟨_,_,v,hv,eq⟩
  have fst : time v = time w := by rw [time,eq]
  have same := Sheet.injective (chart (p := p) (continuous q i)) (base reg i) hv hw fst
  exact (congrArg Prod.snd eq).symm.trans (congrArg (fun a => a.val.2) same)

theorem regular (a : Visit p q i x s z) : Nondegenerate p (move q i s) z := by
  obtain ⟨_,h,mem⟩ := a
  exact Component.member h i mem

theorem different (data : Prepared.Data p q) (a : Visit p q i x s z) :
    ¬ Equilibrium p q z := by
  intro root
  have eq := (level.mp (regular a).1).2.symm.trans (original root i).2
  exact a.1.ne' (Polar.injective (data.active i) (by simpa [Prepared.time] using eq))

theorem identify (data : Prepared.Data p q) (a : Visit p q i x s z)
    (b : Equilibrium p (move q j t) z) : i = j ∧ s = t := by
  have h := level.mp (regular a).1
  have k := level.mp b
  have eq : i = j := Classical.byContradiction fun ne =>
    different data a (PolarIntersection.meet data ne h.1 k.1)
  subst j
  exact ⟨rfl,Polar.injective (data.active i) (h.2.symm.trans k.2)⟩

theorem unique (data : Prepared.Data p q) (a : Visit p q i x s z) (b : Visit p q j y t z) :
    i = j ∧ s = t ∧ x = y := by
  obtain ⟨rfl,rfl⟩ := identify data a (regular b).1
  obtain ⟨_,hx,u,hu,eu⟩ := a
  obtain ⟨_,hy,v,hv,ev⟩ := b
  have eq : u = v := Subtype.ext (eu.trans ev.symm)
  subst v
  have same := (connectedComponent_eq hu).trans (connectedComponent_eq hv).symm
  have inside : base hy i ∈ connectedComponent (base hx i) := by
    rw [same]
    exact mem_connectedComponent
  have starts := Sheet.injective (chart (p := p) (continuous q i)) (base hx i)
    mem_connectedComponent inside rfl
  exact ⟨rfl,rfl,congrArg (fun w => w.val.2) starts⟩

theorem no_fold (data : Prepared.Data p q) (a : Visit p q i x s z) :
    ¬ Event p q j t z := by
  intro e
  obtain ⟨rfl,rfl⟩ := identify data a e.1
  exact e.2 (regular a)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Trajectory
