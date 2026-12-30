import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakWide
import Max.Hypotheses.PolyMax.Diagonal.JointWeakPath

/-! # Bounded regular lifts in a fixed window above the equator

The aperture may be prescribed arbitrarily small before the input
is chosen. The bounds hold on the closure of every regular lift
regardless of the chosen target height. A time-one target with first
component one is too large. The first obstruction is therefore a
genuine positive singular contact, even on a direction outside the
original half-square strip.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusArc

open Electrostatics BranchCircleInverse BranchPairsData BranchPairsRayJet BranchPairsRayBasin
open BranchPairsRayRegion BranchPairsRayStop BranchPairsRayWeakCage BranchPairsRayWeakWide
open Diagonal RayTrace RaySurface RayAngle RayChart RayEnd RayTube Set Metric MeasureTheory

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {a : Data (N m)} {x y c : Space} {h r δ γ : ℝ}
  {v : unitInterval} {d : Plane}

theorem area (gp : 0 < γ) :
    volume (window γ) = ENNReal.ofReal (1-γ) := by
  have eq : window γ = Ioo (0:ℝ) 1 ×ˢ Ioo γ (1:ℝ) := by
    ext z
    exact ⟨fun h => ⟨h.1.1,h.2,h.1.2.2⟩,fun h => ⟨⟨h.1,gp.trans h.2.1,h.2.2⟩,h.2.1⟩⟩
  rw [eq,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo]
  norm_num

theorem measurable (γ : ℝ) : MeasurableSet (window γ) :=
  (measurableSet_Ioo.prod measurableSet_Ioo).inter
    (measurableSet_lt measurable_const measurable_snd)

theorem inside (inj : Function.Injective a.1) (live : ∀ i, a.2 i ≠ 0)
    (gp : 0 < γ) (sh : Tight γ⁻¹ a h r δ) (start : x ∈ region m h r)
    (cp : 0 < c 0) (hd : angle c ∈ window γ)
    (hit : (v,y) ∈ closure (route a.1 a.2 x c)) : y ∈ tube a h δ := by
  let T := Prod.snd '' route a.1 a.2 x c
  have conn : IsPreconnected T :=
    isPreconnected_connectedComponentIn.image _ continuous_snd.continuousOn
  have lim : y ∈ closure T :=
    image_closure_subset_closure_image continuous_snd (mem_image_of_mem _ hit)
  have root : ((0:unitInterval),x) ∈ route a.1 a.2 x c :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp
      (closure_nonempty_iff.mp ⟨_,hit⟩))
  have all {t z} (e : (t,z) ∈ closure (route a.1 a.2 x c)) :
      BranchPairsRayWeakJet.Wide γ⁻¹ (evaluate a z) := by
    rw [evaluate,(JointWeakPath.values inj live e).2,recover cp.ne']
    exact dilate (dilate (cone gp hd) cp.le) (unitInterval.nonneg _)
  have seed : x ∈ T := mem_image_of_mem _ root
  have sub : T ⊆ interior (region m h r) := by
    refine conn.subset_of_closure_inter_subset isOpen_interior
      ⟨x,seed,(sh _ start (all (subset_closure root))).1⟩ ?_
    rintro z ⟨hz,⟨t,z⟩,mem,rfl⟩
    exact (sh _ (closure_minimal interior_subset (closed m h r) hz)
      (all (subset_closure mem))).1
  exact (sh _ (closure_minimal (sub.trans interior_subset) (closed m h r) lim) (all hit)).2

theorem contact (inj : Function.Injective a.1) (live : ∀ i, a.2 i ≠ 0)
    (small : δ < 1) (root : Level.Regular a.1 a.2 0 x)
    (kept : ∀ t y, (t,y) ∈ closure (route a.1 a.2 x (dir d)) → y ∈ tube a h δ) :
    Contact a x d δ := by
  have base : ((0:unitInterval),x) ∈ locus a.1 a.2 (path (dir d)) := by
    change Level.Regular a.1 a.2 (path (dir d) 0) x
    simpa [path] using root
  let b : locus a.1 a.2 (path (dir d)) := ⟨(0,x),base⟩
  have eq : route a.1 a.2 x (dir d) = arc b := connectedComponentIn_eq_image base
  rw [eq] at kept
  have bad : ¬ IsCompact (arc b) := by
    intro cp
    obtain ⟨w,hw,tw⟩ := top (a := b) (time_cont _) rfl cp
    have bound := (kept (time w) (point w) (subset_closure ⟨w,hw,rfl⟩)).2.1
    rw [evaluate,(reg w).value,tw] at bound
    exact small.not_ge ((lower d 1).trans bound)
  obtain ⟨t,y,hit⟩ : Stops b := by
    rcases (classify inj live (time_cont _)).mp bad with yes|⟨_,_,escape⟩
    · exact yes
    obtain ⟨v,z,hz,gt⟩ := (escape ((2*(m:ℝ)+2)*h)).exists
    exact (gt.not_ge (by simpa [zone] using (kept v z (subset_closure hz)).1)).elim
  have bound := (kept _ _ hit.2.2).2.1
  rw [evaluate,hit.2.1] at bound
  have times := RayTerminal.times (time_cont _) (show time b = 0 from rfl) hit
  have init : (0:unitInterval) ∈ Iio t := times ▸ ⟨b,mem_connectedComponent,rfl⟩
  refine ⟨t,y,init,(lower d t).trans bound,hit.1,hit.2.1,?_,?_⟩
  · rw [eq]; exact hit.2.2
  rw [eq,arc,image_image]
  exact times

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusArc
