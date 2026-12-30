import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteOutlet

/-! # At most two incoming starts per fold, one per vanishing pole

The local bounds hold on actual slices just before the event. The
crossing sign is immaterial, since a nonzero donor strength preserves
punctured neighborhoods under the linear change of time.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteMultiplicity

open Electrostatics Set Topology Filter SignSpread
open JointWeakDeleteRoute JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeleteSpine
open JointWeakDeleteFirst JointWeakDeleteGeneric JointWeakDeleteArrival
open JointWeakDeleteApproach JointWeakDeleteDirection

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n} {y : Space}
  {t : unitInterval} {A : Finset Space}

def Hits (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (t : unitInterval)
    (y x : Space) := ∃ h : Nondegenerate p q x, First h (merge q i j) t y

theorem outlet (r : Ready p q) (d : Directed q i j) :
    ∃ U ∈ 𝓝 (p i), ∀ᶠ s in 𝓝[<] (1:unitInterval),
      {z ∈ U | Equilibrium p (w q (merge q i j) s) z}.encard ≤ 1 := by
  let Q := merge q i j
  have vanished : Q i = 0 := zero q d.ne
  obtain ⟨U,hu,cap⟩ := JointWeakDeleteOutlet.graph r.prepared.inj
    ((r.endpoint i j).2 i vanished)
  have c : Continuous (fun s => w q Q s i) :=
    (continuous_apply i).comp (JointWeakDeleteRoute.cont q Q)
  have vanish : w q Q 1 i = 0 := by rw [last,vanished]
  have ca : ContinuousAt (fun s => Pole.sigma (w q Q s i)) 1 :=
    (show ContinuousAt Pole.sigma (w q Q 1 i) by rw [vanish]; exact Pole.sigma_cont).comp
      (f := fun s => w q Q s i) c.continuousAt
  have hit : Tendsto (fun s => (Pole.sigma (w q Q s i),w q Q s)) (𝓝 1) (𝓝 (0,Q)) := by
    simpa only [vanish,Pole.sigma_zero,last] using
      (ca.prodMk_nhds (JointWeakDeleteRoute.cont q Q).continuousAt)
  refine ⟨U,hu,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hit.eventually cap),self_mem_nhdsWithin] with s hs lt
  apply le_trans (encard_mono ?_) hs
  intro z hz
  exact ⟨hz.1,JointWeakDeleteOutlet.solves hz.2 (nonzero r.prepared.active d ⟨s.2.1,lt⟩ i)⟩

theorem fiber (r : Ready p q) (d : Directed q i j) (e : Event p q i j t y) :
    ∃ U ∈ 𝓝 y, ∀ᶠ s in 𝓝[<] t,
      {z ∈ U | Equilibrium p (w q (merge q i j) s) z}.encard ≤ 2 := by
  obtain ⟨v,hv⟩ := critical e
  have sm : ContDiff ℝ 1 (path p q i j) :=
    contDiff_const.add (JointWeakDeleteDirection.smooth i j)
  obtain ⟨U,hu,_,near⟩ := (r.smooth i j d t ⟨t.2.1,e.1.2⟩).fiber sm hv
  have ct : Continuous (fun a : unitInterval => (a:ℝ) * q i) := by fun_prop
  rw [eventually_nhdsWithin_iff] at near
  refine ⟨U,hu,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ct.continuousAt.eventually near),
    self_mem_nhdsWithin] with s hs lt
  have neq : (s:ℝ) * q i ≠ t * q i :=
    fun eq => (show s < t from lt).ne (Subtype.ext (mul_right_cancel₀ (r.prepared.active i) eq))
  have le := (hs neq).2
  rw [JointWeakDeleteDirection.segment] at le
  exact le

theorem one (r : Ready p q) (d : Directed q i j)
    (hit : ∀ x ∈ A, Hits p q i j 1 (p i) x) : A.card ≤ 1 := by
  obtain ⟨U,hu,c⟩ := outlet r d
  exact bill r d zero_lt_one hit hu (by simpa using c)

theorem two (r : Ready p q) (d : Directed q i j) (e : Event p q i j t y)
    (hit : ∀ x ∈ A, Hits p q i j t y x) : A.card ≤ 2 := by
  obtain ⟨U,hu,c⟩ := fiber r d e
  exact bill r d e.1.1 hit hu (by simpa using c)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteMultiplicity
