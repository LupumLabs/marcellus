import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusHilbert
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRestriction
import Mathlib.Order.Interval.Set.Infinite

/-! # Polynomial detection at arbitrarily nearby observations

On any chosen set of labels we can impose one independent condition
per observation until the kernel is zero. The argument never divides
by a determinant, so no uniform conditioning is used.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryRankDrop

open HeightApolloniusDimension HeightApolloniusHilbert HeightApolloniusJet
open HeightApolloniusRestriction Filter Topology Module Finset

set_option autoImplicit false
noncomputable section

variable {m D : ℕ} {P : Poly} {x : Fin m → Space} {s : Finset (Fin m)} {i : Fin m}

theorem nonzero (ne : P ≠ 0) (x : Space) : ∃ᶠ y in 𝓝 x, read y P ≠ 0 := by
  have point : ∃ᶠ y in 𝓝 x.ofLp, MvPolynomial.eval y P ≠ 0 := by
    intro bad
    obtain ⟨ε,pos,sub⟩ := Metric.mem_nhds_iff.mp bad
    apply ne
    apply MvPolynomial.funext_set (fun i => Set.Ioo (x i-ε) (x i+ε))
      (fun _ => Set.Ioo_infinite (by linarith))
    intro y hy
    rw [map_zero]
    apply not_not.mp
    apply sub
    rw [Metric.mem_ball,dist_eq_norm,pi_norm_lt_iff pos]
    intro i
    obtain ⟨lo,hi⟩ := hy i (Set.mem_univ _)
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith
  have lim : Tendsto (WithLp.toLp 2 : Point → Space) (𝓝 x.ofLp) (𝓝 x) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).tendsto _
  exact lim.frequently point

def table (x : Fin m → Space) (s : Finset (Fin m)) (D : ℕ) :=
  values (fun i : s => (x i.val).ofLp) D

def vanish (x : Fin m → Space) (s : Finset (Fin m)) (D : ℕ) := LinearMap.ker (table x s D)

theorem mem {A : Low D} : A ∈ vanish x s D ↔ ∀ i ∈ s, read (x i) A.val = 0 := by
  rw [vanish,LinearMap.mem_ker]
  exact ⟨fun e i hi => congrFun e ⟨i,hi⟩,fun h => funext fun i => h i i.property⟩

theorem step (hi : i ∉ s) (A : Low D) (hz : A ∈ vanish x s D)
    {y : Space} (ne : read y A.val ≠ 0) :
    vanish (Function.update x i y) (insert i s) D < vanish x s D := by
  refine lt_of_le_not_ge ?_ ?_
  · intro Q h
    apply mem.mpr
    intro j hj
    have e := mem.mp h j (mem_insert_of_mem hj)
    rwa [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))] at e
  · intro back
    have e := mem.mp (back hz) i (mem_insert_self ..)
    rw [Function.update_self] at e
    exact ne e

theorem thin (D : ℕ) (s : Finset (Fin m)) (x : Fin m → Space) :
    ∃ᶠ y in 𝓝 x, finrank ℝ (vanish y s D) ≤ finrank ℝ (Low D) - s.card := by
  induction s using Finset.induction_on with
  | empty =>
    exact (Eventually.of_forall fun y => by simpa using (vanish y ∅ D).finrank_le).frequently
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,← frequently_frequently_nhds]
    refine ih.mono fun y hy => ?_
    by_cases zero : vanish y s D = ⊥
    · have sub : vanish y (insert i s) D ≤ vanish y s D :=
        fun _ h => mem.mpr fun _ hj => mem.mp h _ (mem_insert_of_mem hj)
      have eq := Submodule.finrank_eq_zero.mpr (bot_unique (sub.trans_eq zero))
      exact frequently_iff.mpr fun h => ⟨y,mem_of_mem_nhds h,eq.trans_le (Nat.zero_le _)⟩
    obtain ⟨A,hA,nz⟩ := (Submodule.ne_bot_iff _).mp zero
    have ne : A.val ≠ 0 := fun z => nz (Subtype.ext z)
    have lim : Tendsto (Function.update y i) (𝓝 (y i)) (𝓝 y) := by
      simpa using (tendsto_const_nhds (x := y)).update i
        (show Tendsto id (𝓝 (y i)) (𝓝 (y i)) from tendsto_id)
    refine lim.frequently ((nonzero ne (y i)).mono fun z hz => ?_)
    have lt := Submodule.finrank_lt_finrank_of_lt (step hi A hA hz)
    omega

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryRankDrop
