import Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelOrders

/-! # Uniformly small jets on an entire connected region and along every selected charge line

The order and the requested precision are fixed before the array.
The same positions are tested throughout the closed time interval,
even when they are not equilibria, for each selected reversal.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelWindow

open Electrostatics Challenge Filter Topology Set StableChart CancelOrders CancelSplit

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)
open CancelTable Record

variable {n D : ℕ} {A : P n} {j : Fin n} {x : Space} {E : Type*}
  {i : E → Fin n} {U : Set Space}

def Quiet [NeZero n] (D : ℕ) (i : E → Fin n) (A : P n) (x : Space) :=
  (∀ l, x ≠ A.1 l) ∧ Small D 0 A x ∧ ∀ e t, Small D 0 (slice (i e) A t) x

theorem opened [NeZero n] [Finite E] (D : ℕ) (i : E → Fin n) :
    IsOpen {w : P n × Space | Quiet D i w.1 w.2} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨A,x⟩ ⟨off,initial,all⟩
  have away : ∀ᶠ a : P n × Space in 𝓝 (A,x), ∀ l, a.2 ≠ a.1.1 l := by
    refine eventually_all.mpr fun l => ?_
    have c : Continuous (fun a : P n × Space => a.1.1 l) := by fun_prop
    exact (continuousAt_snd.ne_iff_eventually_ne c.continuousAt).mp (off l)
  have sweep (e) : ∀ᶠ a : P n × Space in 𝓝 (A,x),
      ∀ t, Small D 0 (slice (i e) a.1 t) a.2 := by
    have c : Continuous (fun a : (P n × Space) × unitInterval =>
        (slice (i e) a.1.1 a.2,a.1.2)) :=
      ((parameter (i e)).comp (continuous_fst.fst.prodMk continuous_snd)).prodMk
        continuous_fst.snd
    have h : ∀ᶠ a : P n × Space in 𝓝 (A,x),
        ∀ t ∈ (univ : Set unitInterval), Small D 0 (slice (i e) a.1 t) a.2 :=
      isCompact_univ.eventually_forall_of_forall_eventually fun t _ =>
        (c.tendsto ((A,x),t)).eventually (stable (A := slice (i e) A t) off (all e t))
    exact h.mono fun _ g t => g t trivial
  exact away.and ((stable (A := A) off initial).and (eventually_all.mpr sweep))

theorem uniform [Finite E] (D : ℕ) (spare : ∀ e, i e ≠ j)
    (compact : IsCompact U) (off : ∀ x ∈ U, ∀ l, x ≠ A.1 l) :
    ∀ᶠ s in atTop, ∀ x ∈ U, Quiet D (up i) (add A j s) x := by
  have start (k : Fin (D+1)) : ∀ᶠ s : ℝ in atTop, ∀ x ∈ U, size D k j A x < s := by
    have c : ContinuousOn (size D k j A) U :=
      fun x hx => ((cont (A := A) (j := j) (off x hx) D k).comp
        (f := fun z => (A,z)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    obtain ⟨b,hb⟩ := (compact.image_of_continuousOn c).bddAbove
    exact (eventually_gt_atTop b).mono fun _ gt x hx => lt_of_le_of_lt (hb ⟨x,hx,rfl⟩) gt
  have sweep (e) (k : Fin (D+1)) : ∀ᶠ s : ℝ in atTop, ∀ x ∈ U, ∀ t,
      size D k j (slice (i e) A t) x < s := by
    have c : Continuous (fun a : Space × unitInterval => (slice (i e) A a.2,a.1)) :=
      ((parameter (i e)).comp (continuous_const.prodMk continuous_snd)).prodMk continuous_fst
    have w : ContinuousOn (fun a : Space × unitInterval => size D k j (slice (i e) A a.2) a.1)
        (U ×ˢ univ) := fun a ha =>
      ((cont (A := slice (i e) A a.2) (j := j) (off a.1 ha.1) D k).comp
        (f := fun b : Space × unitInterval => (slice (i e) A b.2,b.1))
        c.continuousAt).continuousWithinAt
    obtain ⟨b,hb⟩ := ((compact.prod isCompact_univ).image_of_continuousOn w).bddAbove
    exact (eventually_gt_atTop b).mono fun _ gt x hx t =>
      lt_of_le_of_lt (hb ⟨(x,t),⟨hx,trivial⟩,rfl⟩) gt
  filter_upwards [eventually_all.mpr start,
    eventually_all.mpr fun e => eventually_all.mpr (sweep e)] with s init move
  intro x hx
  refine ⟨duplicate_off (off x hx) j,fun k => ?_,fun e t k => ?_⟩
  · simp only [size,add,split_zero,Record.same]
    simpa only [size,duplicate,Fin.cons_zero] using (init k x hx).trans_le (le_abs_self s)
  simp only [size,slice,up,add,CancelSplit.path (s := s) (.inl (spare e)),split_zero,Record.same]
  simpa only [size,slice,duplicate,Fin.cons_zero] using (move e k x hx t).trans_le (le_abs_self s)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelWindow
