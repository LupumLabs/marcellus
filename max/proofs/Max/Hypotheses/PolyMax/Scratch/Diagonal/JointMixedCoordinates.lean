import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedEnds
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteMultiplicity

/-! # Local coordinates on the entire augmented merge

Time is locally injective at regular points and at the disappearing
pole. At a singular point use the fold coordinate for the transferred
amount, with its original sign. Both time boundaries give ends.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCoordinates

open Electrostatics SignSpread Filter Set Topology
open JointMixedEnds JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeleteSpine
open JointWeakDeleteGeneric JointWeakDeleteDirection JointWeakDeleteOutlet

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {i j k : Fin n} {t : ℝ} {x : Space}

theorem regular (h : Nondegenerate p (load q Q t) x) :
    Coordinate (surface p q Q) (t,x) Prod.fst := by
  obtain ⟨g,_,_,_,uniq⟩ := JetPersistence.persistence_unique_at
    (F := field p) (Transport.smooth _ h.1.1) h.1.2 h.2
  have ct : Continuous (fun z : ℝ × Space => (load q Q z.1,z.2)) := by unfold load; fun_prop
  have good : ∀ᶠ z : ℝ × Space in 𝓝 (t,x), z ∈ surface p q Q → g (load q Q z.1) = z.2 := by
    have off : ∀ᶠ z : ℝ × Space in 𝓝 (t,x), ∀ l, z.2 ≠ p l :=
      eventually_all.mpr fun l => continuousAt_snd.eventually_ne (h.1.1 l)
    filter_upwards [ct.continuousAt.eventually uniq,off] with z hz away mem
    rcases mem.2 with eq|⟨_,l,e,_⟩
    · exact hz.mp eq.2
    exact (away _ e).elim
  exact ⟨continuous_fst,_,good,fun _ hy _ hz eq => Prod.ext eq
    (((hy.2 hy.1).symm.trans (congrArg (g ∘ load q Q) eq)).trans (hz.2 hz.1))⟩

theorem erased (r : Ready p q) (d : Directed q i j) (gone : merge q i j k = 0) : k = i := by
  by_contra ne
  by_cases same : k = j
  · subst k
    exact r.active i j ((at_target q d.ne).symm.trans gone)
  exact r.prepared.active k ((unchanged q ne same).symm.trans gone)

theorem pole (r : Ready p q) (d : Directed q i j) :
    Coordinate (surface p q (merge q i j)) (1,p i) Prod.fst := by
  let Q := merge q i j
  have gone : Q i = 0 := zero q d.ne
  have clear := (r.endpoint i j).2 i gone
  have endpt : load q Q 1 = Q := by simp [load]
  obtain ⟨U,hu,cap⟩ := graph r.prepared.inj clear
  let data (s : ℝ) := (Pole.sigma (load q Q s i),load q Q s)
  have ct : Continuous (load q Q) := by unfold load; fun_prop
  have sc : ContinuousAt (fun s => Pole.sigma (load q Q s i)) 1 :=
    (show ContinuousAt Pole.sigma (load q Q 1 i) by
      rw [endpt,gone]; exact Pole.sigma_cont).comp
      (f := fun s => load q Q s i) ((continuous_apply i).comp ct).continuousAt
  have lim : Tendsto data (𝓝 1) (𝓝 (0,Q)) := by
    simpa only [endpt,gone,Pole.sigma_zero] using sc.prodMk_nhds ct.continuousAt
  have late : ∀ᶠ z : ℝ × Space in 𝓝 (1,p i),
      {y ∈ U | recover p i (data z.1) y = 0}.Subsingleton :=
    by
      have steps : Tendsto (fun z : ℝ × Space => data z.1) (𝓝 (1,p i)) (𝓝 (0,Q)) :=
        lim.comp continuousAt_fst
      exact (steps.eventually cap).mono fun _ h => encard_le_one_iff_subsingleton.mp h
  have here : ∀ᶠ z : ℝ × Space in 𝓝 (1,p i), z ∈ surface p q Q →
      z.2 ∈ U ∧ recover p i (data z.1) z.2 = 0 := by
    have nz := (JointWeakDeleteScaling.smooth r.prepared.inj gone).continuousAt.eventually_ne clear
    filter_upwards [continuousAt_snd hu,continuousAt_snd.eventually nz] with z hz away mem
    refine ⟨hz,?_⟩
    rcases mem.2 with root|⟨one,k,atK,vanish⟩
    · rcases mem.1.2.eq_or_lt with eq|lt
      · rw [eq,endpt] at root
        exact (away root.2).elim
      exact solves root (nonzero r.prepared.active d ⟨mem.1.1,lt⟩ i)
    rw [erased r d vanish] at atK
    simp [data,one,endpt,gone,Pole.sigma_zero,atK,recover,Pole.equation]
  refine ⟨continuous_fst,_,late.and here,?_⟩
  intro u hu' v hv' eq
  apply Prod.ext eq
  have hy := hv'.2.2 hv'.1
  rw [← eq] at hy
  exact hu'.2.1 (hu'.2.2 hu'.1) hy

theorem fold (r : Ready p q) (d : Directed q i j) (ht : t ∈ Ico (0:ℝ) 1)
    (root : Equilibrium p (load q (merge q i j) t) x)
    (sing : ¬Nondegenerate p (load q (merge q i j) t) x) :
    ∃ f, Coordinate (surface p q (merge q i j)) (t,x) f := by
  have crit : ∃ v, Challenge.Folds.Critical (path p q i j (t*q i)) x v := by
    rw [JointWeakDeleteDirection.segment]
    exact Challenge.Folds.not_regular root sing
  obtain ⟨v,hv⟩ := crit
  have sm : ContDiff ℝ 1 (path p q i j) :=
    contDiff_const.add (JointWeakDeleteDirection.smooth i j)
  obtain ⟨A,γ,back,_⟩ := (r.smooth i j d t ht).chart sm hv
  let F (z : ℝ × Space) := (z.1*q i,z.2)
  have ct : Continuous F := by unfold F; fun_prop
  have near : ∀ᶠ z : ℝ × Space in 𝓝 (t,x), z ∈ surface p q (merge q i j) →
      γ (A (F z)) = F z := by
    filter_upwards [ct.continuousAt.eventually back,
      continuousAt_fst.eventually (gt_mem_nhds ht.2)] with z inv lt mem
    apply inv
    change field (path p q i j (z.1*q i)).1 (path p q i j (z.1*q i)).2 z.2 = 0
    rw [JointWeakDeleteDirection.segment]
    exact (mem.2.resolve_right fun h => (show z.1 < 1 from lt).ne h.1).2
  refine ⟨A ∘ F,A.continuous.comp ct,_,near,?_⟩
  intro u hu v hv eq
  have same : F u = F v :=
    ((hu.2 hu.1).symm.trans (congrArg γ eq)).trans (hv.2 hv.1)
  exact Prod.ext (mul_right_cancel₀ (r.prepared.active i) (congrArg Prod.fst same))
    (show (F u).2 = (F v).2 from congrArg Prod.snd same)

theorem coords (r : Ready p q) (d : Directed q i j) :
    ∀ y ∈ surface p q (merge q i j), ∃ f, Coordinate (surface p q (merge q i j)) y f := by
  rintro ⟨t,x⟩ ⟨ht,root|⟨one,k,eq,gone⟩⟩
  · by_cases h : Nondegenerate p (load q (merge q i j) t) x
    · exact ⟨_,regular h⟩
    have lt : t < 1 := ht.2.lt_of_ne fun e => by
      apply h
      change t = 1 at e
      subst t
      simp only [load,one_smul,add_sub_cancel] at root ⊢
      exact (r.endpoint i j).1 _ root
    exact fold r d ⟨ht.1,lt⟩ root h
  change t = 1 at one
  change x = p k at eq
  subst t x
  rw [erased r d gone]
  exact ⟨_,pole r d⟩

theorem initial (r : Ready p q) (Q : Fin n → ℝ) (h : Equilibrium p q x) :
    Tip (surface p q Q) (0,x) :=
  ⟨Prod.fst,regular (by simpa [load] using r.prepared.initial x h),fun _ hy => hy.1.1⟩

theorem terminal (r : Ready p q) (d : Directed q i j) (h : (1,x) ∈ surface p q (merge q i j)) :
    Tip (surface p q (merge q i j)) (1,x) := by
  have chart : Coordinate (surface p q (merge q i j)) (1,x) Prod.fst := by
    rcases h.2 with root|⟨_,k,eq,gone⟩
    · apply regular
      change Equilibrium p (load q (merge q i j) 1) x at root
      simp only [load,one_smul,add_sub_cancel] at root ⊢
      exact (r.endpoint i j).1 _ root
    change x = p k at eq
    rw [eq,erased r d gone]
    exact pole r d
  obtain ⟨ct,U,hu,inj⟩ := chart
  exact ⟨fun y => -y.1,⟨ct.neg,U,hu,fun _ hy _ hz eq => inj hy hz (neg_injective eq)⟩,
    fun _ hy => neg_le_neg hy.1.2⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCoordinates
