import Max.Hypotheses.PolyMax.Scratch.SignSpread.StableTable

/-! # A regular lift stays inside a spatial wall throughout a time interval

Use the inverse to the time projection on the original component.
Intersecting its domain with an interval preserves connectedness.
A single visit inside the wall controls every visit in that interval,
even when other components carry several roots at the same time.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyBall

open Electrostatics Challenge Set Filter Topology Component Graph Transport StableChart Metric

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)

variable {n : ℕ} {A : P n} {i : Fin n} {t a b : unitInterval}
  {p : Fin n → Space} {q : Fin n → ℝ} {x z : Space} {R : ℝ}

theorem strip (h : Nondegenerate p q x) (i : Fin n) (a b : unitInterval) :
    IsPreconnected (arc h i ∩ (Prod.fst ⁻¹' Icc a b)) := by
  let u := base h i
  let U := connectedComponent u
  letI : Nonempty (solutions p (move q i)) := ⟨u⟩
  have m := Graph.chart (p := p) (Transport.continuous q i)
  have patch : Sheet.Patch Graph.time U :=
    ⟨Interval.components m u,isPreconnected_connectedComponent,Sheet.injective m u⟩
  let S := (Graph.time '' U) ∩ Icc a b
  let f := Function.invFunOn Graph.time U
  have c : ContinuousOn f S := (Sheet.inverse m patch).mono inter_subset_left
  have con : IsPreconnected S :=
    ((patch.con.image _ m.continuous.continuousOn).ordConnected.inter
      ordConnected_Icc).isPreconnected
  have e : arc h i ∩ (Prod.fst ⁻¹' Icc a b) = (Subtype.val ∘ f) '' S := by
    ext w
    constructor
    · rintro ⟨⟨v,hv,rfl⟩,tm⟩
      exact ⟨Graph.time v,⟨mem_image_of_mem _ hv,tm⟩,
        congrArg Subtype.val (patch.inj.leftInvOn_invFunOn hv)⟩
    rintro ⟨s,⟨⟨v,hv,rfl⟩,tm⟩,rfl⟩
    rw [Function.comp_apply,show f (Graph.time v) = v from patch.inj.leftInvOn_invFunOn hv]
    exact ⟨⟨v,hv,rfl⟩,tm⟩
  rw [e]
  exact con.image _ (continuous_subtype_val.comp_continuousOn c)

theorem stay (h : Nondegenerate p q x)
    (wall : ∀ s ∈ Icc a b, ∀ y ∈ sphere z R, ¬ Equilibrium p (move q i s) y)
    (entry : ∃ w ∈ arc h i, w ∈ Icc a b ×ˢ ball z R)
    {w : Node} (mem : w ∈ arc h i) (tm : w.1 ∈ Icc a b) : w.2 ∈ ball z R := by
  obtain ⟨v,hv,vtime,hz⟩ := entry
  by_contra bad
  have between : R ∈ Icc (dist v.2 z) (dist w.2 z) :=
    ⟨(mem_ball.mp hz).le,le_of_not_gt (mt mem_ball.mpr bad)⟩
  obtain ⟨y,⟨hy,yt⟩,eq⟩ := (strip h i a b).intermediate_value ⟨hv,vtime⟩ ⟨mem,tm⟩
    (continuous_snd.dist continuous_const).continuousOn between
  exact wall y.1 yt y.2 (mem_sphere.mpr eq) (member h i hy).1

theorem localize (h : Nondegenerate A.1 A.2 x) (hit : (t,z) ∈ closure (arc h i))
    (off : ∀ j, z ≠ A.1 j)
    (iso : ∀ᶠ y in 𝓝 z, field A.1 (move A.2 i t) y = 0 → y = z)
    {V : Set Space} (near : V ∈ 𝓝 z) :
    ∀ᶠ w : (P n × Space) × unitInterval in 𝓝 ((A,x),t),
      ∀ reg : Nondegenerate w.1.1.1 w.1.1.2 w.1.2, ∀ y, (w.2,y) ∈ arc reg i → y ∈ V := by
  have away : ∀ᶠ y in 𝓝 z, ∀ j, y ≠ A.1 j :=
    eventually_all.mpr fun j => continuousAt_id.eventually_ne (off j)
  obtain ⟨r,pos,sub⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem near (away.and iso))
  have wall := StableCompact.avoid (A := A) (i := i) (t := t) (isCompact_sphere z r)
    (fun _ hy => (sub (sphere_subset_closedBall hy)).2.1) (by
      intro y hy eq
      have same := (sub (sphere_subset_closedBall hy)).2.2 eq.2
      exact pos.ne (by simpa [same] using mem_sphere.mp hy))
  obtain ⟨U,ua,T,tt,ok⟩ := mem_nhds_prod_iff.mp wall
  obtain ⟨a,b,_,within,inc⟩ := exists_Icc_mem_subset_of_mem_nhds tt
  have enter := StableRegular.enter (A := A) h hit
    (prod_mem_nhds within (ball_mem_nhds z pos))
  filter_upwards [prod_mem_nhds (inter_mem (continuousAt_fst.preimage_mem_nhds ua) enter)
    within] with w hw reg y mem
  have safe := stay reg (a := a) (b := b) (fun s hs =>
    ok (show (w.1.1,s) ∈ U ×ˢ T from ⟨hw.1.1,inc hs⟩)) (hw.1.2 reg) mem hw.2
  exact (sub (ball_subset_closedBall safe)).1

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyBall
