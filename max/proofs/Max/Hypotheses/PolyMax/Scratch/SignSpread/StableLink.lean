import Max.Hypotheses.PolyMax.Scratch.SignSpread.StableChart

/-! # Persistence is an equivalence relation along a regular path

Two nearby regular points must lie in the same regular component after
perturbation. Transitivity uses a branch through the middle point on
the perturbed array. No common size of the implicit neighborhoods is
assumed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.StableLink

open Electrostatics Challenge.Path StableChart Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {A : P n} {i : Fin n} {u v w : Node}

/-- Uniform connection of nearby regular pairs on nearby arrays. -/
def Link (i : Fin n) (A : P n) (u v : Node) : Prop :=
  ∀ᶠ a : P n × Node × Node in 𝓝 (A,u,v),
    a.2.1 ∈ regular i a.1 → a.2.2 ∈ regular i a.1 →
      connectedComponentIn (regular i a.1) a.2.1 = connectedComponentIn (regular i a.1) a.2.2

theorem Link.symm (h : Link i A u v) : Link i A v u := by
  have c : Continuous (fun a : P n × Node × Node => (a.1,a.2.2,a.2.1)) := by fun_prop
  unfold Link at *
  filter_upwards [(c.continuousAt (x := (A,v,u))).eventually h] with a e ha hb
  exact (e hb ha).symm

theorem Link.trans (h : Link i A u v) (k : Link i A v w) (mid : v ∈ regular i A) :
    Link i A u w := by
  obtain ⟨f,atA,cf,reg⟩ := follow mid
  have c : ContinuousAt (fun a : P n × Node × Node => f a.1) (A,u,w) :=
    cf.comp continuousAt_fst
  have l : Tendsto (fun a : P n × Node × Node => (a.1,a.2.1,f a.1)) (𝓝 (A,u,w))
      (𝓝 (A,u,v)) := by
    rw [← atA]
    exact continuousAt_fst.prodMk_nhds (continuousAt_snd.fst.prodMk_nhds c)
  have r : Tendsto (fun a : P n × Node × Node => (a.1,f a.1,a.2.2)) (𝓝 (A,u,w))
      (𝓝 (A,v,w)) := by
    rw [← atA]
    exact continuousAt_fst.prodMk_nhds (c.prodMk_nhds continuousAt_snd.snd)
  unfold Link at *
  filter_upwards [l.eventually h,r.eventually k,continuousAt_fst.eventually reg]
    with a ha hb hr hu hw using (ha hu hr).trans (hb hr hw)

theorem segment {a : P n} {g : P n → Space} {S : Set unitInterval}
    (con : IsPreconnected S)
    (ok : ∀ t ∈ S, ContinuousAt g (slice i a t) ∧
      Nondegenerate a.1 (slice i a t).2 (g (slice i a t)))
    (hu : u.1 ∈ S) (hv : v.1 ∈ S)
    (eu : g (slice i a u.1) = u.2) (ev : g (slice i a v.1) = v.2) :
    connectedComponentIn (regular i a) u = connectedComponentIn (regular i a) v := by
  let f := fun t => (t,g (slice i a t))
  have c : ContinuousOn f S := fun t ht => (continuousAt_id.prodMk_nhds
    ((ok t ht).1.comp (f := slice i a)
      ((parameter i).comp
        (continuous_const.prodMk continuous_id)).continuousAt)).mono_left nhdsWithin_le_nhds
  have sub : f '' S ⊆ regular i a := by
    rintro _ ⟨t,ht,rfl⟩
    exact (ok t ht).2
  exact connectedComponentIn_eq ((con.image f c).subset_connectedComponentIn
    (show u ∈ f '' S from ⟨_,hu,Prod.ext rfl eu⟩) sub ⟨_,hv,Prod.ext rfl ev⟩)

theorem Link.refl (h : u ∈ regular i A) : Link i A u u := by
  obtain ⟨g,_,ok,unique⟩ := chart (A := slice i A u.1) (x := u.2) h
  have c : Continuous (fun a : P n × Node × Node => (slice i a.1 a.2.1.1,a.2.1.2)) :=
    ((parameter i).comp (continuous_fst.prodMk continuous_snd.fst.fst)).prodMk
      continuous_snd.fst.snd
  have d : Continuous (fun a : P n × Node × Node => (slice i a.1 a.2.2.1,a.2.2.2)) :=
    ((parameter i).comp (continuous_fst.prodMk continuous_snd.snd.fst)).prodMk
      continuous_snd.snd.snd
  obtain ⟨B,ba,V,vu,sub⟩ := mem_nhds_prod_iff.mp
    (((parameter i).continuousAt (x := (A,u.1))).eventually ok)
  obtain ⟨a,b,_,near,small⟩ := exists_Icc_mem_subset_of_mem_nhds vu
  unfold Link
  filter_upwards [(c.continuousAt (x := (A,u,u))).eventually unique,
    (d.continuousAt (x := (A,u,u))).eventually unique,continuousAt_fst.eventually ba,
    continuousAt_snd.fst.fst.eventually near,continuousAt_snd.snd.fst.eventually near]
    with y eu ev hy hu hv h₁ h₂
  exact segment isPreconnected_Icc
    (fun t ht => sub (show (y.1,t) ∈ B ×ˢ V from ⟨hy,small ht⟩))
    hu hv (eu h₁.1) (ev h₂.1)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.StableLink
