import Max.Hypotheses.PolyMax.Scratch.SignSpread.LocalArms
import Max.Hypotheses.PolyMax.Scratch.SignSpread.EndMap

/-! # Transversality alone caps incoming starts at two

Use a scalar coordinate on the space-time equilibrium curve.
The spatial derivative may be singular, the charge height may be
flat to any order and other singularities may occur arbitrarily
nearby. Only surjectivity of the joint field derivative is needed.
Every assertion here concerns one position at one specified time.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.LocalCapacity

open Filter Topology Set Electrostatics Challenge Folds Transport Graph Component EndMap

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {t : unitInterval} {z x y : Space} {T : Finset Space}

def liftTime (q : Fin n → ℝ) (i : Fin n) (w : unitInterval × Space) :=
  (Prepared.time q i w.1,w.2)

theorem continuous_map (q : Fin n → ℝ) (i : Fin n) : Continuous (liftTime q i) := by
  unfold liftTime Prepared.time
  fun_prop

theorem recover (live : q i ≠ 0) : Function.Injective (liftTime q i) :=
  fun _ _ eq => Prod.ext (Polar.injective live (congrArg Prod.fst eq))
    (congrArg (fun w : ℝ × Space => w.2) eq)

theorem distinct (a : Nondegenerate p q x) (b : Nondegenerate p q y)
    {w : unitInterval × Space} (h : w ∈ arc a i) (k : w ∈ arc b i) : x = y := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,e⟩ := k
  have eq : v = u := Subtype.ext e
  subst v
  have same := (connectedComponent_eq hu).trans (connectedComponent_eq hv).symm
  have inside : base b i ∈ connectedComponent (base a i) := same.symm ▸ mem_connectedComponent
  have starts := Sheet.injective (chart (p := p) (Transport.continuous q i)) (base a i)
    mem_connectedComponent inside rfl
  exact congrArg (fun w => w.val.2) starts

theorem two (live : q i ≠ 0) (e : FoldWindow.Event p q i t z)
    (onto : Function.Surjective (fderiv ℝ (Folds.force (Prepared.line p q i))
      (Prepared.time q i t,z))) (all : ∀ x ∈ T, Ends p q i x t z) : T.card ≤ 2 := by
  let w := (Prepared.time q i t,z)
  let F := Folds.force (Prepared.line p q i)
  have sm : ContDiff ℝ 1 (Prepared.line p q i) := contDiff_const.add (Generic.smooth i)
  have root : Equilibrium (Prepared.line p q i w.1).1 (Prepared.line p q i w.1).2 w.2 := by
    unfold w
    rw [Prepared.path]
    exact e.1
  obtain ⟨A,γ,near,smooth⟩ := zero_chart (F := F) (z := w) (smooth_force sm root.1) root.2 onto
  choose reg close using fun x : T => (all x x.property).2
  let U (x : T) := liftTime q i '' arc (reg x) i
  have c := continuous_map q i
  have inj := recover live
  suffices Fintype.card T ≤ 2 by simpa using this
  refine LocalArms.two (z := w) (S := {y | F y = 0}) U ?_ ?_ ?_ ?_ ?_ A γ A.continuous
    smooth.self_of_nhds.1.continuousAt (near.self_of_nhds root.2) near
  · rintro x _ ⟨⟨s,v⟩,h,rfl⟩
    have got : Nondegenerate p (move q i s) v := member (reg x) i h
    change field (Prepared.line p q i (Prepared.time q i s)).1
      (Prepared.line p q i (Prepared.time q i s)).2 v = 0
    rw [Prepared.path]
    exact got.1.2
  · intro x
    exact (isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn).image
      _ c.continuousOn
  · exact fun x => c.continuousAt.continuousWithinAt.mem_closure_image (close x)
  · intro x
    refine ⟨_,mem_image_of_mem _ (initial (reg x) i),?_⟩
    intro eq
    have same : ((0:unitInterval),x.val) = (t,z) := inj eq
    exact e.2 (member (reg x) i (same ▸ initial (reg x) i))
  rintro x y _ ⟨a,ha,rfl⟩ ⟨b,hb,eq⟩
  exact Subtype.ext (distinct (reg x) (reg y) ha ((inj eq) ▸ hb))

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.LocalCapacity
