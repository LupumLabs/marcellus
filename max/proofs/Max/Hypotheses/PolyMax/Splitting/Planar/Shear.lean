import Max.Hypotheses.PolyMax.Splitting.Planar.Shear.Implicit

/-! # Preparing all in-plane equilibria for one common stencil

Choose one translation direction for the finite family, then an analytic
shear at each point. The strength correction is also chosen simultaneously,
after the shears. The scalar components are those of the pulled-back field,
so their signs agree with derivatives of the negative Coulomb potential.

The hypothesis in `prepare` permits a sharper bound on the order.
The version `prepare_all` uses n−1 for arbitrary signed charges.
-/

namespace Max.Hypotheses.PolyMax.Shear

open Electrostatics Filter Topology Set Germ Intrinsic
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n K : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a v : Space}
  {J : Type*} [Fintype J] {x : J → Space}

/-- Only isolation within the site plane is needed. -/
theorem Chart.prepared {H : Space → Space} {k : ℕ} (C : Chart (vectorSpan ℝ (range p)) a v)
    (hit : Equilibrium p q a) (mem : a ∈ affineSpan ℝ (range p))
    (iso : ∀ᶠ y in 𝓝 a, Equilibrium p q y → y ∈ affineSpan ℝ (range p) → y = a)
    (h : Principal (field p q) a H k) (le : k ≤ K) (ne : ⟪v,H v⟫ ≠ 0)
    (missing : ∀ᶠ y in 𝓝 (0:ℝ), coef (C.first (field p q)) (k-1) y = 0) :
    Prepared (C.first (field p q)) (C.second (field p q)) k K := by
  have an := analyticAt_field hit.1 q
  refine ⟨h.pos,le,C.analytic_first an,C.analytic_second an,C.cross hit.1 q,?_,?_,missing,?_⟩
  · intro i hi
    obtain ⟨first,second⟩ := C.vanish h an hit.2 hi
    simp only [coef,Prod.mk_zero_zero,first,second,zero_div,and_self]
  · exact div_ne_zero (C.leading h an ne) (by positivity)
  · have tend : Tendsto (fun y : ℝ => C.point (0,y)) (𝓝 0) (𝓝 a) :=
      C.point_tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
    have away : ∀ᶠ z in 𝓝 a, ∀ i, z ≠ p i :=
      eventually_all.mpr fun i => eventually_ne_nhds (hit.1 i)
    filter_upwards [tend.eventually iso,tend.eventually away] with y localize off first second
    have dir := (direction_affineSpan ℝ (range p)).symm
    have zero := (C.value_field_zero_iff mem dir
      (fun i => mem_affineSpan ℝ (mem_range_self (f := p) i)) q (0,y)).mp
        (Prod.ext first second)
    have eq := localize ⟨off,zero⟩ (C.point_mem mem dir _)
    exact congrArg Prod.snd (C.injective (eq.trans C.point_zero.symm))

private theorem correction (active : ∃ i, q i ≠ 0) (hit : ∀ i, Equilibrium p q (x i))
    (C : ∀ i, Chart (vectorSpan ℝ (range p)) (x i) v) :
    ∃ e : Fin n → ℝ, ∀ i, (C i).second (field p e) 0 ≠ 0 := by
  obtain ⟨j,_⟩ := active
  let test (i : J) (e : Fin n → ℝ) := ⟪(C i).tangent 0,strengthMap p (x i) e⟫
  have analytic (i) (e) : AnalyticAt ℝ (test i) e :=
    ((innerSL ℝ ((C i).tangent 0)).analyticAt _).comp
      ((strengthMap p (x i)).toContinuousLinearMap.analyticAt e)
  have nz (i) : ∃ e, test i e ≠ 0 := by
    obtain ⟨e,eq⟩ := direction_le_range j (hit i).1 ((C i).tangent_mem 0)
    exact ⟨e,by unfold test; rw [eq]; exact inner_self_ne_zero.mpr ((C i).tangent_ne 0)⟩
  obtain ⟨e,he⟩ := (dense_avoid test analytic nz).nonempty
  exact ⟨e,fun i => by rw [Chart.second,Chart.point_zero]; exact he i⟩

/-- Common direction, individual shears, orders, and common correction.
Both the direction and correction are fixed before selecting any signs. -/
theorem prepare (hp : Function.Injective p) (active : ∃ i, q i ≠ 0)
    (dim : Module.finrank ℝ (vectorSpan ℝ (range p)) = 2)
    (hit : ∀ i, Equilibrium p q (x i)) (mem : ∀ i, x i ∈ affineSpan ℝ (range p))
    (iso : ∀ i, ∀ᶠ y in 𝓝 (x i), Equilibrium p q y → y ∈ affineSpan ℝ (range p) → y = x i)
    (bound : ∀ i, ∃ j ≤ K, iteratedFDeriv ℝ j (field p q) (x i) ≠ 0) :
    ∃ (v : Space) (C : ∀ i, Chart (vectorSpan ℝ (range p)) (x i) v)
      (k : J → ℕ) (e : Fin n → ℝ), v ≠ 0 ∧ v ∈ vectorSpan ℝ (range p) ∧
      ∀ i, Prepared ((C i).first (field p q)) ((C i).second (field p q)) (k i) K ∧
        (C i).second (field p e) 0 ≠ 0 := by
  choose H k _ h using fun i => exists_coulomb_principal hp active (hit i)
  have le (i) : k i ≤ K := by
    obtain ⟨j,hj,nz⟩ := bound i
    exact ((h i).order_le_of_jet (analyticAt_field (hit i).1 q) (hit i).2 nz).trans hj
  obtain ⟨v,ne,hv,good⟩ := common_direction dim mem h
  obtain ⟨b⟩ := frame dim hv ne
  choose C missing using fun i => exists_chart b (h i) (analyticAt_field (hit i).1 q)
    (hit i).2 (good i)
  obtain ⟨e,live⟩ := correction active hit C
  exact ⟨v,C,k,e,ne,hv,fun i => ⟨(C i).prepared (hit i) (mem i) (iso i) (h i)
    (le i) (good i) (missing i),live i⟩⟩

theorem prepare_all (hp : Function.Injective p) (active : ∃ i, q i ≠ 0)
    (dim : Module.finrank ℝ (vectorSpan ℝ (range p)) = 2)
    (hit : ∀ i, Equilibrium p q (x i)) (mem : ∀ i, x i ∈ affineSpan ℝ (range p))
    (iso : ∀ i, ∀ᶠ y in 𝓝 (x i), Equilibrium p q y → y ∈ affineSpan ℝ (range p) → y = x i) :
    ∃ (v : Space) (C : ∀ i, Chart (vectorSpan ℝ (range p)) (x i) v)
      (k : J → ℕ) (e : Fin n → ℝ), v ≠ 0 ∧ v ∈ vectorSpan ℝ (range p) ∧
      ∀ i, Prepared ((C i).first (field p q)) ((C i).second (field p q)) (k i) (n-1) ∧
        (C i).second (field p e) 0 ≠ 0 := by
  refine prepare hp active dim hit mem iso fun i => ?_
  obtain ⟨k,lt,ne,_⟩ := exists_coulomb_jet_ne_zero hp active (hit i).1
  exact ⟨k,by omega,ne⟩

end
end Max.Hypotheses.PolyMax.Shear
