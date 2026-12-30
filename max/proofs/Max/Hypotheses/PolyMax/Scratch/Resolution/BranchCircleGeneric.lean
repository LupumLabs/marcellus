import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleOutside

/-! # Planar perturbations avoiding all collinear triples

Move one label within the original affine span to avoid a prescribed
line. Two such moves remove any given collinear triple. The condition
persists on a neighborhood, so one can enforce all triples together.
Repeated sites in the initial array are allowed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleGeneric

open AffineSubspace Set Filter Topology
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p x : Fin n → Space} {A : AffineSubspace ℝ Space}

theorem avoid (nc : ¬Collinear ℝ (range p)) (sites : ∀ j, p j ∈ A)
    (local' : ∀ j, x j ∈ A) (i : Fin n) (a b : Space) :
    ∃ᶠ z in 𝓝 x, (∀ j, z j ∈ A) ∧ z i ∉ line[ℝ,a,b] ∧ ∀ j, j ≠ i → z j = x j := by
  by_cases h : x i ∈ line[ℝ,a,b]
  case neg => exact fun bad => bad.self_of_nhds ⟨local',h,fun _ _ => rfl⟩
  let U := line[ℝ,a,b]
  have some_site : ∃ j, p j ∉ U := by
    by_contra! sub
    apply nc
    apply Collinear.subset (range_subset_iff.mpr sub)
    rw [Collinear,← direction_affineSpan,affineSpan_coe]
    exact (direction_affineSpan ℝ ({a,b} : Set Space)).symm ▸
      (collinear_pair ℝ a b : Collinear ℝ _)
  obtain ⟨k,hk⟩ := some_site
  let z (t : ℝ) (j : Fin n) := if j = i then t • (p k-x i) + x i else x j
  have ct : Continuous z := by
    apply continuous_pi
    intro j
    by_cases same : j = i
    · simp only [z,if_pos same]
      fun_prop
    simp only [z,if_neg same]
    exact continuous_const
  have eq : z 0 = x := by funext j; by_cases same : j = i <;> simp [z,same]
  have tend : Tendsto z (𝓝[≠] (0 : ℝ)) (𝓝 x) := by
    rw [← eq]
    exact (ct.tendsto 0).mono_left nhdsWithin_le_nhds
  apply tend.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with t ht
  have nz : t ≠ 0 := ht
  refine ⟨fun j => ?_,?_,fun j h => if_neg h⟩
  · by_cases same : j = i
    · simp only [z,if_pos same]
      exact vadd_mem_of_mem_direction (Submodule.smul_mem _ _
        (vsub_mem_direction (sites k) (local' i))) (local' i)
    simp only [z,if_neg same]
    exact local' j
  simp only [z,if_pos rfl]
  intro bad
  have dir : t • (p k-x i) ∈ U.direction := by
    simpa only [vsub_eq_sub,add_sub_cancel_right] using vsub_mem_direction bad h
  exact hk ((vsub_right_mem_direction_iff_mem h _).mp
    ((U.direction.smul_mem_iff nz).mp dir))

def Good (x : Fin n → Space) (i j k : Fin n) :=
  i ≠ j → i ≠ k → j ≠ k → ¬Collinear ℝ {x i,x j,x k}

theorem open_test {i j k : Fin n} (g : Good x i j k) : ∀ᶠ z in 𝓝 x, Good z i j k := by
  by_cases diff : i ≠ j ∧ i ≠ k ∧ j ≠ k
  case neg => exact Eventually.of_forall fun _ h a b => (diff ⟨h,a,b⟩).elim
  have triple : AffineIndependent ℝ ![x i,x j,x k] :=
    not_not.mp (mt collinear_iff_not_affineIndependent_set.mpr
      (g diff.1 diff.2.1 diff.2.2))
  have ct : Continuous (fun y : Fin n → Space => ![y i,y j,y k]) := by
    apply continuous_pi
    intro u
    fin_cases u <;> exact continuous_apply _
  filter_upwards [ct.continuousAt.eventually
    (isOpen_setOf_affineIndependent.mem_nhds triple)] with z hz _ _ _ col
  exact collinear_iff_not_affineIndependent_set.mp col hz

theorem frequent (nc : ¬Collinear ℝ (range p)) (sites : ∀ j, p j ∈ A)
    (local' : ∀ j, x j ∈ A) (i j k : Fin n) :
    ∃ᶠ z in 𝓝 x, (∀ l, z l ∈ A) ∧ Good z i j k := by
  by_cases diff : i ≠ j ∧ i ≠ k ∧ j ≠ k
  case neg => exact fun bad =>
    bad.self_of_nhds ⟨local',fun h a b => (diff ⟨h,a,b⟩).elim⟩
  rw [← frequently_frequently_nhds]
  apply (avoid nc sites local' j (x k) (x k)).mono
  rintro z ⟨hz,away,same⟩
  have ne : z j ≠ z k := by
    rw [same _ diff.2.2.symm]
    exact fun eq => away (eq.symm ▸ mem_affineSpan ℝ (mem_insert _ _))
  apply (avoid nc sites hz i (z j) (z k)).mono
  rintro w ⟨hw,out,fixed⟩
  refine ⟨hw,fun ij ik _ col => out ?_⟩
  rw [fixed _ ij.symm,fixed _ ik.symm] at col
  exact col.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) ne

theorem many (nc : ¬Collinear ℝ (range p)) (sites : ∀ j, p j ∈ A)
    (s : Finset (Fin n × Fin n × Fin n)) :
    ∃ᶠ z in 𝓝 p, (∀ l, z l ∈ A) ∧ ∀ t ∈ s, Good z t.1 t.2.1 t.2.2 := by
  induction s using Finset.induction_on with
  | empty => exact fun bad => bad.self_of_nhds ⟨sites,by simp⟩
  | @insert a s _ ih =>
    rw [← frequently_frequently_nhds]
    apply ih.mono
    rintro x ⟨local',pass⟩
    have keep : ∀ᶠ z in 𝓝 x, ∀ t ∈ s, Good z t.1 t.2.1 t.2.2 := by
      refine eventually_all.mpr fun t => ?_
      by_cases mem : t ∈ s
      · exact (open_test (pass t mem)).mono fun _ h _ => h
      exact Eventually.of_forall fun _ h => (mem h).elim
    apply ((frequent nc sites local' a.1 a.2.1 a.2.2).and_eventually keep).mono
    rintro z ⟨⟨hz,g⟩,old⟩
    refine ⟨hz,fun t hit => ?_⟩
    rcases Finset.mem_insert.mp hit with rfl|u
    · exact g
    exact old _ u

theorem full (nc : ¬Collinear ℝ (range p)) (sites : ∀ j, p j ∈ A) :
    ∃ᶠ z in 𝓝 p, (∀ l, z l ∈ A) ∧ ∀ i j k, Good z i j k := by
  apply (many nc sites Finset.univ).mono
  exact fun _ h => ⟨h.1,fun i j k => h.2 (i,j,k) (Finset.mem_univ _)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleGeneric
