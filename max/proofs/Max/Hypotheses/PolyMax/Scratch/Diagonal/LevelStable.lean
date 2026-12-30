import Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelCapture

/-! # Exact local constancy at nonzero target

Simultaneous perturbations of all sites, charges and target preserve an
exhaustive regular fiber as a labeled array with the same determinant signs.
The compact stability theorem counts zeros of the cleared field. The moving
sites already account for all extra zeros in that count.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelStable

open Electrostatics Level LevelPeak LevelBranch LevelCapture LevelGeneric Filter Topology
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c : Space} {z : Fin m → Space}

theorem tally (hp : Function.Injective p) (s : Sample p q c z) :
    (Set.range p ∪ Set.range z).ncard = n+m := by
  have dis : Disjoint (Set.range p) (Set.range z) := by
    rw [Set.disjoint_left]
    rintro x ⟨i,eq⟩ ⟨j,rfl⟩
    exact (s.reg j).off i eq.symm
  rw [Set.ncard_union_eq dis (Set.finite_range _) (Set.finite_range _),
    Set.ncard_range_of_injective hp,Set.ncard_range_of_injective s.inj,
    Nat.card_fin,Nat.card_fin]

theorem subset (s : Sample p q c z) :
    Set.range p ∪ Set.range z ⊆ {x | LevelBias.H p q c x = 0} := by
  rintro x (h|⟨i,rfl⟩)
  · exact LevelBias.zeros.mpr (.inl h)
  exact LevelBias.zeros.mpr (.inr ⟨(s.reg i).off,(s.reg i).value⟩)

theorem union (s : Exact p q c z) :
    {x | LevelBias.H p q c x = 0} = Set.range p ∪ Set.range z := by
  refine Set.Subset.antisymm ?_ (subset s.toSample)
  intro x hx
  exact (LevelBias.zeros.mp hx).imp_right fun h => s.all x h.1 h.2

theorem collect (hc : c ≠ 0) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Exact p q c z) :
    ∀ᶠ t in 𝓝 (p,q,c), {x | G t x = 0}.Finite ∧ {x | G t x = 0}.ncard = n+m := by
  obtain ⟨K,compact,near⟩ := capture p q hc
  have id : ∀ᶠ t in 𝓝 (p,q,c), ExteriorStability.zeros K (G t) = {x | G t x = 0} := by
    filter_upwards [near] with t ht
    exact Set.ext fun x => ⟨fun h => h.2,fun h => ⟨interior_subset (ht x h),h⟩⟩
  have sm := LevelCapture.smooth n
  have good (x) (hx : x ∈ ExteriorStability.zeros K (G (p,q,c))) :
      Function.Bijective (fderiv ℝ (G (p,q,c)) x) := by
    rw [id.self_of_nhds,show G (p,q,c) = LevelBias.H p q c from rfl,union s] at hx
    rcases hx with ⟨i,rfl⟩ | ⟨j,rfl⟩
    · exact (LevelBias.site hp hq c i).1
    exact (LevelBias.physical (s.reg j)).1
  have all := (ExteriorStability.exact_count compact (F := G) (p := (p,q,c))
    (fun _ _ => sm.continuous.continuousAt) (fun x h => near.self_of_nhds x h.2)
    (fun _ _ => (sm.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt) good).2
  filter_upwards [id,all] with t e h
  rw [e,id.self_of_nhds] at h
  have size : {x | G (p,q,c) x = 0}.ncard = n+m :=
    (congrArg Set.ncard (union s)).trans (tally hp s.toSample)
  exact ⟨h.1,h.2.1.trans size⟩

theorem persist (hc : c ≠ 0) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Exact p q c z) :
    ∃ g : Param (Fin n) → Fin m → Space, g (p,q,c) = z ∧ ContinuousAt g (p,q,c) ∧
      ∀ᶠ t in 𝓝 (p,q,c), Function.Injective t.1 ∧ (∀ i, 0 < q i * t.2.1 i) ∧
        t.2.2 ≠ 0 ∧ Exact t.1 t.2.1 t.2.2 (g t) ∧
        ∀ j, 0 < LevelBalance.volume p q z j * LevelBalance.volume t.1 t.2.1 (g t) j := by
  obtain ⟨g,base,cont,near⟩ := LevelBranch.persist hp hq s.toSample
  have nz : ∀ᶠ t in 𝓝 (p,q,c), t.2.2 ≠ 0 := continuousAt_snd.snd.eventually_ne hc
  refine ⟨g,base,cont,?_⟩
  filter_upwards [near,nz,collect hc hp hq s] with t h live num
  refine ⟨h.1,h.2.1,live,⟨h.2.2.1,?_⟩,h.2.2.2⟩
  have all := Set.eq_of_subset_of_ncard_le (subset h.2.2.1)
    (num.2.trans (tally h.1 h.2.2.1).symm).le num.1
  intro x off val
  have mem : x ∈ Set.range t.1 ∪ Set.range (g t) :=
    all.ge (LevelBias.zeros.mpr (.inr ⟨off,val⟩))
  exact mem.resolve_left fun ⟨i,e⟩ => off i e.symm

theorem total (s : Exact p q c z) :
    Good p q c ∧ {x | Regular p q c x}.ncard = m := by
  have full : Good p q c := by
    intro x off val
    obtain ⟨j,rfl⟩ := s.all x off val
    exact s.reg j
  have eq : {x | Regular p q c x} = Set.range z :=
    Set.ext fun _ => ⟨fun h => s.all _ h.off h.value,by rintro ⟨j,rfl⟩; exact s.reg j⟩
  exact ⟨full,by rw [eq,Set.ncard_range_of_injective s.inj,Nat.card_fin]⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelStable
