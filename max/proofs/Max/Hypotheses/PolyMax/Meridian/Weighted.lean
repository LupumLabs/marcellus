import Max.Hypotheses.PolyMax.Meridian.Count
import Max.Hypotheses.PolyMax.Meridian.Weighted.Scale

/-! # A weighted count of off-axis meridian zeros

Increase just one strength. Each off-axis zero of spatial order k
produces at least k distinct meridian zeros under the same perturbation.
This upgrades a count of distinct zeros to a sum of orders.
-/

namespace Max.Hypotheses.PolyMax.Meridian

open Electrostatics Filter Topology

set_option autoImplicit false

variable {n : ℕ} {a q : Fin n → ℝ} {I : Type*} [Fintype I]
  {x : I → ℝ × ℝ} {k : I → ℕ} {H : I → Space → Space}

/-- One prescribed charge is sufficient, with arbitrary prescribed
neighborhoods for a finite family of distinct off-axis zeros. -/
theorem split_family (inj : Function.Injective x) (off : ∀ i, (x i).2 ≠ 0)
    (h : ∀ i, Principal (field (axis ∘ a) q) (plane (x i)) (H i) (k i))
    (l : Fin n) {U : I → Set (ℝ × ℝ)} (hu : ∀ i, U i ∈ 𝓝 (x i)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ y : (Σ i, Fin (k i)) → ℝ × ℝ, Function.Injective y ∧
      ∀ j, y j ∈ U j.1 ∧ (y j).2 ≠ 0 ∧ force a (q + s • (Pi.single l 1 : Fin n → ℝ)) (y j) = 0 := by
  obtain ⟨V,hv,sep⟩ := (Set.finite_range x).t2_separation
  have localize (i) : U i ∩ V (x i) ∈ 𝓝 (x i) :=
    inter_mem (hu i) ((hv _).2.mem_nhds (hv _).1)
  filter_upwards [eventually_all.mpr fun i => split_one (off i) (h i) l (localize i)]
    with s hs
  choose y distinct prop using hs
  refine ⟨fun j => y j.1 j.2,?_, fun j => ⟨(prop _ _).1.1,(prop _ _).2⟩⟩
  rintro ⟨i,r⟩ ⟨j,t⟩ (eq : y i r = y j t)
  have same : i = j := by
    by_contra ne
    exact Set.disjoint_left.mp
      (sep (Set.mem_range_self i) (Set.mem_range_self j) (inj.ne ne))
      (prop i r).1.2 (eq.symm ▸ (prop j t).1.2)
  subst j
  exact congrArg (Sigma.mk i) (distinct i eq)

/-- Weighted version of the off-axis count. The two points of an
equilibrium circle in the meridian are both eligible for the sum. -/
theorem weighted (ha : Function.Injective a) (act : ∃ i, q i ≠ 0)
    (inj : Function.Injective x) (off : ∀ i, (x i).2 ≠ 0)
    (h : ∀ i, Principal (field (axis ∘ a) q) (plane (x i)) (H i) (k i)) :
    ∑ i, k i < n := by
  classical
  obtain ⟨l,active⟩ := act
  have cont : Continuous (fun s : ℝ => (q + s • (Pi.single l 1 : Fin n → ℝ)) l) := by fun_prop
  have nz : ∀ᶠ s in 𝓝[>] (0 : ℝ), (q + s • (Pi.single l 1 : Fin n → ℝ)) l ≠ 0 :=
    (cont.continuousAt.eventually_ne (by simpa using active :
      (q + (0 : ℝ) • (Pi.single l 1 : Fin n → ℝ)) l ≠ 0)).filter_mono nhdsWithin_le_nhds
  have many := split_family inj off h l (U := fun _ => Set.univ) (fun _ => univ_mem)
  obtain ⟨s,hs,y,hy,good⟩ := (nz.and many).exists
  have bound := Meridian.count a _ ha ⟨l,hs⟩ (Finset.univ.image y) (by
    intro v hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact (good j).2)
  simpa [Finset.card_image_of_injective _ hy, Fintype.card_sigma] using bound

/-- Recover the spatial orders and their strict budget from meridional
force evaluations on an arbitrary finite set. -/
theorem weighted_finset (ha : Function.Injective a) (act : ∃ i, q i ≠ 0)
    (T : Finset (ℝ × ℝ)) (zeros : ∀ x ∈ T, x.2 ≠ 0 ∧ force a q x = 0) :
    ∃ (H : T → Space → Space) (k : T → ℕ),
      (∀ x : T, Principal (field (axis ∘ a) q) (plane x.val) (H x) (k x)) ∧
      ∑ x : T, k x < n := by
  have inj : Function.Injective (axis ∘ a) := fun _ _ h => ha (congrArg (fun y : Space => y 0) h)
  choose H k _ h using fun x : T => exists_coulomb_principal inj act
    (Persistence.equilibrium (zeros x x.property).1 (zeros x x.property).2)
  exact ⟨H,k,h,weighted ha act (x := fun x : T => x.val) Subtype.val_injective
    (fun x => (zeros x x.property).1) h⟩

end Max.Hypotheses.PolyMax.Meridian
