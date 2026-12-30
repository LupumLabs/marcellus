import Max.Hypotheses.PolyMax.Projective.Sharp.Sample
import Max.Hypotheses.PolyMax.SignedBranch

/-! # Persistence of a finite sample of distinct upper tuples -/

namespace Max.Hypotheses.PolyMax.Projective.Moments

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

variable {n a : ℕ} {d c : Fin n → ℝ} {r : Fin a → ℝ}
  {U : Set (Fin a → ℂ)} {y : Fin a → ℂ}

/-- All slots are upper and pairwise distinct. -/
def Eligible (U : Set (Fin a → ℂ)) (y : Fin a → ℂ) : Prop :=
  y ∈ U ∧ Upper y ∧ Function.Injective y

theorem Eligible.open_set (op : IsOpen U) : IsOpen {y | Eligible U y} := by
  have im : IsOpen {y : Fin a → ℂ | Upper y} := by
    simp only [Upper,setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)
  have inj : IsOpen {y : Fin a → ℂ | Function.Injective y} := by
    have eq : {y : Fin a → ℂ | Function.Injective y} =
        ⋂ (i : Fin a) (j : Fin a) (_ : i ≠ j), {y | y i ≠ y j} := by
      ext y
      simp only [Set.mem_iInter,Set.mem_setOf_eq]
      exact ⟨fun h _ _ ne => h.ne ne,fun h i j e => by_contra fun ne => h i j ne e⟩
    rw [eq]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  exact op.inter (im.inter inj)

/-- Nodes, magnitudes and exponents may all move. -/
theorem persist_sample (op : IsOpen U) (S : Finset (Fin a → ℂ))
    (ok : ∀ y ∈ S, Eligible U y ∧ system d c r y = 0 ∧
      Function.Bijective (fderiv ℝ (system d c r) y)) :
    ∀ᶠ p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin a → ℝ) in 𝓝 (d,c,r),
      ∃ T : Finset (Fin a → ℂ), T.card = S.card ∧
        ∀ y ∈ T, Eligible U y ∧ system p.1 p.2.1 p.2.2 y = 0 ∧
          Function.Bijective (fderiv ℝ (system p.1 p.2.1 p.2.2) y) := by
  let F := fun p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin a → ℝ) => system p.1 p.2.1 p.2.2
  obtain ⟨V,hv,sep⟩ := S.finite_toSet.t2_separation
  have branches (z) (mem : z ∈ S) :
      ∀ᶠ p in 𝓝 (d,c,r), ∃ w ∈ V z, Eligible U w ∧ F p w = 0 ∧
        Function.Bijective (fderiv ℝ (F p) w) := by
    obtain ⟨good,eq,bij⟩ := ok z mem
    have smooth : ContDiffAt ℝ 1 (Function.uncurry F) ((d,c,r),z) :=
      smooth_family contDiffAt_fst.fst contDiffAt_fst.snd.fst contDiffAt_fst.snd.snd
        contDiffAt_snd (good.2.1.noPole d)
    obtain ⟨g,base,cont,reg,_⟩ := Electrostatics.JetPersistence.persistence_unique_at
      smooth eq bij
    have close : ∀ᶠ p in 𝓝 (d,c,r), g p ∈ V z ∩ {w | Eligible U w} :=
      cont.eventually (((hv z).2.inter (Eligible.open_set op)).mem_nhds
        (by rw [base]; exact ⟨(hv z).1,good⟩))
    filter_upwards [close,reg] with p near hit
    exact ⟨g p,near.1,near.2,hit⟩
  filter_upwards [(eventually_all_finset S).mpr branches] with p h
  choose! g hg using h
  have inj : InjOn g (↑S : Set (Fin a → ℂ)) := by
    intro x hx z hz same
    exact by_contra fun ne => Set.disjoint_left.mp (sep hx hz ne)
      (hg x hx).1 (same.symm ▸ (hg z hz).1)
  refine ⟨S.image g,card_image_of_injOn inj,?_⟩
  intro w hw
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
  exact (hg z hz).2

end
end Max.Hypotheses.PolyMax.Projective.Moments
