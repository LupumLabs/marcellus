import Max.Hypotheses.PolyMax.Projective.Sharp.Center
import Max.Hypotheses.PolyMax.Projective.Sharp.Persist

/-! # Attaining the full count near one upper slot -/

namespace Max.Hypotheses.PolyMax.Projective.Moments

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Metric
open scoped Classical

variable {n a : ℕ} {t c v : Fin (n+1) → ℝ} {u : ℂ} {r : Fin a → ℝ}
  {U : Set (Fin a → ℂ)}

theorem signs_near (h : ∀ j, 0 < c j * v j) :
    ∀ᶠ v' in 𝓝 v, ∀ j, 0 < c j * v' j :=
  eventually_all.mpr fun j =>
    (continuous_const.mul (continuous_apply j)).continuousAt.eventually (lt_mem_nhds (h j))

/-- Even with different exponents, the full falling factorial can be
attained by distinct, regular, upper tuples in a single small ball. -/
theorem attain (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (hu : 0 < u.im)
    (near : U ∈ 𝓝 (fun _ => u)) (hr : ∀ i, 0 ≤ r i) :
    ∃ v : Fin (n+1) → ℝ, (∀ j, 0 < c j * v j) ∧
      ∃ S : Finset (Fin a → ℂ), a.factorial * (budget c).choose a ≤ S.card ∧
        ∀ y ∈ S, Eligible U y ∧ system (offsets t) v r y = 0 ∧
          Function.Bijective (fderiv ℝ (system (offsets t) v r) y) := by
  have self (j) := mul_self_pos.mpr (nz j)
  by_cases ha : a = 0
  · subst a
    refine ⟨c,self,{fun _ => u},by simp,?_⟩
    intro y hy
    obtain rfl := Finset.mem_singleton.mp hy
    exact ⟨⟨mem_of_mem_nhds near,fun _ => hu,fun _ _ _ => Subsingleton.elim _ _⟩,
      Subsingleton.elim _ _,fun _ _ _ => Subsingleton.elim _ _,fun x => ⟨x,Subsingleton.elim _ _⟩⟩
  by_cases pos : 0 < budget c
  swap
  · have lt : budget c < a := by omega
    exact ⟨c,self,∅,by simp [Nat.choose_eq_zero_of_lt lt],by simp⟩
  let z : Fin a → ℂ := fun _ => u
  have up : Upper z := fun _ => hu
  obtain ⟨v,same,root,order⟩ := concentrate ht nz hu pos r
  have nv (j) := right_ne_zero_of_mul (same j).ne'
  have hd := offsets_strict ht
  have op : IsOpen {y : Fin a → ℂ | Upper y} := by
    simp only [Upper,setOf_forall]
    exact isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (by fun_prop)
  obtain ⟨R,hR,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem near (op.mem_nhds up))
  obtain ⟨δ,split,hδ⟩ := ((Perturb.injective_window hd.injective ⟨0,nv 0⟩ hr
    (up.noPole (offsets t)) root).and
      (show ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 R from Ioo_mem_nhdsGT hR)).exists
  obtain ⟨v',⟨good,_⟩,same',count⟩ :=
    ((frequently_regular hd.injective (offsets_zero t) nv hr).and_eventually
      ((signs_near same).and split)).exists
  obtain ⟨S,fiber⟩ := good.fiber
  refine ⟨v',same',(window S z δ).filter Function.Injective,?_,?_⟩
  · rw [count good S fiber,constant_count]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ order)
  intro y hy
  obtain ⟨inS,inj⟩ := mem_filter.mp hy
  obtain ⟨hit,close⟩ := mem_filter.mp inS
  obtain ⟨inU,upper⟩ := sub (ball_subset_ball hδ.2.le close)
  obtain ⟨hn,eq⟩ := (fiber.mem y).mp hit
  exact ⟨⟨inU,upper,inj⟩,eq,(system_regular_iff hr hn eq).mpr (fiber.simple _ hit)⟩

end
end Max.Hypotheses.PolyMax.Projective.Moments
