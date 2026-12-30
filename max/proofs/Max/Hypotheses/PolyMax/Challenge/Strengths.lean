import Max.Hypotheses.PolyMax.OneSite
import Max.Hypotheses.PolyMax.Persistence

/-! # Avoiding bounded integer relations among the charges

The bound on the coefficients may be chosen before the perturbation.
There is no corresponding upper bound on the perturbed heights.
-/

namespace Max.Hypotheses.PolyMax.Challenge

open Electrostatics Set
open Filter Topology MeasureTheory

set_option autoImplicit false
noncomputable section

variable {n m h : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

/-- All sums with coefficients in 0,…,h are distinct. -/
def DistinctSums (h : ℕ) (q : Fin n → ℝ) : Prop :=
  Function.Injective fun k : Fin n → Fin (h+1) => ∑ i, (k i).val * q i

namespace DistinctSums

theorem mass (d : DistinctSums h q) (hh : 0 < h) (hn : 0 < n) : ∑ i, q i ≠ 0 := by
  intro e
  have eq : (fun _ : Fin n => (⟨1, by omega⟩ : Fin (h+1))) = fun _ => 0 :=
    d (by simpa using e)
  exact one_ne_zero (congrArg Fin.val (congrFun eq ⟨0,hn⟩))

theorem smul (d : DistinctSums h q) {t : ℝ} (ht : t ≠ 0) : DistinctSums h (t • q) := by
  intro a b eq
  apply d
  apply mul_left_cancel₀ ht
  simpa only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm] using eq

private def functional (k : Fin n → Fin (h+1)) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, ((k i).val : ℝ) • LinearMap.proj i

private theorem eval (k : Fin n → Fin (h+1)) (q : Fin n → ℝ) :
    functional k q = ∑ i, (k i).val * q i := by
  simp [functional, LinearMap.sum_apply]

private theorem dense (n h : ℕ) : Dense {q : Fin n → ℝ | DistinctSums h q} := by
  have avoid (a b : Fin n → Fin (h+1)) :
      ∀ᵐ r : Fin n → ℝ ∂volume, functional a r = functional b r → a = b := by
    by_cases eq : a = b
    · exact Eventually.of_forall fun _ _ => eq
    let L := functional a - functional b
    have proper : L.ker ≠ ⊤ := by
      intro e
      apply eq
      funext i
      have zero : L (Pi.single i 1) = 0 := LinearMap.mem_ker.mp (e ▸ Submodule.mem_top)
      simp [L,eval,Pi.single_apply,sub_eq_zero] at zero
      exact Fin.ext zero
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (Measure.addHaar_submodule volume _ proper)] with r hr e
    exact (hr (LinearMap.mem_ker.mpr (sub_eq_zero.mpr e))).elim
  apply Measure.dense_of_ae (μ := volume)
  filter_upwards [ae_all_iff.mpr (fun a => ae_all_iff.mpr (avoid a))] with r hr
  intro a b e
  exact hr a b (by simpa only [eval] using e)

theorem frequently_rational (q : Fin n → ℝ) (h : ℕ) :
    ∃ᶠ r in 𝓝 q, DistinctSums h r ∧ ∃ w : Fin n → ℚ, (fun i => (w i : ℝ)) = r := by
  have op : IsOpen {r : Fin n → ℝ | DistinctSums h r} := by
    rw [isOpen_iff_mem_nhds]
    exact fun _ d => eventually_injective_family
      (g := fun k : Fin n → Fin (h+1) => fun r : Fin n → ℝ => ∑ i, (k i).val * r i)
      (fun _ => by apply Continuous.continuousAt; fun_prop) d
  have rat : DenseRange (fun w : Fin n → ℚ => fun i => (w i : ℝ)) :=
    DenseRange.piMap (f := fun _ : Fin n => ((↑) : ℚ → ℝ)) fun _ => Rat.denseRange_cast
  exact mem_closure_iff_frequently.mp (((dense n h).inter_of_isOpen_left rat op) q)

end DistinctSums

/-- First split isolated roots, then retain a regular family while varying strengths. -/
theorem rational_charges (h : ℕ) (hn : 0 < n) (hp : Function.Injective p)
    (nz : ∀ i, q i ≠ 0) (a : Fin m ↪ isolatedLocus p q) :
    ∃ (b : Fin n → Space) (r : Fin n → ℝ), Function.Injective b ∧
      (∀ i, 0 < r i * q i) ∧ DistinctSums h r ∧
      (∃ w : Fin n → ℚ, (fun i => (w i : ℝ)) = r) ∧
      Nonempty (Fin m ↪ isolatedLocus b r) := by
  obtain ⟨b,hb,_,_,x,hx,reg⟩ := oneSiteRegularization p q hp nz ⟨0,hn⟩ 1 zero_lt_one
  have fix : ContinuousAt (fun r => (b,r)) q := continuousAt_const.prodMk continuousAt_id
  have good := fix.eventually (regular_persistence hb nz (hx.comp a.injective) (fun j => reg (a j)))
  obtain ⟨r,⟨sums,rat⟩,_,sign,y,hy,hr⟩ :=
    ((DistinctSums.frequently_rational q h).and_eventually good).exists
  have sub (i) : y i ∈ isolatedLocus b r :=
    ⟨(hr i).1, (hr i).isolated.mono fun _ f e => f e.2⟩
  exact ⟨b,r,hb,sign,sums,rat,⟨⟨fun i => ⟨y i, sub i⟩,
    fun _ _ e => hy (congrArg Subtype.val e)⟩⟩⟩

end
end Max.Hypotheses.PolyMax.Challenge
