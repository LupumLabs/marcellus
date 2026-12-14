import Mhd.Kyp.Hall.Locality.DefectFrontierKernel
import Mathlib.Topology.Instances.Matrix

/-!
# One perturbation for all contact directions

On a compact set a continuous correction strictly positive at each zero of
a nonnegative form improves that form for all sufficiently small positive
steps. Apply this twice, starting with contacts where the velocity in
the last channel vanishes.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.DefectFrontier
noncomputable section

open Matrix Mhd.HallCycle Filter Topology

theorem perturb {X : Type*} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    {f : X → ℝ} {g : ℝ × X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ K, 0 ≤ f x) (hz : ∀ x ∈ K, f x = 0 → 0 < g (0,x)) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ K, 0 < f x + t * g (t,x) := by
  have good : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ K, 0 < f x + t * g (t,x) ∨ 0 < g (t,x) := by
    apply hk.eventually_forall_of_forall_eventually
    intro x hx
    rcases (h x hx).eq_or_lt with he|hp
    · exact (hg.continuousAt.eventually (lt_mem_nhds (hz x hx he.symm))).mono
        fun _ hu => Or.inr hu
    have hc : Continuous fun z : ℝ × X => f z.2 + z.1 * g z := by fun_prop
    have hp' : 0 < f x + (0:ℝ) * g (0,x) := by simpa
    exact (hc.continuousAt.eventually (lt_mem_nhds hp')).mono fun _ hu => Or.inl hu
  obtain ⟨t,ht,hu⟩ := ((eventually_mem_nhdsWithin :
    ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioi 0).and (good.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨t,ht,fun x hx => (hu x hx).elim id
    (fun hg' => add_pos_of_nonneg_of_pos (h x hx) (mul_pos ht hg'))⟩

variable {m R : ℕ} {p : Prop} {B : Storage m}

def unitLive (m : ℕ) := Metric.sphere (0 : State m) 1 ∩ (liveSpace m : Set (State m))

theorem compact_unit (m : ℕ) : IsCompact (unitLive m) :=
  (isCompact_sphere _ _).inter_right (liveSpace m).closed_of_finiteDimensional

theorem nonzero {x : State m} (hx : x ∈ unitLive m) : x ≠ 0 := by
  have := hx.1
  rintro rfl
  simp at this

variable [NeZero (2*m)] {c l : ℝ}

private theorem gain_cont (c : ℝ) (A : Storage m) : Continuous (gain c A) := by
  unfold gain
  simp only [← act]
  fun_prop

private theorem improve {K : Set (State m)} {A D : Storage m}
    (hk : IsCompact K) (ha : Local p R A) (hd : Local p R D)
    (h : ∀ x ∈ K, 0 ≤ gain c A x)
    (hz : ∀ x ∈ K, gain c A x = 0 → 0 < gain c D x) :
    ∃ U, Local p R U ∧ ∀ x ∈ K, 0 < gain c U x := by
  obtain ⟨t,_,ht⟩ := perturb hk (gain_cont c A)
    ((gain_cont c D).comp (continuous_snd (X := ℝ))) h hz
  refine ⟨_,ha.add (hd.scale t),fun x hx => ?_⟩
  simpa only [gain,add_mulVec,smul_mulVec,add_dotProduct,smul_dotProduct,smul_eq_mul,
    Function.comp_apply] using ht x hx

/-- A single local direction improves every affine contact on the live sphere. -/
theorem direction (hm : 3 ≤ m) (hb : Local p R B) (hw : Weak c l B) :
    ∃ D, Local p R D ∧ ∀ x ∈ unitLive m, quad (residual c l B) x = 0 → 0 < gain c D x := by
  let K := unitLive m ∩ {x | quad (residual c l B) x = 0}
  have hk : IsCompact K := (compact_unit m).inter_right
    (isClosed_eq (show Continuous (quad (residual c l B)) by unfold quad; fun_prop)
      continuous_const)
  let T := tilt l B
  let F := K ∩ {x | gain c T x = 0}
  have hf : IsCompact F := hk.inter_right (isClosed_eq (gain_cont c T) continuous_const)
  have hv (x) (hx : x ∈ F) : energy x 3 = 0 := by
    have he : gain c (tilt l B) x = 0 := hx.2
    rw [first_gain hb hw hx.1.1.2 hx.1.2] at he
    linarith
  have ht := local_turn (m := m) (p := p) (positive_radius hm hb.radius hw) c
  have e (x : State m) (k : Fin 4) : 0 ≤ energy x k :=
    Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_self_nonneg (channel x k i)
  obtain ⟨U,hU,hu⟩ := improve (c := c) hf ht (hb.scale l) (by
    intro x hx
    rw [second_gain (hv x hx)]
    exact e _ _) (by
    intro x hx he
    rw [second_gain (hv x hx)] at he
    rw [gain,smul_mulVec,smul_dotProduct,smul_eq_mul]
    exact final_gain hm hb.symm hx.1.1.2 (nonzero hx.1.1) hx.1.2 (hv x hx) he)
  obtain ⟨D,hd,h⟩ := improve (c := c) hk (hb.tilt l) hU (by
    intro x hx
    rw [first_gain hb hw hx.1.2 hx.2]
    exact mul_nonneg (by norm_num) (e _ _)) (fun x hx he => hu x ⟨hx,he⟩)
  exact ⟨D,hd,fun x hx he => h x ⟨hx,he⟩⟩

end
end Mhd.Kyp.Hall.Model.Cycle.DefectFrontier
