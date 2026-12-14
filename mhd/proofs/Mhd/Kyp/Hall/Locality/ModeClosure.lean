import Mhd.Kyp.Hall.Locality.ModalDefs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boundary behavior of strict modal trials

The storage window bounds every entry of a symmetric trial. On this compact
set a violation of weak feasibility persists uniformly in the rate. Likewise,
a strict trial stays strict nearby by compactness of the unit sphere.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Matrix Filter Topology

variable {s l : ℝ} {U : Matrix (Fin 4) (Fin 4) ℝ}

private theorem entry_bound (h : ModeTrial s l U) (i j : Fin 4) :
    U i j ∈ Set.Icc (-2:ℝ) 2 := by
  have b (x : Fin 4 → ℝ) : 0 ≤ x ⬝ᵥ (U *ᵥ x) ∧ x ⬝ᵥ (U *ᵥ x) ≤ 2*(x ⬝ᵥ x) := by
    by_cases hx : x = 0
    · simp [hx]
    have hn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun a _ => mul_self_nonneg _
    exact ⟨le_trans (by linarith) (h.bounds x hx).1.le,(h.bounds x hx).2.le⟩
  let e (k : Fin 4) : Fin 4 → ℝ := Pi.single k 1
  have hp := b (e i + e j)
  have hm := b (e i - e j)
  have hd (k : Fin 4) : e k ⬝ᵥ e k = 1 := by simp [e]
  have he (a b : Fin 4) : e a ⬝ᵥ (U *ᵥ e b) = U a b := by simp [e]
  simp only [mulVec_add,mulVec_sub,add_dotProduct,sub_dotProduct,dotProduct_add,
    dotProduct_sub,hd,he,h.symmetric.apply i j] at hp hm
  constructor <;> linarith only [hp.1,hp.2,hm.1,hm.2]

private theorem performance_continuous {X : Type*} [TopologicalSpace X]
    {L : X → ℝ} {V : X → Matrix (Fin 4) (Fin 4) ℝ} {v : X → Fin 4 → ℝ}
    (hL : Continuous L) (hV : Continuous V) (hv : Continuous v) (s : ℝ) :
    Continuous fun t => modePerformance s (L t) (V t) (v t) := by
  have hg : Continuous fun t => modeG s (v t) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [modeG,Matrix.cons_val] <;> fun_prop
  unfold modePerformance
  fun_prop

/-- A weak symmetric witness exists at a limit approached by strict trials
from above. The storage matrix may vary with the approximating rate. -/
theorem mode_closure (h : ∀ L : ℝ, l < L → ∃ U, ModeTrial s L U) :
    ∃ U : Matrix (Fin 4) (Fin 4) ℝ, U.IsSymm ∧ ∀ x, 0 ≤ modePerformance s l U x := by
  let K := (Set.Icc (-2:ℝ) 2).matrix ∩ {U : Matrix (Fin 4) (Fin 4) ℝ | U.IsSymm}
  have hc : IsCompact K := isCompact_Icc.matrix.inter_right
    (isClosed_eq continuous_id.matrix_transpose continuous_id)
  by_contra! hn
  have bad : ∀ᶠ L in 𝓝 l, ∀ U ∈ K, ∃ x, modePerformance s L U x < 0 := by
    apply hc.eventually_forall_of_forall_eventually
    intro V hV
    obtain ⟨x,hx⟩ := hn V hV.2
    have ht : Continuous fun z : ℝ × Matrix (Fin 4) (Fin 4) ℝ =>
        modePerformance s z.1 z.2 x :=
      performance_continuous continuous_fst continuous_snd continuous_const s
    exact (ht.continuousAt.eventually (gt_mem_nhds hx)).mono fun _ hz => ⟨x,hz⟩
  obtain ⟨L,hl,hL⟩ := ((eventually_mem_nhdsWithin :
    ∀ᶠ L in 𝓝[>] l, L ∈ Set.Ioi l).and (bad.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨V,hV⟩ := h L hl
  obtain ⟨x,hx⟩ := hL V ⟨entry_bound hV,hV.symmetric⟩
  by_cases hz : x = 0
  · simp [hz,modePerformance] at hx
  exact (hV.strict x hz).asymm hx

private theorem performance_smul (s l a : ℝ) (U : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    modePerformance s l U (a • x) = a^2 * modePerformance s l U x := by
  have e : modeG s (a • x) = a • modeG s x := by
    funext i
    fin_cases i <;> simp [modeG,Matrix.cons_val] <;> ring
  rw [modePerformance,modePerformance,e,mulVec_smul,smul_dotProduct,dotProduct_smul]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

/-- Strict feasibility is open in the rate even with the same trial matrix. -/
theorem mode_open (h : ∀ x, x ≠ 0 → 0 < modePerformance s l U x) :
    ∀ᶠ L : ℝ in 𝓝 l, ∀ x, x ≠ 0 → 0 < modePerformance s L U x := by
  have good : ∀ᶠ L in 𝓝 l, ∀ x ∈ Metric.sphere (0 : Fin 4 → ℝ) 1,
      0 < modePerformance s L U x := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro x hx
    have hn : x ≠ 0 := by rintro rfl; simp at hx
    have ht : Continuous fun z : ℝ × (Fin 4 → ℝ) => modePerformance s z.1 U z.2 :=
      performance_continuous continuous_fst continuous_const continuous_snd s
    exact ht.continuousAt.eventually (lt_mem_nhds (h x hn))
  filter_upwards [good] with L hL
  intro x hx
  have hp := hL (‖x‖⁻¹ • x) (by simp [norm_smul,hx])
  rw [performance_smul] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

end
end Mhd.Kyp.Hall.Model.Cycle
