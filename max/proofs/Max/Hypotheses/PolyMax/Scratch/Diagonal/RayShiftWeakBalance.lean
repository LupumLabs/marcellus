import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyRecord
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftSigned
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesTransport

/-! # One small residual charge vector on a whole neighborhood of a split

Merge the second member of an opposite pair onto the first. The
residual vector is small compared with either charge for a large
split amplitude. This is imposed before perturbing the coincident sites.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftWeakBalance

open Electrostatics Challenge Record Filter Topology RaySignedPlan
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {q : Fin n → ℝ} {δ : ℝ} {i j : Fin n}

def rest (q : Fin n → ℝ) (i j k : Fin n) : ℝ :=
  if k = i then q i + q j else if k = j then 0 else q k

def edge (q : Fin n → ℝ) (i j : Fin n) : Plan n 1 :=
  ⟨fun _ => j,fun _ => i,fun _ => q j⟩

def Small (δ : ℝ) (q : Fin n → ℝ) (i j : Fin n) :=
  ∀ k, |rest q i j k| < δ * |q i|

theorem add_eq (q : Fin n → ℝ) (ne : i ≠ j) :
    add (rest q i j) (edge q i j) = q := by
  funext k
  by_cases a : k = i
  · simp [edge,add,rest,a,ne]
  by_cases b : k = j
  · simp [edge,add,rest,b,Ne.symm ne]
  simp [edge,add,rest,a,b]

theorem nearby (h : Small δ q i j) : ∀ᶠ q' in 𝓝 q, Small δ q' i j := by
  refine eventually_all.mpr fun k => ?_
  have ct : Continuous (fun a : Fin n → ℝ => |rest a i j k|) := by
    unfold rest
    split_ifs <;> fun_prop
  exact ct.continuousAt.eventually_lt (show Continuous (fun a : Fin n → ℝ =>
    δ * |a i|) by fun_prop).continuousAt (h k)

theorem normalize {t : ℝ} (pos : 0 < t) (h : Small δ (t⁻¹ • q) i j) : Small δ q i j := by
  intro k
  have eq : rest (t⁻¹ • q) i j k = t⁻¹ * rest q i j k := by
    simp only [rest,Pi.smul_apply,smul_eq_mul]
    split_ifs <;> ring
  have h' := h k
  rw [eq,Pi.smul_apply,smul_eq_mul,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr pos),
    mul_left_comm] at h'
  exact (mul_lt_mul_iff_right₀ (inv_pos.mpr pos)).mp h'

theorem limit (q : Fin n → ℝ) (i : Fin n) :
    Tendsto (fun t : ℝ => t⁻¹ • split q i t) atTop (𝓝 (balanced i)) := by
  let r := (Fin.cons 0 q : Fin (n+1) → ℝ)
  have h : Tendsto (fun t : ℝ => t⁻¹ • r + balanced i) atTop (𝓝 ((0:ℝ) • r + balanced i)) :=
    (tendsto_inv_atTop_zero.smul tendsto_const_nhds).add tendsto_const_nhds
  simp only [zero_smul,zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [split,smul_add,inv_smul_smul₀ ht.ne']

theorem balanced_small (hp : 0 < δ) (i : Fin n) :
    Small δ (balanced i) 0 i.succ ∧ Small δ (balanced i) i.succ 0 := by
  constructor <;> intro k <;> unfold rest <;> split_ifs with a b <;>
    simp_all [balanced,Ne.symm i.succ_ne_zero]

theorem eventual (hp : 0 < δ) (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) :
    ∀ᶠ t in atTop, ∀ᶠ a in 𝓝 (SignSpread.CancelSplit.add (p,q) i t),
      Small δ a.2 0 i.succ ∧ Small δ a.2 i.succ 0 := by
  obtain ⟨l,r⟩ := balanced_small hp i
  filter_upwards [(limit q i).eventually ((nearby l).and (nearby r)),
    eventually_gt_atTop (0:ℝ)] with t hs tp
  have ct : Tendsto Prod.snd (𝓝 (SignSpread.CancelSplit.add (p,q) i t))
      (𝓝 (split q i t)) := continuousAt_snd
  exact ct.eventually ((nearby (normalize tp hs.1)).and (nearby (normalize tp hs.2)))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftWeakBalance
