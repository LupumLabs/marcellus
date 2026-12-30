import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedChart

/-! # Two incoming components fill both sides of the shifted line

At every sufficiently small positive radius each component meets
the sphere in the new coordinates. Distinct components cannot occupy
the same side. This works without a quadratic fold assumption.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCrossings

open Electrostatics Level RayChart RayEnd RayCapacity RayTransverse RayDirection
open JointMixedSlope
open Set Filter Topology Metric
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c x : Space} {R : ℝ}
  {e : OpenPartialHomeomorph Space Space} {L : Space →L[ℝ] ℝ}
  {a b : locus p q (path c R)} {s : ℝ}

def covers (e : OpenPartialHomeomorph Space Space) (x : Space)
    (a : locus p q (path c R)) (s : ℝ) :=
  ∃ z ∈ connectedComponent a, point z ∈ e.source ∧ e (point z) = axis e x c s

theorem exclusive (hc : c ≠ 0) (hr : 0 < R) (time : RayChart.time a = RayChart.time b)
    (ha : covers e x a s) (hb : covers e x b s) : a = b := by
  obtain ⟨u,hu,iu,eu⟩ := ha
  obtain ⟨v,hv,iv,ev⟩ := hb
  have eq := RayCapacity.same (line hc hr) (e.injOn iu iv (eu.trans ev.symm))
  exact same_start (line hc hr).cont time hu (eq.symm ▸ hv)

theorem either (hc : c ≠ 0) (hr : 0 < R) (hx : x ∈ e.source)
    (form : ∀ y, e y = shift p q c L y) (hit : Reaches a 1 x) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), covers e x a t ∨ covers e x a (-t) := by
  have tend : Tendsto (fun t : ℝ => |t| * ‖c‖) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h : Continuous (fun t : ℝ => |t| * ‖c‖) := by fun_prop
      simpa using (h.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos (abs_pos.mpr (show t ≠ 0 from ht)) (norm_pos_iff.mpr hc)
  filter_upwards [tend.eventually (cross (line hc hr).cont hit hx form)] with t ht
  obtain ⟨z,hz,inside,radius⟩ := ht
  obtain ⟨r,eq⟩ := coordinate (line hc hr) z L
  have center : e x = (R + L x) • c := by rw [form,shift,hit.2.1,final,add_smul]
  rw [form (point z),eq,center,dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs] at radius
  have abs := mul_right_cancel₀ (norm_ne_zero_iff.mpr hc) radius
  have reach (w : ℝ) (hw : r - (R + L x) = w) : covers e x a w := by
    refine ⟨z,hz,inside,?_⟩
    rw [axis,form (point z),eq,center,← add_smul]
    exact congrArg (fun d : ℝ => d • c) (by linarith only [hw])
  exact (abs_eq_abs.mp abs).imp (reach t) (reach (-t))

theorem both (hc : c ≠ 0) (hr : 0 < R) (hx : x ∈ e.source)
    (form : ∀ y, e y = shift p q c L y) (ha : Reaches a 1 x) (hb : Reaches b 1 x)
    (same : time a = time b) (ne : a ≠ b) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), covers e x a t ∨ covers e x b t := by
  filter_upwards [either hc hr hx form ha,either hc hr hx form hb] with t u v
  exact u.elim Or.inl fun ua => v.elim Or.inr fun vb =>
    False.elim (ne (exclusive hc hr same ua vb))

theorem below (hc : c ≠ 0) (hr : 0 < R) (form : ∀ y, e y = shift p q c L y)
    (hit : Reaches a 1 x) (cov : covers e x a s) : height e x c L s ≤ 0 := by
  obtain ⟨z,_,inside,eq⟩ := cov
  have pos : (time z : ℝ) ≤ 1 := (time z).property.2
  have same := eq
  rw [axis,form,form,shift,shift,(reg z).value,hit.2.1,final,path,
    ← add_smul,← add_smul,← add_smul] at same
  have t := (smul_left_injective ℝ hc) same
  rw [height,← eq,e.left_inv inside]
  linarith only [t,mul_le_mul_of_nonneg_right pos hr.le]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCrossings
