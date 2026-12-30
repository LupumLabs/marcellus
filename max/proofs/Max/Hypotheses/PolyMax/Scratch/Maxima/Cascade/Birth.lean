import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Types

/-! # Transferring signs from the model to the physical potential

At every sufficiently small positive scale the two strict sign tests
produce a planar maximum and a new saddle. A third test applies when
the model displacement has nonzero normal coordinate. It gives an
off-plane crest on that prescribed side, with weight exactly zero.
Each conclusion can be localized in any neighborhood of the original root.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Birth

open Electrostatics Challenge Filter Topology Offplane Scale Limit Types Split
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {s a z : Space} {c t : ℝ}
variable {v : Space} {U : Set Space}

theorem level (plane : ∀ i, ⟪v,p i⟫ = 0) (base : ⟪v,s⟫ = 0) (axis : ⟪v,a⟫ = 0) (t : ℝ) :
    ∀ i, ⟪v,Scale.insert p s a t i⟫ = 0 := by
  intro i
  cases i using Fin.cases with
  | zero => simp [Scale.insert, point, inner_add_right, real_inner_smul_right, base, axis]
  | succ i => exact plane i

theorem maximum (unit : ‖v‖ = 1) (plane : ∀ i, ⟪v,p i⟫ = 0)
    (base : ⟪v,s⟫ = 0) (axis : ⟪v,a⟫ = 0) (root : Equilibrium p q s)
    (off : z ≠ a) (hit : model (linear p q s) a c z = 0)
    (hm : weightSum (mass p q s) a c z < 0)
    (hd : (slope (linear p q s) a c z).det < 0) (openU : U ∈ 𝓝 s) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ x ∈ U, Peak.Maximum (Scale.insert p s a t) (load q c t) v 0 x := by
  let P (t : ℝ) (w : Space) := point s t w ∈ U ∧
    mass (Scale.insert p s a t) (load q c t) (point s t w) < 0 ∧
    (linear (Scale.insert p s a t) (load q c t) (point s t w)).det < 0
  have h : ∀ᶠ d in near z, P d.1 d.2 :=
    ((location s z).eventually openU).and
      (((weights off root.1 q c).eventually (gt_mem_nhds hm)).and
        ((det off root.1 q c).eventually (gt_mem_nhds hd)))
  filter_upwards [persist (P := P) root off hit hd.ne h] with t yes
  obtain ⟨w,⟨mem,m,d⟩,r⟩ := yes
  exact ⟨_,mem,(maximum_iff unit (level plane base axis t)).mpr ⟨r,m,d⟩⟩

theorem saddle (root : Equilibrium p q s) (off : z ≠ a) (hit : model (linear p q s) a c z = 0)
    (h : Small (weightSum (mass p q s) a c z) (slope (linear p q s) a c z).det)
    (openU : U ∈ 𝓝 s) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ x ∈ U, Saddle (Scale.insert p s a t) (load q c t) x := by
  let P (t : ℝ) (w : Space) := point s t w ∈ U ∧
    Small (mass (Scale.insert p s a t) (load q c t) (point s t w))
      (linear (Scale.insert p s a t) (load q c t) (point s t w)).det
  have want : ∀ᶠ d in near z, P d.1 d.2 :=
    ((location s z).eventually openU).and
      (near_small (weights off root.1 q c) (det off root.1 q c) h)
  filter_upwards [persist (P := P) root off hit h.2.1.ne' want] with t yes
  obtain ⟨w,⟨mem,small⟩,r⟩ := yes
  exact ⟨_,mem,r,small⟩

/-- This test uses a prescribed normal vector. Reversing it gives the other side. -/
theorem spatial (plane : ∀ i, ⟪v,p i⟫ = 0) (base : ⟪v,s⟫ = 0)
    (axis : ⟪v,a⟫ = 0) (root : Equilibrium p q s) (off : z ≠ a)
    (hit : model (linear p q s) a c z = 0) (sign : 0 < ⟪v,z⟫)
    (hd : (slope (linear p q s) a c z).det < 0) (openU : U ∈ 𝓝 s) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ x ∈ U, 0 < ⟪v,x⟫ ∧ Crest (Scale.insert p s a t) (load q c t) x := by
  let P (t : ℝ) (w : Space) := point s t w ∈ U ∧ 0 < ⟪v,w⟫ ∧
    (linear (Scale.insert p s a t) (load q c t) (point s t w)).det < 0
  have cont : ContinuousAt (fun w => ⟪v,w⟫) z := by fun_prop
  have h : ∀ᶠ d in near z, P d.1 d.2 :=
    ((location s z).eventually openU).and
      ((tendsto_snd.eventually (cont.eventually (lt_mem_nhds sign))).and
        ((det off root.1 q c).eventually (gt_mem_nhds hd)))
  filter_upwards [self_mem_nhdsWithin,persist (P := P) root off hit hd.ne h] with t ht yes
  obtain ⟨w,⟨mem,sw,d⟩,r⟩ := yes
  have pos : 0 < ⟪v,point s t w⟫ := by
    rw [point, inner_add_right, base, zero_add, real_inner_smul_right]
    exact mul_pos ht sw
  exact ⟨_,mem,pos,of_spatial (level plane base axis t) pos.ne' r d⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Birth
