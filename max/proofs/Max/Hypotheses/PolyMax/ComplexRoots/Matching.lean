import Max.Hypotheses.PolyMax.ComplexRoots.Schwarz
import Max.Hypotheses.PolyMax.ComplexRoots.Peak

/-! # Finding a nearby projected value in a maximal fiber -/

namespace Max.Hypotheses.PolyMax.ComplexRoots.Bounded

open Filter Topology Set

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

variable {A ι : Type} [Fintype ι] {F : A → Vec ι → Vec ι}
  {D : ℕ} {h : Bounded F D} {u : ℂ → A} {f : Vec ι → ℂ} {z : Vec ι} {R : ℝ}

private theorem analytic_product (pol : Pencil (F ∘ u))
    (an : ∀ t w, Simple (F (u t)) w → AnalyticAt ℂ f w)
    {t : ℂ} (ht : u t ∈ h.good) :
    AnalyticAt ℂ (fun v => ∏ w ∈ h.fiber (u v), f w) t := by
  let J := h.fiber (u t)
  have sol (j : J) : Simple (F (u t)) j.val := h.mem.mp j.property
  obtain ⟨g,base,dg,moving⟩ := pol.branches Subtype.val_injective sol
  have each (j : J) : AnalyticAt ℂ (fun v => f (g j v)) t :=
    (an t _ (by rw [base]; exact sol j)).comp (dg j)
  refine (analyticAt_fun_prod univ (fun j _ => each j)).congr ?_
  filter_upwards [moving] with v hv
  change (∏ j, f (g j v)) = ∏ w ∈ h.fiber (u v), f w
  rw [← (complete (b := u v) ht hv.1 hv.2).2,prod_image hv.1.injOn]

/-- The initial lift only has to be simple. The other sheets can collide
or disappear there. Only the reference fiber at one must be maximal. -/
theorem product_decay (pol : Pencil (F ∘ u)) (big : 1 < R)
    (ref : u 1 ∈ h.good) (root : Simple (F (u 0)) z)
    (an : ∀ t w, Simple (F (u t)) w → AnalyticAt ℂ f w)
    (bound : ∀ t : ℂ, ‖t‖ < R → ∀ w, Simple (F (u t)) w → ‖f w‖ ≤ 1)
    (zero : f z = 0) : ‖∏ w ∈ h.fiber (u 1), f w‖ ≤ 1/R := by
  let g := fun t : ℂ => ∏ w ∈ h.fiber (u t), f w
  have regular : ∀ᶠ t in cofinite, AnalyticAt ℂ g t :=
    (generic ref pol).mono fun _ ht => analytic_product pol an ht
  have le (t : ℂ) (ht : ‖t‖ < R) : ‖g t‖ ≤ 1 := by
    unfold g
    rw [norm_prod]
    exact prod_le_one (fun _ _ => norm_nonneg _) (fun w hw => bound _ ht w (h.mem.mp hw))
  apply Removal.punctured_schwarz big (regular.mono fun _ ht _ => ht) le _ (analytic_product pol an ref).continuousAt
  obtain ⟨b,base,db,sol⟩ := pol.branch root
  have close : Tendsto (fun t => ‖f (b t)‖) (𝓝 (0:ℂ)) (𝓝 0) := by
    have cont := ((an 0 _ (by rw [base]; exact root)).comp db).continuousAt.norm
    simpa only [ContinuousAt,Function.comp_def,base,zero,norm_zero] using cont
  refine (tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ close)).mono_left
      nhdsWithin_le_nhds
  filter_upwards [sol,continuous_norm.continuousAt.eventually
    (gt_mem_nhds (show ‖(0:ℂ)‖ < R by simpa using zero_lt_one.trans big))] with t ht small
  have mem : b t ∈ h.fiber (u t) := h.mem.mpr ht
  change ‖∏ w ∈ h.fiber (u t), f w‖ ≤ ‖f (b t)‖
  rw [norm_prod,← prod_erase_mul _ _ mem]
  exact mul_le_of_le_one_left (norm_nonneg _) (prod_le_one (fun _ _ => norm_nonneg _)
    fun w hw => bound t small w (h.mem.mp (mem_erase.mp hw).2))

/-- Match one projected value with a value in the reference fiber. The
disc size controls the error through the simple degree, even at a
parameter where other roots become singular. -/
theorem near_value (pol : Pencil (F ∘ u)) (big : 1 < R)
    (ref : u 1 ∈ h.good) (root : Simple (F (u 0)) z)
    (an : ∀ t w, Simple (F (u t)) w → AnalyticAt ℂ f w)
    {C δ : ℝ} (pos : 0 < δ) (small : δ ≤ 2*C)
    (radius : 1/R < (δ/(2*C))^D)
    (bound : ∀ t : ℂ, ‖t‖ < R → ∀ w, Simple (F (u t)) w → ‖f w‖ ≤ C) :
    ∃ w ∈ h.fiber (u 1), ‖f w - f z‖ < δ := by
  have c := pos.trans_le small
  let g (w) := (f w - f z) / ((2*C:ℝ) : ℂ)
  have value (w) : ‖g w‖ = ‖f w - f z‖ / (2*C) := by
    unfold g
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos c]
  have unit (t : ℂ) (lt : ‖t‖ < R) (w) (hw : Simple (F (u t)) w) : ‖g w‖ ≤ 1 := by
    rw [value,div_le_iff₀ c,one_mul,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (bound t lt w hw)
      (bound _ (by simpa using zero_lt_one.trans big) _ root))
  have zero : g z = 0 := by simp [g]
  have le := product_decay (f := g) pol big ref root
    (fun t w hw => ((an t w hw).sub analyticAt_const).div_const) unit zero
  rw [norm_prod] at le
  by_contra! miss
  apply radius.not_ge
  have shrink := pow_le_pow_of_le_one (div_nonneg pos.le c.le)
    (div_le_one_of_le₀ small c.le) (h.card (u 1))
  apply shrink.trans
  rw [← prod_const]
  apply le_trans _ le
  exact prod_le_prod (fun _ _ => div_nonneg pos.le c.le) fun w hw => by
    rw [value]
    exact div_le_div_of_nonneg_right (miss w hw) c.le

/-- Local constancy on the simple branches suffices to transport a sum.
The pencil may have exceptional parameters between its endpoints. -/
theorem transport (pol : Pencil (F ∘ u))
    (start : u 0 ∈ h.good) (finish : u 1 ∈ h.good) (V : Vec ι → ℝ)
    (fixed : ∀ t : ℂ, ‖t‖ < 2 → ∀ w, Simple (F (u t)) w → ∀ᶠ v in 𝓝 w, V v = V w) :
    h.total V (u 0) = h.total V (u 1) := by
  have stable (t : ℂ) (ht : u t ∈ h.good) (small : ‖t‖ < 2) :
      ∀ᶠ s in 𝓝 t, h.total V (u s) = h.total V (u t) := by
    let J := h.fiber (u t)
    have sol (j : J) : Simple (F (u t)) j.val := h.mem.mp j.property
    obtain ⟨g,base,dg,moving⟩ := pol.branches Subtype.val_injective sol
    have const (j : J) : ∀ᶠ s in 𝓝 t, V (g j s) = V j.val := by
      have cont : Tendsto (g j) (𝓝 t) (𝓝 j.val) := by
        simpa only [ContinuousAt,base] using (dg j).continuousAt
      exact cont.eventually (fixed t small j.val (sol j))
    filter_upwards [moving,eventually_all.mpr const] with s hs each
    rw [total_eq (b := u s) ht hs.1 hs.2]
    exact (sum_congr rfl fun j _ => each j).trans (J.sum_coe_sort V)
  exact Removal.same_value (g := fun t => h.total V (u t))
    ((generic start pol).mono fun t ht => stable t ht)
    (stable _ start (by norm_num)) (stable _ finish (by norm_num))

end
end Max.Hypotheses.PolyMax.ComplexRoots.Bounded
