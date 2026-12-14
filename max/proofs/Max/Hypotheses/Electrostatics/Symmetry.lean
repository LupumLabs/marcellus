import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact axial interlacing for mirrored pairs

After division by height, the contribution of each axial pair decreases on
both sides of its positive pole. This leaves just one gap whose root count
depends on the strengths. The field interpretation is in `SymmetryField`.
-/

namespace Max.Hypotheses.Electrostatics.Symmetry

set_option autoImplicit false
noncomputable section

open Set Filter Topology

/-- Background field on the axis, after dividing out its odd factor. -/
structure Background where
  B : ℝ → ℝ
  cont : Continuous B
  pos : ∀ z, 0 < B z
  dec : StrictAntiOn B (Ici 0)

/-- One charge of mass `m i` at each of the heights `±a i`. -/
structure Pairs (ι : Type*) where
  a : ι → ℝ
  m : ι → ℝ
  ha : ∀ i, 0 < a i
  hm : ∀ i, 0 < m i

/-- Reduced field of a pair for nonnegative heights, extended at zero.
The value at the pole is never used. -/
def kernel (a m z : ℝ) : ℝ :=
  if z < a then -(4 * m * a / (a ^ 2 - z ^ 2) ^ 2)
  else (m / (z - a) ^ 2 + m / (z + a) ^ 2) / z

private theorem kernel_dec {a m x y : ℝ} (ha : 0 < a) (hm : 0 < m)
    (hx : 0 ≤ x) (hxy : x < y) (gap : y < a ∨ a < x) :
    kernel a m y < kernel a m x := by
  rcases gap with h | h
  · rw [kernel, kernel, if_pos h, if_pos (hxy.trans h), neg_lt_neg_iff]
    have hy : 0 < a ^ 2 - y ^ 2 := sub_pos.mpr ((sq_lt_sq₀ (hx.trans hxy.le) ha.le).mpr h)
    exact div_lt_div_of_pos_left (by positivity) (by positivity)
      (pow_lt_pow_left₀ (sub_lt_sub_left ((sq_lt_sq₀ hx (hx.trans hxy.le)).mpr hxy) _)
        hy.le (by decide))
  · rw [kernel, kernel, if_neg (h.trans hxy).not_gt, if_neg h.not_gt]
    have hx' := ha.trans h
    have hax := sub_pos.mpr h
    exact div_lt_div₀ (add_lt_add
      (div_lt_div_of_pos_left hm (by positivity)
        (pow_lt_pow_left₀ (sub_lt_sub_right hxy a) hax.le (by decide)))
      (div_lt_div_of_pos_left hm (by positivity)
        (pow_lt_pow_left₀ (add_lt_add_left hxy a) (by positivity) (by decide))))
      hxy.le (by positivity) hx'

private theorem kernel_cont {a m z : ℝ} (ha : 0 < a) (hz : 0 ≤ z) (hne : z ≠ a) :
    ContinuousAt (kernel a m) z := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hn := sub_pos.mpr ((sq_lt_sq₀ hz ha.le).mpr h)
    have hc : ContinuousAt (fun x => -(4 * m * a / (a ^ 2 - x ^ 2) ^ 2)) z := by
      fun_prop (disch := positivity)
    exact hc.congr_of_eventuallyEq ((eventually_lt_nhds h).mono fun _ hx => if_pos hx)
  · have hz' := ha.trans h
    have hn := sub_pos.mpr h
    have hc : ContinuousAt (fun x => (m / (x - a) ^ 2 + m / (x + a) ^ 2) / x) z := by
      fun_prop (disch := positivity)
    exact hc.congr_of_eventuallyEq ((eventually_gt_nhds h).mono fun _ hx => if_neg hx.not_gt)

variable {ι : Type*} [Fintype ι] (P : Pairs ι) (D : Background)

def reduced (z : ℝ) : ℝ := D.B z + ∑ i, kernel (P.a i) (P.m i) z

/-- The gap condition permits either endpoint to be an actual pole. -/
def Gap (l u : ℝ) : Prop := ∀ i, P.a i ≤ l ∨ u ≤ P.a i

variable {P D} {l u x y : ℝ}

omit [Fintype ι] in
theorem Gap.away (g : Gap P l u) (hx : x ∈ Ioo l u) (i : ι) : x ≠ P.a i := by
  rcases g i with h | h
  · exact (h.trans_lt hx.1).ne'
  · exact (hx.2.trans_le h).ne

theorem reduced_dec (P : Pairs ι) (D : Background) (hx : 0 ≤ x) (hxy : x < y)
    (gap : ∀ i, y < P.a i ∨ P.a i < x) : reduced P D y < reduced P D x := by
  exact add_lt_add_of_lt_of_le (D.dec hx (hx.trans hxy.le) hxy)
    (Finset.sum_le_sum fun i _ => (kernel_dec (P.ha i) (P.hm i) hx hxy (gap i)).le)

private theorem Gap.anti (g : Gap P l u) (D : Background) (hl : 0 ≤ l) :
    StrictAntiOn (reduced P D) (Ioo l u) := by
  intro x hx y hy hxy
  apply reduced_dec P D (hl.trans hx.1.le) hxy
  intro i
  exact (g i).symm.imp (hy.2.trans_le ·) (·.trans_lt hx.1)

private theorem Gap.cont (g : Gap P l u) (D : Background) (hl : 0 ≤ l) :
    ContinuousOn (reduced P D) (Ioo l u) := by
  intro z hz
  have hc : ContinuousAt (fun x => ∑ i, kernel (P.a i) (P.m i) x) z :=
    tendsto_finsetSum _ fun i _ => kernel_cont (P.ha i) (hl.trans hz.1.le) (g.away hz i)
  exact (D.cont.continuousAt.add hc).continuousWithinAt

/-- A single pair tends to minus infinity on the inside of its pole. -/
private theorem below {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (hla : l < a) (hl : 0 ≤ l)
    (c : ℝ) : ∃ z ∈ Ioo l a, kernel a m z < c := by
  have hc : ContinuousAt (fun z => -c * (a ^ 2 - z ^ 2) ^ 2) a := by fun_prop
  have he : ∀ᶠ z in 𝓝 a, -c * (a ^ 2 - z ^ 2) ^ 2 < 4 * m * a :=
    hc.eventually_lt continuousAt_const (by simpa using show 0 < 4 * m * a by positivity)
  obtain ⟨z, hz, h⟩ := ((show ∀ᶠ z in 𝓝[<] a, z ∈ Ioo l a from Ioo_mem_nhdsLT hla).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨z, hz, ?_⟩
  have hn := sub_pos.mpr ((sq_lt_sq₀ (hl.trans hz.1.le) ha.le).mpr hz.2)
  rw [kernel, if_pos hz.2, neg_lt, lt_div_iff₀ (by positivity)]
  exact h

/-- A single pair tends to plus infinity on the outside of its pole. -/
private theorem above {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (hau : a < u)
    (c : ℝ) : ∃ z ∈ Ioo a u, c < kernel a m z := by
  have hc : ContinuousAt (fun z => c * z * (z - a) ^ 2) a := by fun_prop
  have he : ∀ᶠ z in 𝓝 a, c * z * (z - a) ^ 2 < m :=
    hc.eventually_lt continuousAt_const (by simpa using hm)
  obtain ⟨z, hz, h⟩ := ((show ∀ᶠ z in 𝓝[>] a, z ∈ Ioo a u from Ioo_mem_nhdsGT hau).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨z, hz, ?_⟩
  have hn := sub_pos.mpr hz.1
  have hz' := ha.trans hz.1
  rw [kernel, if_neg hz.1.not_gt, lt_div_iff₀ hz']
  exact lt_add_of_lt_of_nonneg ((lt_div_iff₀ (by positivity)).mpr h) (by positivity)

/-- Erasing the singular summand leaves a decreasing function. This avoids
any separation or distinctness hypothesis on the other pairs. -/
private theorem Gap.rest (g : Gap P l u) (D : Background) (hl : 0 ≤ l) (i : ι) :
    StrictAntiOn (fun z => reduced P D z - kernel (P.a i) (P.m i) z) (Ioo l u) := by
  classical
  have eq (z : ℝ) : reduced P D z - kernel (P.a i) (P.m i) z =
      D.B z + ∑ j ∈ Finset.univ.erase i, kernel (P.a j) (P.m j) z := by
    unfold reduced
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  intro x hx y hy hxy
  dsimp only
  rw [eq, eq]
  refine add_lt_add_of_lt_of_le (D.dec (hl.trans hx.1.le) (hl.trans hy.1.le) hxy)
    (Finset.sum_le_sum fun j _ => (kernel_dec (P.ha j) (P.hm j) (hl.trans hx.1.le) hxy
      ((g j).symm.imp (hy.2.trans_le ·) (·.trans_lt hx.1))).le)

private theorem negative (D : Background) (i : ι) (hl : 0 ≤ l) (hu : l < P.a i)
    (g : Gap P l (P.a i)) : ∃ z ∈ Ioo l (P.a i), reduced P D z < 0 := by
  obtain ⟨y, hy, hy'⟩ := exists_between hu
  obtain ⟨z, hz, h⟩ := below (P.ha i) (P.hm i) hy' (hl.trans hy.le)
    (kernel (P.a i) (P.m i) y - reduced P D y)
  have hz' : z ∈ Ioo l (P.a i) := ⟨hy.trans hz.1, hz.2⟩
  have hr := g.rest D hl i (show y ∈ Ioo l (P.a i) from ⟨hy, hy'⟩) hz' hz.1
  exact ⟨z, hz', by dsimp only at hr; linarith only [hr, h]⟩

private theorem positive (D : Background) (i : ι) (hu : P.a i < u)
    (g : Gap P (P.a i) u) : ∃ z ∈ Ioo (P.a i) u, 0 < reduced P D z := by
  obtain ⟨y, hy, hy'⟩ := exists_between hu
  obtain ⟨z, hz, h⟩ := above (P.ha i) (P.hm i) hy
    (kernel (P.a i) (P.m i) y - reduced P D y)
  have hz' : z ∈ Ioo (P.a i) u := ⟨hz.1, hz.2.trans hy'⟩
  have hr := g.rest D (P.ha i).le i hz' (show y ∈ Ioo (P.a i) u from ⟨hy, hy'⟩) hz.2
  exact ⟨z, hz', by dsimp only at hr; linarith only [hr, h]⟩

private theorem cross (hl : 0 ≤ l) (g : Gap P l u)
    (hpos : ∃ z ∈ Ioo l u, 0 < reduced P D z) (hneg : ∃ z ∈ Ioo l u, reduced P D z < 0) :
    ∃! z, z ∈ Ioo l u ∧ reduced P D z = 0 := by
  obtain ⟨x, hx, hx'⟩ := hneg
  obtain ⟨y, hy, hy'⟩ := hpos
  obtain ⟨z, hz, hz'⟩ := isPreconnected_Ioo.intermediate_value hx hy (g.cont D hl)
    (show (0 : ℝ) ∈ Icc (reduced P D x) (reduced P D y) from ⟨hx'.le, hy'.le⟩)
  exact ⟨z, ⟨hz, hz'⟩, fun _ hw => (g.anti D hl).injOn hw.1 hz (hw.2.trans hz'.symm)⟩

/-- Each gap between consecutive distinct positive heights has exactly one root. -/
theorem interlace (D : Background) (i j : ι) (h : P.a i < P.a j)
    (g : Gap P (P.a i) (P.a j)) :
    ∃! z, z ∈ Ioo (P.a i) (P.a j) ∧ reduced P D z = 0 :=
  cross (P.ha i).le g (positive D i h g) (negative D j (P.ha i).le h g)

/-- Nothing beyond the outermost pair can balance the background. -/
theorem exterior (D : Background) (h : ∀ i, P.a i < x) : 0 < reduced P D x := by
  apply add_pos_of_pos_of_nonneg (D.pos x)
  apply Finset.sum_nonneg
  intro i _
  rw [kernel, if_neg (h i).not_gt]
  have hx := (P.ha i).trans (h i)
  have hm := P.hm i
  positivity

theorem reduced_zero (P : Pairs ι) (D : Background) :
    reduced P D 0 = D.B 0 - ∑ i, 4 * P.m i / P.a i ^ 3 := by
  rw [reduced, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have ha := P.ha i
  rw [kernel, if_pos ha, zero_pow (by decide : 2 ≠ 0), sub_zero]
  field_simp

/-- At equality the extra roots are already absent. -/
theorem central (D : Background) (i : ι) (first : ∀ j, P.a i ≤ P.a j) :
    (∃! z, z ∈ Ioo 0 (P.a i) ∧ reduced P D z = 0) ↔
      (∑ j, 4 * P.m j / P.a j ^ 3) < D.B 0 := by
  rw [← sub_pos, ← reduced_zero]
  have g : Gap P 0 (P.a i) := fun j => Or.inr (first j)
  constructor
  · rintro ⟨z, ⟨hz, h⟩, _⟩
    exact h.symm.trans_lt (reduced_dec P D le_rfl hz.1 (fun j => Or.inl (hz.2.trans_le (first j))))
  · intro h
    have hc : ContinuousAt (fun z => ∑ j, kernel (P.a j) (P.m j) z) 0 :=
      tendsto_finsetSum _ fun j _ => kernel_cont (P.ha j) le_rfl (P.ha j).ne
    have hc' : ContinuousAt (reduced P D) 0 := D.cont.continuousAt.add hc
    have he : ∀ᶠ z in 𝓝 0, 0 < reduced P D z := continuousAt_const.eventually_lt hc' h
    exact cross le_rfl g
      (((show ∀ᶠ z in 𝓝[>] (0 : ℝ), z ∈ Ioo 0 (P.a i) from Ioo_mem_nhdsGT (P.ha i)).and
        (he.filter_mono nhdsWithin_le_nhds)).exists)
      (negative D i le_rfl (P.ha i) g)

theorem central_negative (D : Background) (hx : 0 < x) (inside : ∀ i, x < P.a i)
    (h : D.B 0 ≤ ∑ j, 4 * P.m j / P.a j ^ 3) : reduced P D x < 0 := by
  apply (reduced_dec P D le_rfl hx (fun j => Or.inl (inside j))).trans_le
  rw [reduced_zero]
  exact sub_nonpos.mpr h

end
end Max.Hypotheses.Electrostatics.Symmetry
