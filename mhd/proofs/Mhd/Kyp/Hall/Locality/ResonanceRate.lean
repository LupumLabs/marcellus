import Mhd.Kyp.Hall.Model.ApproximateRotation
import Mhd.Kyp.Hall.Locality.DefectResonance

/-!
# The rate pole near the eighteen-site defect resonance

Moving the contrast directly changes the generator on an unpenalized
channel. A parity ramp in the third channel preserves the first two
equations of rotation. The remaining error is the contrast gap times a
continuous field. The weak penalty then gives an inverse-distance lower
bound, even for dense storages with no prescribed norm bound.
-/

namespace Mhd.Kyp.Hall.Locality.DefectResonance
noncomputable section

open Matrix Mhd.HallCycle Mhd.Kyp.Hall.Model

/-- On each parity the ramp rises by the defect jump at eight edges and
drops by eight times that jump at the remaining edge. It has zero mean. -/
def ramp (f : Field) : Field := fun i =>
  let j := (i.val + 1) / 2
  let jump := if i.val % 2 = 0 then f 4 - f 2 else f 3 - f 1
  (if j < 2 then (j : ℝ) + 3 else (j : ℝ) - 6) * jump

def scale (c : ℝ) : ℝ := 9 + 8*c

/-- Clear the denominator in the rank-two update of the magnetic inverse. -/
theorem ramp_identity (a c : ℝ) (f : Field) :
    H c (scale c • f + (c-a) • ramp f) = scale c • H a f := by
  funext i
  fin_cases i <;>
    simp only [H, Cycle.H, Cycle.C, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Pi.add_apply, Fin.add_def, Fin.sub_def] <;>
    norm_num [Cycle.coefficient, ramp, scale] <;> ring!

private theorem ramp_balanced (f : Field) (r : ℕ) :
    (∑ i : Fin 18, if i.val % 2 = r then ramp f i else 0) = 0 := by
  by_cases he : 0 = r
  · subst r
    norm_num [Fin.sum_univ_succ, ramp]
    ring
  by_cases ho : 1 = r
  · subst r
    norm_num [Fin.sum_univ_succ, ramp]
    ring
  norm_num [Fin.sum_univ_succ, he, ho]

def correction (x : State 9) : State 9 :=
  fun (k,i) => ![0, 0, ramp (fun j => x (2,j)) i, 0] k

def deform (a c : ℝ) (x : State 9) : State 9 :=
  scale c • x + (c-a) • correction x

theorem live_deform {x : State 9} (hx : Live x) (a c : ℝ) : Live (deform a c x) := by
  have hc : Live (correction x) := by
    rintro ⟨k,r⟩
    rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
    fin_cases k <;> simp [mask, block, ite_and, ite_mul, correction, Matrix.cons_val]
    exact ramp_balanced _ _
  intro b
  simp only [deform, dotProduct_add, dotProduct_smul, hx b, hc b, smul_zero, add_zero]

def drift (c : ℝ) (x : State 9) : State 9 :=
  let f : Field := fun j => x (0,j)
  fun (k,i) => ![0, 0, 4*scale c*(H 1 f i - H 0 f i),
    4*C (ramp (fun j => x (2,j))) i] k

/-- The change in action after the correction is entirely penalized. -/
theorem action_deform (a c : ℝ) (x : State 9) :
    (4 : ℝ) • G c (deform a c x) =
      scale c • ((4 : ℝ) • G a x) + (c-a) • drift c x := by
  funext ⟨k,i⟩
  fin_cases k <;> simp [G, Cycle.G, drift, deform, correction,
    Matrix.cons_val]
  · have h := congrFun (ramp_identity a c (fun j => x (2,j))) i
    simp only [H, Pi.smul_apply, smul_eq_mul] at h
    change 4 * (_ - Cycle.H c (scale c • (fun j => x (2,j)) +
      (c-a) • ramp (fun j => x (2,j))) i) = _
    rw [h]
    simp only [Cycle.C]
    ring
  · simp only [Cycle.C]
    ring
  · simp only [H, Cycle.H, Cycle.C, Cycle.coefficient, Pi.neg_apply]
    split_ifs <;> ring
  · simp only [C, Cycle.C]
    ring

/-- Polynomial certificate in the contrast and the rate times the contrast gap. -/
def certificate (a z : ℝ) (x y : State 9) (c t : ℝ) : ℝ :=
  let r := drift c x - correction y
  let s := drift c y + z • correction x
  t^2 * (z * (r ⬝ᵥ r) + s ⬝ᵥ s) +
    15 * (z * supply (deform a c x) + supply (deform a c y))

/-- Any rotating pair at contrast `a` yields a necessary inequality for all
contrasts `c`, including across the singularity of the magnetic inverse. -/
theorem certificate_nonneg {a z c l : ℝ} {x y : State 9} {B : Storage 9}
    (hz : 0 ≤ z) (hx : Live x) (hy : Live y)
    (gx : (4 : ℝ) • G a x = y) (gy : (4 : ℝ) • G a y = (-z) • x)
    (hs : LiveSymm B) (hw : Weak c l B) :
    0 ≤ certificate a z x y c (l*(c-a)) := by
  have hr : Cycle.Penalized (drift c x - correction y) := by
    intro i
    simp [drift, correction]
  have ht : Cycle.Penalized (drift c y + z • correction x) := by
    intro i
    simp [drift, correction]
  have eqx : (4 : ℝ) • G c (deform a c x) =
      deform a c y + (c-a) • (drift c x - correction y) := by
    rw [action_deform, gx, deform, smul_sub]
    abel
  have eqy : (4 : ℝ) • G c (deform a c y) =
      (-z) • deform a c x + (c-a) • (drift c y + z • correction x) := by
    rw [action_deform, gy, deform]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h := Cycle.Weak.rotation_bound hw hs hz
    (live_deform hx a c) (live_deform hy a c) hr ht eqx eqy
  unfold certificate
  linarith only [h]

private theorem supply_scale (k : ℝ) (x : State 9) :
    supply (k • x) = k^2 * supply x := by
  unfold supply Cycle.supply
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem certificate_center (a z : ℝ) (x y : State 9) :
    certificate a z x y a 0 = 15 * (scale a)^2 * (z * supply x + supply y) := by
  simp only [certificate, deform, sub_self, zero_smul, add_zero, supply_scale]
  ring

theorem continuous_certificate (a z : ℝ) (x y : State 9) :
    Continuous (fun p : ℝ × ℝ => certificate a z x y p.1 p.2) := by
  have hd (u : State 9) : Continuous (fun p : ℝ × ℝ => drift p.1 u) := by
    apply continuous_pi
    rintro ⟨k,i⟩
    fin_cases k <;> simp [drift, scale, Matrix.cons_val] <;> fun_prop
  have he (u : State 9) : Continuous (fun p : ℝ × ℝ => deform a p.1 u) := by
    unfold deform scale
    fun_prop
  have hdi (u : State 9) (i : Index 9) :
      Continuous (fun p : ℝ × ℝ => drift p.1 u i) := (continuous_apply i).comp (hd u)
  have hei (u : State 9) (i : Index 9) :
      Continuous (fun p : ℝ × ℝ => deform a p.1 u i) := (continuous_apply i).comp (he u)
  simp only [certificate, supply, Cycle.supply, dotProduct, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  fun_prop

/-- The inverse-distance obstruction for any negatively supplied rotation.
There is a single positive constant for every storage and every signed rate. -/
theorem rotation_rate_gap {a z : ℝ} {x y : State 9} (ha : 0 < scale a)
    (hz : 0 ≤ z) (hx : Live x) (hy : Live y)
    (gx : (4 : ℝ) • G a x = y) (gy : (4 : ℝ) • G a y = (-z) • x)
    (hn : z * supply x + supply y < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (c l : ℝ) (B : Storage 9), LiveSymm B → Weak c l B →
      ε ≤ max 1 |l| * |c-a| := by
  have hn' : certificate a z x y a 0 < 0 := by
    rw [certificate_center]
    exact mul_neg_of_pos_of_neg (by positivity) hn
  have h := (continuous_certificate a z x y).continuousAt (x := (a, (0 : ℝ)))
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp
    (h.eventually_lt continuousAt_const hn')
  refine ⟨ε,hε,?_⟩
  intro c l B hs hw
  by_contra! hlt
  have hdist : dist (c,l*(c-a)) (a,(0 : ℝ)) < ε := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_mul]
    rwa [max_mul_of_nonneg _ _ (abs_nonneg _), one_mul] at hlt
  exact (he hdist).not_ge (certificate_nonneg hz hx hy gx gy hs hw)

/-- Every weak realization incurs at least an inverse-distance rate cost
near the isolated algebraic resonance. -/
theorem resonance_rate_gap {z : ℝ} (hz : z ∈ window) (hp : polynomial z = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (c l : ℝ) (B : Storage 9), LiveSymm B → Weak c l B →
      ε ≤ max 1 |l| * |c - contrast z| := by
  obtain ⟨x,y,hx,hy,gx,gy,hn⟩ := separator hz hp
  have ha : 0 < scale (contrast z) := by
    unfold scale
    linarith only [(contrast_bounds hz).1]
  have hpos : 0 ≤ z := by linarith only [hz.1]
  exact rotation_rate_gap ha hpos hx hy gx gy hn

end
end Mhd.Kyp.Hall.Locality.DefectResonance
