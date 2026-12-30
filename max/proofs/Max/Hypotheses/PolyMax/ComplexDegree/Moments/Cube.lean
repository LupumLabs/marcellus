import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Characters
import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Blowup

/-! # The sign cube in a real Coulomb fiber -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

namespace PathTest

open Finset Lift Electrostatics Sheet

variable {n : ℕ} {p : Fin n → Space} {i o : Fin n} {e : Equiv.Perm (Fin n)}

private def factorAt (i j : Fin n) (k : ℕ) : ℝ := if j = i then (k:ℝ)^3 else 1

private def base (p : Fin n → Space) (i o j : Fin n) :=
  if j = i then dist (p i) (p o) else dist (p i) (p j)

private def coeff (p : Fin n → Space) (i o a b : Fin n) :=
  (dist (p i) (p a) / base p i o b + dist (p i) (p b) / base p i o a) / 2

/-- Baseline magnitude for a ratio at the weak site i.
Each incident edge contributes one power of the radius scale k³. -/
def weight (p : Fin n → Space) (i o : Fin n) (e : Equiv.Perm (Fin n)) (k : ℕ) (j : Fin n) :=
  factorAt i (e j) k * factorAt i (e (finRotate n j)) k *
    coeff p i o (e j) (e (finRotate n j))

private theorem base_pos (hp : Function.Injective p) (ne : i ≠ o) (a : Fin n) :
    0 < base p i o a := by
  unfold base
  split
  · exact dist_pos.mpr (hp.ne ne)
  · rename_i h
    exact dist_pos.mpr (hp.ne (Ne.symm h))

private theorem coeff_pos (hp : Function.Injective p) (ne : i ≠ o) {a b : Fin n} (ab : a ≠ b) :
    0 < coeff p i o a b := by
  have ha := base_pos hp ne a
  have hb := base_pos hp ne b
  unfold coeff
  by_cases h : i = a
  · have := dist_pos.mpr (hp.ne (h.symm ▸ ab : i ≠ b))
    positivity
  have := dist_pos.mpr (hp.ne h)
  positivity

private theorem factor_pos (i j : Fin n) {k : ℕ} (hk : 0 < k) :
    0 < factorAt i j k := by unfold factorAt; split <;> positivity

theorem weight_pos (hp : Function.Injective p) (ne : i ≠ o) (hn : 2 ≤ n) {k : ℕ}
    (hk : 0 < k) (e : Equiv.Perm (Fin n)) (j : Fin n) : 0 < weight p i o e k j :=
  mul_pos (mul_pos (factor_pos _ _ hk) (factor_pos _ _ hk)) (coeff_pos hp ne (edge_ne hn e j))

private theorem times {x : ℕ → Space} (hx : Tendsto x atTop (𝓝 (p i)))
    (lead : Tendsto (fun k : ℕ => (k:ℝ)^3 * dist (x k) (p i)) atTop (𝓝 (dist (p i) (p o))))
    (a : Fin n) :
    Tendsto (fun k => factorAt i a k * dist (x k) (p a)) atTop (𝓝 (base p i o a)) := by
  by_cases h : a = i
  · simpa [factorAt,base,h] using lead
  simpa [factorAt,base,h] using hx.dist (tendsto_const_nhds (x := p a))

private theorem over {x : ℕ → Space} (hx : Tendsto x atTop (𝓝 (p i))) (a : Fin n) :
    Tendsto (fun k => dist (x k) (p a) / factorAt i a k) atTop (𝓝 (dist (p i) (p a))) := by
  have lim := hx.dist (tendsto_const_nhds (x := p a))
  by_cases h : a = i
  · have pow : Tendsto (fun k : ℕ => (k:ℝ)^3) atTop atTop :=
      (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop
    simpa [factorAt,h] using lim.div_atTop pow
  simpa [factorAt,h] using lim

private def ratio (p : Fin n → Space) (a b : Fin n) (x : Space) :=
  (dist x (p a) / dist x (p b) + dist x (p b) / dist x (p a)) / 2

private theorem relative (hp : Function.Injective p) (ne : i ≠ o)
    {x : ℕ → Space} (hx : Tendsto x atTop (𝓝 (p i)))
    (lead : Tendsto (fun k : ℕ => (k:ℝ)^3 * dist (x k) (p i)) atTop (𝓝 (dist (p i) (p o))))
    {a b : Fin n} (ab : a ≠ b) :
    Tendsto (fun k => ratio p a b (x k) /
      (factorAt i a k * factorAt i b k * coeff p i o a b)) atTop (𝓝 1) := by
  have lim (l j) := (over hx l).div (times hx lead j) (base_pos hp ne _).ne'
  have pos := coeff_pos hp ne ab
  have conv : Tendsto _ atTop (𝓝 (coeff p i o a b)) := ((lim a b).add (lim b a)).div_const 2
  have h := conv.div_const (coeff p i o a b)
  rw [div_self pos.ne'] at h
  apply h.congr'
  filter_upwards with k
  simp only [ratio,Pi.div_apply,div_eq_mul_inv,mul_inv]
  ring

private theorem edge_eq (e : Equiv.Perm (Fin n)) (u : Signs n) (j : Fin n) {x : Space}
    {q : Fin n → ℝ} (hx : Equilibrium p q x) :
    (edge e (radii (signed p u x)) j).re =
      parity e u j * ratio p (e j) (e (finRotate n j)) x := by
  rw [signed,radii_sign,radii_physical hx,edge,parity,ratio]
  cases a : u (e j) <;> cases b : u (e (finRotate n j)) <;>
    simp [Path.flip,a,b,polarity,dist_eq_norm,-finRotate_apply,neg_div,div_neg]
  all_goals ring

theorem cube (d : Fin n → ℕ) (hp : Function.Injective p) (ne : i ≠ o) (hn : 2 ≤ n)
    (e : Equiv.Perm (Fin n)) (u : Signs n) :
    ∃ z : ℕ → Point n, (∀ᶠ k in atTop, system p (input d o k) (z k) = 0 ∧ RealPosition (z k)) ∧
      (∀ j, Tendsto (fun k => (edge e (radii (z k)) j).re / weight p i o e k j)
        atTop (𝓝 (parity e u j))) ∧
      ∀ᶠ k in atTop, ∀ y ∈ Metric.closedBall (p i) (1 / width k),
        Equilibrium p (charges (ray d o k) u) y → signed p u y = z k := by
  obtain ⟨x,hx,lead,root⟩ := ray_near d hp ne u
  refine ⟨fun k => signed p u (x k),?_,fun j => ?_,?_⟩
  · filter_upwards [root] with k ⟨hk,_⟩
    have eq := system_physical hk
    rw [← charges_complex,system_sign,Function.comp_apply] at eq
    exact ⟨eq,fun a => by simp⟩
  · have h := (relative hp ne hx lead (edge_ne hn e j)).const_mul (parity e u j)
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [root] with k ⟨hk,_⟩
    rw [edge_eq e u j hk,mul_div_assoc,weight]
  · filter_upwards [root,dominant_signs d hp o u,eventually_gt_atTop 0] with k ⟨hx,near⟩ dom pk
    obtain ⟨w,_,_,uniq⟩ := dom.unique ne (mul_ne_zero (polarity_ne _) (ray_pos d pk _).ne')
    intro y hy root
    exact congrArg (signed p u) ((uniq y hy root).trans (uniq _ near hx).symm)

/-- Every nonconstant monomial sees at least one weak pole. -/
theorem growth (hp : Function.Injective p) (o : Fin n) (hn : 2 ≤ n)
    (e : Equiv.Perm (Fin n)) {v : Finset (Fin n)} (nv : v.Nonempty) :
    ∃ i, i ≠ o ∧ ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 0 < k →
      (k:ℝ)^3 * c ≤ ∏ j ∈ v, weight p i o e k j := by
  obtain ⟨l,hl⟩ := nv
  have weak : ∃ i, i ≠ o ∧ (e l = i ∨ e (finRotate n l) = i) := by
    by_cases h : e l = o
    · exact ⟨_,(edge_ne hn e l).symm.trans_eq h,Or.inr rfl⟩
    exact ⟨_,h,Or.inl rfl⟩
  obtain ⟨a,ne,inc⟩ := weak
  let b (j) := coeff p a o (e j) (e (finRotate n j))
  have pos j : 0 < b j := coeff_pos hp ne (edge_ne hn e j)
  refine ⟨a,ne,∏ j ∈ v, b j,prod_pos (fun j _ => pos j),fun k hk => ?_⟩
  have one (j) : 1 ≤ factorAt a j k := by
    unfold factorAt
    split
    · exact one_le_pow₀ (by exact_mod_cast hk)
    exact le_rfl
  rw [show (k:ℝ)^3 = ∏ j ∈ v, if j = l then (k:ℝ)^3 else 1 from
    by rw [prod_ite_eq',if_pos hl],← prod_mul_distrib]
  refine prod_le_prod (fun j _ => mul_nonneg (by split <;> positivity) (pos j).le)
    fun j _ => mul_le_mul_of_nonneg_right ?_ (pos j).le
  split
  · rename_i h
    subst j
    rcases inc with le|ri
    · exact le_of_eq_of_le (by rw [factorAt,if_pos le])
        (le_mul_of_one_le_right (factor_pos _ _ hk).le (one (e (finRotate n l))))
    exact le_of_eq_of_le (by rw [factorAt,if_pos ri])
      (le_mul_of_one_le_left (factor_pos _ _ hk).le (one (e l)))
  exact one_le_mul_of_one_le_of_one_le (one _) (one _)

theorem away (p : Fin n → Space) (i o : Fin n) (e : Equiv.Perm (Fin n))
    {j : Fin n} (left : j ≠ e.symm i) (right : j ≠ (finRotate n).symm (e.symm i)) (k : ℕ) :
    weight p i o e k j = weight p i o e 1 j := by
  have l : e j ≠ i := mt e.apply_eq_iff_eq_symm_apply.mp left
  have r : e (finRotate n j) ≠ i :=
    mt e.apply_eq_iff_eq_symm_apply.mp (mt (finRotate n).apply_eq_iff_eq_symm_apply.mp right)
  simp [weight,factorAt,l,r,-finRotate_apply]

def Incident (e : Equiv.Perm (Fin n)) (i j : Fin n) : Prop :=
  e j = i ∨ e (finRotate n j) = i

theorem incident_weight (p : Fin n → Space) (o : Fin n) (hn : 2 ≤ n)
    {j : Fin n} (inc : Incident e i j) (k : ℕ) :
    weight p i o e k j =
      (k:ℝ)^3 * (dist (p (e j)) (p (e (finRotate n j))) / dist (p i) (p o) / 2) := by
  have diff := edge_ne hn e j
  rcases inc with rfl|rfl
  · simp [weight,factorAt,coeff,base,diff.symm,-finRotate_apply]
  simp [weight,factorAt,coeff,base,diff,-finRotate_apply,
    dist_comm (p (e (finRotate n j))) (p (e j))]

end PathTest

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
