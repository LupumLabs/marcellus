import Max.Hypotheses.PolyMax.Scratch.Diagonal.Principal

/-! # Signed collisions at arbitrary positive speeds

We use one speed for each sheet. Distinct speeds guarantee that
mixed signed sums do not vanish near the pivot. A diagonal pair
uses the same sheet and speed and has no extra guard. The axial
squared-distance difference is allowed to vanish quadratically.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.GramRays

open Finset Signs Collision SignedKernel Coordinates Filter Topology
set_option autoImplicit false
noncomputable section

variable {I : Type*} [DecidableEq I] {p : I → Space} {i j : I}
  {a b : ℝ} {s u : Finset I}

theorem different (p : I → Space) (j i : I) (s u : Finset I)
    (ha : 0 < a) (hb : 0 < b) (ne : a ≠ b) :
    (∀ᶠ t in approach,
      radius p i (atRay p j s (a*t)) + radius p i (atRay p j u (b*t)) ≠ 0) ∧
    Tendsto (fun t => t^3 /
      (radius p i (atRay p j s (a*t)) + radius p i (atRay p j u (b*t)))) approach (𝓝 0) := by
  have diff := (side_limit p j i s a).sub (side_limit p j i u b)
  have lim := diff.mul_const (-3/((a-b)*(a+b)))
  apply divide (a := 3*(p j-p i) 0/(a+b)) lim
  intro t
  rw [← mul_assoc,← sq_sub_sq,square,square]
  have h := sub_ne_zero.mpr ne
  field_simp
  ring

theorem safe [Fintype I] (inj : Function.Injective p) (j : I)
    (ha : 0 < a) (hb : 0 < b) (sep : a = b → s = u) :
    ∀ᶠ t in approach, regular p (atRay p j s (a*t)) (atRay p j u (b*t)) := by
  apply eventually_all.mpr
  intro i
  refine (active inj j i s ha).and ((active inj j i u hb).and ?_)
  by_cases e : a = b
  · rw [e,sep e]
    filter_upwards [active inj j i u hb] with t h
    rw [← two_mul]
    exact mul_ne_zero (by norm_num) h
  exact (different p j i s u ha hb e).1

theorem small (inj : Function.Injective p) (ne : i ≠ j)
    (ha : 0 < a) (hb : 0 < b) (sep : a = b → s = u) :
    Tendsto (fun t => t^3 /
      (radius p i (atRay p j s (a*t)) + radius p i (atRay p j u (b*t)))) approach (𝓝 0) := by
  by_cases e : a = b
  · rw [e,sep e]
    have lim := side_limit p j i u b
    have nz : side p j i u + side p j i u ≠ 0 := by
      rw [← two_mul]
      exact mul_ne_zero (by norm_num) (side_live inj ne u)
    simpa using! (tends.pow 3).div (lim.add lim) nz
  exact (different p j i s u ha hb e).2

theorem other (inj : Function.Injective p) (ne : i ≠ j)
    (ha : 0 < a) (hb : 0 < b) (sep : a = b → s = u) (k l : Index) :
    Tendsto (fun t => t^3 * summand p i (atRay p j s (a*t)) (atRay p j u (b*t)) k l)
      approach (𝓝 0) := by
  obtain ⟨m,c⟩ := Principal.suppress (side_live inj ne s) (side_live inj ne u)
    (side_limit p j i s a) (side_limit p j i u b) (small inj ne ha hb sep)
  have points := ((place p j s a).sub_const (p i)).add ((place p j u b).sub_const (p i))
  have coord (d : Index) := (EuclideanSpace.proj d : Space →L[ℝ] ℝ).continuous.continuousAt
    |>.tendsto.comp points
  have h := (m.const_mul (if k = l then (1:ℝ) else 0)).sub (c.mul ((coord k).mul (coord l)))
  rw [mul_zero,zero_mul,sub_zero] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  have proj (d : Index) (x : Space) : (EuclideanSpace.proj d) x = x d := rfl
  simp only [Function.comp_apply,proj,summand]
  ring

def block (x y w : ℝ) : Mat :=
  Matrix.of fun k l => (if k = l then 1 else 0) * Secant.mean x y -
    Secant.slope x y * (w*axis k * (w*axis l))

theorem pivot (p : I → Space) (j : I) (s u : Finset I) (ha : 0 < a) (hb : 0 < b)
    (k l : Index) {t : ℝ} (ht : 0 < t) :
    t^3 * summand p j (atRay p j s (a*t)) (atRay p j u (b*t)) k l =
      block (sign s j * a) (sign u j * b) (a+b) k l := by
  rw [summand,origin p j s (mul_pos ha ht),origin p j u (mul_pos hb ht),
    ← mul_assoc,← mul_assoc (sign u j)]
  obtain ⟨m,c⟩ := Principal.homogeneous (r := sign s j * a) (s := sign u j * b) ht
  rw [m,c,block,Matrix.of_apply]
  simp only [atRay,ray,add_sub_cancel_left,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  field_simp

theorem limit [Fintype I] (inj : Function.Injective p) (q : I → ℝ) (j : I)
    (ha : 0 < a) (hb : 0 < b) (sep : a = b → s = u) :
    Tendsto (fun t => (t^3 • SignedKernel.block p q (atRay p j s (a*t))
      (atRay p j u (b*t))).det) approach
      (𝓝 (q j • block (sign s j * a) (sign u j * b) (a+b)).det) := by
  apply Principal.det_limit
  intro k l
  let B := block (sign s j * a) (sign u j * b) (a+b)
  let L (i : I) := if i = j then q i * B k l else 0
  have h (i : I) : Tendsto (fun t =>
      t^3 * (q i * summand p i (atRay p j s (a*t)) (atRay p j u (b*t)) k l))
      approach (𝓝 (L i)) := by
    by_cases e : i = j
    · subst i
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [pos] with t ht
      rw [mul_left_comm,pivot p j s u ha hb k l ht]
      simp [L,B]
    have c := (other inj e ha hb sep k l).const_mul (q i)
    rw [mul_zero] at c
    simp only [L,if_neg e]
    exact c.congr' (Eventually.of_forall fun _ => mul_left_comm ..)
  simpa only [Matrix.smul_apply,smul_eq_mul,SignedKernel.block,Matrix.of_apply,
    mul_sum,L,sum_ite_eq',mem_univ,if_true,B] using tendsto_finsetSum univ (fun i _ => h i)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.GramRays
