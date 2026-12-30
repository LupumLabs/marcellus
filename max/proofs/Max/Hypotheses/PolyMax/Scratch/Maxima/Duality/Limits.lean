import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Cone

/-! # The two near-source tests

Continuity fills the two omitted marked sites. As the source approaches a test point,
multiplication by the cube of its distance isolates a rank-one matrix. When the matrix
slot vanishes, the analogous square isolates the gradient in either direction.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Limits

open Jet Cone Module Filter Topology
set_option autoImplicit false
noncomputable section

variable {x y a b d : V} {L : Dual ℝ Two}

/-- Nonnegativity on all actual unit charges away from the two observations. -/
def Nonnegative (x y : V) (L : Dual ℝ Two) : Prop :=
  ∀ p, p ≠ x → p ≠ y → 0 ≤ L (source x y p)

theorem continuous_atom (hd : d ≠ 0) : ContinuousAt atom d := by
  have r : ContinuousAt radius d := by unfold radius; fun_prop
  have rn := (radius_pos hd).ne'
  unfold atom outer
  fun_prop (disch := positivity)

theorem continuous_source {p : V} (hx : p ≠ x) (hy : p ≠ y) :
    ContinuousAt (source x y) p :=
  ((continuous_atom (sub_ne_zero.mpr hx)).comp (f := fun z => z - x)
    (continuousAt_id.sub continuousAt_const)).prodMk
    ((continuous_atom (sub_ne_zero.mpr hy)).comp (f := fun z => z - y)
      (continuousAt_id.sub continuousAt_const))

private theorem near_ray (p d : V) :
    Tendsto (fun t : ℝ => p + t • d) (𝓝[>] 0) (𝓝 p) := by
  have h := (show Continuous (fun t : ℝ => p + t • d) by fun_prop).tendsto 0
  simpa using h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))

private theorem avoids (p a : V) (hd : d ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, p + t • d ≠ a := by
  by_cases hp : p = a
  · subst a
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact add_ne_left.mpr (smul_ne_zero (ne_of_gt (show 0 < t from ht)) hd)
  exact (near_ray p d).eventually_ne hp

/-- Nonnegativity at the two marked locations follows from the tests at other sources. -/
theorem extend (c : Certificate x y a b L) : Nonnegative x y L := by
  intro p hx hy
  let d : V := (1, 0)
  have hd : d ≠ 0 := by simp [d]
  have lim := (L.continuous_of_finiteDimensional.tendsto _).comp
    ((continuous_source hx hy).tendsto.comp (near_ray p d))
  apply ge_of_tendsto lim
  filter_upwards [avoids p x hd, avoids p y hd, avoids p a hd, avoids p b hd]
    with t tx ty ta tb
  exact c.other _ tx ty ta tb

/-- Hence the marked locations are genuine zeros. -/
theorem marked_zero (c : Certificate x y a b L)
    (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y) :
    L (source x y a) = 0 ∧ L (source x y b) = 0 :=
  ⟨le_antisymm c.left (extend c _ ax ay), le_antisymm c.right (extend c _ bx by')⟩

/-- Exact scaling of the gradient and matrix in the near-source test. -/
theorem scale {t : ℝ} (ht : 0 < t) (d : V) :
    t ^ 3 • atom (t • d) = (t • (atom d).1, (atom d).2) := by
  apply Prod.ext
  · simp only [Prod.smul_fst, atom, radius_smul ht.le, smul_smul, mul_pow]
    congr 1
    rw [one_div, one_div, mul_inv]
    field_simp
  simp only [Prod.smul_snd, atom, radius_smul ht.le, outer_smul, smul_smul, mul_pow]
  congr 1
  rw [one_div, one_div, mul_inv]
  field_simp

/-- Positive rescaled values along a ray approaching the first point. -/
private theorem near_sign (h : Nonnegative x y L) (hd : d ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 ≤ L ((t • (atom d).1, (atom d).2), t ^ 3 • atom (x + t • d - y)) := by
  filter_upwards [avoids x x hd, avoids x y hd, self_mem_nhdsWithin] with t tx ty ht
  have tp : 0 < t := ht
  have ev := mul_nonneg (pow_nonneg tp.le 3) (h _ tx ty)
  rw [← smul_eq_mul, ← map_smul, source, Prod.smul_def, add_sub_cancel_left, scale tp] at ev
  exact ev

/-- A general positive source test must be nonnegative on the first rank-one cone. -/
theorem positive_first (xy : x ≠ y) (h : Nonnegative x y L) : Positive (first L) := by
  intro d
  by_cases hd : d = 0
  · subst d
    rw [show outer 0 = 0 by ext <;> simp [outer], map_zero]
  have cont : ContinuousAt (fun t : ℝ =>
      ((t • (atom d).1, (atom d).2), t ^ 3 • atom (x + t • d - y))) 0 := by
    have hh : ContinuousAt (fun t : ℝ => atom (x + t • d - y)) 0 :=
      (continuous_atom (by simpa using sub_ne_zero.mpr xy : x + (0 : ℝ) • d - y ≠ 0)).comp
      (f := fun t : ℝ => x + t • d - y)
        (show ContinuousAt (fun t : ℝ => x + t • d - y) 0 by fun_prop)
    exact (ContinuousAt.prodMk (by fun_prop) continuousAt_const).prodMk
      (ContinuousAt.smul (by fun_prop) hh)
  have lim := (L.continuous_of_finiteDimensional.tendsto _).comp
    (cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
  have sign := ge_of_tendsto lim (near_sign h hd)
  simp only [zero_smul, zero_pow (by decide : 3 ≠ 0)] at sign
  change 0 ≤ first L ((1 / radius d ^ 5) • outer d) at sign
  rw [map_smul, smul_eq_mul] at sign
  exact nonneg_of_mul_nonneg_right sign (one_div_pos.mpr (pow_pos (radius_pos hd) _))

/-- Interchange the points in a paired form. -/
def flip (L : Dual ℝ Two) : Dual ℝ Two := L.comp (LinearEquiv.prodComm ℝ One One).toLinearMap

theorem nonnegative_flip (h : Nonnegative x y L) : Nonnegative y x (flip L) :=
  fun p py px => h p px py

/-- The two near-source limits imply both matrix sign conditions. -/
theorem admissible (xy : x ≠ y) (h : Nonnegative x y L) : Admissible L :=
  ⟨positive_first xy h, positive_first xy.symm (nonnegative_flip h)⟩

private theorem erase_first (hz : first L = 0) (g : V) (S : Sym) (J : One) :
    L ((g, S), J) = L ((g, 0), J) := by
  have eq : ((g, S), J) = ((g, 0), J) + ((0, S), 0) := by simp [Prod.mk_add_mk]
  rw [eq, map_add]
  change _ + first L S = _
  simp [hz]

/-- Once the first matrix vanishes, the first gradient alone must have nonnegative
pairing with every direction. -/
private theorem grad_nonneg (xy : x ≠ y) (h : Nonnegative x y L) (hz : first L = 0) (d : V) :
    0 ≤ L ((d, 0), 0) := by
  by_cases hd : d = 0
  · subst d
    exact (map_zero L).symm.le
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 ≤ L (((atom d).1, 0), t ^ 2 • atom (x + t • d - y)) := by
    filter_upwards [near_sign h hd, self_mem_nhdsWithin] with t hs ht
    rw [erase_first hz] at hs
    apply nonneg_of_mul_nonneg_right _ (show 0 < t from ht)
    rw [← smul_eq_mul, ← map_smul, Prod.smul_def, Prod.smul_def, smul_zero, smul_smul,
      show t * t ^ 2 = t ^ 3 by ring]
    exact hs
  have hh : ContinuousAt (fun t : ℝ => atom (x + t • d - y)) 0 :=
    (continuous_atom (by simpa using sub_ne_zero.mpr xy : x + (0 : ℝ) • d - y ≠ 0)).comp
      (f := fun t : ℝ => x + t • d - y)
      (show ContinuousAt (fun t : ℝ => x + t • d - y) 0 by fun_prop)
  have cont : ContinuousAt (fun t : ℝ =>
      (((atom d).1, (0 : Sym)), t ^ 2 • atom (x + t • d - y))) 0 :=
    continuousAt_const.prodMk (ContinuousAt.smul (by fun_prop) hh)
  have lim := (L.continuous_of_finiteDimensional.tendsto _).comp
    (cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
  have sign := ge_of_tendsto lim ev
  simp only [zero_pow (by decide : 2 ≠ 0), zero_smul] at sign
  apply nonneg_of_mul_nonneg_right _ (one_div_pos.mpr (pow_pos (radius_pos hd) 3))
  rw [← smul_eq_mul, ← map_smul, Prod.smul_def, Prod.smul_def, smul_zero, smul_zero]
  exact sign

/-- If a matrix test vanishes then its gradient test must vanish too. -/
theorem left_zero (xy : x ≠ y) (h : Nonnegative x y L) (hz : first L = 0) (J : One) :
    L (J, 0) = 0 := by
  have nh := grad_nonneg xy h hz (-J.1)
  rw [show ((-J.1, 0), 0) = -(((J.1, 0), 0) : Two) by simp,
    map_neg] at nh
  change L ((J.1, J.2), 0) = 0
  rw [erase_first hz]
  exact le_antisymm (neg_nonneg.mp nh) (grad_nonneg xy h hz _)

/-- A nonzero form passing the physical tests must use a matrix slot. -/
theorem active (xy : x ≠ y) (h : Nonnegative x y L) (ne : L ≠ 0) : Active L := by
  unfold Active
  by_contra! no
  apply ne
  apply LinearMap.ext
  rintro ⟨A, B⟩
  have hb : L (0, B) = 0 := left_zero xy.symm (nonnegative_flip h) no.2 B
  rw [show (A, B) = (A, (0 : One)) + (0, B) by simp [Prod.mk_add_mk], map_add,
    left_zero xy h no.1, hb]
  simp

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Limits
