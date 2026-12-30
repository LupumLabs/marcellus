import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayDualAtom
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayUpper

/-! # A physical two-point comparison on the perpendicular bisector

For two candidate maxima, combine a strictly positive multiple of the lower
vertical Hessian, nonnegative multiples of the upper vertical Hessian and
the upper mass, and the difference of the vertical field components. The
marks contribute zero. Every far site contributes nonnegatively. This
forces a negative contribution from a near label. In particular three
independent scalar restrictions on the only near pole follow.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayDual

open Challenge Electrostatics Ridge RidgeFar RidgeAxisFrame RidgeRayField
  RidgeRayDualAtom RidgeRayDualMark Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l k : Fin n} {v e : Space}
  {b x y : ℝ} (A : Axes p i l v e b)

/-- Common ratio of distances to either mark. -/
def ratio (x y : ℝ) := dist (A.axis y) (p i) / dist (A.axis x) (p i)

/-- The signed comparison contribution from one unit source. -/
def test (x y : ℝ) (j : Fin n) :=
  atom (scale (x / y) (ratio A x y)) (cap (x / y) (ratio A x y)) (x - A.z j) (y - A.z j)
    (dist (A.axis x) (p j)) (dist (A.axis y) (p j))

theorem diff (j : Fin n) (x y : ℝ) :
    dist (A.axis y) (p j) ^ 2 - dist (A.axis x) (p j) ^ 2 =
      (y - A.z j) ^ 2 - (x - A.z j) ^ 2 := by
  rw [dist_sq,dist_sq,add_sub_add_left_eq_sub]

theorem mark_zero {j : Fin n} (hm : j = i ∨ j = l) (hx : 0 < x) (xy : x < y) :
    test A x y j = 0 := by
  obtain ⟨hz,hB⟩ := RidgeRayUpper.mark A hm
  have equal (t : ℝ) : dist (A.axis t) (p j) = dist (A.axis t) (p i) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,dist_sq,hz,hB,sub_zero,(A.mark_dist t).1]
  have pos (t : ℝ) : 0 < dist (A.axis t) (p j) := by
    have hp := A.pos
    have eq := (A.mark_dist t).1
    rw [equal]
    nlinarith [dist_nonneg (x := A.axis t) (y := p i),sq_pos_of_pos hp,sq_nonneg t]
  have hy := hx.trans xy
  rw [test,ratio,← equal y,← equal x]
  exact RidgeRayDualAtom.zero (pos x) (pos y) (by linarith)
    (by rw [hz,sub_zero]; exact hy.ne') (by simp [hz]) (diff A j x y)

private theorem formula (q : Fin n → ℝ) (off : ∀ j, A.axis x ≠ p j)
    (out : ∀ j, A.axis y ≠ p j) (k C : ℝ) :
    (∑ j, q j * atom k C (x - A.z j) (y - A.z j)
      (dist (A.axis x) (p j)) (dist (A.axis y) (p j))) =
      iteratedFDeriv ℝ 2 (potential q p) (A.axis x) ![A.u,A.u] +
      (k - 1 + C / 3) * iteratedFDeriv ℝ 2 (potential q p) (A.axis y) ![A.u,A.u] +
      C / 3 * (∑ j, weight p q (A.axis y) j) +
      k / (y - x) * (RidgeAxisField.vertical A q y - RidgeAxisField.vertical A q x) := by
  rw [Offplane.hessian_self off,Offplane.hessian_self out,A.up,one_pow,mul_one,mul_one]
  simp only [RidgeAxisField.vertical,field,sum_inner,real_inner_smul_left,proj,
    mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [atom,curvature,curvature,sub_sub_sub_cancel_right]
  unfold weight
  ring

/-- The dual is strictly negative on the combination representing actual maxima. -/
theorem strict (hx : 0 < x) (xy : x < y)
    (h : Maximum p q v b (A.axis x)) (h' : Maximum p q v b (A.axis y)) :
    ∑ j, q j * test A x y j < 0 := by
  obtain ⟨off,fx⟩ := mem_iff.mp h.1
  obtain ⟨out,fy⟩ := mem_iff.mp h'.1
  have mass := ((Offplane.crest_iff A.f.unit A.f.level h'.2.1 out).mp h'.2.2).1
  have hy := hx.trans xy
  have T : 0 < ratio A x y := div_pos (dist_pos.mpr (out i)) (dist_pos.mpr (off i))
  obtain ⟨c,k⟩ := signs (div_pos hx hy) ((div_lt_one hy).mpr xy) T
  unfold test
  rw [formula A q off out,RidgeAxisField.vertical,RidgeAxisField.vertical,fx,fy,
    inner_zero_left,sub_zero,mul_zero,add_zero]
  exact add_neg_of_neg_of_nonpos (add_neg_of_neg_of_nonpos (h.2.2 _ A.vertical A.u_ne)
    (mul_nonpos_of_nonneg_of_nonpos k (h'.2.2 _ A.vertical A.u_ne).le))
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) mass.le)

/-- The two maxima require some active near source with negative test value. -/
theorem witness (pos : ∀ j, j ≠ i → j ≠ l → 0 ≤ q j) (hx : 0 < x) (xy : x < y)
    (h : Maximum p q v b (A.axis x)) (h' : Maximum p q v b (A.axis y)) :
    ∃ j ∈ rest i l, 0 < q j ∧ p j ∈ side p i e ∧ test A x y j < 0 := by
  obtain ⟨j,neg⟩ : ∃ j, q j * test A x y j < 0 := by
    by_contra! none
    exact (strict A hx xy h h').not_ge (sum_nonneg fun j _ => none j)
  have nm : ¬(j = i ∨ j = l) := by
    intro hm
    rw [mark_zero A hm hx xy,mul_zero] at neg
    exact lt_irrefl _ neg
  obtain ⟨ji,jl⟩ := not_or.mp nm
  have hj := pos j ji jl
  have bad := neg_of_mul_neg_right neg hj
  have nz : 0 < q j := hj.lt_of_ne fun eq => by rw [← eq,zero_mul] at neg; exact lt_irrefl _ neg
  refine ⟨j,mem_rest.mpr ⟨ji,jl⟩,nz,(A.mem_side _).mpr ?_,bad⟩
  apply lt_of_not_ge
  intro hz
  have off := (mem_iff.mp h.1).1
  have out := (mem_iff.mp h'.1).1
  have T : 0 < ratio A x y := div_pos (dist_pos.mpr (out i)) (dist_pos.mpr (off i))
  have lo : (x - A.z j) ^ 2 ≤ dist (A.axis x) (p j) ^ 2 := by
    rw [dist_sq]
    exact le_add_of_nonneg_left (B_nonneg A j)
  exact bad.not_ge (far hx xy hz T (dist_pos.mpr (off j)) (dist_pos.mpr (out j))
    lo (diff A j x y))

/-- With just one near site its jet is forced to violate the dual test. -/
theorem necessary (s : Single p q i l k v e b) (hx : 0 < x) (xy : x < y)
    (h : Maximum p q v b (A.axis x)) (h' : Maximum p q v b (A.axis y)) :
    test A x y k < 0 := by
  obtain ⟨j,_,pos,up,neg⟩ := witness A (fun j ji jl => (s.pos j ji jl).le) hx xy h h'
  have eq : j = k := (Set.mem_singleton_iff.mp <| sources s ▸
    (show j ∈ {j | 0 < q j ∧ p j ∈ side p i e} from ⟨pos,up⟩))
  exact eq ▸ neg

/-- No pair below an axial near pole. The far sites are arbitrary. -/
theorem below (s : Single p q i l k v e b) (hx : 0 < x) (xy : x < y)
    (higher : y < A.z k) (equidistant : dist (p k) (p i) = dist (p k) (p l))
    (h : Maximum p q v b (A.axis x)) (h' : Maximum p q v b (A.axis y)) : False := by
  have off := (mem_iff.mp h.1).1
  have out := (mem_iff.mp h'.1).1
  have T : 0 < ratio A x y := div_pos (dist_pos.mpr (out i)) (dist_pos.mpr (off i))
  have distance (z : ℝ) (hz : z < A.z k) : dist (A.axis z) (p k) = -(z - A.z k) := by
    rw [← A.site k equidistant,A.axis_dist,abs_of_neg (sub_neg.mpr hz)]
  have neg := necessary A s hx xy h h'
  rw [test,distance x (xy.trans higher),distance y higher] at neg
  have hy := hx.trans xy
  exact neg.not_ge (axial_above (div_pos hx hy) ((div_lt_one hy).mpr xy) T
    (sub_lt_sub_right xy _) (sub_neg.mpr higher))

/-- A nonpositive gradient coefficient excludes even an off-axis near pole
at or above the higher observation. -/
theorem displaced (s : Single p q i l k v e b) (hx : 0 < x) (xy : x < y)
    (higher : y ≤ A.z k) (coeff : scale (x / y) (ratio A x y) ≤ 0)
    (h : Maximum p q v b (A.axis x)) (h' : Maximum p q v b (A.axis y)) : False := by
  have off := (mem_iff.mp h.1).1
  have out := (mem_iff.mp h'.1).1
  have T : 0 < ratio A x y := div_pos (dist_pos.mpr (out i)) (dist_pos.mpr (off i))
  have hy := hx.trans xy
  exact (necessary A s hx xy h h').not_ge (above (div_pos hx hy) ((div_lt_one hy).mpr xy)
    T coeff (sub_lt_sub_right xy _) (sub_nonpos.mpr higher)
    (dist_pos.mpr (off k)) (dist_pos.mpr (out k)) (diff A k x y))

/-- A nonnegative gradient coefficient controls an intervening pole with
offset small relative to both vertical separations. -/
theorem middle (s : Single p q i l k v e b) (hx : 0 < x) (xy : x < y)
    (higher : x < A.z k) (lower : A.z k < y) (coeff : 0 ≤ scale (x / y) (ratio A x y))
    (lo : B A k ≤ 2 * (x - A.z k) ^ 2) (hi : B A k ≤ 2 * (y - A.z k) ^ 2)
    (h : Maximum p q v b (A.axis x)) (h' : Maximum p q v b (A.axis y)) : False := by
  have off := (mem_iff.mp h.1).1
  have out := (mem_iff.mp h'.1).1
  have T : 0 < ratio A x y := div_pos (dist_pos.mpr (out i)) (dist_pos.mpr (off i))
  have hy := hx.trans xy
  exact (necessary A s hx xy h h').not_ge (between (div_pos hx hy) ((div_lt_one hy).mpr xy)
    T coeff (sub_neg.mpr higher) (sub_pos.mpr lower)
    (dist_pos.mpr (off k)) (dist_pos.mpr (out k))
    (by rw [dist_sq]; linarith) (by rw [dist_sq]; linarith))

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayDual
