import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallRankFrame

/-! # A vanishing residual at every site forces zero planar trace

The marked coordinates of the forces are unchanged by a direct similarity.
The reflection classification in the normalized frame therefore yields
equal distances in any frame. Subtracting the two gradient equations gives
zero signed inverse-cube sum. This excludes the exceptional rank whenever
one test jet has negative trace.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallRankDistance

open Jet Exclusion DependRays SmallRankFrame SmallRankMap ModeCanonical Inversion
open ModeNormalize ModeTurn Finset

set_option autoImplicit false
noncomputable section

variable {x y a b d : V} {p : Fin 4 → V} {q : Fin 4 → ℝ}

theorem normalized (inj : Function.Injective p) (ab : a ≠ b) (opp : Opposite a b 0 e)
    (hx : ∀ i, p i ≠ 0) (hy : ∀ i, p i ≠ e)
    (same : ∀ i, SmallRankFrame.diff 0 e a b (p i) = 0) (i : Fin 4) :
    radius (p i - e) = radius (p i - 0) := by
  let M := transform (force 0 a) (force 0 b) (force e a) (force e b)
  let r (j) := radius (p j-e) / radius (p j)
  have h (j) : Law M (p j) (r j) := law (hx j) (hy j) (common_map ab opp (same j))
  have hd : SmallRankMap.det M < 0 := orientation (sign ab opp)
  have he := (SmallRankMirror.mirror inj h hd i).1
  rw [sub_zero]
  exact (div_eq_one_iff_eq (radius_pos (hx i)).ne').mp he

theorem move_force (d o z p : V) :
    force (move d o z) (move d o p) = (1 / radius d ^ 3) • turn d (force z p) := by
  simp only [force,atom,ModeNormalize.diff,ModeTurn.length,map_smul,smul_smul,mul_pow]
  rw [one_div,one_div,one_div,mul_inv]

private theorem move_area (d o z p q : V) :
    area (force (move d o z) (move d o p)) (force (move d o z) (move d o q)) =
      ((1 / radius d ^ 3)^2 * radius d ^ 2) * area (force z p) (force z q) := by
  rw [move_force,move_force,mul_assoc,← ModeTurn.det]
  simp only [area,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem move_coeff (hd : d ≠ 0) (o z a b p : V) :
    coeff (move d o z) (move d o a) (move d o b) (move d o p) = coeff z a b p := by
  have h : ((1 / radius d ^ 3)^2 * radius d ^ 2) ≠ 0 := by
    have h := radius_pos hd
    positivity
  ext <;> simp only [coeff,coords,LinearMap.coe_mk,AddHom.coe_mk,move_area,
    mul_div_mul_left _ _ h]

theorem distances (inj : Function.Injective p) (ab : a ≠ b) (opp : Opposite a b x y)
    (hx : ∀ i, p i ≠ x) (hy : ∀ i, p i ≠ y)
    (same : ∀ i, SmallRankFrame.diff x y a b (p i) = 0) (i : Fin 4) :
    radius (p i - y) = radius (p i - x) := by
  have xy := (distinct opp).1
  let d := invert (y-x)
  have hd : d ≠ 0 := invert_ne (sub_ne_zero.mpr xy.symm)
  have im := ModeNormalize.inj x hd
  have first : move d x x = 0 := (observed xy).1
  have second : move d x y = e := (observed xy).2
  have h := ModeNormalize.side x hd ab opp
  rw [first,second] at h
  have offx (j) : (move d x ∘ p) j ≠ 0 := (im.ne (hx j)).trans_eq first
  have offy (j) : (move d x ∘ p) j ≠ e := (im.ne (hy j)).trans_eq second
  have he (j) : SmallRankFrame.diff 0 e (move d x a) (move d x b) ((move d x ∘ p) j) = 0 := by
    rw [← first,← second,Function.comp_apply,SmallRankFrame.diff,move_coeff hd,move_coeff hd]
    rw [first]
    exact same j
  have eq := normalized (im.comp inj) (im.ne ab) h offx offy he i
  rw [← second,← first,Function.comp_apply,ModeNormalize.diff,ModeNormalize.diff,
    ModeTurn.length,ModeTurn.length] at eq
  exact mul_left_cancel₀ (radius_pos hd).ne' eq

/-- Equal distances at every site determine the change of gradient by the trace. -/
theorem change (hx : ∀ i, p i ≠ x) (dist : ∀ i, radius (p i - y) = radius (p i - x)) :
    (load p x q).1 - (load p y q).1 = tr (load p x q).2 • (y-x) := by
  change (∑ i, q i • atom (p i - x)).1 - (∑ i, q i • atom (p i - y)).1 =
    tr (∑ i, q i • atom (p i - x)).2 • (y-x)
  rw [Prod.fst_sum,Prod.fst_sum,Prod.snd_sum,map_sum,Finset.sum_smul,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Prod.smul_fst,Prod.smul_fst,Prod.smul_snd,map_smul,tr_atom (sub_ne_zero.mpr (hx i)),
    smul_eq_mul,mul_smul]
  simp only [atom,dist,← smul_sub,sub_sub_sub_cancel_left]

theorem nonzero (inj : Function.Injective p) (ab : a ≠ b) (opp : Opposite a b x y)
    (hx : ∀ i, p i ≠ x) (hy : ∀ i, p i ≠ y)
    (gx : (load p x q).1 = 0) (gy : (load p y q).1 = 0) (ht : tr (load p x q).2 ≠ 0) :
    ∃ i, SmallRankFrame.diff x y a b (p i) ≠ 0 := by
  by_contra! h
  have eq := change (q := q) hx (distances inj ab opp hx hy h)
  rw [gx,gy,sub_self] at eq
  exact (smul_ne_zero ht (sub_ne_zero.mpr (distinct opp).1.symm)) eq.symm

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallRankDistance
