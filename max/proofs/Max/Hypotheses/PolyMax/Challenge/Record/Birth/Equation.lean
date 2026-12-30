import Max.Hypotheses.PolyMax.Challenge.Record.Birth.Profile

/-! # Returning from the normalized equation to physical space -/

namespace Max.Hypotheses.PolyMax.Challenge.Record.Birth

open Electrostatics Filter Topology
open Conditioned.WeakSite

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {e : Space}
    {i : Fin n} {t c : ℝ}

def param (r : ℝ) : ℝ × ℝ := (r, r * |r|)

theorem param_zero : Tendsto param (𝓝 0) (𝓝 0) := by
  simpa [param] using! (show Continuous param by unfold param; fun_prop).tendsto 0

private theorem separated (p : Fin n → Space) (q : Fin n → ℝ)
    (i : Fin n) (e : Space) (t s : ℝ) (x : Space) :
    field (shift p i e s) (split q i t) x =
      source t (x - (p i + s • e)) + source (q i - t) (x - p i) + rest p q i x := by
  have eq : field (shift p i e s) (split q i t) x = ∑ j,
      source (split q i t j) (x - shift p i e s j) := by
    simp only [field, weight, dist_eq_norm, source]
  rw [eq, Fin.sum_univ_succ, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [shift_zero, shift_succ, split_zero, split_succ_self, ← add_assoc]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [split_succ_of_ne q t (Finset.mem_erase.mp hj).1]

private theorem scale (b : ℝ) (z : Space) {r : ℝ} (hr : r ≠ 0) :
    (r * |r|) • source b (r • z) = source b z := by
  rw [source, source, norm_smul, Real.norm_eq_abs, mul_pow, smul_smul, smul_smul]
  congr 1
  rw [pow_succ |r| 2, sq_abs]
  field_simp

private theorem rescale (z : Space) (hc : 0 < c) (rel : t / c^2 = t - q i) :
    source (q i - t) z = -source t (c • z) := by
  rw [source, source, norm_smul, Real.norm_of_nonneg hc.le,
    smul_smul, ← neg_smul, mul_pow, ← neg_sub, ← rel, neg_div]
  congr 1
  rw [div_mul_eq_mul_div, ← div_div]
  field_simp

theorem equation (p : Fin n → Space) (e : Space)
    (hc : 0 < c) (rel : t / c^2 = t - q i) {r : ℝ} (hr : r ≠ 0) (z : Space) :
    profile p q i e t c (param r) z = (r * |r|) •
      field (shift p i e (r * (1-c))) (split q i t) (p i + r • z) := by
  rw [separated, add_sub_add_left_eq_sub, mul_smul r (1-c), ← smul_sub,
    add_sub_cancel_left, smul_add, smul_add, scale _ _ hr, scale _ _ hr,
    rescale z hc rel, ← sub_eq_add_neg]
  rfl

theorem lift_regular (hc : 0 < c) (rel : t / c^2 = t - q i) {r : ℝ} (hr : r ≠ 0)
    {z : Space} (off : ∀ j, p i + r • z ≠ shift p i e (r * (1-c)) j)
    (reg : profile p q i e t c (param r) z = 0 ∧
      Function.Bijective (fderiv ℝ (profile p q i e t c (param r)) z)) :
    Nondegenerate (shift p i e (r * (1-c))) (split q i t) (p i + r • z) := by
  let F := field (shift p i e (r * (1-c))) (split q i t)
  have nz := mul_ne_zero hr (abs_ne_zero.mpr hr)
  refine ⟨⟨off, (smul_eq_zero.mp ((equation p e hc rel hr z).symm.trans reg.1)).resolve_left nz⟩,
    ?_⟩
  have hD := (hasStrictFDerivAt_field (q := split q i t) off).hasFDerivAt
  have hx := ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul r).const_add (p i)
  have comp := ((hD.comp z hx).const_smul (r * |r|)).fderiv
  have eq (v : Space) :
      fderiv ℝ (profile p q i e t c (param r)) z v =
        (r * |r|) • fderiv ℝ F (p i + r • z) (r • v) := by
    rw [funext (equation p e hc rel hr), show fderiv ℝ F _ = _ from hD.fderiv]
    exact congrArg (fun L : Space →L[ℝ] Space => L v) comp
  have inj : Function.Injective (fderiv ℝ F (p i + r • z)) := by
    intro v w h
    obtain ⟨v,rfl⟩ := (MulAction.bijective₀ (α := Space) hr).2 v
    obtain ⟨w,rfl⟩ := (MulAction.bijective₀ (α := Space) hr).2 w
    exact congrArg _ (reg.2.1 (by rw [eq, eq, h]))
  exact ⟨inj, (LinearMap.injective_iff_surjective (f :=
    (fderiv ℝ F (p i + r • z)).toLinearMap)).mp inj⟩

end
end Max.Hypotheses.PolyMax.Challenge.Record.Birth
