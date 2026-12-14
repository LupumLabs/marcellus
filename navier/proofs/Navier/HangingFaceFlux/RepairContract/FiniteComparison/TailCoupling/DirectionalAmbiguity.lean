import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeControls
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.Core

/-! Exact controls for what one directional action and approximate operator data can identify. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalAmbiguity

open Submodule Module.End SelectedBand
open DegreeEdgeControls (H vec line e z)

noncomputable section

private theorem vec_ext (x : H) : vec (x 0) (x 1) (x 2) = x := by
  ext i
  fin_cases i <;> rfl

private theorem add_vec (a b c d f g : ℝ) : vec a b c + vec d f g = vec (a+d) (b+f) (c+g) := by
  ext i
  fin_cases i <;> rfl

private theorem smul_vec (r a b c : ℝ) : r • vec a b c = vec (r*a) (r*b) (r*c) := by
  ext i
  fin_cases i <;> rfl

private theorem dot_vec (a b c d f g : ℝ) :
    inner ℝ (vec a b c) (vec d f g) = a*d + b*f + c*g := by
  simp [vec, PiLp.inner_apply, Fin.sum_univ_three, mul_comm, add_assoc]

private theorem norm_vec (a b c : ℝ) : ‖vec a b c‖^2 = a^2+b^2+c^2 := by
  rw [← real_inner_self_eq_norm_sq, dot_vec]
  ring

private theorem proj_vec (a b c d f g : ℝ) :
    (line (vec a b c)).starProjection (vec d f g) =
      ((a*d+b*f+c*g)/(a^2+b^2+c^2)) • vec a b c := by
  rw [Submodule.starProjection_singleton, norm_vec, dot_vec]
  rfl

private def first (p : ℝ) : H := vec 1 p 0
private def second (p : ℝ) : H := vec (-p) 1 0
private abbrev spectator : ℝ := 1/10
abbrev lower : ℝ := 1/20
abbrev upper : ℝ := 2299/10000

private def frame (p a b : ℝ) : H →L[ℝ] H :=
  a • (line (first p)).starProjection + b • (line (second p)).starProjection +
    spectator • (line z).starProjection

private theorem frame_symm (p a b : ℝ) : (frame p a b).toLinearMap.IsSymmetric :=
  (((line (first p)).starProjection_isSymmetric.smul (c := a) rfl).add
    ((line (second p)).starProjection_isSymmetric.smul (c := b) rfl)).add
    ((line z).starProjection_isSymmetric.smul (c := spectator) rfl)

private theorem frame_eval (p a b : ℝ) (x : H) :
    frame p a b x = a • (line (first p)).starProjection x + b • (line (second p)).starProjection x +
      spectator • (line z).starProjection x := rfl

private theorem frame_first (p a b : ℝ) : frame p a b (first p) = a • first p := by
  rw [frame_eval]
  simp only [first, second, proj_vec]
  have hh : (1*1 + p*p + (0:ℝ)*0)/(1^2+p^2+0^2) = 1 := by field_simp
  rw [hh]
  simp

private theorem frame_second (p a b : ℝ) : frame p a b (second p) = b • second p := by
  rw [frame_eval]
  simp only [first, second, proj_vec]
  have hh : ((-p)*(-p) + 1*1 + (0:ℝ)*0)/((-p)^2+1^2+0^2) = 1 := by field_simp
  rw [hh]
  simp

private theorem frame_spectator (p a b : ℝ) : frame p a b z = spectator • z := by
  rw [frame_eval]
  simp [first, second, proj_vec]

private theorem proj_frame_sum (p : ℝ) (x : H) :
    (line (first p)).starProjection x + (line (second p)).starProjection x +
      (line z).starProjection x = x := by
  rw [← vec_ext x]
  simp only [first, second, proj_vec, smul_vec, add_vec]
  have h : (1:ℝ)+p^2 ≠ 0 := by positivity
  have h' : p^2+(1:ℝ) ≠ 0 := by positivity
  congr 1 <;> simp <;> field_simp <;> ring

private theorem proj_pair (L : Submodule ℝ H) (x : H) :
    inner ℝ (L.starProjection x) x = ‖L.starProjection x‖^2 := by
  rw [← inner_projection_projection L x x, real_inner_self_eq_norm_sq]

private theorem frame_order (p a b : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (x : H) : 0 ≤ inner ℝ (frame p a b x) x ∧ inner ℝ (frame p a b x) x ≤ ‖x‖^2 := by
  have split : ‖x‖^2 = ‖(line (first p)).starProjection x‖^2 +
      ‖(line (second p)).starProjection x‖^2 + ‖(line z).starProjection x‖^2 := by
    conv_lhs => rw [← real_inner_self_eq_norm_sq]; enter [2]; rw [← proj_frame_sum p x]
    simp only [inner_add_left, proj_pair]
  rw [split]
  simp only [frame_eval, inner_add_left, real_inner_smul_left, proj_pair]
  exact ⟨by
    have ha' : 0 ≤ a := ha.1
    have hb' : 0 ≤ b := hb.1
    positivity, by
    have ha' := mul_le_of_le_one_left (sq_nonneg ‖(line (first p)).starProjection x‖) ha.2
    have hb' := mul_le_of_le_one_left (sq_nonneg ‖(line (second p)).starProjection x‖) hb.2
    have hz := mul_le_of_le_one_left (sq_nonneg ‖(line z).starProjection x‖)
      (by norm_num : spectator ≤ 1)
    linarith⟩

private theorem outside_eigenvector (T : H →L[ℝ] H) (symm : T.toLinearMap.IsSymmetric)
    {μ : ℝ} (hμ : μ ∉ Set.Icc lower upper) (x : H) (hx : T x = μ • x) :
    x ∈ (space T lower upper)ᗮ := by
  have le : space T lower upper ≤ (eigenspace T.toLinearMap μ)ᗮ := by
    apply iSup_le
    intro t v hv y hy
    exact symm.orthogonalFamily_eigenspaces (i := μ) (j := t.val)
      (fun he => hμ (he ▸ t.property)) ⟨y,hy⟩ ⟨v,hv⟩
  have he : x ∈ eigenspace T.toLinearMap μ := mem_eigenspace_iff.mpr hx
  exact (Submodule.orthogonal_le le) ((Submodule.le_orthogonal_orthogonal _) he)

private theorem project_split (p : ℝ) :
    e = (line (first p)).starProjection e + (line (second p)).starProjection e := by
  simpa [proj_vec] using (proj_frame_sum p e).symm

private theorem first_projection (p : ℝ) :
    ‖(line (first p)).starProjection e‖^2 = 1/(1+p^2) := by
  rw [first, proj_vec, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_vec]
  simp only [mul_one, mul_zero, add_zero, zero_pow (by decide : (2:ℕ) ≠ 0), one_pow]
  field_simp

private theorem frame_probe (p a b : ℝ) :
    frame p a b e = vec ((a+b*p^2)/(1+p^2)) ((a-b)*p/(1+p^2)) 0 := by
  rw [frame_eval]
  simp only [first, second, proj_vec, smul_vec, add_vec]
  have h : (1:ℝ)+p^2 ≠ 0 := by positivity
  have h' : p^2+(1:ℝ) ≠ 0 := by positivity
  congr 1 <;> simp <;> field_simp <;> ring

private def hit (t : ℝ) := frame t (lower+t^2/40) (1/40)
private def miss (t : ℝ) := frame (-t/10) (lower-t^2/400) (3/10)

/-- The mass of the physical probe in the complete closed spectral interval. -/
def mass (T : H →L[ℝ] H) : ℝ := ‖(space T lower upper).starProjection e‖^2

private theorem spectator_mem (p a b : ℝ) : z ∈ space (frame p a b) lower upper :=
  eigenspace_le _ (by norm_num : spectator ∈ Set.Icc lower upper) (mem_eigenspace_iff.mpr
    (frame_spectator p a b))

private theorem nonempty_frame (p a b : ℝ) : space (frame p a b) lower upper ≠ ⊥ := by
  intro hz
  have hm := spectator_mem p a b
  rw [hz, Submodule.mem_bot] at hm
  have he := congrArg (fun v : H => v 2) hm
  change (1:ℝ) = 0 at he
  norm_num at he

private theorem probe_hit (t : ℝ) : hit t e = vec lower (t/40) 0 := by
  rw [hit, frame_probe]
  have hn : (1:ℝ)+t^2 ≠ 0 := by positivity
  congr 1 <;> field_simp <;> ring

private theorem probe_miss (t : ℝ) : miss t e = vec lower (t/40) 0 := by
  rw [miss, frame_probe]
  have hn : (1:ℝ)+(-t/10)^2 ≠ 0 := by positivity
  congr 1 <;> field_simp <;> ring

private theorem mass_hit {t : ℝ} (ht : 0 < t) (hle : t ≤ 1) : mass (hit t) = 1/(1+t^2) := by
  have a : lower+t^2/40 ∈ Set.Icc lower upper := by
    constructor <;> nlinarith [sq_nonneg t, mul_nonneg (sub_nonneg.mpr hle) ht.le]
  have bv : (1/40 : ℝ) ∉ Set.Icc lower upper := by norm_num
  have h₁ : (line (first t)).starProjection e ∈ space (hit t) lower upper := by
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp ((line (first t)).starProjection_apply_mem e)
    rw [← hr]
    exact (space (hit t) lower upper).smul_mem _ (eigenspace_le _ a (mem_eigenspace_iff.mpr (frame_first ..)))
  have h₂ : (line (second t)).starProjection e ∈ (space (hit t) lower upper)ᗮ := by
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp ((line (second t)).starProjection_apply_mem e)
    rw [← hr]
    exact ((space (hit t) lower upper)ᗮ).smul_mem _
      (outside_eigenvector (hit t) (frame_symm t _ _) bv _ (frame_second t _ _))
  have eq : (space (hit t) lower upper).starProjection e = (line (first t)).starProjection e := by
    apply Submodule.eq_starProjection_of_mem_orthogonal h₁
    rw [show e-(line (first t)).starProjection e = (line (second t)).starProjection e by
      nth_rw 1 [project_split t]
      abel]
    exact h₂
  rw [mass, eq, first_projection]

private theorem mass_miss {t : ℝ} (ht : 0 < t) : mass (miss t) = 0 := by
  have av : lower-t^2/400 ∉ Set.Icc lower upper := by
    intro h
    nlinarith [sq_pos_of_pos ht, h.1]
  have bv : (3/10 : ℝ) ∉ Set.Icc lower upper := by norm_num
  let p := -t/10
  have h₁ : (line (first p)).starProjection e ∈ (space (miss t) lower upper)ᗮ := by
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp ((line (first p)).starProjection_apply_mem e)
    rw [← hr]
    exact ((space (miss t) lower upper)ᗮ).smul_mem _
      (outside_eigenvector (miss t) (frame_symm p _ _) av _ (frame_first p _ _))
  have h₂ : (line (second p)).starProjection e ∈ (space (miss t) lower upper)ᗮ := by
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp ((line (second p)).starProjection_apply_mem e)
    rw [← hr]
    exact ((space (miss t) lower upper)ᗮ).smul_mem _
      (outside_eigenvector (miss t) (frame_symm p _ _) bv _ (frame_second p _ _))
  have hm : e ∈ (space (miss t) lower upper)ᗮ := by
    rw [project_split p]
    exact Submodule.add_mem _ h₁ h₂
  rw [mass, (space (miss t) lower upper).starProjection_apply_eq_zero_iff.mpr hm, norm_zero, zero_pow (by decide)]

/-- Even the entire exact first action and nonempty bands can leave nearly all of the
unit probe mass undetermined. The nonempty part in the second model is invisible to it. -/
theorem one_action {δ : ℝ} (hδ : 0 < δ) :
    ∃ A B : H →L[ℝ] H,
      A.toLinearMap.IsSymmetric ∧ B.toLinearMap.IsSymmetric ∧
      (∀ x, 0 ≤ inner ℝ (A x) x ∧ inner ℝ (A x) x ≤ ‖x‖^2) ∧
      (∀ x, 0 ≤ inner ℝ (B x) x ∧ inner ℝ (B x) x ≤ ‖x‖^2) ∧
      space A lower upper ≠ ⊥ ∧ space B lower upper ≠ ⊥ ∧ A e = B e ∧
      1-δ < mass A ∧ mass B = 0 := by
  let t : ℝ := min (1/2) (δ/2)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have hhalf : t ≤ 1/2 := min_le_left ..
  have hle : t ≤ 1 := by linarith
  have hd : t ≤ δ/2 := min_le_right ..
  have hsq : t^2 ≤ t := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hle)]
  refine ⟨hit t, miss t, frame_symm t _ _, frame_symm (-t/10) _ _, ?_, ?_, nonempty_frame t _ _,
    nonempty_frame (-t/10) _ _,
    (probe_hit t).trans (probe_miss t).symm, ?_, mass_miss ht⟩
  · apply frame_order
    · constructor <;> nlinarith [sq_nonneg t]
    · norm_num
  · apply frame_order
    · constructor <;> nlinarith [sq_nonneg t]
    · norm_num
  rw [mass_hit ht hle, lt_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hδ.le (sq_nonneg t)]

theorem one_action_at_one_percent :
    hit (1/100) e = miss (1/100) e ∧ mass (hit (1/100)) = 10000/10001 ∧ mass (miss (1/100)) = 0 := by
  refine ⟨(probe_hit _).trans (probe_miss _).symm, ?_, mass_miss (by norm_num)⟩
  rw [mass_hit (by norm_num) (by norm_num)]
  norm_num

private theorem face_probe (a : ℝ) : frame 0 a (1/2) e = a • e := frame_first 0 a (1/2)

private theorem norm_probe : ‖e‖^2 = 1 := by simpa using norm_vec 1 0 0

private theorem probe_in {a : ℝ} (ha : a ∈ Set.Icc lower upper) : mass (frame 0 a (1/2)) = 1 := by
  rw [mass, (space (frame 0 a (1/2)) lower upper).starProjection_eq_self_iff.mpr
    (eigenspace_le _ ha (mem_eigenspace_iff.mpr (face_probe a))), norm_probe]

private theorem probe_out {a : ℝ} (ha : a ∉ Set.Icc lower upper) : mass (frame 0 a (1/2)) = 0 := by
  have he := outside_eigenvector (frame 0 a (1/2)) (frame_symm 0 a (1/2)) ha e (face_probe a)
  rw [mass, (space (frame 0 a (1/2)) lower upper).starProjection_apply_eq_zero_iff.mpr he,
    norm_zero, zero_pow (by decide)]

/-- Arbitrarily close positive contractions can move the entire observed mass across
the band endpoint. A common invisible eigenvector keeps each band nonempty. -/
theorem small_operator_error {ε : ℝ} (hε : 0 < ε) :
    ∃ A B : H →L[ℝ] H,
      A.toLinearMap.IsSymmetric ∧ B.toLinearMap.IsSymmetric ∧
      (∀ x, 0 ≤ inner ℝ (A x) x ∧ inner ℝ (A x) x ≤ ‖x‖^2) ∧
      (∀ x, 0 ≤ inner ℝ (B x) x ∧ inner ℝ (B x) x ≤ ‖x‖^2) ∧
      space A lower upper ≠ ⊥ ∧ space B lower upper ≠ ⊥ ∧ ‖A-B‖ < ε ∧
      mass A = 1 ∧ mass B = 0 := by
  let t : ℝ := min (1/100) (ε/4)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have small : t ≤ 1/100 := min_le_left ..
  have htε : t ≤ ε/4 := min_le_right ..
  let a := lower+t
  let b := lower-t
  have ha : a ∈ Set.Icc lower upper := by
    constructor <;> dsimp [a, lower, upper] <;> linarith
  have hb : b ∉ Set.Icc lower upper := by intro h; have := h.1; dsimp [b] at this; linarith
  refine ⟨frame 0 a (1/2), frame 0 b (1/2), frame_symm 0 a (1/2), frame_symm 0 b (1/2),
    frame_order _ _ _ ?_ (by norm_num), frame_order _ _ _ ?_ (by norm_num),
    nonempty_frame 0 a (1/2), nonempty_frame 0 b (1/2), ?_, probe_in ha, probe_out hb⟩
  · constructor <;> dsimp [a, lower] <;> linarith
  · constructor <;> dsimp [b, lower] <;> linarith
  have eq : frame 0 a (1/2) - frame 0 b (1/2) = (a-b) • (line e).starProjection := by
    rw [sub_smul, frame, frame]
    change _ + _ + _ - (_ + _ + _) =
      a • (line (first 0)).starProjection - b • (line (first 0)).starProjection
    abel
  have hd : a-b = 2*t := by dsimp [a,b]; ring
  have hp : ‖(line e).starProjection‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
      simpa only [one_mul] using (line e).norm_starProjection_apply_le x)
  rw [eq, hd, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2*t)]
  exact (mul_le_of_le_one_right (by positivity) hp).trans_lt (by linarith)

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DirectionalAmbiguity
