import Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelCapture
import Max.Hypotheses.Electrostatics.JetPersistence

/-! # A regular branch at the end of a target ray

Write the target as c/t² for t > 0. Invert the contribution of one pole after
subtracting the field of the other charges. The new equation extends across
t = 0, with the identity as its spatial derivative at the pole. Its local
implicit function gives an actual solution and exhausts all solutions in
that neighborhood. The field determinant has the opposite sign to the pole.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPole

open Electrostatics Level Filter Topology Finset
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n} {x c : Space} {t : ℝ}

def radial (u : Space) := (‖u‖^3)⁻¹ • u

def inverse (v : Space) := (‖v‖ * Real.sqrt ‖v‖)⁻¹ • v

theorem left (u : Space) : inverse (radial u) = u := by
  by_cases hu : u = 0
  · simp [hu,radial,inverse]
  have pos := norm_pos_iff.mpr hu
  have eq : ‖radial u‖ = (‖u‖^2)⁻¹ := by
    rw [radial,norm_smul,Real.norm_of_nonneg (by positivity)]
    field_simp
  rw [inverse,eq,Real.sqrt_inv,Real.sqrt_sq pos.le,radial,smul_smul]
  convert one_smul ℝ u using 2
  field_simp

theorem right (v : Space) : radial (inverse v) = v := by
  by_cases hv : v = 0
  · simp [hv,radial,inverse]
  have pos := norm_pos_iff.mpr hv
  have root := Real.sqrt_pos.mpr pos
  have eq : ‖inverse v‖ = (Real.sqrt ‖v‖)⁻¹ := by
    rw [inverse,norm_smul,Real.norm_of_nonneg (by positivity)]
    field_simp
  rw [radial,eq,inverse,smul_smul]
  convert one_smul ℝ v using 2
  field_simp
  nlinarith [Real.sq_sqrt (norm_nonneg v)]

theorem radial_scale (ht : 0 < t) (u : Space) :
    radial (t⁻¹ • u) = t^2 • radial u := by
  by_cases hu : u = 0
  · simp [hu,radial]
  have pos := norm_pos_iff.mpr hu
  rw [radial,norm_smul,Real.norm_of_nonneg (by positivity),radial,smul_smul,smul_smul]
  congr 1
  field_simp

def rest (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) :=
  ∑ j ∈ univ.erase i, weight p q x j • (x-p j)

theorem split (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) :
    field p q x = q i • radial (x-p i) + rest p q i x := by
  rw [field,← add_sum_erase _ _ (mem_univ i),rest,radial,smul_smul]
  rfl

def bias (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (c : Space) (t : ℝ) (x : Space) :=
  (q i)⁻¹ • (c - t^2 • rest p q i x)

def equation (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (c : Space) (t : ℝ)
    (x : Space) :=
  x-p i - t • inverse (bias p q i c t x)

theorem equation_iff (hi : q i ≠ 0) (ht : 0 < t) :
    equation p q i c t x = 0 ↔ field p q x = (t^2)⁻¹ • c := by
  rw [equation,sub_eq_zero,← inv_smul_eq_iff₀ ht.ne']
  have eq (u v : Space) : u = inverse v ↔ radial u = v :=
    ⟨fun h => h ▸ right v,fun h => h ▸ (left u).symm⟩
  rw [eq,radial_scale ht,bias,eq_inv_smul_iff₀ hi,eq_sub_iff_add_eq,split _ _ i,
    eq_inv_smul_iff₀ (pow_ne_zero _ ht.ne'),smul_add,smul_comm (q i)]

theorem smooth (hp : Function.Injective p) (hi : q i ≠ 0) (hc : c ≠ 0) :
    ContDiffAt ℝ 1 (Function.uncurry (equation p q i c)) (0,p i) := by
  have r : ContDiffAt ℝ 1 (rest p q i) (p i) := by
    apply ContDiffAt.sum
    intro j hj
    have ne := hp.ne (mem_erase.mp hj).1.symm
    exact (contDiffAt_const.div ((contDiffAt_id.dist ℝ contDiffAt_const ne).pow 3)
      (pow_ne_zero _ (dist_ne_zero.mpr ne))).smul (contDiffAt_id.sub contDiffAt_const)
  have b : ContDiffAt ℝ 1 (Function.uncurry (bias p q i c)) (0,p i) :=
    by
      unfold Function.uncurry bias
      exact (contDiffAt_const (c := (q i)⁻¹)).smul
        ((contDiffAt_const (c := c)).sub ((contDiffAt_id.fst.pow 2).smul
          (r.comp (f := Prod.snd) ((0:ℝ),p i) contDiffAt_id.snd)))
  have nz : Function.uncurry (bias p q i c) (0,p i) ≠ 0 := by
    simp [Function.uncurry,bias,smul_ne_zero (inv_ne_zero hi) hc]
  have h := b.norm ℝ nz
  have hn := norm_ne_zero_iff.mpr nz
  refine (contDiffAt_id.snd.sub contDiffAt_const).sub (contDiffAt_id.fst.smul ?_)
  exact ((h.mul (h.sqrt hn)).inv
    (mul_ne_zero hn (Real.sqrt_pos.mpr (norm_pos_iff.mpr nz)).ne')).smul b

theorem branch (hp : Function.Injective p) (hi : q i ≠ 0) (hc : c ≠ 0) :
    ∃ g : ℝ → Space, g 0 = p i ∧ ContinuousAt g 0 ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), Regular p q ((t^2)⁻¹ • c) (g t) ∧
        (fderiv ℝ (field p q) (g t)).det * q i < 0) ∧
      ∀ᶠ z : ℝ × Space in 𝓝 (0,p i), 0 < z.1 →
        field p q z.2 = (z.1^2)⁻¹ • c → g z.1 = z.2 := by
  have base : equation p q i c 0 = fun y => y - p i := by funext y; simp [equation]
  have bij : Function.Bijective (fderiv ℝ (equation p q i c 0) (p i)) := by
    rw [base,fderiv_sub_const]
    simpa using (Function.bijective_id : Function.Bijective (id : Space → Space))
  obtain ⟨g,h,cg,reg,uniq⟩ := JetPersistence.persistence_unique_at (smooth hp hi hc)
    (by simp [base]) bij
  refine ⟨g,h,cg,?_,?_⟩
  · have no : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, t^2 • field p q (p j) ≠ c := by
      refine eventually_all.mpr fun j => ?_
      exact ((continuousAt_id.pow 2).smul continuousAt_const).eventually_ne (by simpa using hc.symm)
    have lim : Tendsto g (𝓝 0) (𝓝 (p i)) := h ▸ cg.tendsto
    have sign := lim.eventually (eventually_nhdsWithin_iff.mp (Discriminant.pole hp i hi))
    filter_upwards [reg.filter_mono nhdsWithin_le_nhds,no.filter_mono nhdsWithin_le_nhds,
      sign.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t rt nt st pt
    have ht : 0 < t := pt
    have val := (equation_iff hi ht).mp rt.1
    have off (j) : g t ≠ p j := by
      intro e
      rw [e,eq_inv_smul_iff₀ (pow_ne_zero _ ht.ne')] at val
      exact nt j val
    have neg := st (off i)
    refine ⟨⟨off,val,(det_ne_iff_bijective _).mp ?_⟩,neg⟩
    exact left_ne_zero_of_mul neg.ne
  filter_upwards [uniq] with z hz pos eq
  exact hz.mp ((equation_iff hi pos).mpr eq)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPole
