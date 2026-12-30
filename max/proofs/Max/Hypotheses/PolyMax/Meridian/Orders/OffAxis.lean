import Max.Hypotheses.PolyMax.Meridian.Layers.Slit
import Max.Hypotheses.PolyMax.Meridian.Persistence.Power

/-! # Off-axis winding in the physical coordinates

Keep the same orientation in the source and target. The leading
field is then a nonzero multiple of the conjugate power.
-/

namespace Max.Hypotheses.PolyMax.Meridian.Orders

open Electrostatics Layers Filter Topology Asymptotics
open scoped RealInnerProductSpace ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} {a q : Fin n → ℝ} {z : ℂ} {H : Space → Space}

def embed : ℂ →ₗᵢ[ℝ] Space where
  toFun z := plane (z.re,z.im)
  map_add' z w := by
    ext i
    fin_cases i <;> simp [plane]
  map_smul' r z := by
    ext i
    fin_cases i <;> simp [plane]
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Complex.sq_norm, Complex.normSq_apply]
    simp [plane, Fin.sum_univ_three]
    ring

def readout : Space →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => Complex.mk (y 0) (y 1)
    map_add' := by intro y u; rfl
    map_smul' := by intro r y; apply Complex.ext <;> simp
  }

@[simp] theorem embed_real (x : ℝ) : embed x = axis x := rfl

theorem forceC_readout (a q : Fin n → ℝ) (z : ℂ) :
    forceC a q z = readout (field (axis ∘ a) q (embed z)) := rfl

theorem off_axis_expansion (off : z.im ≠ 0)
    (h : Principal (field (axis ∘ a) q) (embed z) H k) :
    ∃ c : ℂ, c ≠ 0 ∧ (fun u => forceC a q (z+u) - c * (conj u)^k) =o[𝓝 0]
      (fun u : ℂ => ‖u‖^k) := by
  let v : Space := EuclideanSpace.single 2 1
  have dot (y : Space) : ⟪y,v⟫ = y 2 := by simp [v, EuclideanSpace.inner_single_right]
  have flat (y) : ⟪H y,v⟫ = 0 :=
    (dot _).trans (Persistence.horizontal_leading (x := (z.re,z.im)) off h y)
  have left (y : Space) (hy : ⟪y,v⟫ = 0) : embed (readout y) = y := by
    rw [dot] at hy
    change plane (y 0,y 1) = y
    ext i
    fin_cases i <;> simp [plane,hy]
  have ne := Persistence.projected_ne (E := embed) h flat (by simp [v])
    (fun _ => dot _) left
  let c := readout (H (embed 1))
  have power (u : ℂ) : readout (H (embed u)) = c * (conj u)^k := by
    simpa [c] using congrArg (conj : ℂ → ℂ) (Persistence.projected h flat left u)
  have lim : Tendsto embed (𝓝 0) (𝓝 0) := by simpa using embed.continuous.tendsto 0
  have rem := (readout.isBigO_comp _ _).trans_isLittleO (h.error.comp_tendsto lim)
  refine ⟨c,by simpa [c] using ne,?_⟩
  simpa only [Function.comp_def, embed.norm_map, forceC_readout, map_add, map_sub, power] using! rem

theorem off_axis_slit (off : z.im ≠ 0)
    (h : Principal (field (axis ∘ a) q) (embed z) H k) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ᶠ y in 𝓝[≠] z, forceC a q y * (y-z)^k / c ∈ Complex.slitPlane := by
  obtain ⟨c,nz,expansion⟩ := off_axis_expansion off h
  have bound : (fun u : ℂ => ‖u‖^k) =O[𝓝 0] (fun u : ℂ => (conj u)^k) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun u => by simp)
  have lim := ((expansion.trans_isBigO bound).tendsto_div_nhds_zero.div_const c)
  rw [zero_div] at lim
  have rel : Tendsto (fun u : ℂ => forceC a q (z+u) / (conj u)^k / c) (𝓝[≠] 0) (𝓝 1) := by
    have t := lim.add_const (1:ℂ)
    rw [zero_add] at t
    refine (t.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
    have nh : conj u ≠ 0 := by simpa using hu
    field_simp
    ring
  have shift : Tendsto (fun y : ℂ => y-z) (𝓝[≠] z) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_sub_nhds_zero_iff.mpr nhdsWithin_le_nhds,
      Eventually.mono self_mem_nhdsWithin fun _ e => sub_ne_zero.mpr e⟩
  refine ⟨c,nz,?_⟩
  filter_upwards [shift.eventually (rel.eventually (Complex.isOpen_slitPlane.eventually_mem
    Complex.one_mem_slitPlane)), self_mem_nhdsWithin] with y hy (ne : y ≠ z)
  rw [add_sub_cancel] at hy
  have nu : y-z ≠ 0 := sub_ne_zero.mpr ne
  have nc : conj (y-z) ≠ 0 := (map_ne_zero (conj : ℂ →+* ℂ)).mpr nu
  have b := scale_slit hy (pow_pos (sq_pos_of_pos (norm_pos_iff.mpr nu)) k)
  rw [Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.conj_mul', mul_pow] at b
  convert b using 1
  field_simp
  rw [mul_div_cancel_right₀ _ (pow_ne_zero k nc)]

end
end Max.Hypotheses.PolyMax.Meridian.Orders
