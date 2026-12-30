import Max.Hypotheses.PolyMax.Splitting.Planar.Germ.Profile
import Max.Hypotheses.PolyMax.Splitting.Planar.Stencil.Signs

/-! # Positive rescaling of oriented rectangles -/

namespace Max.Hypotheses.PolyMax.Rectangle

open Filter Topology Set Germ Stencil

set_option autoImplicit false
noncomputable section

variable {k K : ℕ}

def zoom (P : Profile k K) (t : ℝ) (z : ℝ × ℝ) := (t * z.1,P.scale t * z.2)

def turn (ε η : Bool) (z : ℝ × ℝ) := (side ε * z.1,side η * z.2)

theorem continuous_zoom (P : Profile k K) (t : ℝ) : Continuous (zoom P t) := by
  unfold zoom
  fun_prop

theorem continuous_turn (ε η : Bool) : Continuous (turn ε η) := by
  unfold turn
  fun_prop

theorem zoom_injective (P : Profile k K) {t : ℝ} (ht : 0 < t) :
    Function.Injective (zoom P t) :=
  fun _ _ eq => Prod.ext (mul_left_cancel₀ ht.ne' (congrArg Prod.fst eq))
    (mul_left_cancel₀ (P.scale_pos t ht).ne' (congrArg Prod.snd eq))

theorem zoom_limit (P : Profile k K) (z : ℝ × ℝ) :
    Tendsto (fun p : ℝ × ℝ × ℝ => zoom P p.1 p.2) (𝓝[>] 0 ×ˢ 𝓝 z) (𝓝 0) := by
  have base : Tendsto Prod.fst (𝓝[>] (0 : ℝ) ×ˢ 𝓝 z) (𝓝[>] 0) := tendsto_fst
  have pt : Tendsto Prod.snd (𝓝[>] (0 : ℝ) ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
  have x := (base.mono_right nhdsWithin_le_nhds).mul (continuous_fst.continuousAt.tendsto.comp pt)
  have y := (P.scale_lim.comp base).mul (continuous_snd.continuousAt.tendsto.comp pt)
  rw [zero_mul] at x y
  exact x.prodMk_nhds y

theorem turn_maps {a b : ℝ} (ha : 0 ≤ a) (ε η : Bool) :
    MapsTo (turn ε η) (Icc a b ×ˢ Icc (0:ℝ) 1) (Icc (-b) b ×ˢ Icc (-1:ℝ) 1) := by
  rintro ⟨x,y⟩ ⟨⟨hx,hb⟩,⟨hy,ho⟩⟩
  change side ε * x ∈ Icc (-b) b ∧ side η * y ∈ Icc (-1:ℝ) 1
  change a ≤ x at hx
  change x ≤ b at hb
  change 0 ≤ y at hy
  change y ≤ 1 at ho
  constructor
  · cases ε <;> simp [side] <;> constructor <;> linarith
  · cases η <;> simp [side] <;> constructor <;> linarith

end
end Max.Hypotheses.PolyMax.Rectangle
