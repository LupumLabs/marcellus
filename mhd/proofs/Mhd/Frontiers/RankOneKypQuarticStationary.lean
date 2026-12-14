import Mhd.Frontiers.RankOneKypQuartic

/-! A positive contact cannot be stationary in both squared rotations. -/

namespace Mhd.RankOneKypQuartic

noncomputable section

-- The partials in coordinates (d = A - x, B, x) are dd, t * db and dx.
-- Here M = m₂₂ and m = m₁₁ = M*d² - d - 2*x + t*x*(2*d+1).
private def dd (d M B t x : ℝ) : ℝ :=
  (2*M*d - 1 + 2*t*x)*M - 4*t^2*B*x*(2*d+1)

private def db (d M m t x : ℝ) : ℝ :=
  m + M*d^2 - t*x*(2*d+1)^2

private def dx (d M m B t : ℝ) : ℝ :=
  t*m + M*(t*(d+1)^2 - 2) - t^2*B*(2*d+1)^2

private theorem along {a b s : ℝ → ℝ} {a' b' s' u : ℝ} (t : ℝ)
    (ha : HasDerivAt a a' u) (hb : HasDerivAt b b' u) (hs : HasDerivAt s s' u) :
    let d := a u - s u
    let M := m₂₂ (b u) t (s u)
    let m := m₁₁ (a u) (b u) t (s u)
    HasDerivAt (fun z => D (a z) (b z) t (s z))
      ((a'-s') * dd d M (b u) t (s u) + b'*t * db d M m t (s u) +
        s' * dx d M m (b u) t) u := by
  have hd := ha.sub hs
  have hM := ((hb.add hs).const_mul t).const_add g
  have hn := (hd.const_mul 2).add_const 1
  have hm := (((hM.mul (hd.pow 2)).sub hd).sub (hs.const_mul 2)).add
    ((hs.const_mul t).mul hn)
  have h := (hm.mul hM).sub (((hb.const_mul (t^2)).mul hs).mul (hn.pow 2))
  dsimp only
  convert h using 1 <;> try rfl
  · funext z
    simp only [D, m₁₁, m₂₂, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
    ring
  · norm_num [dd, db, dx, m₁₁, m₂₂, Pi.pow_apply]
    ring

private theorem eliminate {d M m B t x : ℝ} (hM : 0 < M) (ht : 0 < t) (hx : 0 < x)
    (h₂ : M = g + t*(B+x)) (h₁ : m = M*d^2 - d - 2*x + t*x*(2*d+1))
    (hz : m*M - t^2*B*x*(2*d+1)^2 = 0)
    (hd : dd d M B t x = 0) (hb : db d M m t x = 0) (hs : dx d M m B t = 0) : False := by
  unfold dd at hd
  unfold db at hb
  unfold dx at hs
  have hg : 0 < g := by norm_num [g]
  have h₃ : M*d = g*t*x*(2*d+1)^2 := by
    linear_combination (g+t*B)*hb + x*hs - 2*hz + M*h₁ + (m + M*d^2)*h₂
  have hn : 2*d+1 ≠ 0 := by
    intro he
    rw [he] at h₃
    linarith only [h₃, hM, congrArg (M * ·) he]
  have hp : 0 < d := by
    apply pos_of_mul_pos_right _ hM.le
    rw [h₃]
    positivity
  have h₄ : M*g*d = g+t*x := by
    apply mul_left_cancel₀ (mul_pos hM hp).ne'
    linear_combination g*M*hb - g*hz - (M-t*B)*h₃ + M*d*h₂
  -- Eliminate the common factor t*x*(g*(2*d+1)-1).
  have hk : 2*t*x*(4*d+1)*(g*(2*d+1)-1) = 1 := by
    apply mul_left_cancel₀ hM.ne'
    linear_combination hd - 2*M*h₃ + 4*t*x*(2*d+1)*(h₄ - h₂)
  have hl : t*x*(g*(2*d+1)-1)*(g*(2*d+1)+1) = g := by
    linear_combination h₄ - g*h₃
  have he : 6*g*d = 1-g := by
    linear_combination (g*(2*d+1)+1)*hk - 2*(4*d+1)*hl
  unfold g at he
  linarith only [he, hp]

/-- Feasibility supplies the frequency derivative at every interior contact. -/
theorem no_stationary {A B t x : ℝ} (hB : 0 < B) (ht : 0 < t)
    (hf : Feasible A B t) (hx : 0 < x) (hz : D A B t x = 0)
    (ha : HasDerivAt (fun a => D a B t x) 0 A)
    (hb : HasDerivAt (fun b => D A b t x) 0 B) : False := by
  have hm : IsLocalMin (D A B t) x := by
    filter_upwards [lt_mem_nhds hx] with s hs
    exact hz.le.trans (hf s hs.le)
  have hd := (along t (hasDerivAt_id' A) (hasDerivAt_const A B) (hasDerivAt_const A x)).unique ha
  have he := (along t (hasDerivAt_const B A) (hasDerivAt_id' B) (hasDerivAt_const B x)).unique hb
  have hs := hm.hasDerivAt_eq_zero
    (along t (hasDerivAt_const x A) (hasDerivAt_const x B) (hasDerivAt_id' x))
  simp only [sub_zero, zero_sub, zero_mul, one_mul, add_zero, zero_add, neg_mul] at hd he hs
  rw [hd, neg_zero, zero_add] at hs
  refine eliminate (M := m₂₂ B t x) (m := m₁₁ A B t x) (d := A-x) (B := B)
    ?_ ht hx rfl ?_ hz hd ((mul_eq_zero.mp he).resolve_left ht.ne') hs
  · unfold m₂₂ g
    positivity
  · unfold m₁₁ m₂₂
    ring

end
end Mhd.RankOneKypQuartic
