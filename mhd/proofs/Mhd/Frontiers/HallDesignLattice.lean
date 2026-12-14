import Mhd.Frontiers.HallContrastRate

/-!
# Denominator obstruction at rate 229

At contrast 113/215 five linear support inequalities suffice to exclude all
designs on any common grid of denominator at most 65535. Two integer linear
forms are forced successively to equal 1 and 0. With those two equalities a
third integer lies strictly between 0 and 1.
-/

namespace Mhd.HallContrast

/-- On a grid of step t, the only point in (0,2t) is t. -/
private theorem grid_step {t r : ℝ} (ht : 0 < t) (hr : ∃ m : ℤ, r = m*t)
    (hl : 0 < r) (hu : r < 2*t) : r = t := by
  obtain ⟨m, rfl⟩ := hr
  have h₁ : 0 < m := by exact_mod_cast pos_of_mul_pos_left hl ht.le
  have h₂ : m < 2 := by exact_mod_cast lt_of_mul_lt_mul_right hu ht.le
  have hm : m = 1 := by omega
  simp [hm]

private theorem grid_excluded {p : Design} {t : ℝ} (ht : 1/65535 ≤ t)
    (h : Weak p (113/215) ((229:ℝ)^2)⁻¹)
    (ha : ∃ m : ℤ, -6*p.X + 32*p.Y + 17*p.Z + 2*p.L + 3 = m*t)
    (hb : ∃ m : ℤ, -88*p.X + 41*p.Y + 52*p.Z + 6*p.L + 8 + t = m*t)
    (hc : ∃ m : ℤ, 24*p.X + 20*p.Y - 53*p.Z + 16*p.L + 22 = m*t) : False := by
  have ht' : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have he : 0 ≤ ((229:ℝ)^2)⁻¹ := by norm_num
  have a := Block.tangent h.1 he (-0.3387) 0.7535
  have b := Block.tangent h.1 he (-0.3405) 0.754
  have c := Block.tangent h.2.1 he (-0.3574) 0.415
  have e := Block.tangent h.2.2.1 he 6.3734 (-0.7536)
  have f := Block.tangent h.2.2.2 he 5.9549 (-1.0024)
  norm_num [left, right, ratio, Block.eval] at a b c e f
  have h₁ := grid_step ht' ha (by linarith only [a,b,c,e]) (by linarith only [a,b,c,f,ht])
  have h₂ := grid_step ht' hb (by linarith only [h₁,a,c,f,ht]) (by linarith only [h₁,b,c,f,ht])
  have h₃ := grid_step ht' hc (by linarith only [h₁,h₂,c,f,ht]) (by linarith only [h₁,h₂,a,c,ht])
  linarith only [h₁,h₂,h₃,a,c,ht]

/-- The obstruction uses the unsigned denominator bound alone, with no
range restriction on the four signed numerators. -/
theorem lattice_excluded (x y z w d : ℤ) (hd : 0 < d) (hmax : d ≤ 65535) :
    ¬ Weak ⟨(x:ℝ)/d, (y:ℝ)/d, (z:ℝ)/d, (w:ℝ)/d⟩ (113/215) ((229:ℝ)^2)⁻¹ := by
  intro h
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have ht : (1:ℝ)/65535 ≤ 1/d := one_div_le_one_div_of_le hd' (by exact_mod_cast hmax)
  have hu := mul_inv_cancel₀ hd'.ne'
  refine grid_excluded ht h ⟨-6*x + 32*y + 17*z + 2*w + 3*d, ?_⟩
    ⟨-88*x + 41*y + 52*z + 6*w + 8*d + 1, ?_⟩ ⟨24*x + 20*y - 53*z + 16*w + 22*d, ?_⟩
  all_goals
    push_cast
    simp only [div_eq_mul_inv]
    linarith only [hu]

end Mhd.HallContrast
