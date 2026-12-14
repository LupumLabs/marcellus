import Mhd.Kyp.Hall.Locality.SampledTrim
import Mhd.Kyp.Hall.Locality.SampledMargin

/-!
# The critical radius excludes every bounded quadratic rate

Each fixed rate budget buys a sampled margin. Trimming turns the
margin into a fixed fraction of the radius. This gives an explicit
finite obstruction, even along sparse subsequences of sizes.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Mhd.HallCycle

variable {m R h r : ℕ} {l c : ℝ}

/-- Each affordable trimming scale costs two sites of radius per
degree, up to the same three-site error as the unrestricted limit. -/
theorem radius_budget [NeZero (2*m)] {B : Storage m} (hm : 3 ≤ m)
    (hs : LiveSymm B) (hw : Weak 0 l B) (hb : Radius R B) (hc : |l| ≤ c*(m:ℝ)^2)
    (hr : 0 < r) (he : 36/(r:ℝ) ≤ slack c) (hh : 128*(2^r*h) ≤ m) :
    fraction*m + 2*h ≤ (R:ℝ)+3 := by
  have hm' : 0 < m := by omega
  have hf := (le_div_iff₀ (show 0 < (m:ℝ) by positivity)).mp (fraction_bounds hm').2
  rcases Nat.eq_zero_or_pos h with hz|hz
  · have a : 2*(scalarDegree m:ℝ) ≤ R+2 := by exact_mod_cast necessary hm hs hw hb
    rw [hz,Nat.cast_zero]
    linarith only [hf,a]
  have ht : 128*h ≤ m := le_trans (Nat.mul_le_mul_left _
    (Nat.le_mul_of_pos_left h (by positivity))) hh
  by_cases hu : 32*(R/2+1) ≤ 15*m
  · have hl : m ≤ 4*(R/2+1) := by
      have := RadiusBound.weak_radius hs hw hb
      omega
    obtain ⟨a,h₁,h₂⟩ := trim hr hz hh hl hu (passes_budget hm hs hw hb hc)
      (by linarith only [slack_pos c])
    have hp : Passes m (R/2+1-h) :=
      ⟨a,h₁,fun i => lt_of_lt_of_le (h₂ i) (by linarith only [he])⟩
    have hd : scalarDegree m ≤ R/2+1-h := Nat.sInf_le (s := {e | Passes m e}) hp
    have a : 2*(scalarDegree m:ℝ) + 2*h ≤ R+2 := by
      exact_mod_cast (show 2*scalarDegree m + 2*h ≤ R+2 by omega)
    linarith only [hf,a]
  have a : 9*(m:ℝ) + 20*h ≤ 10*R+30 := by
    exact_mod_cast (show 9*m + 20*h ≤ 10*R+30 by omega)
  linarith only [a,mul_le_mul_of_nonneg_right fraction_upper (Nat.cast_nonneg m),
    Nat.cast_nonneg (α := ℝ) m]

/-- An explicit scale for the gap above the limiting radius fraction. -/
theorem finite_separation [NeZero (2*m)] {B : Storage m} (hm : 3 ≤ m)
    (hs : LiveSymm B) (hw : Weak 0 l B) (hb : Radius R B) (hc : |l| ≤ c*(m:ℝ)^2)
    (hr : 216000*(1+c^2) ≤ (r:ℝ)) :
    (fraction+1/(64*(2:ℝ)^r))*m ≤ (R:ℝ)+5 := by
  have hr' : 0 < (r:ℝ) := lt_of_lt_of_le (by positivity) hr
  have he : 36/(r:ℝ) ≤ slack c := by
    rw [slack,div_le_div_iff₀ hr' (by positivity)]
    linarith only [hr]
  let n := 128*2^r
  have hn : 0 < n := by unfold n; positivity
  have hh : 128*(2^r*(m/n)) ≤ m := by
    rw [← mul_assoc]
    exact Nat.mul_div_le m n
  have hb' := radius_budget hm hs hw hb hc (by exact_mod_cast hr') he hh
  have ht : (2/(n:ℝ))*m ≤ 2*((m/n:ℕ):ℝ)+2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have a : (m:ℝ) < (((m/n:ℕ):ℝ)+1)*n := by
      exact_mod_cast (show m < (m/n+1)*n from
        lt_of_not_ge (fun h => (Nat.not_succ_le_self _)
          ((Nat.le_div_iff_mul_le hn).mpr h)))
    linarith only [a]
  rw [show 1/(64*(2:ℝ)^r) = 2/n by unfold n; push_cast; field_simp; ring]
  linarith only [hb',ht]

/-- Every fixed quadratic budget moves the necessary radius fraction
strictly above the limiting fraction, uniformly in size up to five sites. -/
theorem separation (c : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {m : ℕ} [NeZero (2*m)] {B : Storage m} {l : ℝ} {R : ℕ},
      3 ≤ m → LiveSymm B → Weak 0 l B → Radius R B → |l| ≤ c*(m:ℝ)^2 →
      (fraction+δ)*m ≤ (R:ℝ)+5 := by
  obtain ⟨r,hr⟩ := exists_nat_gt (216000*(1+c^2))
  exact ⟨1/(64*(2:ℝ)^r),by positivity,fun hm hs hw hb hc =>
    finite_separation hm hs hw hb hc hr.le⟩

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
