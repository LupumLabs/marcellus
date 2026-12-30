import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteDefect

/-! # One unit for the total index correction

All unaffected strengths retain their signs, and the total retains
its sign. At the possibly zero merged strength either small sign is
allowed. The sum of the two old signs then vanishes, so the entire
discrepancy still costs only one unit.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteOrientation

open Electrostatics Challenge Index Finset Filter Topology
open JointWeakDeleteFamily JointWeakDeleteMerge JointWeakDeleteTips

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin (n+1) → Space} {q : Fin (n+1) → ℝ}
  {i j : Fin (n+1)} {a b : ℝ}

theorem stable (nz : a ≠ 0) : ∀ᶠ x in 𝓝 a, orientation x = orientation a := by
  rcases nz.lt_or_gt with h | h
  · filter_upwards [gt_mem_nhds h] with x hx
    simp [orientation,h,h.not_gt,show x < 0 from hx,(show x < 0 from hx).not_gt]
  filter_upwards [lt_mem_nhds h] with x hx
  simp [orientation,h,h.not_gt,show 0 < x from hx,(show 0 < x from hx).not_gt]

theorem combine (ha : a ≠ 0) (hb : b ≠ 0) :
    ∀ᶠ x in 𝓝 (a+b), |orientation a + orientation b - orientation x| ≤ 1 := by
  rcases ha.lt_or_gt with ah | ah <;> rcases hb.lt_or_gt with bh | bh
  · filter_upwards [stable (add_neg ah bh).ne] with x hx
    have c := add_neg ah bh
    rw [hx]
    norm_num [orientation,ah,bh,c,ah.not_gt,bh.not_gt,c.not_gt]
  · filter_upwards with x
    simp [orientation,ah,bh,ah.not_gt,bh.not_gt]
    split_ifs <;> norm_num
  · filter_upwards with x
    simp [orientation,ah,bh,ah.not_gt,bh.not_gt]
    split_ifs <;> norm_num
  filter_upwards [stable (add_pos ah bh).ne'] with x hx
  have c := add_pos ah bh
  rw [hx]
  norm_num [orientation,ah,bh,c,ah.not_gt,bh.not_gt,c.not_gt]

theorem mass (p : Fin (n+1) → Space) (q : Fin (n+1) → ℝ) (ne : i ≠ j) :
    (∑ k, (drop p (merge q i j) i).2 k) = ∑ k, q k := by
  have e := net q i j
  rw [Fin.sum_univ_succAbove _ i,zero q ne,zero_add] at e
  exact e

theorem charge (p : Fin (n+1) → Space) (live : ∀ a, q a ≠ 0) (ne : i ≠ j) :
    ∀ᶠ A in 𝓝 (drop p (merge q i j) i),
      |(∑ k, orientation (q k)) - ∑ k, orientation (A.2 k)| ≤ 1 := by
  obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq ne.symm
  let B := drop p (merge q i j) i
  have tend (k : Fin n) : Tendsto (fun A : Path.P n => A.2 k) (𝓝 B) (𝓝 (B.2 k)) :=
    ((continuous_apply k).comp continuous_snd).tendsto _
  have side : ∀ᶠ A in 𝓝 B, ∀ k ∈ univ.erase a,
      orientation (A.2 k) = orientation (q (i.succAbove k)) := by
    apply eventually_all.mpr
    intro k
    by_cases hk : k = a
    · subst k
      simp
    have miss := Fin.succAbove_ne i k
    have out : i.succAbove k ≠ j := by
      rw [← ha]
      exact fun h => hk (Fin.succAbove_right_injective h)
    have step : B.2 k = _ := unchanged q miss out
    have v := tend k
    rw [step] at v
    exact (v.eventually (stable (live _))).mono fun _ h _ => h
  have chosen := tend a
  rw [show B.2 a = q j + q i by
    change merge q i j (i.succAbove a) = _
    rw [ha,at_target q ne]] at chosen
  filter_upwards [side,chosen.eventually (combine (live j) (live i))] with A same hi
  rw [Fin.sum_univ_succAbove _ i,← univ.add_sum_erase _ (mem_univ a),
    ← univ.add_sum_erase (fun k => orientation (A.2 k)) (mem_univ a),ha,
    sum_congr rfl same]
  convert hi using 2
  ring

theorem balance (p : Fin (n+1) → Space) (active : ∀ a, q a ≠ 0) (ne : i ≠ j)
    (nz : (∑ k, q k) ≠ 0) :
    ∀ᶠ A in 𝓝 (drop p (merge q i j) i),
      orientation (∑ k, A.2 k) = orientation (∑ k, q k) ∧
      |(∑ k, orientation (q k)) - ∑ k, orientation (A.2 k)| ≤ 1 := by
  have ct : Continuous (fun A : Path.P n => ∑ k, A.2 k) :=
    continuous_finsetSum _ fun k _ => (continuous_apply k).comp continuous_snd
  have t := ct.tendsto (drop p (merge q i j) i)
  rw [mass p q ne] at t
  exact (t.eventually (stable nz)).and (charge p active ne)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteOrientation
