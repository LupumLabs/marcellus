import Max.Hypotheses.PolyMax.Challenge.Record.Adaptive.Stable
import Max.Hypotheses.PolyMax.Challenge.Record.Birth.Basic

/-! # Passing the gain test on the separation scale -/

namespace Max.Hypotheses.PolyMax.Challenge.Record

open Electrostatics Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {e : Space} {i : Fin n}
    {u v t b : ℝ} {y : ℝ → Space}

private theorem zoom_mass (p : ℝ → Fin (n+1) → Space) (q : Fin (n+1) → ℝ)
    (k : Fin (n+1)) (pos : 0 < u)
    (h : Tendsto (fun s => dist (y s) (p s k) / |s|) (𝓝[≠] 0) (𝓝 u)) :
    Tendsto (fun s => |s|^3 * mass (p s) q (y s) k) (𝓝[≠] 0) (𝓝 (|q k| / u^3)) := by
  refine (tendsto_const_nhds.div (h.pow 3) (pow_ne_zero _ pos.ne')).congr fun s => ?_
  rw [Pi.div_apply,mass,dist_eq_norm,div_pow,div_div_eq_mul_div]
  ring

private theorem zoom_rem (hp : Function.Injective p) (i : Fin n) (e : Space) (q : Fin (n+1) → ℝ)
    (near : Tendsto y (𝓝[≠] 0) (𝓝 (p i))) :
    Tendsto (fun s => |s|^3 * remMass (shift p i e s) q (y s) 0 i.succ) (𝓝[≠] 0) (𝓝 0) := by
  simp only [remMass,Finset.mul_sum]
  have zero : (0:ℝ) = ∑ _k ∈ (Finset.univ.erase (0 : Fin (n+1))).erase i.succ, (0:ℝ) := by simp
  rw [show 𝓝 (0:ℝ) = 𝓝 (∑ _k ∈ (Finset.univ.erase (0 : Fin (n+1))).erase i.succ, (0:ℝ))
      by rw [← zero]]
  apply tendsto_finsetSum
  intro k hk
  obtain ⟨ne,h⟩ := Finset.mem_erase.mp hk
  have nz := (Finset.mem_erase.mp h).1
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero nz
  have off : p i ≠ p j := hp.ne (fun eq => ne (congrArg Fin.succ eq.symm))
  have norm := (near.sub (tendsto_const_nhds (x := p j))).norm.pow 3
  have m := (tendsto_const_nhds (x := |q j.succ|)).div norm
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr off)))
  have lim : Tendsto (fun s : ℝ => s) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa [mass] using (lim.abs.pow 3).mul m

private theorem zoom_gap (hp : Function.Injective p) (he : ‖e‖ = 1) (hb : 0 < b)
    (near : Tendsto y (𝓝[≠] 0) (𝓝 (p i))) {l : Fin (n+1)} (which : l = 0 ∨ l = i.succ)
    (hl : Tendsto (fun s => dist (y s) (shift p i e s l) / |s|) (𝓝[≠] 0) (𝓝 u))
    (margin : 1 < b * u) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ k,
      dist (shift p i e s l) (shift p i e s k) < b * dist (y s) (shift p i e s l) ∨
      dist (y s) (shift p i e s l) < b * dist (shift p i e s l) (shift p i e s k) := by
  have main : ∀ᶠ s in 𝓝[≠] (0:ℝ), |s| < b * dist (y s) (shift p i e s l) := by
    filter_upwards [(hl.const_mul b).eventually (lt_mem_nhds margin),
      self_mem_nhdsWithin] with s h hs
    have nz : s ≠ 0 := hs
    change 1 < b * (_ / |s|) at h
    rwa [← mul_div_assoc,lt_div_iff₀ (abs_pos.mpr nz),one_mul] at h
  refine eventually_all.mpr fun k => ?_
  by_cases pair : k = 0 ∨ k = i.succ
  · filter_upwards [main] with s h
    apply Or.inl
    refine lt_of_le_of_lt ?_ h
    rcases which with rfl|rfl <;> rcases pair with rfl|rfl <;>
      simp [dist_eq_norm,he,norm_smul]
  have h := tendsto_pi_nhds.mp ((shift_tendsto p i e).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ)))
  have hl' : Tendsto (fun s => shift p i e s l) (𝓝[≠] 0) (𝓝 (p i)) := by
    simpa only [show duplicate p i l = p i by
      rcases which with rfl|rfl <;> simp [duplicate]] using h l
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (fun eq => pair (Or.inl eq))
  have off : p i ≠ p j := hp.ne fun eq => pair (Or.inr (congrArg Fin.succ eq.symm))
  have far : dist (p i) (p i) < b * dist (p i) (duplicate p i j.succ) := by
    simpa [duplicate] using mul_pos hb (dist_pos.mpr off)
  exact ((near.dist hl').eventually_lt ((hl'.dist (h j.succ)).const_mul b) far).mono
    fun _ h => Or.inr h

/-- The larger observation radius gives the sharper adaptive threshold. -/
theorem ahead_of_zoom (hp : Function.Injective p) (he : ‖e‖ = 1)
    (pos : 0 < t) (big : q i < t) (near : Tendsto y (𝓝[≠] 0) (𝓝 (p i)))
    (hu : 0 < u) (hv : 0 < v)
    (first : Tendsto (fun s => dist (y s) (shift p i e s 0) / |s|) (𝓝[≠] 0) (𝓝 u))
    (second : Tendsto (fun s => dist (y s) (shift p i e s i.succ) / |s|) (𝓝[≠] 0) (𝓝 v))
    (balance : t / u^3 + (t - q i) / v^3 < 2 * max u v * |t / u^3 - (t - q i) / v^3|) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ), Ahead (shift p i e s) (split q i t) (y s) 0 i.succ := by
  let m := t / u^3
  let d := (t-q i) / v^3
  have hm : 0 < m := by unfold m; positivity
  have hd : 0 < d := div_pos (sub_pos.mpr big) (by positivity)
  have lt : 1 / max u v < 2 * |m-d| / (m+d) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    unfold m d
    linarith only [balance]
  obtain ⟨b,low,high⟩ := exists_between lt
  have hb := lt_trans (by positivity : 0 < 1 / max u v) low
  have ba := (div_lt_iff₀ (by positivity : 0 < max u v)).mp low
  obtain ⟨l,gap⟩ : ∃ l, ∀ᶠ s in 𝓝[≠] (0:ℝ), ∀ k,
      dist (shift p i e s l) (shift p i e s k) < b * dist (y s) (shift p i e s l) ∨
      dist (y s) (shift p i e s l) < b * dist (shift p i e s l) (shift p i e s k) := by
    rcases le_total u v with le|le
    · rw [max_eq_right le] at ba
      exact ⟨_,zoom_gap hp he hb near (Or.inr rfl) second ba⟩
    rw [max_eq_left le] at ba
    exact ⟨_,zoom_gap hp he hb near (Or.inl rfl) first ba⟩
  have ma := zoom_mass (shift p i e) (split q i t) 0 hu first
  have mb := zoom_mass (shift p i e) (split q i t) i.succ hv second
  have rem := zoom_rem hp i e (split q i t) near
  rw [split_zero,abs_of_pos pos] at ma
  rw [split_succ_self,abs_of_neg (sub_neg.mpr big),neg_sub] at mb
  have strict : b * (m+d+0) + 4*0 < 2 * |m-d| := by
    simpa using (lt_div_iff₀ (by positivity : 0 < m+d)).mp high
  have test := ((((ma.add mb).add rem).const_mul b).add (rem.const_mul 4)).eventually_lt
    ((ma.sub mb).abs.const_mul 2) strict
  filter_upwards [test,gap,self_mem_nhdsWithin] with s pass sep nz
  refine ⟨by simpa using pos,by simpa using sub_neg.mpr big,l,b,hb,sep,?_⟩
  have hs : s ≠ 0 := nz
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ |s|^3)
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ |s|^3)] at pass
  linarith only [pass]

end
end Max.Hypotheses.PolyMax.Challenge.Record
