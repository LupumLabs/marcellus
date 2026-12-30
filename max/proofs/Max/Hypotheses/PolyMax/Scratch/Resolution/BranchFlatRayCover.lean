import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatRayShell
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentRate

/-! # Centres of least derivative on a lattice array

The coarse grid is fixed by the distance to a nearest site, with no
dependence on the derivative at a root. Each occupied box supplies one
minimizer of the operator norm. Nothing is selected for empty boxes.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatRayCover

open Electrostatics SplitScale BranchCuspImplicit BranchCuspBounds BranchSpectrum
open BranchFlatRay BranchFlatRayShell HeightMomentGrid HeightMomentBox LiftInteger Finset

set_option autoImplicit false
noncomputable section

variable {n M h K L b r : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
variable {a : Fin n → Fin 3 → ℤ} {u : Fin n → ℤ} {T : Finset Space} {C : ℝ}

/-- Only the number of labels, the input height and the coarse depth enter. -/
abbrev Index (n h M : ℕ) := (Fin n × Fin (4*h+6)) × Grid M 1

omit [NeZero n] in
theorem size (pos : 0 < h) (M : ℕ) :
    Fintype.card (Index n h M) ≤ 2 ^ HeightMomentRate.width n h M := by
  refine le_trans (le_of_eq ?_) (HeightMomentRate.cells pos M)
  simp [Index,Grid,← pow_mul,Nat.mul_comm]

private theorem reach_of_close {x y : Space} (nearby : near p x M 1 y) :
    dist x y ≤ reach p x M := by
  simp only [near,pow_one,radius,pow_add] at nearby
  rw [reach]
  have := dist_nonneg (x := x) (y := y)
  rw [le_div_iff₀ (by positivity)] at nearby ⊢
  linarith only [nearby,mul_nonneg this (by positivity : (0:ℝ) ≤ 2^M)]

theorem centres (data : HeightData.Data a u h) (inj : Function.Injective (sites a))
    (all : ∀ i, charges u i ≠ 0) (nz : (∑ i, charges u i) ≠ 0)
    (root : ∀ x ∈ T, Equilibrium (sites a) (charges u) x) (M : ℕ) :
    ∃ c : Index n h M → Space, Cover (sites a) (charges u) M T c := by
  classical
  let δ := ((2:ℝ)^(h+1))⁻¹
  let R (i : Fin (4*h+6)) := 2^i.val * δ
  have pos (i) : 0 < R i := by unfold R δ; positivity
  let ok (v : Index n h M) (x : Space) :=
    R v.1.2 ≤ gap (sites a) x ∧ box (sites a v.1.1) (R v.1.2) v.2 x
  have pick (x) (hx : x ∈ T) : ∃ v, ok v x := by
    obtain ⟨lo,hi⟩ := HeightMomentLattice.bands data inj all nz (root x hx)
    have dp : 0 < δ := by unfold δ; positivity
    obtain ⟨i,l,w⟩ := exists_nat_pow_near ((one_le_div dp).mpr lo) (by norm_num : (1:ℝ) < 2)
    rw [le_div_iff₀ dp] at l
    rw [div_lt_iff₀ dp,pow_succ,mul_comm _ 2,mul_assoc] at w
    have lt : i < 4*h+6 := by
      by_contra! bad
      exact hi.not_ge ((mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) bad) dp.le).trans l)
    let j : Fin (4*h+6) := ⟨i,lt⟩
    obtain ⟨k,_,hit⟩ := exists_mem_eq_inf' univ_nonempty fun k => dist x (sites a k)
    have eq : gap (sites a) x = dist x (sites a k) := hit
    have upper : dist x (sites a k) < 2 * R j := eq ▸ w
    obtain ⟨t,place⟩ := HeightMomentGrid.find M 1 (pos j) upper
    exact ⟨((k,j),t),l,place⟩
  let U (v) := T.filter (ok v)
  let normJ (x) := ‖J (sites a) (charges u) x‖
  have best (v) : ∃ z, (U v).Nonempty → z ∈ U v ∧ ∀ y ∈ U v, normJ z ≤ normJ y := by
    by_cases yes : (U v).Nonempty
    · obtain ⟨z,hz,h⟩ := exists_min_image (U v) normJ yes
      exact ⟨z,fun _ => ⟨hz,h⟩⟩
    exact ⟨0,fun no => (yes no).elim⟩
  choose c hc using best
  refine ⟨c,fun y hy => ?_⟩
  obtain ⟨v,here⟩ := pick y hy
  have mem : y ∈ U v := mem_filter.mpr ⟨hy,here⟩
  obtain ⟨good,le⟩ := hc v ⟨y,mem⟩
  obtain ⟨inT,low,same⟩ := mem_filter.mp good
  exact ⟨v,inT,reach_of_close (close (pos _) same here.2 low),le y mem⟩

/-- Coarse covering plus the capped shell estimate. -/
theorem count (data : HeightData.Data a u h) (inj : Function.Injective (sites a))
    (all : ∀ i, charges u i ≠ 0) (nz : (∑ i, charges u i) ≠ 0)
    (reg : ∀ y ∈ T, Nondegenerate (sites a) (charges u) y)
    (ctrl : ∀ x ∈ T, Control (sites a) (charges u) x M C)
    (scale : 4 * 2^K * C ≤ 2^M)
    (gain : ∀ x ∈ T, SecondGain (sites a) (charges u) x K)
    (strong : ∀ y ∈ T, ¬ Flat (sites a) (charges u) y L)
    (many : 2^HeightMomentRate.width n h M * (L+1) * 2^(3*(K+7+1+23)) ≤ 2^b)
    (price : n + Nat.clog 2 h + b ≤ 2*r) :
    T.card ≤ (18*n+87)*2^b + 2^(r+2*Nat.clog 2 n+17) := by
  obtain ⟨c,cover⟩ := centres data inj all nz (fun x hx => (reg x hx).1) M
  have live : ∃ i, u i ≠ 0 := ⟨0,Int.cast_ne_zero.mp (all 0)⟩
  exact BranchFlatRayShell.count (g := 1) (j := 0) (b := b) (r := r)
    data live reg ctrl scale gain strong c cover
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (size (n := n) data.positive M))).trans many)
    (by decide) price

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatRayCover
