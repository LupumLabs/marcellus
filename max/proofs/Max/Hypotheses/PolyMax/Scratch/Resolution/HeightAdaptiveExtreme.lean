import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveIdeal

/-! # An extremal signed row on a strict box

In a strict box every nonzero signed sample attains the supremum of
its moments. If more than m³ distinct rows occur, first annihilate
the low box, then shift by one monomial and normalize. The result has
profile one with a pure mth power exactly equal to one. No precision
or separation threshold appears.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveExtreme

open BranchFlatMoment Finset Filter Topology

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {ι : Type} [Fintype ι] {v : ι → Space} {u : ι → ℝ}

def Strict (v : ι → Space) := ∀ i j, |v i j| < 1

omit [Fintype ι] in
theorem closed (small : Strict v) : UnitBox v := fun i j => (small i j).le

theorem move (v : ι → Space) (u : ι → ℝ) (d r : Index) :
    moment v u (d+r) = moment v (fun i => u i * mon d (v i)) r := by
  simp only [moment,mon_add,mul_assoc]

theorem lower {a : ℕ} (j : Fin 3) (d : Index) (ge : a ≤ d j) :
    d = Pi.single j a + (d - Pi.single j a) := by
  ext k
  by_cases eq : k = j
  · subst k
    simp [Nat.add_sub_of_le ge]
  simp [Pi.single_eq_of_ne eq]

theorem decay (small : Strict v) (u : ι → ℝ) (j : Fin 3) {H : ℝ} (hp : 0 < H) :
    ∀ᶠ N : ℕ in atTop, ∀ d : Index, N ≤ d j → |moment v u d| < H := by
  have lim : Tendsto (fun N : ℕ => ∑ i, |u i * (v i j)^N|) atTop (𝓝 0) := by
    simp only [abs_mul,abs_pow]
    simpa using tendsto_finsetSum univ (fun i _ =>
      (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) (small i j)).const_mul |u i|)
  filter_upwards [lim.eventually (gt_mem_nhds hp)] with N lt d high
  have eq := lower (a := N) j d high
  rw [eq,move]
  apply (bounded (closed small) _ _).trans_lt
  simpa only [mon_single] using lt

theorem peak (inj : Function.Injective v) (box : Strict v) (nz : u ≠ 0) :
    ∃ d, 0 < |moment v u d| ∧ Profile v u |moment v u d| := by
  obtain ⟨a,ha⟩ : ∃ a, moment v u a ≠ 0 :=
    not_forall.mp (fun eq => nz (separate inj eq))
  have pos := abs_pos.mpr ha
  obtain ⟨N,hi⟩ := (eventually_all.mpr fun j => decay box u j pos).exists
  have lo (j) : a j < N := lt_of_not_ge fun e => (hi j a e).false
  let atN (x : Fin 3 → Fin N) : Index := fun j => x j
  let a' : Fin 3 → Fin N := fun j => ⟨a j,lo j⟩
  obtain ⟨x,_,top⟩ := exists_max_image univ (fun y => |moment v u (atN y)|)
    ⟨a',mem_univ _⟩
  have le : |moment v u a| ≤ |moment v u (atN x)| := top a' (mem_univ _)
  refine ⟨atN x,pos.trans_le le,fun d => ?_⟩
  by_cases each : ∀ j, d j < N
  · exact top (fun j => ⟨d j,each j⟩) (mem_univ _)
  push Not at each
  obtain ⟨j,hj⟩ := each
  exact (hi j d hj).le.trans le

theorem witness (inj : Function.Injective v) (box : Strict v) (many : m^3 < Fintype.card ι) :
    ∃ (u : ι → ℝ) (j : Fin 3), Profile v u 1 ∧ moment v u (Pi.single j m) = 1 := by
  obtain ⟨u,nz,kill⟩ := annihilator v many
  obtain ⟨a,pos,all⟩ := peak inj box nz
  have large : ¬∀ j, a j < m := fun h => pos.ne' (by rw [kill a h,abs_zero])
  push Not at large
  obtain ⟨j,hj⟩ := large
  let d := a - Pi.single j m
  let w (i) := u i * mon d (v i) / moment v u a
  have eq (b : Index) : moment v w b = moment v u (d+b) / moment v u a := by
    rw [move,moment,moment,sum_div]
    exact sum_congr rfl fun i _ => div_mul_eq_mul_div ..
  refine ⟨w,j,fun b => ?_,?_⟩
  · rw [eq,abs_div,div_le_one pos]
    exact all _
  have same : d + Pi.single j m = a := by
    rw [add_comm]
    exact (lower (a := m) j a hj).symm
  rw [eq,same,div_self (abs_pos.mp pos)]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveExtreme
