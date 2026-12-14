import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate.Atoms

/-! # No atoms at genuine junctions and at oblique contacts (C9)

For a normal step system with continuous `M` and `f`, the costate has one-sided traces at every
interior time, and its jump there is `Σ_{τ k = t₀} mass k • n (face k)`. The trace lemmas of
`Atoms` then exclude atoms:

* entry with the moving side on the left (`no_entry_atom`): if a coordinate rate is positive at
  times accumulating from the left and every atom at `t₀` sits on a face whose normal has a
  nonnegative component in that coordinate, the atoms with a positive component have zero mass;
* exit with the moving side on the right (`no_exit_atom`): the mirror statement for normals with
  a nonpositive component;
* oblique contact (`no_oblique_atom`): both rates positive at times accumulating from both sides
  and all atoms at `t₀` on faces with `w · n > 0` for one `w`: every atom at `t₀` has zero mass.
-/

open Set MeasureTheory Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate

open PotentialLower (Coord dot)

noncomputable section

theorem continuous_dot_left (e : Coord) : Continuous fun x : Coord => dot e x := by
  simp only [dot]; fun_prop

namespace StepSystem

variable {p : ℕ} {n : Fin p → Coord} {c : Fin p → ℝ} {h : ℝ} {r v M f : ℝ → Coord}

theorem continuousAt_primitive (hf : ContinuousOn f (Icc 0 h)) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 h) :
    ContinuousAt (primitive f 0) t₀ := by
  have hd := (primitive_hasDerivAt isOpen_Ioo ordConnected_Ioo (hf.mono Ioo_subset_Icc_self)
    ht₀ ht₀).continuousAt
  have heq : (fun s => primitive f 0 t₀ + primitive f t₀ s) =ᶠ[𝓝 t₀] primitive f 0 := by
    filter_upwards [Icc_mem_nhds ht₀.1 ht₀.2] with s hs
    rw [← primitive_sub ordConnected_Icc hf ⟨le_rfl, (ht₀.1.trans ht₀.2).le⟩
      (Ioo_subset_Icc_self ht₀) hs]
    abel
  exact (continuousAt_const.add hd).congr heq

open Classical in
theorem tendsto_left (S : StepSystem p) (hf : ContinuousOn f (Icc 0 h)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo 0 h) :
    Tendsto (S.costate n f) (𝓝[<] t₀) (𝓝 (S.init + S.cost • primitive f 0 t₀ +
      ∑ k, (if S.time k < t₀ then S.mass k else 0) • n (S.face k))) := by
  have hev : ∀ k, ∀ᶠ s in 𝓝[<] t₀,
      (if S.time k < s then S.mass k else 0) = (if S.time k < t₀ then S.mass k else 0) := by
    intro k
    by_cases hk : S.time k < t₀
    · filter_upwards [Ioo_mem_nhdsLT hk] with s hs
      simp [hs.1, hk]
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have : ¬ S.time k < s := fun h' => hk (h'.trans hs)
      simp [this, hk]
  have hcont : Tendsto (fun s => S.init + S.cost • primitive f 0 s) (𝓝[<] t₀)
      (𝓝 (S.init + S.cost • primitive f 0 t₀)) :=
    (tendsto_const_nhds.add ((continuousAt_primitive hf ht₀).const_smul S.cost)).mono_left
      nhdsWithin_le_nhds
  refine (hcont.add_const _).congr' ?_
  filter_upwards [eventually_all.2 hev] with s hs
  simp only [costate]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [hs k]

open Classical in
theorem tendsto_right (S : StepSystem p) (hf : ContinuousOn f (Icc 0 h)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo 0 h) :
    Tendsto (S.costate n f) (𝓝[>] t₀) (𝓝 (S.init + S.cost • primitive f 0 t₀ +
      ∑ k, (if S.time k ≤ t₀ then S.mass k else 0) • n (S.face k))) := by
  have hev : ∀ k, ∀ᶠ s in 𝓝[>] t₀,
      (if S.time k < s then S.mass k else 0) = (if S.time k ≤ t₀ then S.mass k else 0) := by
    intro k
    by_cases hk : S.time k ≤ t₀
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have : S.time k < s := hk.trans_lt hs
      simp [this, hk]
    · filter_upwards [Ioo_mem_nhdsGT (not_le.1 hk)] with s hs
      have : ¬ S.time k < s := not_lt.2 hs.2.le
      simp [this, hk]
  have hcont : Tendsto (fun s => S.init + S.cost • primitive f 0 s) (𝓝[>] t₀)
      (𝓝 (S.init + S.cost • primitive f 0 t₀)) :=
    (tendsto_const_nhds.add ((continuousAt_primitive hf ht₀).const_smul S.cost)).mono_left
      nhdsWithin_le_nhds
  refine (hcont.add_const _).congr' ?_
  filter_upwards [eventually_all.2 hev] with s hs
  simp only [costate]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [hs k]

open Classical in
/-- The pairing of the jump with `e`: the atoms at `t₀`. -/
theorem jump_dot (S : StepSystem p) (t₀ : ℝ) (e : Coord) :
    dot e (∑ k, (if S.time k ≤ t₀ then S.mass k else 0) • n (S.face k)) -
        dot e (∑ k, (if S.time k < t₀ then S.mass k else 0) • n (S.face k)) =
      ∑ k, (if S.time k = t₀ then S.mass k * dot e (n (S.face k)) else 0) := by
  rw [← dot_sub_right, ← Finset.sum_sub_distrib]
  have : ∀ k, dot e ((if S.time k ≤ t₀ then S.mass k else 0) • n (S.face k) -
      (if S.time k < t₀ then S.mass k else 0) • n (S.face k)) =
      (if S.time k = t₀ then S.mass k * dot e (n (S.face k)) else 0) := by
    intro k
    rw [← sub_smul, dot_smul_right]
    rcases lt_trichotomy (S.time k) t₀ with hlt | heq | hgt
    · simp [hlt.le, hlt, hlt.ne]
    · simp [heq]
    · simp [not_le.2 hgt, not_lt.2 hgt.le, hgt.ne']
  induction (Finset.univ : Finset (Fin S.atoms)) using Finset.induction_on with
  | empty => simp [dot]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, dot_add_right, ih, this]

theorem cone_coord {M v P e : Coord} (hc : Cone M v P) (he : e = (1, 0) ∨ e = (0, 1)) :
    dot e P ≤ dot e M ∧ dot e v * (dot e P - dot e M) = 0 := by
  obtain ⟨c1, c2, e1, e2⟩ := hc
  rcases he with rfl | rfl <;> simp only [dot] <;> constructor <;> simp [*]

/-- Atoms at `t₀` with nonnegative summands summing to zero vanish. -/
theorem masses_zero (S : StepSystem p) (hm : ∀ k, 0 ≤ S.mass k) {t₀ : ℝ} {e : Coord}
    (hnn : ∀ k, S.time k = t₀ → 0 ≤ dot e (n (S.face k)))
    (hsum : ∑ k, (if S.time k = t₀ then S.mass k * dot e (n (S.face k)) else 0) = 0) :
    ∀ k, S.time k = t₀ → 0 < dot e (n (S.face k)) → S.mass k = 0 := by
  intro k hk hpos
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by
    split_ifs with hj
    · exact mul_nonneg (hm j) (hnn j hj)
    · exact le_rfl)).1 hsum k (Finset.mem_univ _)
  rw [if_pos hk] at hterm
  exact (mul_eq_zero.1 hterm).resolve_right hpos.ne'

/-- **No atom at a genuine entry.** With the coordinate `e` moving at times accumulating from the
left and every atom at `t₀` on a face with `e · n ≥ 0`, each atom at `t₀` with `e · n > 0` has
mass zero. Atoms with `e · n = 0`, for instance on a zero-normal face, are not constrained. -/
theorem no_entry_atom (S : StepSystem p) (hS : S.Valid n c h r v M f) (hcost : S.cost = 1)
    (hf : ContinuousOn f (Icc 0 h)) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 h) (hM : ContinuousAt M t₀)
    {e : Coord} (he : e = (1, 0) ∨ e = (0, 1))
    (hmove : ∃ᶠ s in 𝓝[<] t₀, 0 < dot e (v s))
    (hout : ∀ k, S.time k = t₀ → 0 ≤ dot e (n (S.face k))) :
    ∀ k, S.time k = t₀ → 0 < dot e (n (S.face k)) → S.mass k = 0 := by
  classical
  have hMe : ContinuousAt (fun s => dot e (M s)) t₀ := by
    simp only [dot]; exact (continuousAt_const.mul hM.fst).add (continuousAt_const.mul hM.snd)
  have hcone : ∀ s ∈ Icc 0 h, dot e (S.costate n f s) ≤ dot e (M s) ∧
      dot e (v s) * (dot e (S.costate n f s) - dot e (M s)) = 0 := fun s hs => by
    have := hS.cone s hs; rw [hcost, one_smul] at this; exact cone_coord this he
  have hIcc : ∀ᶠ s in 𝓝 t₀, s ∈ Icc 0 h := Icc_mem_nhds ht₀.1 ht₀.2
  have hfreq : ∃ᶠ s in 𝓝[<] t₀, dot e (S.costate n f s) = dot e (M s) := by
    refine (hmove.and_eventually (hIcc.filter_mono nhdsWithin_le_nhds)).mono fun s hs => ?_
    have := (hcone s hs.2).2
    have := (mul_eq_zero.1 this).resolve_left hs.1.ne'
    linarith
  have hle : ∀ᶠ s in 𝓝[>] t₀, dot e (S.costate n f s) ≤ dot e (M s) :=
    (hIcc.filter_mono nhdsWithin_le_nhds).mono fun s hs => (hcone s hs).1
  have tl : Tendsto (fun s => dot e (S.costate n f s)) (𝓝[<] t₀) _ :=
    ((continuous_dot_left e).tendsto _).comp (S.tendsto_left (n := n) hf ht₀)
  have tr : Tendsto (fun s => dot e (S.costate n f s)) (𝓝[>] t₀) _ :=
    ((continuous_dot_left e).tendsto _).comp (S.tendsto_right (n := n) hf ht₀)
  have hjump := jump_dot (n := n) S t₀ e
  have hnonneg : 0 ≤ ∑ k, (if S.time k = t₀ then S.mass k * dot e (n (S.face k)) else 0) :=
    Finset.sum_nonneg fun k _ => by
      split_ifs with hk
      · exact mul_nonneg (hS.mass_nonneg k) (hout k hk)
      · exact le_rfl
  have heq := jump_zero_of_left hMe tl tr hfreq hle (by
    simp only [dot_add_right]; linarith)
  simp only [dot_add_right] at heq
  exact S.masses_zero hS.mass_nonneg hout (by linarith)

/-- **No atom at a genuine exit.** With `e` moving at times accumulating from the right and every
atom at `t₀` on a face with `e · n ≤ 0`, each atom at `t₀` with `e · n < 0` has mass zero.
Atoms with `e · n = 0` are not constrained. -/
theorem no_exit_atom (S : StepSystem p) (hS : S.Valid n c h r v M f) (hcost : S.cost = 1)
    (hf : ContinuousOn f (Icc 0 h)) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 h) (hM : ContinuousAt M t₀)
    {e : Coord} (he : e = (1, 0) ∨ e = (0, 1))
    (hmove : ∃ᶠ s in 𝓝[>] t₀, 0 < dot e (v s))
    (hout : ∀ k, S.time k = t₀ → dot e (n (S.face k)) ≤ 0) :
    ∀ k, S.time k = t₀ → dot e (n (S.face k)) < 0 → S.mass k = 0 := by
  classical
  have hMe : ContinuousAt (fun s => dot e (M s)) t₀ := by
    simp only [dot]; exact (continuousAt_const.mul hM.fst).add (continuousAt_const.mul hM.snd)
  have hcone : ∀ s ∈ Icc 0 h, dot e (S.costate n f s) ≤ dot e (M s) ∧
      dot e (v s) * (dot e (S.costate n f s) - dot e (M s)) = 0 := fun s hs => by
    have := hS.cone s hs; rw [hcost, one_smul] at this; exact cone_coord this he
  have hIcc : ∀ᶠ s in 𝓝 t₀, s ∈ Icc 0 h := Icc_mem_nhds ht₀.1 ht₀.2
  have hfreq : ∃ᶠ s in 𝓝[>] t₀, dot e (S.costate n f s) = dot e (M s) := by
    refine (hmove.and_eventually (hIcc.filter_mono nhdsWithin_le_nhds)).mono fun s hs => ?_
    have := (hcone s hs.2).2
    have := (mul_eq_zero.1 this).resolve_left hs.1.ne'
    linarith
  have hle : ∀ᶠ s in 𝓝[<] t₀, dot e (S.costate n f s) ≤ dot e (M s) :=
    (hIcc.filter_mono nhdsWithin_le_nhds).mono fun s hs => (hcone s hs).1
  have tl : Tendsto (fun s => dot e (S.costate n f s)) (𝓝[<] t₀) _ :=
    ((continuous_dot_left e).tendsto _).comp (S.tendsto_left (n := n) hf ht₀)
  have tr : Tendsto (fun s => dot e (S.costate n f s)) (𝓝[>] t₀) _ :=
    ((continuous_dot_left e).tendsto _).comp (S.tendsto_right (n := n) hf ht₀)
  have hjump := jump_dot (n := n) S t₀ e
  have hjump' := jump_dot (n := n) S t₀ (-e)
  have hnonpos : ∑ k, (if S.time k = t₀ then S.mass k * dot e (n (S.face k)) else 0) ≤ 0 :=
    Finset.sum_nonpos fun k _ => by
      split_ifs with hk
      · exact mul_nonpos_of_nonneg_of_nonpos (hS.mass_nonneg k) (hout k hk)
      · exact le_rfl
  have heq := jump_zero_of_right hMe tl tr hfreq hle (by
    simp only [dot_add_right]; linarith)
  simp only [dot_add_right] at heq
  have neg : ∀ x : Coord, dot (-e) x = -dot e x := fun x => by simp only [dot]; simp; ring
  simp only [neg] at hjump'
  intro k hk hneg
  refine S.masses_zero (e := -e) hS.mass_nonneg (fun j hj => by
    rw [neg]; linarith [hout j hj]) (by simp only [neg]; linarith) k hk (by rw [neg]; linarith)

/-- **No atom at an oblique contact.** Both rates positive at times accumulating from both sides
and `w · n > 0` for every atom at `t₀`: all atoms at `t₀` have mass zero. -/
theorem no_oblique_atom (S : StepSystem p) (hS : S.Valid n c h r v M f) (hcost : S.cost = 1)
    (hf : ContinuousOn f (Icc 0 h)) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 h) (hM : ContinuousAt M t₀)
    (hleft : ∃ᶠ s in 𝓝[<] t₀, 0 < (v s).1 ∧ 0 < (v s).2)
    (hright : ∃ᶠ s in 𝓝[>] t₀, 0 < (v s).1 ∧ 0 < (v s).2) {w : Coord}
    (hw : ∀ k, S.time k = t₀ → 0 < dot w (n (S.face k))) :
    ∀ k, S.time k = t₀ → S.mass k = 0 := by
  classical
  have hIcc : ∀ᶠ s in 𝓝 t₀, s ∈ Icc 0 h := Icc_mem_nhds ht₀.1 ht₀.2
  have zero : ∀ e : Coord, (e = (1, 0) ∨ e = (0, 1)) → (∃ᶠ s in 𝓝[<] t₀, 0 < dot e (v s)) →
      (∃ᶠ s in 𝓝[>] t₀, 0 < dot e (v s)) →
      ∑ k, (if S.time k = t₀ then S.mass k * dot e (n (S.face k)) else 0) = 0 := by
    intro e he hl hr
    have hMe : ContinuousAt (fun s => dot e (M s)) t₀ := by
      simp only [dot]; exact (continuousAt_const.mul hM.fst).add (continuousAt_const.mul hM.snd)
    have hcone : ∀ s ∈ Icc 0 h, dot e (v s) * (dot e (S.costate n f s) - dot e (M s)) = 0 :=
      fun s hs => by
        have := hS.cone s hs; rw [hcost, one_smul] at this; exact (cone_coord this he).2
    have pin : ∀ l : Filter ℝ, l ≤ 𝓝 t₀ → (∃ᶠ s in l, 0 < dot e (v s)) →
        ∃ᶠ s in l, dot e (S.costate n f s) = dot e (M s) := by
      intro l hl' hfr
      refine (hfr.and_eventually (hIcc.filter_mono hl')).mono fun s hs => ?_
      have := (mul_eq_zero.1 (hcone s hs.2)).resolve_left hs.1.ne'
      linarith
    have tl : Tendsto (fun s => dot e (S.costate n f s)) (𝓝[<] t₀) _ :=
      ((continuous_dot_left e).tendsto _).comp (S.tendsto_left (n := n) hf ht₀)
    have tr : Tendsto (fun s => dot e (S.costate n f s)) (𝓝[>] t₀) _ :=
      ((continuous_dot_left e).tendsto _).comp (S.tendsto_right (n := n) hf ht₀)
    have a := trace_eq_of_frequently nhdsWithin_le_nhds hMe tl (pin _ nhdsWithin_le_nhds hl)
    have b := trace_eq_of_frequently nhdsWithin_le_nhds hMe tr (pin _ nhdsWithin_le_nhds hr)
    have hjump := jump_dot (n := n) S t₀ e
    simp only [dot_add_right] at a b
    linarith
  have z1 := zero (1, 0) (Or.inl rfl) (hleft.mono fun s hs => by simp [dot, hs.1])
    (hright.mono fun s hs => by simp [dot, hs.1])
  have z2 := zero (0, 1) (Or.inr rfl) (hleft.mono fun s hs => by simp [dot, hs.2])
    (hright.mono fun s hs => by simp [dot, hs.2])
  have hsplit : ∑ k, (if S.time k = t₀ then S.mass k * dot w (n (S.face k)) else 0) =
      w.1 * ∑ k, (if S.time k = t₀ then S.mass k * dot (1, 0) (n (S.face k)) else 0) +
        w.2 * ∑ k, (if S.time k = t₀ then S.mass k * dot (0, 1) (n (S.face k)) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · simp only [dot]; ring
    · ring
  rw [z1, z2, mul_zero, mul_zero, add_zero] at hsplit
  intro k hk
  exact S.masses_zero hS.mass_nonneg (fun j hj => (hw j hj).le) hsplit k hk (hw k hk)

end StepSystem

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate
