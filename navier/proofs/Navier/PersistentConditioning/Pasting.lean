import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shared priors, independent continuations and first arrival

One layer of a fixed policy partitions its terminal paths by the next public report `B`.
`O` can encode the whole remaining transcript and its latent final hit bit. A member of
`Family` supplies the joint terminal law under one original prior. A `Choice` keeps an
original report marginal and chooses the source of the conditional law independently in
each reached branch. Null branches require no conditional witness. All terminal payoffs are
mathematical readouts. An adaptive detector in the four-atom example sees only the report.
-/

open scoped BigOperators

namespace Navier.PersistentConditioning.Pasting

noncomputable section

/-- An uncertainty family indexed by its admissible original priors. -/
structure Family (W B O : Type*) [Fintype B] [Fintype O] where
  law : W → B × O → ℝ
  nonneg : ∀ w t, 0 ≤ law w t
  total : ∀ w, ∑ t, law w t = 1

/-- Expectation of a terminal payoff, evaluated on a finite array. -/
def expectation {T : Type*} [Fintype T] (f μ : T → ℝ) : ℝ := ∑ t, μ t * f t

theorem expectation_neg {T : Type*} [Fintype T] (f μ : T → ℝ) :
    expectation (-f) μ = -expectation f μ := by simp [expectation]

namespace Family

variable {W B O : Type*} [Fintype B] [Fintype O] (M : Family W B O)

/-- Marginal mass of a public report. -/
def mass (w : W) (b : B) : ℝ := ∑ o, M.law w (b, o)

theorem mass_nonneg (w : W) (b : B) : 0 ≤ M.mass w b :=
  Finset.sum_nonneg fun o _ => M.nonneg w (b, o)

theorem sum_mass (w : W) : ∑ b, M.mass w b = 1 := by
  simpa only [mass, Fintype.sum_prod_type] using M.total w

theorem cell_le_mass (w : W) (b : B) (o : O) : M.law w (b, o) ≤ M.mass w b :=
  Finset.single_le_sum (fun j _ => M.nonneg w (b, j)) (Finset.mem_univ o)

/-- Ordinary conditioning on positive mass. The value on null branches is immaterial. -/
def conditional (w : W) (b : B) (o : O) : ℝ := M.law w (b, o) / M.mass w b

theorem conditional_sum (w : W) (b : B) (h : 0 < M.mass w b) :
    ∑ o, M.conditional w b o = 1 := by
  simp only [conditional, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ h.ne'

theorem mass_mul_conditional (w : W) (b : B) (o : O) :
    M.mass w b * M.conditional w b o = M.law w (b, o) := by
  by_cases h : M.mass w b = 0
  · have hz := le_antisymm ((M.cell_le_mass w b o).trans_eq h) (M.nonneg w (b, o))
    simp [h, hz]
  · unfold conditional
    field_simp

/-- A different positive-mass child witness can be used for each reached report. -/
structure Choice where
  root : W
  child : B → W
  reached : ∀ b, 0 < M.mass root b → 0 < M.mass (child b) b

/-- The same prior at every branch gives the original law. -/
def diagonal (w : W) : M.Choice := ⟨w, fun _ => w, fun _ h => h⟩

def paste (c : M.Choice) (t : B × O) : ℝ :=
  M.mass c.root t.1 * M.conditional (c.child t.1) t.1 t.2

@[simp] theorem paste_diagonal (w : W) : M.paste (M.diagonal w) = M.law w := by
  funext ⟨b, o⟩
  exact M.mass_mul_conditional w b o

theorem paste_mass (c : M.Choice) (b : B) : ∑ o, M.paste c (b, o) = M.mass c.root b := by
  rcases (M.mass_nonneg c.root b).eq_or_lt with h | h
  · simp [paste, ← h]
  · simp only [paste, ← Finset.mul_sum, M.conditional_sum _ _ (c.reached b h), mul_one]

/-- A completed layer is itself a normalized family of terminal laws. -/
def completion : Family M.Choice B O where
  law := M.paste
  nonneg c t := mul_nonneg (M.mass_nonneg c.root t.1)
    (div_nonneg (M.nonneg (c.child t.1) t) (M.mass_nonneg (c.child t.1) t.1))
  total c := by simp only [Fintype.sum_prod_type, M.paste_mass, M.sum_mass]

/-- Conditional payoff of the whole subtree after the given report. -/
def branchValue (f : B × O → ℝ) (w : W) (b : B) : ℝ :=
  ∑ o, M.conditional w b o * f (b, o)

def weighted (w : W) (v : B → ℝ) : ℝ := ∑ b, M.mass w b * v b

theorem expectation_paste (f : B × O → ℝ) (c : M.Choice) :
    expectation f (M.paste c) = M.weighted c.root (fun b => M.branchValue f (c.child b) b) := by
  simp only [expectation, Fintype.sum_prod_type, paste, weighted, branchValue, Finset.mul_sum,
    mul_assoc]

theorem expectation_law (f : B × O → ℝ) (w : W) :
    expectation f (M.law w) = M.weighted w (M.branchValue f w) := by
  rw [← M.paste_diagonal w]
  exact M.expectation_paste f (M.diagonal w)

theorem weighted_le (w : W) {u v : B → ℝ} (h : ∀ b, 0 < M.mass w b → u b ≤ v b) :
    M.weighted w u ≤ M.weighted w v := by
  apply Finset.sum_le_sum
  intro b _
  rcases (M.mass_nonneg w b).eq_or_lt with hz | hp
  · simp [← hz]
  · exact mul_le_mul_of_nonneg_left (h b hp) hp.le

theorem weighted_eq_iff (w : W) {u v : B → ℝ} (h : ∀ b, 0 < M.mass w b → u b ≤ v b) :
    M.weighted w u = M.weighted w v ↔ ∀ b, 0 < M.mass w b → u b = v b := by
  constructor
  · intro he b hb
    have hn (i : B) : 0 ≤ M.mass w i * (v i - u i) := by
      rcases (M.mass_nonneg w i).eq_or_lt with hz | hp
      · simp [← hz]
      · exact mul_nonneg hp.le (sub_nonneg.mpr (h i hp))
    have hsum : ∑ i, M.mass w i * (v i - u i) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr he.symm
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hsum b
      (Finset.mem_univ b)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left hb.ne')).symm
  · intro he
    apply Finset.sum_congr rfl
    intro b _
    rcases (M.mass_nonneg w b).eq_or_lt with hz | hp
    · simp [← hz]
    · rw [he b hp]

/-- The exact loss against an upper recursion is the root loss plus weighted child losses. -/
theorem endpoint_gap (f : B × O → ℝ) (u : B → ℝ) (cap : ℝ) (w : W) :
    cap - expectation f (M.law w) = (cap - M.weighted w u) +
      ∑ b, M.mass w b * (u b - M.branchValue f w b) := by
  rw [M.expectation_law]
  simp only [weighted, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Bounds on the reached children and on the root marginal bound every allowed paste. -/
theorem paste_le (f : B × O → ℝ) (u : B → ℝ) (cap : ℝ)
    (hc : ∀ w b, 0 < M.mass w b → M.branchValue f w b ≤ u b)
    (hr : ∀ w, M.weighted w u ≤ cap) (c : M.Choice) : expectation f (M.paste c) ≤ cap := by
  rw [M.expectation_paste]
  exact (M.weighted_le c.root fun b h => hc (c.child b) b (c.reached b h)).trans (hr c.root)

/-- At one endpoint, a single original witness attaining the root and each reached child
is necessary and sufficient. This check can succeed without realizability of other pastes. -/
theorem shared_greatest_iff (f : B × O → ℝ) (u : B → ℝ) (cap : ℝ)
    (hc : ∀ w b, 0 < M.mass w b → M.branchValue f w b ≤ u b)
    (hr : ∀ w, M.weighted w u ≤ cap) :
    IsGreatest (Set.range fun w => expectation f (M.law w)) cap ↔
      ∃ w, M.weighted w u = cap ∧ ∀ b, 0 < M.mass w b → M.branchValue f w b = u b := by
  constructor
  · rintro ⟨⟨w, hw⟩, _⟩
    change expectation f (M.law w) = cap at hw
    rw [M.expectation_law] at hw
    have hle := M.weighted_le w (hc w)
    have he := le_antisymm hle ((hr w).trans_eq hw.symm)
    exact ⟨w, he.symm.trans hw, (M.weighted_eq_iff w (hc w)).mp he⟩
  · rintro ⟨w, hrw, hcw⟩
    refine ⟨⟨w, ?_⟩, ?_⟩
    · change expectation f (M.law w) = cap
      rw [M.expectation_law, (M.weighted_eq_iff w (hc w)).mpr hcw, hrw]
    · rintro _ ⟨v, rfl⟩
      simpa only [paste_diagonal] using M.paste_le f u cap hc hr (M.diagonal v)

/-- Independently attained child bounds give an attaining paste at an optimal marginal.
Only children of that marginal need witnesses, including when other marginals differ. -/
theorem pasted_greatest (f : B × O → ℝ) (u : B → ℝ) (cap : ℝ)
    (hc : ∀ w b, 0 < M.mass w b → M.branchValue f w b ≤ u b)
    (hr : ∀ w, M.weighted w u ≤ cap) (r : W) (hr' : M.weighted r u = cap)
    (hw : ∀ b, 0 < M.mass r b → ∃ w, 0 < M.mass w b ∧ M.branchValue f w b = u b) :
    IsGreatest (Set.range fun c => expectation f (M.paste c)) cap := by
  classical
  let child (b : B) : W := if h : 0 < M.mass r b then (hw b h).choose else r
  have hchild (b : B) (hb : 0 < M.mass r b) :
      0 < M.mass (child b) b ∧ M.branchValue f (child b) b = u b := by
    simpa only [child, dif_pos hb] using (hw b hb).choose_spec
  let c : M.Choice := ⟨r, child, fun b hb => (hchild b hb).1⟩
  refine ⟨⟨c, ?_⟩, ?_⟩
  · change expectation f (M.paste c) = cap
    rw [M.expectation_paste]
    exact ((M.weighted_eq_iff r fun b hb => hc _ b (hchild b hb).1).mpr
      (fun b hb => (hchild b hb).2)).trans hr'
  · rintro _ ⟨c', rfl⟩
    exact M.paste_le f u cap hc hr c'

/-- The same original-witness test for a lower endpoint. -/
theorem shared_least_iff (f : B × O → ℝ) (l : B → ℝ) (floor : ℝ)
    (hc : ∀ w b, 0 < M.mass w b → l b ≤ M.branchValue f w b)
    (hr : ∀ w, floor ≤ M.weighted w l) :
    IsLeast (Set.range fun w => expectation f (M.law w)) floor ↔
      ∃ w, M.weighted w l = floor ∧ ∀ b, 0 < M.mass w b → M.branchValue f w b = l b := by
  constructor
  · rintro ⟨⟨w, hw⟩, _⟩
    change expectation f (M.law w) = floor at hw
    rw [M.expectation_law] at hw
    have he := le_antisymm (M.weighted_le w (hc w)) (hw.le.trans (hr w))
    exact ⟨w, he.trans hw, fun b hb => ((M.weighted_eq_iff w (hc w)).mp he b hb).symm⟩
  · rintro ⟨w, hrw, hcw⟩
    refine ⟨⟨w, ?_⟩, ?_⟩
    · exact (M.expectation_law f w).trans <| Eq.trans
        ((M.weighted_eq_iff w (hc w)).mpr (fun b h => (hcw b h).symm)).symm hrw
    · rintro _ ⟨v, rfl⟩
      exact (hr v).trans ((M.weighted_le v (hc v)).trans_eq (M.expectation_law f v).symm)

/-- Payoffs factoring through the observed next report see exactly the chosen marginal. -/
theorem report_payoff (g : B → ℝ) (c : M.Choice) :
    expectation (fun t => g t.1) (M.paste c) = expectation (fun t => g t.1) (M.law c.root) := by
  simp only [expectation, Fintype.sum_prod_type, ← Finset.sum_mul, M.paste_mass, mass]

theorem expectation_report (g : B → ℝ) (w : W) :
    expectation (fun t => g t.1) (M.law w) = M.weighted w g := by
  simp only [expectation, Fintype.sum_prod_type, ← Finset.sum_mul, weighted, mass]

theorem shared_values_subset (f : B × O → ℝ) :
    (Set.range fun w => expectation f (M.law w)) ⊆
      Set.range fun c => expectation f (M.paste c) := by
  rintro _ ⟨w, rfl⟩
  exact ⟨M.diagonal w, congrArg (expectation f) (M.paste_diagonal w)⟩

theorem report_payoff_values (g : B → ℝ) :
    (Set.range fun w => expectation (fun t => g t.1) (M.law w)) =
      Set.range fun c => expectation (fun t => g t.1) (M.paste c) := by
  refine Set.Subset.antisymm (M.shared_values_subset _) ?_
  rintro _ ⟨c, rfl⟩
  exact ⟨c.root, (M.report_payoff g c).symm⟩

/-- Every allowed independent choice is induced by one original prior. -/
def Rectangular : Prop := ∀ c : M.Choice, ∃ w, M.law w = M.paste c

theorem completion_mass (c : M.Choice) (b : B) :
    M.completion.mass c b = M.mass c.root b := M.paste_mass c b

theorem completion_conditional (c : M.Choice) (b : B) (o : O) (h : 0 < M.mass c.root b) :
    M.completion.conditional c b o = M.conditional (c.child b) b o := by
  rw [conditional, M.completion_mass]
  change M.mass c.root b * M.conditional (c.child b) b o / M.mass c.root b = _
  exact mul_div_cancel_left₀ _ h.ne'

/-- Pasting the completed family at the same partition introduces no further laws. -/
theorem completion_rectangular : M.completion.Rectangular := by
  intro d
  have hchild (b : B) (h : 0 < M.mass d.root.root b) : 0 < M.mass (d.child b).root b := by
    simpa only [M.completion_mass] using d.reached b ((M.completion_mass d.root b).symm ▸ h)
  let c : M.Choice := ⟨d.root.root, fun b => (d.child b).child b,
    fun b h => (d.child b).reached b (hchild b h)⟩
  refine ⟨c, ?_⟩
  funext ⟨b, o⟩
  change M.mass d.root.root b * M.conditional ((d.child b).child b) b o =
    M.completion.mass d.root b * M.completion.conditional (d.child b) b o
  rw [M.completion_mass]
  rcases (M.mass_nonneg d.root.root b).eq_or_lt with hz | hp
  · simp [← hz]
  · rw [M.completion_conditional (d.child b) b o (hchild b hp)]

theorem values_of_rectangular (h : M.Rectangular) (f : B × O → ℝ) :
    (Set.range fun w => expectation f (M.law w)) = Set.range fun c => expectation f (M.paste c) := by
  refine Set.Subset.antisymm (M.shared_values_subset f) ?_
  rintro _ ⟨c, rfl⟩
  obtain ⟨w, hw⟩ := h c
  exact ⟨w, congrArg (expectation f) hw⟩

/-- A missing paste has a strictly separating numerical terminal payoff when the original
law image is closed and convex. No geometric hypothesis on the completion is needed. -/
theorem separating_terminal_payoff (hcv : Convex ℝ (Set.range M.law))
    (hcl : IsClosed (Set.range M.law)) (c : M.Choice) (hc : M.paste c ∉ Set.range M.law) :
    ∃ (f : B × O → ℝ) (cut : ℝ), (∀ w, expectation f (M.law w) < cut) ∧
      cut < expectation f (M.paste c) := by
  classical
  obtain ⟨φ, cut, horig, hpaste⟩ := geometric_hahn_banach_closed_point hcv hcl hc
  let f : B × O → ℝ := fun i => φ (fun j => if i = j then 1 else 0)
  have repr (μ : B × O → ℝ) : φ μ = expectation f μ := φ.toLinearMap.pi_apply_eq_sum_univ μ
  exact ⟨f, cut, fun w => (repr _).symm.trans_lt (horig _ ⟨w, rfl⟩), hpaste.trans_eq (repr _)⟩

/-- For all terminal payoffs together, preservation of every upper bound is precisely
full pasting. In particular this tests optimal support values without requiring an optimizer. -/
theorem rectangular_iff_all_upper_bounds (hcv : Convex ℝ (Set.range M.law))
    (hcl : IsClosed (Set.range M.law)) :
    M.Rectangular ↔ ∀ (f : B × O → ℝ) (cap : ℝ), (∀ w, expectation f (M.law w) ≤ cap) →
      ∀ c, expectation f (M.paste c) ≤ cap := by
  constructor
  · intro h f cap hub c
    obtain ⟨w, hw⟩ := h c
    exact (congrArg (expectation f) hw).symm.le.trans (hub w)
  · intro h c
    by_contra hmiss
    obtain ⟨f, cap, horig, hpaste⟩ := M.separating_terminal_payoff hcv hcl c hmiss
    exact hpaste.not_ge (h f cap (fun w => (horig w).le) c)

/-- Payoffs between zero and one have expectations in that same interval. -/
theorem expectation_mem_unit (f : B × O → ℝ) (hf : ∀ t, f t ∈ Set.Icc 0 1) (w : W) :
    expectation f (M.law w) ∈ Set.Icc 0 1 := by
  refine ⟨Finset.sum_nonneg (fun t _ => mul_nonneg (M.nonneg w t) (hf t).1), ?_⟩
  calc
    ∑ t, M.law w t * f t ≤ ∑ t, M.law w t * 1 :=
      Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hf t).2 (M.nonneg w t)
    _ = 1 := by simpa only [mul_one] using M.total w

/-- A supplied finite set of original generators, with a convex decomposition for each law.
The indexing type and its number of generators are part of the certificate. -/
structure VertexCover (V : Type*) [Fintype V] where
  vertex : V → W
  decompose : ∀ w, ∃ a : V → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
    ∀ t, M.law w t = ∑ i, a i * M.law (vertex i) t

theorem VertexCover.upper_bound_iff {V : Type*} [Fintype V] (C : M.VertexCover V)
    (f : B × O → ℝ) (cap : ℝ) :
    (∀ w, expectation f (M.law w) ≤ cap) ↔ ∀ i, expectation f (M.law (C.vertex i)) ≤ cap := by
  refine ⟨fun h i => h (C.vertex i), ?_⟩
  intro hv w
  obtain ⟨a, ha, hsum, hm⟩ := C.decompose w
  calc
    expectation f (M.law w) = ∑ t, ∑ i, a i * (M.law (C.vertex i) t * f t) := by
      simp only [expectation, hm, Finset.sum_mul, mul_assoc]
    _ = ∑ i, a i * expectation f (M.law (C.vertex i)) := by
      rw [Finset.sum_comm]
      simp only [expectation, Finset.mul_sum]
    _ ≤ ∑ i, a i * cap := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i) (ha i)
    _ = cap := by rw [← Finset.sum_mul, hsum, one_mul]

/-- A signed terminal row checks an upper child bound before dividing by its report mass. -/
def branchExcess (b : B) (f : B × O → ℝ) (bound : ℝ) : B × O → ℝ := by
  classical exact fun t => if t.1 = b then f t - bound else 0

theorem expectation_branchExcess (f : B × O → ℝ) (b : B) (bound : ℝ) (w : W) :
    expectation (branchExcess b f bound) (M.law w) = M.mass w b * (M.branchValue f w b - bound) := by
  classical
  calc
    _ = ∑ o, M.law w (b, o) * (f (b, o) - bound) := by
      rw [expectation, Fintype.sum_prod_type, Finset.sum_eq_single b]
      · simp [branchExcess]
      · intro i _ hi
        simp [branchExcess, hi]
      · simp
    _ = (∑ o, M.law w (b, o) * f (b, o)) - M.mass w b * bound := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mass]
    _ = _ := by
      rw [mul_sub, branchValue, Finset.mul_sum]
      simp only [← mul_assoc, M.mass_mul_conditional]

/-- A finite upper certificate. Each vertex supplies one marginal inequality and one
unnormalized inequality per child. One original optimizer then suffices for the endpoint. -/
theorem vertex_shared_greatest_iff {V : Type*} [Fintype V] (C : M.VertexCover V)
    (f : B × O → ℝ) (u : B → ℝ) (cap : ℝ)
    (hc : ∀ i b, expectation (branchExcess b f (u b)) (M.law (C.vertex i)) ≤ 0)
    (hr : ∀ i, M.weighted (C.vertex i) u ≤ cap) :
    IsGreatest (Set.range fun w => expectation f (M.law w)) cap ↔
      ∃ w, M.weighted w u = cap ∧ ∀ b, 0 < M.mass w b → M.branchValue f w b = u b := by
  apply M.shared_greatest_iff
  · intro w b hb
    have he := ((C.upper_bound_iff M (branchExcess b f (u b)) 0).mpr (fun i => hc i b)) w
    rw [M.expectation_branchExcess] at he
    exact le_of_not_gt fun hgt => he.not_gt (mul_pos hb (sub_pos.mpr hgt))
  · have hr' : ∀ i, expectation (fun t => u t.1) (M.law (C.vertex i)) ≤ cap := by
      simpa only [M.expectation_report] using hr
    intro w
    simpa only [M.expectation_report] using ((C.upper_bound_iff M _ cap).mpr hr') w

end Family

namespace FourAtom

/-- A single common parameter for the line segment in the report. -/
abbrev Parameter := Set.Icc (0 : ℝ) 1

def low : Parameter := ⟨0, by norm_num⟩

def high : Parameter := ⟨1, by norm_num⟩

def reflect (p : Parameter) : Parameter :=
  ⟨1 - (p : ℝ), sub_nonneg.mpr p.property.2, sub_le_self _ p.property.1⟩

/-- The Boolean coordinates encode public `L/R` and persistent hidden tag `0/1`, respectively.
In order `L0,L1,R0,R1` the law is
`(p,1-p,1-p,p)/2`. -/
def family : Family Parameter Bool Bool where
  law p t := (if t.1 = t.2 then (p : ℝ) else 1 - (p : ℝ)) / 2
  nonneg p t := by
    apply div_nonneg _ (by norm_num)
    split
    · exact p.property.1
    · exact sub_nonneg.mpr p.property.2
  total p := by
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool]
    ring

/-- The original segment admits a two-generator certificate with weights `1-p,p`. -/
def endpoints : family.VertexCover Bool where
  vertex b := if b then high else low
  decompose p := by
    let a (i : Bool) : ℝ := if i then (p : ℝ) else 1 - (p : ℝ)
    refine ⟨a, ?_, ?_, ?_⟩
    · intro i
      cases i
      · exact sub_nonneg.mpr p.property.2
      · exact p.property.1
    · simp [a]
    · rintro ⟨b, o⟩
      cases b <;> cases o <;> norm_num [a, family, high, low, Fintype.sum_bool] <;> ring

@[simp] theorem half_mass (p : Parameter) (b : Bool) : family.mass p b = 1 / 2 := by
  cases b <;> norm_num [Family.mass, family, Fintype.sum_bool] <;> ring

theorem tag_conditional (p : Parameter) (b o : Bool) :
    family.conditional p b o = if b = o then (p : ℝ) else 1 - (p : ℝ) := by
  rw [Family.conditional, half_mass]
  change (if b = o then (p : ℝ) else 1 - (p : ℝ)) / 2 / (1 / 2) = _
  ring

/-- The first request reports the branch and detects nothing. The second request is
selected by that report, reports a constant, and hits exactly the indicated hidden tag. -/
def firstHit (target : Bool → Bool) (t : Bool × Bool) : ℝ :=
  if t.2 = target t.1 then 1 else 0

theorem firstHit_mem_unit (target : Bool → Bool) (t : Bool × Bool) :
    firstHit target t ∈ Set.Icc 0 1 := by unfold firstHit; split <;> norm_num

theorem branch_firstHit (target : Bool → Bool) (p : Parameter) (b : Bool) :
    family.branchValue (firstHit target) p b = if b = target b then (p : ℝ) else 1 - (p : ℝ) := by
  calc
    family.branchValue (firstHit target) p b = family.conditional p b (target b) := by
      cases h : target b <;> simp [Family.branchValue, firstHit, h]
    _ = _ := tag_conditional p b _

/-- The children use their original conditional laws and the root marginal is `(1/2,1/2)`. -/
def select (left right : Parameter) : family.Choice where
  root := low
  child b := if b then right else left
  reached b _ := by rw [half_mass]; norm_num

/-- For the detector pair `L0,R0`, each child has the full sharp conditional range. -/
theorem local_zeroTag_range (b : Bool) :
    (Set.range fun p => family.branchValue (firstHit fun _ => false) p b) = Set.Icc 0 1 := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    cases b
    · simpa only [branch_firstHit, if_true] using p.property
    · simpa only [branch_firstHit, Bool.true_eq_false, if_false, reflect] using (reflect p).property
  · intro hx
    let p : Parameter := ⟨x, hx⟩
    cases b
    · exact ⟨p, by simp [branch_firstHit, p]⟩
    · exact ⟨reflect p, by simp [branch_firstHit, reflect, p]⟩

theorem shared_zeroTag (p : Parameter) :
    expectation (firstHit fun _ => false) (family.law p) = 1 / 2 := by
  rw [family.expectation_law]
  norm_num [Family.weighted, Fintype.sum_bool, branch_firstHit]
  ring

theorem pasted_zeroTag (c : family.Choice) :
    expectation (firstHit fun _ => false) (family.paste c) =
      ((c.child false : ℝ) + (1 - (c.child true : ℝ))) / 2 := by
  rw [family.expectation_paste]
  norm_num [Family.weighted, Fintype.sum_bool, branch_firstHit]
  ring

theorem shared_zeroTag_range :
    (Set.range fun p => expectation (firstHit fun _ => false) (family.law p)) = {1 / 2} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact shared_zeroTag p
  · intro hx
    exact ⟨low, (shared_zeroTag low).trans (Set.mem_singleton_iff.mp hx).symm⟩

/-- Each intermediate point, as well as both independent endpoints, is realized by a paste. -/
theorem pasted_zeroTag_range :
    (Set.range fun c => expectation (firstHit fun _ => false) (family.paste c)) = Set.Icc 0 1 := by
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    exact family.completion.expectation_mem_unit _ (firstHit_mem_unit _) c
  · intro hx
    let p : Parameter := ⟨x, hx⟩
    refine ⟨select p (reflect p), ?_⟩
    change expectation _ (family.paste (select p (reflect p))) = x
    rw [pasted_zeroTag]
    dsimp [select, reflect, p]
    ring

/-- The explicit zero-hit paste has masses `(0,1/2,0,1/2)`. -/
theorem zero_hit_paste_atoms (b o : Bool) :
    family.paste (select low high) (b, o) = if o then 1 / 2 else 0 := by
  cases b <;> cases o <;> norm_num [Family.paste, select, tag_conditional, low, high]

theorem not_rectangular : ¬ family.Rectangular := by
  intro hr
  obtain ⟨p, hp⟩ := hr (select low high)
  have he := congrArg (expectation (firstHit fun _ => false)) hp
  rw [shared_zeroTag, pasted_zeroTag] at he
  norm_num [select, low, high] at he

/-- For the different report-adaptive detector pair `L0,R1`, one common parameter
optimizes both branches, and the exact original interval is the full unit interval. -/
theorem shared_diagonalTag (p : Parameter) :
    expectation (firstHit id) (family.law p) = (p : ℝ) := by
  rw [family.expectation_law]
  norm_num [Family.weighted, Fintype.sum_bool, branch_firstHit]
  ring

theorem shared_diagonalTag_range :
    (Set.range fun p => expectation (firstHit id) (family.law p)) = Set.Icc 0 1 := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    simpa only [shared_diagonalTag] using p.property
  · intro hx
    exact ⟨⟨x, hx⟩, shared_diagonalTag _⟩

theorem pasted_diagonalTag_range :
    (Set.range fun c => expectation (firstHit id) (family.paste c)) = Set.Icc 0 1 := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨c, rfl⟩
    exact family.completion.expectation_mem_unit _ (firstHit_mem_unit _) c
  · rw [← shared_diagonalTag_range]
    exact family.shared_values_subset _

/-! ## Which terminal payoffs distinguish the two families? -/

private def interpolate (p : Parameter) (x y : ℝ) : ℝ := (1 - (p : ℝ)) * x + (p : ℝ) * y

private theorem interpolate_le_max (p : Parameter) (x y : ℝ) : interpolate p x y ≤ max x y := by
  calc
    _ ≤ (1 - (p : ℝ)) * max x y + (p : ℝ) * max x y := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left x y) (sub_nonneg.mpr p.property.2))
      (mul_le_mul_of_nonneg_left (le_max_right x y) p.property.1)
    _ = _ := by ring

private def maximizer (x y : ℝ) : Parameter := if x ≤ y then high else low

private theorem interpolate_maximizer (x y : ℝ) :
    interpolate (maximizer x y) x y = max x y := by
  by_cases h : x ≤ y
  · simp [interpolate, maximizer, h, high]
  · simp [interpolate, maximizer, h, low, max_eq_left (le_of_not_ge h)]

private theorem shared_interpolate (f : Bool × Bool → ℝ) (p : Parameter) :
    expectation f (family.law p) = interpolate p
      ((f (false, true) + f (true, false)) / 2) ((f (false, false) + f (true, true)) / 2) := by
  norm_num [expectation, Fintype.sum_prod_type, Fintype.sum_bool, family, interpolate]
  ring

private theorem pasted_interpolate (f : Bool × Bool → ℝ) (c : family.Choice) :
    expectation f (family.paste c) = (interpolate (c.child false) (f (false, true)) (f (false, false)) +
      interpolate (c.child true) (f (true, false)) (f (true, true))) / 2 := by
  rw [family.expectation_paste]
  norm_num [Family.weighted, Family.branchValue, Fintype.sum_bool, tag_conditional, interpolate]
  ring

def sharedUpper (f : Bool × Bool → ℝ) : ℝ :=
  max ((f (false, true) + f (true, false)) / 2) ((f (false, false) + f (true, true)) / 2)

def pastedUpper (f : Bool × Bool → ℝ) : ℝ :=
  (max (f (false, true)) (f (false, false)) + max (f (true, false)) (f (true, true))) / 2

theorem shared_payoff_greatest (f : Bool × Bool → ℝ) :
    IsGreatest (Set.range fun p => expectation f (family.law p)) (sharedUpper f) := by
  let x := (f (false, true) + f (true, false)) / 2
  let y := (f (false, false) + f (true, true)) / 2
  refine ⟨⟨maximizer x y, (shared_interpolate f _).trans (interpolate_maximizer x y)⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact (shared_interpolate f p).le.trans (interpolate_le_max p x y)

theorem pasted_payoff_greatest (f : Bool × Bool → ℝ) :
    IsGreatest (Set.range fun c => expectation f (family.paste c)) (pastedUpper f) := by
  let l := maximizer (f (false, true)) (f (false, false))
  let r := maximizer (f (true, false)) (f (true, true))
  refine ⟨⟨select l r, (pasted_interpolate f _).trans ?_⟩, ?_⟩
  · change (interpolate l _ _ + interpolate r _ _) / 2 = pastedUpper f
    simp only [l, r, interpolate_maximizer, pastedUpper]
  · rintro _ ⟨c, rfl⟩
    refine (pasted_interpolate f c).le.trans ?_
    exact div_le_div_of_nonneg_right (add_le_add (interpolate_le_max _ _ _)
      (interpolate_le_max _ _ _)) (by norm_num)

private theorem least_of_negative {X : Type*} (v : X → ℝ) (cap : ℝ)
    (h : IsGreatest (Set.range fun x => -v x) cap) : IsLeast (Set.range v) (-cap) := by
  obtain ⟨⟨x, hx⟩, hb⟩ := h
  refine ⟨⟨x, by simpa using congrArg Neg.neg hx⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  simpa using neg_le_neg (hb ⟨y, rfl⟩)

theorem shared_payoff_least (f : Bool × Bool → ℝ) :
    IsLeast (Set.range fun p => expectation f (family.law p)) (-(sharedUpper (-f))) := by
  apply least_of_negative
  simpa only [expectation_neg] using shared_payoff_greatest (-f)

theorem pasted_payoff_least (f : Bool × Bool → ℝ) :
    IsLeast (Set.range fun c => expectation f (family.paste c)) (-(pastedUpper (-f))) := by
  apply least_of_negative
  simpa only [expectation_neg] using pasted_payoff_greatest (-f)

/-- The two branches weakly prefer the same endpoint of the **original parameter** `p`.
Ties include payoffs that ignore the tag on one or both branches. -/
def SamePreference (f : Bool × Bool → ℝ) : Prop :=
  (f (false, false) ≤ f (false, true) ∧ f (true, true) ≤ f (true, false)) ∨
  (f (false, true) ≤ f (false, false) ∧ f (true, false) ≤ f (true, true))

/-- Complete classification for arbitrary numerical terminal observations on the four atoms. -/
theorem upper_agrees_iff (f : Bool × Bool → ℝ) : sharedUpper f = pastedUpper f ↔ SamePreference f := by
  let a := f (false, false)
  let b := f (false, true)
  let c := f (true, false)
  let d := f (true, true)
  change max ((b + c) / 2) ((a + d) / 2) = (max b a + max c d) / 2 ↔
    (a ≤ b ∧ d ≤ c) ∨ (b ≤ a ∧ c ≤ d)
  have hb := le_max_left b a
  have ha := le_max_right b a
  have hc := le_max_left c d
  have hd := le_max_right c d
  constructor
  · intro h
    rcases le_total ((a + d) / 2) ((b + c) / 2) with hleft | hright
    · rw [max_eq_left hleft] at h
      exact Or.inl ⟨by linarith, by linarith⟩
    · rw [max_eq_right hright] at h
      exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨hab, hdc⟩ | ⟨hba, hcd⟩)
    · rw [max_eq_left hab, max_eq_left hdc, max_eq_left (by linarith)]
    · rw [max_eq_right hba, max_eq_right hcd, max_eq_right (by linarith)]

theorem lower_agrees_iff (f : Bool × Bool → ℝ) :
    -(sharedUpper (-f)) = -(pastedUpper (-f)) ↔ SamePreference f := by
  rw [neg_inj, upper_agrees_iff]
  simp only [SamePreference, Pi.neg_apply, neg_le_neg_iff]
  exact or_comm

end FourAtom

end

end Navier.PersistentConditioning.Pasting
