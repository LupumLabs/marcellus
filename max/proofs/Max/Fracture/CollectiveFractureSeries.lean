import Max.Fracture.CollectiveFractureEnvelope
import Mathlib.Tactic

/-! # Exact compression of a free unary spring path

Each capped retain preserves the actual child minimum. The elastic part adds
compliances and the rupture part takes the least charge along the path.
-/

namespace Max.CollectiveFracture.Envelope

set_option autoImplicit false

def seriesStiffness (k l : ℚ) : ℚ := k * l / (k + l)

theorem seriesStiffness_pos {k l : ℚ} (hk : 0 < k) (hl : 0 < l) :
    0 < seriesStiffness k l :=
  div_pos (mul_pos hk hl) (add_pos hk hl)

theorem seriesStiffness_compliance {k l : ℚ} (hk : 0 < k) (hl : 0 < l) :
    (seriesStiffness k l)⁻¹ = k⁻¹ + l⁻¹ := by
  have sum_ne := (add_pos hk hl).ne'
  unfold seriesStiffness
  field_simp [hk.ne', hl.ne', sum_ne]; ring

private theorem series_energy {k l : ℝ} (positive : 0 < k + l) (x z y : ℝ) :
    k * (z-y)^2/2 + l * (x-z)^2/2 =
      (k*l/(k+l)) * (x-y)^2/2 + (k+l) * (z - (k*y+l*x)/(k+l))^2/2 := by
  field_simp [positive.ne']; ring

theorem retain_series (env : Envelope) {k l : ℚ} (hk : 0 < k) (hl : 0 < l) (x : ℝ) :
    ((env.retain k hk).retain l hl).eval x =
      (env.retain (seriesStiffness k l) (seriesStiffness_pos hk hl)).eval x := by
  have positiveK : (0 : ℝ) < k := by exact_mod_cast hk
  have positiveL : (0 : ℝ) < l := by exact_mod_cast hl
  have hs := seriesStiffness_pos hk hl
  refine le_antisymm ?_ ?_
  · obtain ⟨y, hy⟩ := env.retain_attained (seriesStiffness k l) hs x
    let z := ((k : ℝ)*y+(l : ℝ)*x)/((k : ℝ)+(l : ℝ))
    have energy := series_energy (add_pos positiveK positiveL) x z y
    rw [show z - ((k : ℝ)*y+(l : ℝ)*x)/((k : ℝ)+(l : ℝ)) = 0 from sub_self z] at energy
    calc
      _ ≤ (env.retain k hk).eval z + (l : ℝ) * (x-z)^2/2 :=
        (env.retain k hk).retain_le l hl x z
      _ ≤ (env.eval y + (k : ℝ) * (z-y)^2/2) + (l : ℝ) * (x-z)^2/2 :=
        add_le_add (env.retain_le k hk z y) le_rfl
      _ = _ := by
        rw [hy, add_assoc, energy]
        simp [seriesStiffness]
  · obtain ⟨z, hz⟩ := (env.retain k hk).retain_attained l hl x
    obtain ⟨y, hy⟩ := env.retain_attained k hk z
    have energy := series_energy (add_pos positiveK positiveL) x z y
    have correction := div_nonneg (mul_nonneg (add_pos positiveK positiveL).le
      (sq_nonneg (z - ((k : ℝ)*y+(l : ℝ)*x)/((k : ℝ)+(l : ℝ))))) (by norm_num : (0 : ℝ) ≤ 2)
    have split : (seriesStiffness k l : ℝ) * (x-y)^2/2 ≤
        (k : ℝ) * (z-y)^2/2 + (l : ℝ) * (x-z)^2/2 := by
      rw [energy]
      push_cast [seriesStiffness]
      exact le_add_of_nonneg_right correction
    calc
      _ ≤ env.eval y + (seriesStiffness k l : ℝ) * (x-y)^2/2 :=
        env.retain_le (seriesStiffness k l) hs x y
      _ ≤ _ := by
        rw [hz, hy, add_assoc]
        exact add_le_add le_rfl split

/-- Nonnegative rupture charges preserve the actual unconstrained minimum. -/
theorem advance_minimum (env : Envelope) {k c : ℚ} (hk : 0 < k) (hc : 0 ≤ c) :
    (env.advance k hk c).minimum = env.minimum := by
  obtain ⟨x, hx⟩ := env.minimum_attained
  obtain ⟨y, hy⟩ := (env.advance k hk c).minimum_attained
  have lower : (0 : ℝ) ≤ c := by exact_mod_cast hc
  have stiffness : (0 : ℝ) ≤ k := by exact_mod_cast hk.le
  apply (Rat.cast_injective (α := ℝ))
  refine le_antisymm ?_ ?_
  · have trial := (env.advance k hk c).minimum_le_eval (x : ℝ)
    have bound := env.advance_le k hk c (x : ℝ) (x : ℝ)
    simpa [hx, min_eq_left lower] using trial.trans bound
  · obtain ⟨z, hz⟩ := env.advance_attained k hk c (y : ℝ)
    rw [← hy, hz]
    exact (env.minimum_le_eval z).trans <| le_add_of_nonneg_right <|
      le_min (div_nonneg (mul_nonneg stiffness (sq_nonneg _)) (by norm_num)) lower

@[simp] private theorem singleton_constant_retain (value k : ℚ) (hk : 0 < k) (x : ℝ) :
    ((singleton (.constant value)).retain k hk).eval x = (value : ℝ) := by
  have hkR : (0 : ℝ) ≤ k := by exact_mod_cast hk.le
  obtain ⟨y, hy⟩ := (singleton (.constant value)).retain_attained k hk x
  refine le_antisymm ?_ ?_
  · simpa [eval_singleton] using (singleton (.constant value)).retain_le k hk x x
  · rw [hy, eval_singleton, Response.eval_constant]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hkR (sq_nonneg _)) (by norm_num))

/-- A free vertex with no added child energy composes the two capped responses. -/
theorem advance_series (env : Envelope) {k l c d : ℚ}
    (hk : 0 < k) (hl : 0 < l) (hc : 0 ≤ c) (x : ℝ) :
    ((env.advance k hk c).advance l hl d).eval x =
      (env.advance (seriesStiffness k l) (seriesStiffness_pos hk hl) (min c d)).eval x := by
  rw [advance_eval, advance_minimum env hk hc, advance_eval]
  have kept : ((env.advance k hk c).retain l hl).eval x =
      min (((env.retain k hk).retain l hl).eval x) ((c : ℝ)+(env.minimum : ℝ)) := by
    simp only [advance, eval_retain_union, singleton_constant_retain, Rat.cast_add]
  rw [kept, retain_series env hk hl, min_assoc, Rat.cast_min]
  congr 1
  exact min_add_add_right (c : ℝ) (d : ℝ) (env.minimum : ℝ)

private theorem advance_congr {a b : Envelope} (same : ∀ x : ℝ, a.eval x = b.eval x)
    (k : ℚ) (hk : 0 < k) (c : ℚ) (x : ℝ) :
    (a.advance k hk c).eval x = (b.advance k hk c).eval x := by
  obtain ⟨y, left⟩ := a.advance_attained k hk c x
  obtain ⟨z, right⟩ := b.advance_attained k hk c x
  exact le_antisymm ((a.advance_le k hk c x z).trans_eq (by rw [same, right]))
    ((b.advance_le k hk c x y).trans_eq (by rw [← same, left]))

/-- Spring data for a free path whose intermediate side messages vanish. -/
structure SeriesSpring where
  stiffness : ℚ
  charge : ℚ
  stiffness_pos : 0 < stiffness
  charge_nonneg : 0 ≤ charge

namespace SeriesSpring

def run (spring : SeriesSpring) (env : Envelope) : Envelope :=
  env.advance spring.stiffness spring.stiffness_pos spring.charge

def combine (a b : SeriesSpring) : SeriesSpring where
  stiffness := seriesStiffness a.stiffness b.stiffness
  charge := min a.charge b.charge
  stiffness_pos := seriesStiffness_pos a.stiffness_pos b.stiffness_pos
  charge_nonneg := le_min a.charge_nonneg b.charge_nonneg

/-- List the springs from the outer boundary toward the input envelope. -/
def compress (first : SeriesSpring) : List SeriesSpring → SeriesSpring
  | [] => first
  | next :: rest => (compress next rest).combine first

theorem compress_sound (env : Envelope) (first : SeriesSpring) (rest : List SeriesSpring) :
    ∀ x : ℝ, ((first :: rest).foldr run env).eval x = ((compress first rest).run env).eval x := by
  induction rest generalizing first with
  | nil => intro x; rfl
  | cons next rest ih =>
    intro x
    have same := advance_congr (ih next) first.stiffness first.stiffness_pos first.charge x
    exact same.trans (advance_series env (compress next rest).stiffness_pos
      first.stiffness_pos (compress next rest).charge_nonneg x)

theorem compress_compliance (first : SeriesSpring) (rest : List SeriesSpring) :
    (compress first rest).stiffness⁻¹ = ((first :: rest).map fun s => s.stiffness⁻¹).sum := by
  induction rest generalizing first with
  | nil => simp [compress]
  | cons next rest ih =>
    change (seriesStiffness (compress next rest).stiffness first.stiffness)⁻¹ = _
    rw [seriesStiffness_compliance (compress next rest).stiffness_pos first.stiffness_pos, ih next]
    simp only [List.map_cons, List.sum_cons]
    ac_rfl

theorem compress_charge (first : SeriesSpring) (rest : List SeriesSpring) :
    (∀ s ∈ first :: rest, (compress first rest).charge ≤ s.charge) ∧
      ∃ s ∈ first :: rest, (compress first rest).charge = s.charge := by
  induction rest generalizing first with
  | nil => simp [compress]
  | cons next rest ih =>
    obtain ⟨lower, s, member, score⟩ := ih next
    have firstBound : (compress first (next :: rest)).charge ≤ first.charge := min_le_right _ _
    have tailBound : (compress first (next :: rest)).charge ≤ (compress next rest).charge :=
      min_le_left _ _
    refine ⟨?_, ?_⟩
    · intro t h
      rcases List.mem_cons.mp h with rfl | h
      · exact firstBound
      · exact tailBound.trans (lower t h)
    · rcases le_total (compress next rest).charge first.charge with keep | reset
      · exact ⟨s, List.mem_cons_of_mem _ member, (min_eq_left keep).trans score⟩
      · exact ⟨first, List.mem_cons_self, min_eq_right reset⟩

end SeriesSpring

private def lowWell : Envelope := singleton (.quadratic 2 0 1 (by norm_num))

private def outer : SeriesSpring := ⟨2, 3/4, by norm_num, by norm_num⟩
private def middle : SeriesSpring := ⟨3, 1/4, by norm_num, by norm_num⟩
private def inner : SeriesSpring := ⟨5, 2/3, by norm_num, by norm_num⟩

/-- The middle rupture controls this nonzero drop across all three springs. -/
theorem active_path_cap :
    ((([outer, middle, inner]).foldr SeriesSpring.run lowWell).eval (1 : ℝ)) = 5/4 := by
  have summary : SeriesSpring.compress outer [middle, inner] =
      ⟨30/31, 1/4, by norm_num, by norm_num⟩ := by
    simp only [SeriesSpring.compress, SeriesSpring.combine, outer, middle, inner, SeriesSpring.mk.injEq]
    norm_num [seriesStiffness, min_def]
  rw [SeriesSpring.compress_sound lowWell outer [middle, inner], summary]
  change (lowWell.advance (30/31) (by norm_num) (1/4)).eval (1 : ℝ) = _
  have kept : (lowWell.retain (30/31) (by norm_num)).eval (1 : ℝ) = 61/46 := by
    change (singleton ((Response.quadratic 2 0 1 (by norm_num)).retain (30/31)
      (by norm_num))).eval (1 : ℝ) = _
    norm_num [eval_singleton, Response.retain]
  rw [advance_eval, kept, show lowWell.minimum = 1 from rfl]
  norm_num [min_def]

end Max.CollectiveFracture.Envelope

/-- info: 'Max.CollectiveFracture.Envelope.SeriesSpring.compress_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CollectiveFracture.Envelope.SeriesSpring.compress_sound

/-- info: 'Max.CollectiveFracture.Envelope.active_path_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CollectiveFracture.Envelope.active_path_cap
