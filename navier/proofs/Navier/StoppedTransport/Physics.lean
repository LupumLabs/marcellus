import Navier.StoppedTransport.Model

/-!
A physical controller sees only the two successful reports after the erased
withdrawal at A. It can also stop before either draw. The loss and the
rotation occur only in the interpretation of a controller.
-/

namespace Navier.StoppedTransport

set_option autoImplicit false
noncomputable section

namespace Physics

abbrev Field := Site → ℝ

def opening (w : Site) : Field := fun i =>
  if i = w then 4 else if i = w + 1 then 3 else if i = w + 2 then 2 else 1

def mass (x : Field) : ℝ := x 0 + x 1 + x 2 + x 3

/-- Withdraw a fraction of a unit cell, then restore its volume with blank. -/
def refill (x : Field) (i : Site) (d : ℝ) : Field := fun j =>
  if j = i then (1 - d) * x j else x j

/-- All four cells receive material simultaneously from their successor. -/
def transport (x : Field) : Field := fun i => (5 * x i + x (i + 1)) / 6

def start (s : ℝ) (w : Site) := transport (refill (opening w) 0 s)

def mix (x : Field) : Field := fun k => (x k + mass x / 4) / 2

def report (x : Field) (i : Site) (d y : ℝ) : Prop :=
  d * x i - err ≤ y ∧ y ≤ d * x i + err

/-- Legal physical withdrawals, even after unreachable reports. -/
abbrev Dose := Set.Icc (0 : ℝ) 1

inductive Step (α : Type) where
  | stop (k : Site)
  | draw (i : Site) (d : Dose) (answer : ℝ → α)

abbrev Policy := Step (Step Site)

def finished (k : Site) (x : Field) := 3 < mix x k

def Step.safe {α : Type} (after : α → Field → Prop) : Step α → Field → Prop
  | .stop k, x => finished k x
  | .draw i d answer, x =>
      ∀ y, report x i d y → after (answer y) (refill x i d)

def safe : Policy → Field → Prop := Step.safe (Step.safe finished)

theorem mass_opening (w : Site) : mass (opening w) = 10 := by
  fin_cases w <;> simp (config := {decide := true}) [mass, opening] <;> norm_num

theorem mass_refill (x : Field) (i : Site) (d : ℝ) :
    mass (refill x i d) = mass x - d * x i := by
  fin_cases i <;> simp (config := {decide := true}) [mass, refill] <;> ring

theorem mass_transport (x : Field) : mass (transport x) = mass x := by
  simp [mass, transport]
  ring

theorem mass_mix (x : Field) : mass (mix x) = mass x := by
  unfold mass mix mass
  ring

theorem mass_start (s : ℝ) (w : Site) : mass (start s w) = 10 - s * opening w 0 := by
  rw [start, mass_transport, mass_refill, mass_opening]

theorem table (s : ℝ) (w i : Site) : start s w i = level s w i := by
  fin_cases w <;> fin_cases i <;>
    simp (config := {decide := true}) [start, transport, refill, opening, level] <;> ring

theorem scaled_budget (s : ℝ) (w : Site) :
    8 * (mix (start s w) w - 3) = budget s w := by
  rw [mix, mass_start, table]
  fin_cases w <;>
    simp (config := {decide := true}) [opening, level, budget] <;> ring

theorem nonhot {s : ℝ} (hs : 0 ≤ s) {w k : Site} (hne : k ≠ w) :
    mix (start s w) k ≤ 3 := by
  rw [mix, mass_start, table]
  fin_cases w <;> fin_cases k <;>
    simp (config := {decide := true}) [opening, level] at hne ⊢ <;> linarith

theorem scaled_refill (x : Field) (k i : Site) (m : ℝ) :
    8 * (mix (refill x i m) k - 3) =
      8 * (mix x k - 3) - (if i = k then 5 else 1) * (m * x i) := by
  unfold mix
  rw [mass_refill]
  by_cases h : i = k
  · subst k
    simp [refill]
    ring
  · simp [refill, h, Ne.symm h]
    ring

private theorem refill_nn {x : Field} (hx : ∀ k, 0 ≤ x k) (i : Site)
    {d : ℝ} (hd : d ≤ 1) (k : Site) : 0 ≤ refill x i d k := by
  unfold refill
  split
  · exact mul_nonneg (sub_nonneg.mpr hd) (hx k)
  · exact hx k

private theorem start_nn {s : ℝ} (us : s ≤ request) (w k : Site) :
    0 ≤ start s w k := by
  have ho : ∀ i, 0 ≤ opening w i := by
    intro i
    unfold opening
    split_ifs <;> norm_num
  have hr := refill_nn ho 0 (us.trans (by norm_num [request] : request ≤ 1))
  exact div_nonneg (add_nonneg (mul_nonneg (by norm_num) (hr k)) (hr (k + 1))) (by norm_num)

private theorem mix_refill_le {x : Field} (hx : ∀ k, 0 ≤ x k) (i : Site)
    {d : ℝ} (hd : 0 ≤ d) (k : Site) : mix (refill x i d) k ≤ mix x k := by
  have hw : (0 : ℝ) ≤ (if i = k then 5 else 1) := by split <;> norm_num
  linarith only [scaled_refill x k i d, mul_nonneg hw (mul_nonneg hd (hx i))]

/-- The second dose is measured relative to its cell just after transport. -/
def effective (i j : Site) (m d : ℝ) := (if i = j then 1 - m else 1) * d

theorem removed (x : Field) (i j : Site) (m d : ℝ) :
    d * refill x i m j = effective i j m d * x j := by
  by_cases h : i = j
  · subst i
    simp [refill, effective]
    ring
  · simp [refill, effective, h, Ne.symm h]

theorem balance (s : ℝ) (w i j : Site) (m d : ℝ) :
    mass (mix (refill (refill (start s w) i m) j d)) +
      s * opening w 0 + m * level s w i + effective i j m d * level s w j = 10 := by
  rw [mass_mix, mass_refill, mass_refill, mass_start, removed, table, table]
  ring

theorem scaled_final (s : ℝ) (w i j : Site) (m d : ℝ) :
    8 * (mix (refill (refill (start s w) i m) j d) w - 3) =
      budget s w - cost s w i m - cost s w j (effective i j m d) := by
  rw [scaled_refill, scaled_refill, scaled_budget, removed, table, table]
  rfl

theorem finished_iff {s m : ℝ} (hs : 0 ≤ s) (us : s ≤ request)
    (hm : 0 ≤ m) (um : m ≤ 1) (w i j k : Site) (d : Dose) :
    finished k (refill (refill (start s w) i m) j d) ↔
      cost s w i m + cost s w j (effective i j m d) < budget s w ∧ k = w := by
  have score := scaled_final s w i j m d
  unfold finished
  constructor
  · intro h
    have h1 := mix_refill_le (start_nn us w) i hm k
    have h2 := mix_refill_le (refill_nn (start_nn us w) i um) j d.property.1 k
    have hk : k = w := by
      by_contra hne
      exact (not_lt_of_ge (nonhot hs hne)) ((h.trans_le h2).trans_le h1)
    subst k
    exact ⟨by linarith only [h, score], rfl⟩
  · rintro ⟨hc, rfl⟩
    linarith only [hc, score]

theorem first_report (s : ℝ) (w i : Site) (m y : ℝ) :
    report (start s w) i m y ↔ fits s w i m y := by
  rw [report, table, fits]

theorem second_report (s : ℝ) (w i j : Site) (m d z : ℝ) :
    report (refill (start s w) i m) j d z ↔ fits s w j (effective i j m d) z := by
  rw [report, removed, table, fits]

theorem effective_bounds (i j : Site) {m : ℝ} (um : m ≤ 1) (d : Dose) :
    0 ≤ effective i j m d ∧ effective i j m d ≤ (if i = j then 1 - m else 1) := by
  have hr : 0 ≤ (if i = j then 1 - m else 1) := by
    split
    · exact sub_nonneg.mpr um
    · exact zero_le_one
  exact ⟨mul_nonneg hr d.property.1, mul_le_of_le_one_right hr d.property.2⟩

/-- Truncation makes a controller total even on reports that cannot occur. -/
def clip (d : ℝ) : Dose :=
  ⟨max 0 (min 1 d), le_max_left .., max_le zero_le_one (min_le_left ..)⟩

theorem clip_eq {d : ℝ} (hd : 0 ≤ d) (ud : d ≤ 1) : (clip d : ℝ) = d := by
  simp [clip, min_eq_right ud, max_eq_right hd]

/-- With no residual solute fraction left, the inverse convention is zero. -/
def actual (i j : Site) (m n : ℝ) : Dose :=
  clip (n / (if i = j then 1 - m else 1))

/-- Includes a repeated draw after a full first withdrawal. -/
theorem actual_zero (i j : Site) (m : ℝ) : (actual i j m 0 : ℝ) = 0 := by
  simp [actual, clip]

theorem effective_actual {i j : Site} {m n : ℝ}
    (hn : 0 ≤ n) (un : n ≤ (if i = j then 1 - m else 1)) :
    effective i j m (actual i j m n) = n := by
  unfold effective actual
  generalize (if i = j then 1 - m else 1) = r at *
  rcases (hn.trans un).eq_or_lt with hr | hr
  · have hz := le_antisymm un (hr ▸ hn : r ≤ n)
    rw [hz, ← hr, zero_mul]
  · rw [clip_eq (div_nonneg hn hr.le) ((div_le_one hr).mpr un), mul_div_cancel₀ n hr.ne']

private theorem draw_iff {s m : ℝ} (hs : 0 ≤ s) (us : s ≤ request)
    (hm : 0 ≤ m) (um : m ≤ 1) (w i j : Site) (d : Dose) (choose : ℝ → Site) :
    Step.safe finished (.draw j d choose) (refill (start s w) i m) ↔
      Last.Wins ⟨j, effective i j m d, choose⟩ s w i m := by
  simp only [Step.safe, second_report, finished_iff hs us hm um, Last.Wins]
  obtain ⟨hn, un⟩ := effective_bounds i j um d
  constructor
  · intro h
    have mid : fits s w j (effective i j m d) (effective i j m d * level s w j) := by
      unfold fits err
      constructor <;> linarith
    exact ⟨hn, un, (h _ mid).1, fun z hz => (h z hz).2⟩
  · rintro ⟨_, _, hc, choose_ok⟩ z hz
    exact ⟨hc, choose_ok z hz⟩

private def zeroDose : Dose := ⟨0, le_rfl, zero_le_one⟩

theorem refill_zero (x : Field) (i : Site) : refill x i 0 = x := by
  funext j
  simp [refill]

/-- Ignore the report of a zero withdrawal to pad an early stop. -/
private theorem pad {α : Type} (after : α → Field → Prop) (a : α) (x : Field) :
    Step.safe after (.draw 0 zeroDose (fun _ => a)) x ↔ after a x := by
  simp only [Step.safe, zeroDose, refill_zero]
  exact ⟨fun h => h 0 (by norm_num [report, err]), fun h _ _ => h⟩

def encodeLast (i : Site) (m : ℝ) : Step Site → Last
  | .stop k => ⟨0, effective i 0 m 0, fun _ => k⟩
  | .draw j d choose => ⟨j, effective i j m d, choose⟩

private theorem encodeLast_iff {s m : ℝ} (hs : 0 ≤ s) (us : s ≤ request)
    (hm : 0 ≤ m) (um : m ≤ 1) (w i : Site) (a : Step Site) :
    Step.safe finished a (refill (start s w) i m) ↔ (encodeLast i m a).Wins s w i m := by
  cases a with
  | stop k =>
    exact (pad finished k _).symm.trans (draw_iff hs us hm um w i 0 zeroDose (fun _ => k))
  | draw j d choose => exact draw_iff hs us hm um w i j d choose

def encode : Policy → Plan
  | .stop k => ⟨0, 0, fun _ => encodeLast 0 0 (.stop k)⟩
  | .draw i d r => ⟨i, d, fun y => encodeLast i d (r y)⟩

theorem encode_bounds (t : Policy) : 0 ≤ (encode t).m ∧ (encode t).m ≤ 1 := by
  cases t with
  | stop k => exact zeroDose.property
  | draw i d r => exact d.property

private theorem encode_draw_iff {s : ℝ} (hs : 0 ≤ s) (us : s ≤ request)
    (w i : Site) (d : Dose) (r : ℝ → Step Site) :
    safe (.draw i d r) (start s w) ↔
      ∀ y, fits s w i d y → (encodeLast i d (r y)).Wins s w i d := by
  rw [safe, Step.safe]
  simp only [first_report, encodeLast_iff hs us d.property.1 d.property.2]

theorem encode_iff {s : ℝ} (hs : 0 ≤ s) (us : s ≤ request) (w : Site) (t : Policy) :
    safe t (start s w) ↔ ∀ y, fits s w (encode t).i (encode t).m y →
      ((encode t).next y).Wins s w (encode t).i (encode t).m := by
  cases t with
  | stop k =>
    exact (pad (Step.safe finished) (.stop k) _).symm.trans
      (encode_draw_iff hs us w 0 zeroDose (fun _ => .stop k))
  | draw i d r => exact encode_draw_iff hs us w i d r

/-- Both physical requests are functions of information available at the draw. -/
def decode (p : Plan) : Policy :=
  .draw p.i (clip p.m) fun y =>
    .draw (p.next y).j (actual p.i (p.next y).j p.m (p.next y).n) (p.next y).choose

/-- Realize a given witness by a single physical policy across the interval. -/
theorem decode_safe {p : Plan} {l h : ℝ} (hl : 0 ≤ l) (hh : h ≤ request)
    (hw : Works p l h) (s : ℝ) (ls : l ≤ s) (sh : s ≤ h) (w : Site) :
    safe (decode p) (start s w) := by
  apply (encode_iff (hl.trans ls) (sh.trans hh) w (decode p)).mpr
  simp only [encode, decode, encodeLast, clip_eq hw.1 hw.2.1]
  intro y hy
  have win := hw.2.2 s ls sh w y hy
  rw [effective_actual win.1 win.2.1]
  exact win

end Physics

/-- A single policy for all possible loss fractions and all four rotations.
No report is supplied for the erased draw. -/
def Physical (l h : ℝ) : Prop :=
  ∃ t : Physics.Policy, ∀ s, l ≤ s → s ≤ h → ∀ w, Physics.safe t (Physics.start s w)

open Physics in
theorem physical_iff_works {l h : ℝ} (hl : 0 ≤ l) (_lh : l ≤ h) (hh : h ≤ request) :
    Physical l h ↔ ∃ p, Works p l h := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨hm, um⟩ := encode_bounds t
    exact ⟨encode t, hm, um, fun s ls sh w =>
      (encode_iff (hl.trans ls) (sh.trans hh) w t).mp (ht s ls sh w)⟩
  · rintro ⟨p, hw⟩
    exact ⟨decode p, decode_safe hl hh hw⟩

end
end Navier.StoppedTransport

/-- info: 'Navier.StoppedTransport.Physics.balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.StoppedTransport.Physics.balance

/-- info: 'Navier.StoppedTransport.physical_iff_works' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.StoppedTransport.physical_iff_works
