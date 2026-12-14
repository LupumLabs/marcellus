import Navier.Endpoint.FirstReach

/-! Inclusive first contact for histories retained across a change of representation.
All guard values are signed physical observations at a common physical time. -/

namespace Navier.Endpoint.RemeshContact

open Set FirstReach

set_option autoImplicit false

/-- The complete trajectory in the episode clock. -/
structure EpisodeHistory (State : Type*) where
  state : ℝ → State

def EpisodeHistory.atOffset {State : Type*} (history : EpisodeHistory State) (origin offset : ℝ) :
    State :=
  history.state (origin + offset)

theorem EpisodeHistory.atOffset_sub {State : Type*} (history : EpisodeHistory State)
    (origin time : ℝ) : history.atOffset origin (time - origin) = history.state time := by
  unfold atOffset
  congr 1
  ring

/-- The reference witnesses consistency. Continuity is required of each composed physical guard. -/
structure Family (History Label : Type*) (horizon : ℝ) where
  members : Set History
  reference : History
  reference_mem : reference ∈ members
  guard : History → Label → ℝ → ℝ
  continuous : ∀ x ∈ members, ∀ i, ContinuousOn (guard x i) (Icc 0 horizon)
  initial : ∀ x ∈ members, ∀ i, guard x i 0 < 0

variable {History Label Old New : Type*} {H : ℝ}

theorem Family.nonempty (F : Family History Label H) : F.members.Nonempty :=
  ⟨F.reference, F.reference_mem⟩

/-- The families range over the same physical histories. Local mesh representations can
differ; a retained history and the designated reference keep their identity. -/
structure PrefixTransfer {cut : ℝ} (prior : Family History Label cut)
    (next : Family History Label H) : Prop where
  cut_in : cut ∈ Icc 0 H
  retained : next.members ⊆ prior.members
  reference_eq : next.reference = prior.reference
  guard_eq : ∀ x ∈ next.members, ∀ i, ∀ t ∈ Icc 0 cut,
    next.guard x i t = prior.guard x i t

variable {cut : ℝ} {prior : Family History Label cut} {next : Family History Label H}

theorem PrefixTransfer.reference_guard (transfer : PrefixTransfer prior next) (i : Label)
    {t : ℝ} (within : t ∈ Icc 0 cut) : next.guard next.reference i t = prior.guard prior.reference i t := by
  rw [transfer.guard_eq _ next.reference_mem i t within, transfer.reference_eq]

theorem PrefixTransfer.closed_prefix (transfer : PrefixTransfer prior next)
    (below : ∀ x ∈ prior.members, ∀ i, ∀ t ∈ Icc 0 cut, prior.guard x i t < 0) :
    ∀ x ∈ next.members, ∀ i, ∀ t ∈ Icc 0 cut, next.guard x i t < 0 := by
  intro x member i t within
  rw [transfer.guard_eq x member i t within]
  exact below x (transfer.retained member) i t within

/-- An open upper cut preserves the possibility of a contact at that cut. -/
def BelowBefore (F : Family History Label H) (cut : ℝ) : Prop :=
  ∀ x ∈ F.members, ∀ i, ∀ t ∈ Ico 0 cut, F.guard x i t < 0

/-- Each retained history determines its two local histories. Their *interpreted*
observations agree with the same physical guard on their respective closed windows. -/
structure Windows (F : Family History Label H) (cut : ℝ) (Old New : Type*) where
  oldHistory : History → Old
  newHistory : History → New
  oldGuard : Old → Label → ℝ → ℝ
  newGuard : New → Label → ℝ → ℝ
  old_eq : ∀ x ∈ F.members, ∀ i, ∀ t ∈ Icc 0 cut, oldGuard (oldHistory x) i t = F.guard x i t
  new_eq : ∀ x ∈ F.members, ∀ i, ∀ t ∈ Icc cut H, newGuard (newHistory x) i t = F.guard x i t

variable {F : Family History Label H} {r a lower upper : ℝ}

theorem Windows.at_cut (w : Windows F r Old New) (hr : r ∈ Icc 0 H) {x : History}
    (hx : x ∈ F.members) (i : Label) :
    w.oldGuard (w.oldHistory x) i r = w.newGuard (w.newHistory x) i r :=
  (w.old_eq x hx i r ⟨hr.1, le_rfl⟩).trans (w.new_eq x hx i r ⟨le_rfl, hr.2⟩).symm

/-- The old open prefix and the new left-closed interval cover every earlier physical time. -/
theorem Windows.belowBefore (w : Windows F r Old New) (ha : a ≤ H)
    (old : ∀ x ∈ F.members, ∀ i, ∀ t ∈ Ico 0 r, w.oldGuard (w.oldHistory x) i t < 0)
    (fresh : ∀ x ∈ F.members, ∀ i, ∀ t ∈ Ico r a, w.newGuard (w.newHistory x) i t < 0) :
    BelowBefore F a := by
  intro x hx i t ht
  by_cases hr : t < r
  · rw [← w.old_eq x hx i t ⟨ht.1, hr.le⟩]
    exact old x hx i t ⟨ht.1, hr⟩
  · have hr' := le_of_not_gt hr
    rw [← w.new_eq x hx i t ⟨hr', ht.2.le.trans ha⟩]
    exact fresh x hx i t ⟨hr', ht.2⟩

/-- A vector predicate may use shared latent variables. It transfers pointwise on an arbitrary
set of physical times, including a bracket that straddles the remesh. -/
theorem Windows.on_times (w : Windows F r Old New) {times : Set ℝ} (domain : times ⊆ Icc 0 H)
    (P : ℝ → (Label → ℝ) → Prop)
    (old : ∀ x ∈ F.members, ∀ t ∈ times, t ≤ r → P t (fun i => w.oldGuard (w.oldHistory x) i t))
    (fresh : ∀ x ∈ F.members, ∀ t ∈ times, r ≤ t → P t (fun i => w.newGuard (w.newHistory x) i t)) :
    ∀ x ∈ F.members, ∀ t ∈ times, P t (fun i => F.guard x i t) := by
  intro x hx t ht
  rcases le_total t r with h | h
  · simpa only [w.old_eq x hx _ t ⟨(domain ht).1, h⟩] using old x hx t ht h
  · simpa only [w.new_eq x hx _ t ⟨h, (domain ht).2⟩] using fresh x hx t ht h

/-- The physical first set at a finite time. Every active guard is exactly zero and
all other guards are strictly negative there. -/
structure IsFirstSet (f : Label → ℝ → ℝ) (labels : Set Label) (time : ℝ) : Prop where
  nonempty : labels.Nonempty
  after_origin : 0 ≤ time
  earlier : ∀ i, ∀ t ∈ Ico 0 time, f i t < 0
  contact : ∀ i ∈ labels, f i time = 0
  excluded : ∀ i ∉ labels, f i time < 0

theorem IsFirstSet.mem_iff {f : Label → ℝ → ℝ} {labels : Set Label} {t : ℝ}
    (hit : IsFirstSet f labels t) (i : Label) :
    i ∈ labels ↔ IsFirstReach (f i) 0 t := by
  refine ⟨fun hi => ⟨hit.after_origin, (hit.contact i hi).ge, hit.earlier i⟩, fun h => ?_⟩
  exact by_contra fun hi => (hit.excluded i hi).not_ge h.nonnegative

/-- A finite first time and its entire physical set are unique. -/
theorem IsFirstSet.unique {f : Label → ℝ → ℝ} {S T : Set Label} {s t : ℝ}
    (one : IsFirstSet f S s) (two : IsFirstSet f T t) : s = t ∧ S = T := by
  have noLater {A B : Set Label} {v w : ℝ} (a' : IsFirstSet f A v) (b' : IsFirstSet f B w) :
      v ≤ w := by
    obtain ⟨i, hi⟩ := b'.nonempty
    exact le_of_not_gt fun late => (a'.earlier i w ⟨b'.after_origin, late⟩).ne (b'.contact i hi)
  obtain rfl := (noLater one two).antisymm (noLater two one)
  exact ⟨rfl, Set.ext fun i => (one.mem_iff i).trans (two.mem_iff i).symm⟩

/-- The distinguished guard has a signed lower exclusion and an inclusive upper witness.
The prefix ends where the lower exclusion starts. -/
structure Bracket (F : Family History Label H) (k : Label) (a lower upper : ℝ) : Prop where
  onset_nonneg : 0 ≤ a
  onset_le_lower : a ≤ lower
  ordered : lower ≤ upper
  in_horizon : upper ≤ H
  below_onset : BelowBefore F a
  left : ∀ x ∈ F.members, ∀ t ∈ Ico a lower, F.guard x k t < 0
  witness : ∀ x ∈ F.members, 0 ≤ F.guard x k upper

/-- These implications are evaluated on one retained history at one physical time. -/
structure Joint (F : Family History Label H) (k : Label) (labels : Set Label) (a upper : ℝ) :
    Prop where
  includes : k ∈ labels
  before : ∀ x ∈ F.members, ∀ t ∈ Icc a upper, F.guard x k t < 0 → ∀ i, F.guard x i t < 0
  contact : ∀ x ∈ F.members, ∀ t ∈ Icc a upper, F.guard x k t = 0 →
    ∀ i ∈ labels, F.guard x i t = 0
  excluded : ∀ x ∈ F.members, ∀ t ∈ Icc a upper, F.guard x k t = 0 →
    ∀ i ∉ labels, F.guard x i t < 0

theorem Joint.singleton {k : Label}
    (separation : ∀ x ∈ F.members, ∀ t ∈ Icc a upper, F.guard x k t ≤ 0 →
      ∀ i ≠ k, F.guard x i t < 0) : Joint F k {k} a upper := by
  refine ⟨mem_singleton k, ?_, ?_, ?_⟩
  · intro x hx t ht hk i
    by_cases hi : i = k
    · simpa only [hi] using hk
    · exact separation x hx t ht hk.le i hi
  · intro x hx t ht hk i hi
    obtain rfl : i = k := hi
    exact hk
  · intro x hx t ht hk i hi
    exact separation x hx t ht hk.le i hi

/-- A positive exact multiple shares the first zero of the distinguished guard.
Outsiders use the same-history implication only through that zero. -/
theorem Joint.of_positive_multiples {k : Label} {labels : Set Label} (hk : k ∈ labels)
    (scale : Label → ℝ) (positive : ∀ i ∈ labels, 0 < scale i)
    (identity : ∀ x ∈ F.members, ∀ t ∈ Icc a upper, ∀ i ∈ labels,
      F.guard x i t = scale i * F.guard x k t)
    (separation : ∀ x ∈ F.members, ∀ t ∈ Icc a upper, F.guard x k t ≤ 0 →
      ∀ i ∉ labels, F.guard x i t < 0) : Joint F k labels a upper := by
  refine ⟨hk, ?_, ?_, fun x hx t ht h => separation x hx t ht h.le⟩
  · intro x hx t ht h i
    by_cases hi : i ∈ labels
    · rw [identity x hx t ht i hi]
      exact mul_neg_of_pos_of_neg (positive i hi) h
    · exact separation x hx t ht h.le i hi
  · intro x hx t ht h i hi
    rw [identity x hx t ht i hi, h, mul_zero]

/-- Scalar first contact with an open earlier exclusion, an inclusive upper witness, and a
closed output bracket, including coincident cuts. -/
theorem first_of_closed_signs {f : ℝ → ℝ} (hl : 0 ≤ lower) (ordered : lower ≤ upper)
    (continuous : ContinuousOn f (Icc 0 upper)) (initial : f 0 < 0)
    (below : ∀ t ∈ Ico 0 lower, f t < 0) (witness : 0 ≤ f upper) :
    ∃ t ∈ Icc lower upper, IsFirstReach f 0 t ∧ f t = 0 := by
  have hu : 0 < upper := (hl.trans ordered).lt_of_ne fun h => initial.not_ge (h ▸ witness)
  obtain ⟨t, ht, first, zero⟩ := firstReach_of_prefix (origin := 0) (lower := 0) le_rfl hu
    continuous (by intro s hs; obtain rfl : s = 0 := hs.2.antisymm hs.1; exact initial) witness
  have hlt : lower ≤ t := le_of_not_gt fun early => (below t ⟨ht.1.le, early⟩).ne zero
  exact ⟨t, ⟨hlt, ht.2⟩, first, zero⟩

/-- Every retained history has a unique physical first set in the *closed* bracket.
The upper witness can have value zero and both cuts can coincide. -/
theorem Bracket.firstSet {k : Label} {labels : Set Label} (b : Bracket F k a lower upper)
    (joint : Joint F k labels a upper) :
    ∀ x ∈ F.members, ∃ time ∈ Icc lower upper, IsFirstSet (F.guard x) labels time := by
  intro x hx
  have before : ∀ t ∈ Ico 0 lower, F.guard x k t < 0 := by
    intro t ht
    rcases lt_or_ge t a with h | h
    · exact b.below_onset x hx k t ⟨ht.1, h⟩
    · exact b.left x hx t ⟨h, ht.2⟩
  obtain ⟨time, ht, first, zero⟩ := first_of_closed_signs (b.onset_nonneg.trans b.onset_le_lower)
    b.ordered ((F.continuous x hx k).mono (Icc_subset_Icc_right b.in_horizon))
    (F.initial x hx k) before (b.witness x hx)
  have within : time ∈ Icc a upper := ⟨b.onset_le_lower.trans ht.1, ht.2⟩
  refine ⟨time, ht, ⟨k, joint.includes⟩, first.after_origin, ?_,
    joint.contact x hx time within zero, joint.excluded x hx time within zero⟩
  intro i t hb
  rcases lt_or_ge t a with h | h
  · exact b.below_onset x hx i t ⟨hb.1, h⟩
  · exact joint.before x hx t ⟨h, hb.2.le.trans ht.2⟩ (first.earlier t hb) i

/-- Coincident cuts determine the exact physical time, including a zero-width enclosure. -/
theorem Bracket.exact_cut {t : ℝ} {k : Label} {labels : Set Label}
    (b : Bracket F k a t t) (joint : Joint F k labels a t) :
    ∀ x ∈ F.members, IsFirstSet (F.guard x) labels t := by
  intro x hx
  obtain ⟨s, hs, hit⟩ := b.firstSet joint x hx
  exact hs.2.antisymm hs.1 ▸ hit

/-- One remesh followed by isolation. Earlier absence is supplied separately on each
representation. Every suffix observation and separation test uses the new history of that
same retained physical path. The contact may be exactly at the remesh. -/
theorem Windows.firstSet_after (w : Windows F r Old New) (k : Label)
    (hr : r ∈ Icc 0 a) (hal : a ≤ lower) (hlu : lower ≤ upper) (hu : upper ≤ H)
    (old : ∀ x ∈ F.members, ∀ i, ∀ t ∈ Ico 0 r, w.oldGuard (w.oldHistory x) i t < 0)
    (fresh : ∀ x ∈ F.members, ∀ i, ∀ t ∈ Ico r a, w.newGuard (w.newHistory x) i t < 0)
    (left : ∀ x ∈ F.members, ∀ t ∈ Ico a lower, w.newGuard (w.newHistory x) k t < 0)
    (witness : ∀ x ∈ F.members, 0 ≤ w.newGuard (w.newHistory x) k upper)
    (separation : ∀ x ∈ F.members, ∀ t ∈ Icc a upper, w.newGuard (w.newHistory x) k t ≤ 0 →
      ∀ i ≠ k, w.newGuard (w.newHistory x) i t < 0) :
    ∀ x ∈ F.members, ∃ t ∈ Icc lower upper, IsFirstSet (F.guard x) {k} t := by
  have b : Bracket F k a lower upper := by
    refine ⟨hr.1.trans hr.2, hal, hlu, hu, w.belowBefore (hal.trans (hlu.trans hu)) old fresh, ?_, ?_⟩
    · intro x hx t ht
      rw [← w.new_eq x hx k t ⟨hr.2.trans ht.1, ht.2.le.trans (hlu.trans hu)⟩]
      exact left x hx t ht
    · intro x hx
      rw [← w.new_eq x hx k upper ⟨hr.2.trans (hal.trans hlu), hu⟩]
      exact witness x hx
  apply b.firstSet
  apply Joint.singleton
  intro x hx t ht hk i hi
  have within : t ∈ Icc r H := ⟨hr.2.trans ht.1, ht.2.trans hu⟩
  rw [← w.new_eq x hx k t within] at hk
  rw [← w.new_eq x hx i t within]
  exact separation x hx t ht hk i hi

/-- A strictly increasing signed modulus supplies both endpoint obligations. The declared
radius bounds every distance at which the modulus is compared, including a zero-width bracket. -/
theorem bracket_of_signed_modulus {k : Label} {a t₀ h ρ η : ℝ} {ω p : ℝ → ℝ}
    (ha : 0 ≤ a) (leftRoom : a ≤ t₀ - h) (rightRoom : t₀ + h ≤ H)
    (width : 0 ≤ h) (radius : t₀ - a ≤ ρ) (monotone : StrictMonoOn ω (Icc 0 ρ))
    (error : ω h = η) (belowOnset : BelowBefore F a)
    (signedLeft : ∀ t ∈ Ico a t₀, p t ≤ -ω (t₀ - t))
    (signedUpper : ω h ≤ p (t₀ + h))
    (tube : ∀ x ∈ F.members, ∀ t ∈ Icc a (t₀ + h), |F.guard x k t - p t| ≤ η) :
    Bracket F k a (t₀ - h) (t₀ + h) := by
  refine ⟨ha, leftRoom, by linarith, rightRoom, belowOnset, ?_, ?_⟩
  · intro x hx t ht
    have pre : t < t₀ := by linarith [ht.2]
    have within : t ∈ Icc a (t₀ + h) := ⟨ht.1, by linarith⟩
    have strict := monotone (show h ∈ Icc 0 ρ from ⟨width, by linarith⟩)
      (show t₀ - t ∈ Icc 0 ρ from ⟨by linarith, by linarith [ht.1]⟩)
      (show h < t₀ - t by linarith [ht.2])
    linarith [(abs_le.mp (tube x hx t within)).2, signedLeft t ⟨ht.1, pre⟩]
  · intro x hx
    linarith [(abs_le.mp (tube x hx (t₀ + h) ⟨by linarith, le_rfl⟩)).1]

/-- The inclusive rational guard for exact amount words can be checked by cross multiplication
once its denominator is known to be positive. -/
theorem rational_guard_nonnegative {amount numerator denominator : ℕ} (hd : 0 < denominator) :
    0 ≤ (amount : ℝ) - (numerator : ℝ) / denominator ↔ numerator ≤ amount * denominator := by
  rw [sub_nonneg, div_le_iff₀ (by exact_mod_cast hd)]
  norm_cast

/-- The remesh is at the grazing zero. A negative numerical reading with error of equal size
encloses that exact physical contact. -/
theorem remesh_grazing (δ : ℝ) (hδ : 0 < δ) :
    IsFirstReach (fun t : ℝ => -(t - 1 / 2) ^ 2) 0 (1 / 2) ∧
    -(1 / 2 - 1 / 2 : ℝ) ^ 2 = 0 ∧ -δ < 0 ∧ |(0 : ℝ) - (-δ)| = δ := by
  refine ⟨⟨by norm_num, by norm_num, ?_⟩, by norm_num, neg_neg_of_pos hδ, by simpa using abs_of_pos hδ⟩
  intro t ht
  exact neg_lt_zero.mpr (sq_pos_of_ne_zero (sub_ne_zero.mpr ht.2.ne))

/-- Both labels observe the very same bounded, continuous physical offset. -/
noncomputable def sharedOffsets : Family (ℝ → ℝ) Bool 1 where
  members := {x | ContinuousOn x (Icc 0 1) ∧ ∀ t ∈ Icc 0 1, |x t| ≤ 1 / 20}
  reference := fun _ => 0
  reference_mem := ⟨continuousOn_const, fun _ _ => by norm_num⟩
  guard x i t := t - 1 / 2 + x t - (if i then 1 / 100 else 0)
  continuous x hx i := ((continuousOn_id.sub continuousOn_const).add hx.1).sub continuousOn_const
  initial x hx i := by
    have bound := (abs_le.mp (hx.2 0 ⟨le_rfl, by norm_num⟩)).2
    cases i <;> norm_num <;> linarith

/-- The marginal first-time brackets overlap. The shared difference of 1/100 certifies
the singleton first set for every offset, including arbitrarily oscillatory ones. -/
theorem sharedOffset_firstSet :
    ∀ x ∈ sharedOffsets.members, ∃ t ∈ Icc (9 / 20 : ℝ) (11 / 20),
      IsFirstSet (sharedOffsets.guard x) {false} t := by
  have b : Bracket sharedOffsets false 0 (1 / 2 - 1 / 20) (1 / 2 + 1 / 20) := by
    apply bracket_of_signed_modulus (p := fun t => t - 1 / 2) (ω := id) (η := 1 / 20) (ρ := 1)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact fun _ _ _ _ h => h
    · rfl
    · intro x hx i t ht
      exact (ht.2.not_ge ht.1).elim
    · intro t ht
      simp only [id_eq]
      linarith
    · norm_num
    · intro x hx t ht
      have bound := hx.2 t ⟨ht.1, ht.2.trans (by norm_num)⟩
      change |t - 1 / 2 + x t - 0 - (t - 1 / 2)| ≤ 1 / 20
      simpa only [sub_zero, add_sub_cancel_left] using bound
  have joint : Joint sharedOffsets false {false} 0 (1 / 2 + 1 / 20) := by
    apply Joint.singleton
    intro x hx t ht hk i hi
    cases i
    · exact (hi rfl).elim
    · change t - 1 / 2 + x t - 1 / 100 < 0
      change t - 1 / 2 + x t - 0 ≤ 0 at hk
      linarith
  convert b.firstSet joint using 1
  norm_num

/-- Constant admissible offsets attain every time in the guaranteed closed bracket. -/
theorem sharedOffset_attains (t : ℝ) (ht : t ∈ Icc (9 / 20 : ℝ) (11 / 20)) :
    ∃ x ∈ sharedOffsets.members, IsFirstSet (sharedOffsets.guard x) {false} t := by
  let x := fun _ : ℝ => 1 / 2 - t
  have member : x ∈ sharedOffsets.members :=
    ⟨continuousOn_const, fun _ _ => abs_le.mpr ⟨by dsimp [x]; linarith [ht.2],
      by dsimp [x]; linarith [ht.1]⟩⟩
  obtain ⟨s, _, hit⟩ := sharedOffset_firstSet x member
  have eq := hit.contact false (mem_singleton false)
  change s - 1 / 2 + (1 / 2 - t) - 0 = 0 at eq
  have same : s = t := by linarith
  exact ⟨x, member, same ▸ hit⟩

section Finite

variable [Fintype Label] [Nonempty Label]

/-- Maximum of the finite physical guard family at one time. -/
noncomputable def envelope (f : Label → ℝ → ℝ) (t : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => f i t)

theorem envelope_continuousOn {f : Label → ℝ → ℝ} {times : Set ℝ}
    (h : ∀ i, ContinuousOn (f i) times) : ContinuousOn (envelope f) times :=
  ContinuousOn.finset_sup'_apply Finset.univ_nonempty fun i _ => h i

theorem envelope_lt {f : Label → ℝ → ℝ} {t c : ℝ} : envelope f t < c ↔ ∀ i, f i t < c := by
  simp [envelope, Finset.sup'_lt_iff]

theorem le_envelope {f : Label → ℝ → ℝ} {t c : ℝ} : c ≤ envelope f t ↔ ∃ i, c ≤ f i t := by
  simp [envelope, Finset.le_sup'_iff]

theorem guard_le_envelope (f : Label → ℝ → ℝ) (i : Label) (t : ℝ) : f i t ≤ envelope f t :=
  Finset.le_sup' (fun j => f j t) (Finset.mem_univ i)

theorem firstSet_of_envelope {f : Label → ℝ → ℝ} {t : ℝ}
    (first : IsFirstReach (envelope f) 0 t) (zero : envelope f t = 0) :
    IsFirstSet f {i | 0 ≤ f i t} t := by
  refine ⟨le_envelope.mp first.nonnegative, first.after_origin,
    fun i s hs => envelope_lt.mp (first.earlier s hs) i, ?_, ?_⟩
  · intro i hi
    exact ((guard_le_envelope f i t).trans zero.le).antisymm hi
  · intro i hi
    exact lt_of_not_ge hi

/-- The upper witness label may depend on the history. The output includes a nonempty
physical first set contained in the outer candidate set. -/
theorem firstSet_of_disjunctive_upper (possible : Set Label) (hl : 0 ≤ lower)
    (ordered : lower ≤ upper) (hH : upper ≤ H) (before : BelowBefore F lower)
    (witness : ∀ x ∈ F.members, ∃ i, 0 ≤ F.guard x i upper)
    (exclude : ∀ x ∈ F.members, ∀ t ∈ Icc lower upper, ∀ i ∉ possible, F.guard x i t < 0) :
    ∀ x ∈ F.members, ∃ t ∈ Icc lower upper, ∃ S ⊆ possible, IsFirstSet (F.guard x) S t := by
  intro x hx
  obtain ⟨t, ht, first, zero⟩ := first_of_closed_signs hl ordered
    ((envelope_continuousOn (F.continuous x hx)).mono (Icc_subset_Icc_right hH))
    (envelope_lt.mpr (F.initial x hx)) (fun t ht => envelope_lt.mpr (fun i => before x hx i t ht))
    (le_envelope.mpr (witness x hx))
  refine ⟨t, ht, {i | 0 ≤ F.guard x i t}, ?_, firstSet_of_envelope first zero⟩
  intro i hi
  exact by_contra fun h => (exclude x hx t ht i h).not_ge hi

theorem IsFirstSet.envelope_first {f : Label → ℝ → ℝ} {S : Set Label} {t : ℝ}
    (hit : IsFirstSet f S t) : IsFirstReach (envelope f) 0 t := by
  obtain ⟨i, hi⟩ := hit.nonempty
  exact ⟨hit.after_origin, le_envelope.mpr ⟨i, (hit.contact i hi).ge⟩,
    fun s hs => envelope_lt.mpr (fun j => hit.earlier j s hs)⟩

/-- Uniform componentwise perturbation on the whole physical horizon. -/
def Close (f g : Label → ℝ → ℝ) (H δ : ℝ) : Prop :=
  ∀ i, ∀ t ∈ Icc 0 H, |g i t - f i t| < δ

/-- On the compact horizon, pointwise strict comparisons in `Close` have one common
strict reserve in the uniform norm. -/
theorem close_iff_uniform_bound {f g : Label → ℝ → ℝ} {δ : ℝ} (hH : 0 ≤ H)
    (fc : ∀ i, ContinuousOn (f i) (Icc 0 H)) (gc : ∀ i, ContinuousOn (g i) (Icc 0 H)) :
    Close f g H δ ↔ ∃ d < δ, ∀ i, ∀ t ∈ Icc 0 H, |g i t - f i t| ≤ d := by
  let err (i : Label) (t : ℝ) := |g i t - f i t|
  obtain ⟨q, hq, maximum⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hH)
    (envelope_continuousOn (f := err) (fun i => ((gc i).sub (fc i)).abs))
  constructor
  · intro close
    exact ⟨envelope err q, envelope_lt.mpr (fun i => close i q hq),
      fun i t ht => (guard_le_envelope err i t).trans (isMaxOn_iff.mp maximum t ht)⟩
  · rintro ⟨d, hd, bound⟩ i t ht
    exact (bound i t ht).trans_lt hd

/-- A closed strictly negative prefix has a positive perturbation reserve. -/
theorem absence_stable {f : Label → ℝ → ℝ} (hH : 0 ≤ H)
    (hc : ∀ i, ContinuousOn (f i) (Icc 0 H)) (neg : ∀ i, ∀ t ∈ Icc 0 H, f i t < 0) :
    ∃ δ > 0, ∀ g, Close f g H δ → ∀ i, ∀ t ∈ Icc 0 H, g i t < 0 := by
  obtain ⟨q, hq, maximum⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hH)
    (envelope_continuousOn hc)
  refine ⟨-envelope f q, neg_pos.mpr (envelope_lt.mpr (fun i => neg i q hq)), ?_⟩
  intro g close i t ht
  linarith [(abs_lt.mp (close i t ht)).2, guard_le_envelope f i t, isMaxOn_iff.mp maximum t ht]

/-- Uniform stability of an attained first time, with absence a distinct outcome.
The quantified perturbations range over all continuous initially negative guard paths. -/
def TimeStable (f : Label → ℝ → ℝ) (H τ : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ g, (∀ i, ContinuousOn (g i) (Icc 0 H)) → (∀ i, g i 0 < 0) →
    Close f g H δ → ∃ t ∈ Icc 0 H, IsFirstReach (envelope g) 0 t ∧ |t - τ| < ε

/-- Every physical right neighborhood of the first time contains a strictly positive guard. -/
def PositiveRight (f : Label → ℝ → ℝ) (H τ : ℝ) : Prop :=
  ∀ ε > 0, ∃ s ∈ Ioc τ H, s < τ + ε ∧ ∃ i, 0 < f i s

/-- A positive right witness is necessary and sufficient in the unrestricted uniform path
model. The necessity proof uses an admissible constant downward shift of every guard. -/
theorem timeStable_iff_positiveRight {f : Label → ℝ → ℝ} {τ : ℝ} (hτ : τ ≤ H)
    (hc : ∀ i, ContinuousOn (f i) (Icc 0 H)) (initial : ∀ i, f i 0 < 0)
    (first : IsFirstReach (envelope f) 0 τ) :
    TimeStable f H τ ↔ PositiveRight f H τ := by
  have neg0 := envelope_lt.mpr initial
  have τpos : 0 < τ := first.after_origin.lt_of_ne fun h => neg0.not_ge (h ▸ first.nonnegative)
  have zero : envelope f τ = 0 := by
    obtain ⟨v, _, first', hz⟩ := first_of_closed_signs (lower := 0) le_rfl τpos.le
      ((envelope_continuousOn hc).mono (Icc_subset_Icc_right hτ)) neg0
      (fun _ ht => (ht.2.not_ge ht.1).elim) first.nonnegative
    simpa only [first.unique first'] using hz
  constructor
  · intro stable ε hε
    obtain ⟨δ, hδ, control⟩ := stable ε hε
    let g (i : Label) (s : ℝ) := f i s - δ / 2
    have shifted : Close f g H δ := by
      intro i s hs
      change |f i s - δ / 2 - f i s| < δ
      rw [show f i s - δ / 2 - f i s = -(δ / 2) by ring, abs_neg, abs_of_pos (half_pos hδ)]
      linarith
    obtain ⟨s, hs, hit, dist⟩ := control g (fun i => (hc i).sub continuousOn_const)
      (fun i => sub_neg_of_lt ((initial i).trans (half_pos hδ))) shifted
    obtain ⟨i, hi⟩ := le_envelope.mp hit.nonnegative
    have positive : 0 < f i s := by
      change 0 ≤ f i s - δ / 2 at hi
      linarith
    have after : τ < s := by
      by_contra! early
      rcases early.lt_or_eq with lt | eq
      · exact (envelope_lt.mp (first.earlier s ⟨hs.1, lt⟩) i).not_gt positive
      · subst s
        exact (positive.trans_le (guard_le_envelope f i τ)).ne' zero
    exact ⟨s, ⟨after, hs.2⟩, by linarith [(abs_lt.mp dist).2], i, positive⟩
  · intro right ε hε
    obtain ⟨s, hs, near, i, positive⟩ := right ε hε
    let c := max 0 (τ - ε / 2)
    have c0 : 0 ≤ c := le_max_left _ _
    have cτ : c < τ := max_lt τpos (by linarith)
    obtain ⟨η, hη, reserve⟩ := absence_stable c0
      (fun j => (hc j).mono (Icc_subset_Icc_right (cτ.le.trans hτ)))
      (fun j t ht => envelope_lt.mp (first.earlier t ⟨ht.1, ht.2.trans_lt cτ⟩) j)
    refine ⟨min η (f i s), lt_min hη positive, ?_⟩
    intro g gc gi close
    have below := reserve g (fun j t ht => (close j t ⟨ht.1, ht.2.trans (cτ.le.trans hτ)⟩).trans_le
      (min_le_left _ _))
    have gp : 0 ≤ g i s := by
      have hs0 := τpos.le.trans hs.1.le
      linarith [(abs_lt.mp (close i s ⟨hs0, hs.2⟩)).1, min_le_right η (f i s)]
    obtain ⟨t, ht, hit, _⟩ := first_of_closed_signs c0 (cτ.le.trans hs.1.le)
      ((envelope_continuousOn gc).mono (Icc_subset_Icc_right hs.2)) (envelope_lt.mpr gi)
      (fun u hu => envelope_lt.mpr (fun j => below j u ⟨hu.1, hu.2.le⟩))
      (le_envelope.mpr ⟨i, gp⟩)
    refine ⟨t, ⟨c0.trans ht.1, ht.2.trans hs.2⟩, hit, abs_lt.mpr ⟨?_, ?_⟩⟩
    · have : τ - ε / 2 ≤ c := le_max_right _ _
      linarith [ht.1]
    · linarith [ht.2]

/-- An attained contact exactly at the horizon is unstable in the unrestricted path model. -/
theorem horizon_unstable {f : Label → ℝ → ℝ}
    (hc : ∀ i, ContinuousOn (f i) (Icc 0 H)) (initial : ∀ i, f i 0 < 0)
    (first : IsFirstReach (envelope f) 0 H) : ¬ TimeStable f H H := by
  intro stable
  obtain ⟨s, hs, _⟩ := (timeStable_iff_positiveRight le_rfl hc initial first).mp stable 1 zero_lt_one
  exact hs.1.not_ge hs.2

end Finite

end Navier.Endpoint.RemeshContact
