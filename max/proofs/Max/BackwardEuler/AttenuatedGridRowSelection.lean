import Max.BackwardEuler.AttenuatedGridRowSupport

/-! # Boundary dispatch in a counterclockwise fan cell

The zero pattern of a feasible triangle determines its smallest face containing
the target. A vertex uses unit weight. Every selected edge passes strict
segment feasibility after recomputing its weights on the first nonzero axis.
-/

namespace Max.AttenuatedGridRow

set_option autoImplicit false

inductive Support where
  | vertex (p : Point)
  | edge (a b : Point)
  | face (a b c : Point)
  deriving DecidableEq

def Support.weights (s : Support) (L : ℤ) (P : Point) : Weights :=
  match s with
  | .vertex _ => point
  | .edge a b => segment L P a b
  | .face a b c => triangle L P a b c

def Support.Valid (s : Support) (L : ℤ) (P : Point) : Prop :=
  match s with
  | .vertex p => P.1 = L * p.1 ∧ P.2 = L * p.2
  | .edge a b =>
    let w := segment L P a b
    b ≠ a ∧ det (delta b a) (residual L P a) = 0 ∧ 0 < w.n1 ∧ w.n1 < w.den
  | .face a b c =>
    let w := triangle L P a b c
    0 < det (delta b a) (delta c a) ∧ 0 < w.n0 ∧ 0 < w.n1 ∧ 0 < w.n2

/-- Branch order shared by the row compiler: test slots zero, one, then two. -/
def selectSupport (L : ℤ) (P a b c : Point) : Support :=
  let w := triangle L P a b c
  if w.n0 = 0 then
    if w.n1 = 0 then .vertex c else if w.n2 = 0 then .vertex b else .edge b c
  else if w.n1 = 0 then
    if w.n2 = 0 then .vertex a else .edge a c
  else if w.n2 = 0 then .edge a b else .face a b c

theorem Weights.Affine.barycentric {w : Weights} {L : ℤ} {P a b c : Point}
    (h : w.Affine L P a b c) (hE : 0 < w.den) :
    Barycentric L P a b c ((w.n0 : ℚ) / w.den) ((w.n1 : ℚ) / w.den) ((w.n2 : ℚ) / w.den) := by
  have hd : (w.den : ℚ) ≠ 0 := by exact_mod_cast hE.ne'
  have coord {p x y z : ℤ} (eq : L * (w.n0 * x + w.n1 * y + w.n2 * z) = w.den * p) :
      (L : ℚ) * (w.n0 / (w.den : ℚ) * x + w.n1 / (w.den : ℚ) * y +
        w.n2 / (w.den : ℚ) * z) = p := by
    have hq : (L : ℚ) * (w.n0 * x + w.n1 * y + w.n2 * z) = w.den * p := by exact_mod_cast eq
    field_simp
    linear_combination hq
  refine ⟨?_, coord h.x_eq, coord h.y_eq⟩
  rw [← add_div, ← add_div, div_eq_iff hd, one_mul]
  exact_mod_cast h.sum_eq

private theorem pair_selection {L E r s : ℤ} {P a b : Point} (hL : 0 < L) (hE : 0 < E)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hne : b ≠ a)
    (h : Barycentric L P a b a ((r : ℚ) / E) ((s : ℚ) / E) 0) :
    (if r = 0 then Support.vertex b else if s = 0 then .vertex a else .edge a b).Valid L P := by
  by_cases zr : r = 0
  · rw [if_pos zr]
    have one : (s : ℚ) / E = 1 := by simpa [zr] using h.sum_eq
    constructor
    · exact_mod_cast (show (P.1 : ℚ) = L * (b.1 : ℚ) by simpa [zr, one] using h.x_eq.symm)
    · exact_mod_cast (show (P.2 : ℚ) = L * (b.2 : ℚ) by simpa [zr, one] using h.y_eq.symm)
  rw [if_neg zr]
  by_cases zs : s = 0
  · rw [if_pos zs]
    have one : (r : ℚ) / E = 1 := by simpa [zs] using h.sum_eq
    constructor
    · exact_mod_cast (show (P.1 : ℚ) = L * (a.1 : ℚ) by simpa [zs, one] using h.x_eq.symm)
    · exact_mod_cast (show (P.2 : ℚ) = L * (a.2 : ℚ) by simpa [zs, one] using h.y_eq.symm)
  rw [if_neg zs]
  obtain ⟨collinear, h0, h1⟩ := segment_recovers h
  let w := segment L P a b
  have e : 0 < w.den := mul_pos hL (abs_pos.mpr (axis_ne_zero hne))
  have positive {m n : ℤ} (hm : 0 < m) (eq : (n : ℚ) = (m : ℚ) / E * w.den) : 0 < n := by
    exact_mod_cast (show (0 : ℚ) < n by
      rw [eq]
      exact mul_pos (div_pos (by exact_mod_cast hm) (by exact_mod_cast hE)) (by exact_mod_cast e))
  have n0 : 0 < w.n0 := positive (by omega : 0 < r) h0
  have n1 : 0 < w.n1 := positive (by omega : 0 < s) h1
  have n0eq : w.n0 = w.den - w.n1 := rfl
  exact ⟨hne, collinear, n1, (by omega : w.n1 < w.den)⟩

theorem selectSupport_valid {L : ℤ} {P a b c : Point} (hL : 0 < L)
    (ccw : 0 < det (delta b a) (delta c a)) (feasible : (triangle L P a b c).Feasible) :
    (selectSupport L P a b c).Valid L P := by
  let w := triangle L P a b c
  have hE : 0 < w.den := mul_pos hL ccw
  have h : Barycentric L P a b c ((w.n0 : ℚ) / w.den) ((w.n1 : ℚ) / w.den)
      ((w.n2 : ℚ) / w.den) := (triangle_affine L P a b c).barycentric hE
  have hab : b ≠ a := by rintro rfl; simp [det, delta] at ccw
  have hac : c ≠ a := by rintro rfl; simp [det, delta] at ccw
  have hbc : c ≠ b := by rintro rfl; simp [det, delta, mul_comm] at ccw
  rcases feasible with ⟨(h0 : 0 ≤ w.n0), (h1 : 0 ≤ w.n1), (h2 : 0 ≤ w.n2)⟩
  unfold selectSupport
  by_cases z0 : w.n0 = 0
  · rw [if_pos z0]
    apply pair_selection hL hE h1 h2 hbc
    exact ⟨by simpa [z0] using h.sum_eq,
      by simpa [z0] using h.x_eq, by simpa [z0] using h.y_eq⟩
  rw [if_neg z0]
  by_cases z1 : w.n1 = 0
  · rw [if_pos z1]
    have h' : Barycentric L P a c a ((w.n0 : ℚ) / w.den) ((w.n2 : ℚ) / w.den) 0 :=
      ⟨by simpa [z1] using h.sum_eq, by simpa [z1] using h.x_eq, by simpa [z1] using h.y_eq⟩
    simpa only [if_neg z0] using pair_selection hL hE h0 h2 hac h'
  rw [if_neg z1]
  by_cases z2 : w.n2 = 0
  · rw [if_pos z2]
    have h' : Barycentric L P a b a ((w.n0 : ℚ) / w.den) ((w.n1 : ℚ) / w.den) 0 :=
      ⟨by simpa [z2] using h.sum_eq, by simpa [z2] using h.x_eq, by simpa [z2] using h.y_eq⟩
    simpa only [if_neg z0, if_neg z1] using pair_selection hL hE h0 h1 hab h'
  rw [if_neg z2]
  exact ⟨ccw, (by omega : 0 < w.n0), (by omega : 0 < w.n1), (by omega : 0 < w.n2)⟩

def Support.All (q : Point → Prop) : Support → Prop
  | .vertex a => q a
  | .edge a b => q a ∧ q b
  | .face a b c => q a ∧ q b ∧ q c

abbrev Support.InBox (D : ℤ) := Support.All (AttenuatedGridRow.InBox D)

theorem selectSupport_all {L : ℤ} {P a b c : Point} {q : Point → Prop} (ha : q a) (hb : q b)
    (hc : q c) : (selectSupport L P a b c).All q := by
  dsimp only [selectSupport]
  split <;> split <;> (try split) <;> simp_all [Support.All]

theorem Support.Valid.outputBound {D : ℤ} {b : ℕ} {P : Point} {s : Support} (hD : 0 < D)
    (hs : s.Valid (factor b) P) (box : s.InBox D) : OutputBound b D (s.weights (factor b) P) := by
  cases s with
  | vertex a => exact point_outputBound b hD
  | edge a p =>
    obtain ⟨hne, _, lo, hi⟩ := hs
    apply segment_outputBound hD box.1 box.2 hne
    exact ⟨sub_nonneg.mpr hi.le, lo.le, le_rfl⟩
  | face a p c =>
    obtain ⟨ccw, h0, h1, h2⟩ := hs
    exact triangle_outputBound box.1 box.2.1 box.2.2 ccw ⟨h0.le, h1.le, h2.le⟩

theorem selectSupport_outputBound {D : ℤ} {b : ℕ} {P a p c : Point} (hD : 0 < D)
    (ha : InBox D a) (hp : InBox D p) (hc : InBox D c) (ccw : 0 < det (delta p a) (delta c a))
    (feasible : (triangle (factor b) P a p c).Feasible) :
    OutputBound b D ((selectSupport (factor b) P a p c).weights (factor b) P) := by
  apply (selectSupport_valid (factor_pos b) ccw feasible).outputBound hD
  exact selectSupport_all ha hp hc

/-- Positions of the three integer slots. Unused slots have zero weight and
repeat the first vertex. -/
def Support.slot : Support → Fin 3 → Point
  | .vertex a => ![a, a, a]
  | .edge a p => ![a, p, a]
  | .face a p c => ![a, p, c]

theorem Support.All.slot {s : Support} {q : Point → Prop} (h : s.All q) (i : Fin 3) :
    q (s.slot i) := by
  cases s with
  | vertex a => fin_cases i <;> exact h
  | edge a p => fin_cases i <;> first | exact h.1 | exact h.2
  | face a p c => fin_cases i <;> first | exact h.1 | exact h.2.1 | exact h.2.2

theorem Support.Valid.affine {L : ℤ} {P : Point} {s : Support} (h : s.Valid L P) :
    (s.weights L P).Affine L P (s.slot 0) (s.slot 1) (s.slot 2) := by
  cases s with
  | vertex a => exact point_affine h.1 h.2 a a
  | edge a b => exact segment_affine h.2.1 a
  | face a b c => exact triangle_affine L P a b c

def Support.terms (s : Support) (D L : ℤ) (P : Point) :=
  (s.weights L P).positiveTerms D (s.slot 0) (s.slot 1) (s.slot 2)

open AttenuatedPolygonCertificate (ExactRow Vertex damping transform)

/-- A successful fan cell supplies the branch-specific raw field bound and an
exact physical replay row on the original vertex directory. -/
theorem selectSupport_exactRow {D : ℤ} {b : ℕ} {source a p c : Point} {vertices : Array Vertex}
    (hD : 0 < D) (ha : InBox D a) (hp : InBox D p) (hc : InBox D c)
    (ma : physical D a ∈ vertices) (mp : physical D p ∈ vertices) (mc : physical D c ∈ vertices)
    (ccw : 0 < det (delta p a) (delta c a))
    (feasible : (triangle (factor b) (transport b source) a p c).Feasible) :
    let L := factor b
    let P := transport b source
    let s := selectSupport L P a p c
    let ts := s.terms D L P
    OutputBound b D (s.weights L P) ∧ 0 < ts.length ∧ ts.length ≤ 3 ∧
      (∀ t ∈ ts, 0 < t.1) ∧ ExactRow vertices (transform (damping b) (physical D source)) ts := by
  let s := selectSupport (factor b) (transport b source) a p c
  have valid := selectSupport_valid (factor_pos b) ccw feasible
  have bound := selectSupport_outputBound hD ha hp hc ccw feasible
  have members : s.All (fun q => physical D q ∈ vertices) := selectSupport_all ma mp mc
  exact ⟨bound, Weights.transported_exactRow hD bound valid.affine
    (Weights.positiveTerms_mem (members.slot 0) (members.slot 1) (members.slot 2))⟩

/-- On a shared ray the selected edge recomputes its denominator; at a vertex
the selected record has unit denominator. -/
theorem selection_controls :
    selectSupport 10 (0, -20) (0, 0) (0, -5) (5, 0) = .edge (0, 0) (0, -5) ∧
    (selectSupport 10 (0, -20) (0, 0) (0, -5) (5, 0)).weights 10 (0, -20) =
      ⟨50, 30, 20, 0⟩ ∧
    selectSupport 10 (50, 0) (0, 0) (0, -5) (5, 0) = .vertex (5, 0) := by decide +kernel

end Max.AttenuatedGridRow

/-- info: 'Max.AttenuatedGridRow.selectSupport_valid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedGridRow.selectSupport_valid

/-- info: 'Max.AttenuatedGridRow.selectSupport_outputBound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedGridRow.selectSupport_outputBound

/-- info: 'Max.AttenuatedGridRow.selectSupport_exactRow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedGridRow.selectSupport_exactRow
