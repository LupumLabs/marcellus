import Max.Hypotheses.PolyMax.Challenge.Mountain.Height
import Max.Hypotheses.PolyMax.Challenge.Mountain.Local

/-! # Counting maxima against the exceptional equilibria of one sign -/

namespace Max.Hypotheses.PolyMax.Challenge.Mountain

open Set Filter Topology Real Electrostatics

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

private theorem lift_pieces (off : x ∉ range p)
    (h : PiecesIn (range p)ᶜ (potential q p) x k) : Pieces (height p q) (x:Sphere) k := by
  classical
  let g : Space → Sphere := (↑)
  let U := {z ∈ (range p)ᶜ | potential q p x < potential q p z}
  let W := {z ∈ univ | height p q x < height p q z}
  have sub : g '' U ⊆ W := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨mem_univ _,by rw [ordinary off,ordinary hz.1]; exact arctan_strictMono hz.2⟩
  obtain ⟨s,le,near⟩ := h
  refine ⟨s.image g,Finset.card_image_le.trans le,?_⟩
  rw [OnePoint.nhds_coe_eq,eventually_map]
  filter_upwards [near,(finite_range p).isClosed.isOpen_compl.mem_nhds off] with y hy away up
  rw [ordinary off,ordinary away,arctan_lt_arctan_iff] at up
  obtain ⟨u,hu,inside⟩ := hy up
  have source : u ∈ U := connectedComponentIn_nonempty_iff.mp ⟨_,inside⟩
  exact ⟨g u,Finset.mem_image_of_mem g hu,connectedComponentIn_mono _ sub
    (OnePoint.continuous_coe.mapsTo_connectedComponentIn source inside)⟩

def SimpleUp (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : Prop :=
  PiecesIn (range p)ᶜ (potential q p) x 1

def EndUp (p : Fin n → Space) (q : Fin n → ℝ) : Prop :=
  Pieces (height p q) OnePoint.infty 1 ∧
    ∃ᶠ y in 𝓝 OnePoint.infty, height p q OnePoint.infty < height p q y

def positiveEnds (q : Fin n → ℝ) :=
  Finset.univ.filter fun i : Option (Fin n) => 0 < charge q i

theorem side_bound (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x)
    (flat : ∑ i, q i = 0 → EndUp p q)
    (Y : Finset Space) (mark : ∀ x, Equilibrium p q x → SimpleUp p q x ∨ x ∈ Y) :
    (positiveEnds q).card ≤ Y.card + 1 := by
  classical
  let P := (positiveEnds q).image (location p)
  let Z := Y.image (fun y : Space => (y : Sphere))
  let f := height p q
  have peak (z : Sphere) (hz : z ∈ P) : ∀ᶠ y in 𝓝 z, f y ≤ f z := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have high := maximum_end hp i (q := q) (Finset.mem_filter.mp hi).2
    filter_upwards [insert_mem_nhds_iff.mpr high] with y hy
    rcases hy with rfl|h
    · exact le_rfl
    exact le_of_lt h
  have lower (i : Option (Fin n)) (hz : location p i ∉ P) :
      Pieces f (location p i) 1 ∧ ∃ᶠ y in 𝓝 (location p i), f (location p i) < f y := by
    have le : charge q i ≤ 0 := le_of_not_gt fun pos =>
      hz (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos⟩))
    rcases le.lt_or_eq with neg|eq
    · exact minimum (minimum_end hp _ neg)
    cases i with
    | some j => exact (hq j eq).elim
    | none => exact flat (neg_eq_zero.mp eq)
  have cases' (z : Sphere) (outside : z ∉ P) :
      (Pieces f z 1 ∨ z ∈ Z ∧ Pieces f z 2) ∧ ∃ᶠ y in 𝓝 z, f z < f y := by
    have ends (i : Option (Fin n)) (eq : location p i = z) :
        Pieces f z 1 ∧ ∃ᶠ y in 𝓝 z, f z < f y := by
      subst z
      exact lower _ outside
    induction z using OnePoint.rec with
    | infty =>
      obtain ⟨one,h⟩ := ends none rfl
      exact ⟨Or.inl one,h⟩
    | coe x =>
      by_cases off : x ∈ range p
      · obtain ⟨i,rfl⟩ := off
        obtain ⟨one,h⟩ := ends (some i) rfl
        exact ⟨Or.inl one,h⟩
      have up : (∃ᶠ y in 𝓝 x, potential q p x < potential q p y) →
          ∃ᶠ y in 𝓝 (x : Sphere), f x < f y := by
        rw [OnePoint.nhds_coe_eq,frequently_map]
        intro often
        refine (often.and_eventually ((finite_range p).isClosed.isOpen_compl.eventually_mem off)).mono
          fun y hy => ?_
        change height p q x < height p q y
        rw [ordinary off,ordinary hy.2]
        exact arctan_strictMono hy.1
      by_cases root : Equilibrium p q x
      · obtain ⟨two,h⟩ := (pieces_regular (reg x root)).1
        refine ⟨?_,up h⟩
        rcases mark x root with one|exc
        · exact Or.inl (lift_pieces off one)
        exact Or.inr ⟨Finset.mem_image_of_mem _ exc,lift_pieces off two⟩
      obtain ⟨one,h⟩ := pieces_nonroot off root
      exact ⟨Or.inl (lift_pieces off one),up h⟩
  letI := locally_connected
  have H : Peaks f P := ⟨continuous_height hp hq,peak,fun z hz => (cases' z hz).2⟩
  have count := H.bound Z fun z hz => (cases' z hz).1
  rw [show P.card = _ from Finset.card_image_of_injective _ (location_injective hp)] at count
  exact count.trans (Nat.succ_le_succ Finset.card_image_le)

end
end Max.Hypotheses.PolyMax.Challenge.Mountain
