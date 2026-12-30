import Max.Hypotheses.PolyMax.MarkedSite.Components.Incidence

/-! # Distinct curves in one group determine distinct orbits

For a noncollinear group its own potential vanishes identically.
Indeed, it is the second moment of the balanced weights, independent
of the origin. A nonzero value would freeze every distance.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Components.ProfileGroup

open Electrostatics Electrostatics.Kelvin EuclideanGeometry Set

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {p : Option ι → Space} {q : Option ι → ℝ}
  {S T : Set Space} {A : Finset ι} {x y : Space}
  (g : ProfileGroup p q S A)

include g in
private theorem ratio {i : ι} (hi : i ∈ A) (hx : x ∈ S) :
    ∀ y ∈ S, dist y (p (some i))^2 =
      (dist x (p (some i))^2 / dist x (p none)^2) * dist y (p none)^2 := by
  obtain ⟨t,h⟩ := (g.companions i).mp hi
  intro y hy
  rw [h _ hx,mul_div_cancel_right₀ _ (pow_ne_zero _ (dist_ne_zero.mpr (g.away x hx none)))]
  exact h y hy

include g in
private theorem proportional (hx : x ∈ S) (hy : y ∈ S) (i : Option A) :
    dist (keep A p i) y^2 = (dist y (p none)^2 / dist x (p none)^2) * dist (keep A p i) x^2 := by
  rw [dist_comm _ y,dist_comm _ x]
  cases i with
  | none =>
    change dist y (p none)^2 = _ * dist x (p none)^2
    rw [div_mul_cancel₀ _ (pow_ne_zero _ (dist_ne_zero.mpr (g.away x hx none)))]
  | some i =>
    change dist y (p (some i))^2 = _ * dist x (p (some i))^2
    rw [g.ratio i.property hx y hy]
    ring

include g in
theorem potential_zero (nl : ¬Collinear ℝ (range (keep A p))) (hx : x ∈ S) :
    potential (keep A p) (keep A q) x = 0 := by
  by_contra nz
  have all (y) (hy : y ∈ S) : dist y (p none)^2 / dist x (p none)^2 = 1 := by
    apply mul_right_cancel₀ nz
    rw [one_mul]
    have ex := g.balanced x hx
    conv_lhs => rw [← second_moment ex x,Finset.mul_sum]
    conv_rhs => rw [← second_moment ex y]
    exact Finset.sum_congr rfl fun i _ => by rw [g.proportional hx hy i,mul_assoc]
  apply g.infinite
  apply Resonance.finite_of_distances (p := keep A p) (S := univ) (by simpa using nl)
  intro i _
  apply (finite_singleton (dist x (keep A p i)^2)).subset
  rintro _ ⟨y,hy,rfl⟩
  change dist y (keep A p i)^2 = dist x (keep A p i)^2
  rw [dist_comm y,dist_comm x,g.proportional hx hy,all _ hy,one_mul]

include g in
theorem image_exceptional (hp : Function.Injective p)
    (nl : ¬Collinear ℝ (range (keep A p))) (hy : y ∈ inverted p S) :
    Exceptional (sites (keep A p)) (charges (keep A p) (keep A q)) y := by
  obtain ⟨x,hx,rfl⟩ := hy
  exact (transfer (keep_injective hp A) (g.balanced x hx) (g.potential_zero nl hx)).1

include g in
private theorem unique (hp : Function.Injective p) (h : ProfileGroup p q T A)
    (hx : x ∈ S) (hy : y ∈ T) (same : ∀ i ∈ A,
      dist x (p (some i))^2 / dist x (p none)^2 =
        dist y (p (some i))^2 / dist y (p none)^2) : S = T := by
  have both (i) (hi : i ∈ A) (z) (hz : z ∈ S ∪ T) :
      dist z (p (some i)) ^ 2 =
        (dist x (p (some i))^2 / dist x (p none)^2) * dist z (p none)^2 := by
    rcases hz with hs|ht
    · exact g.ratio hi hx z hs
    rw [same i hi]
    exact h.ratio hi hy z ht
  obtain ⟨i,hi,j,hj,ij⟩ := Finset.one_lt_card.mp g.size
  obtain ⟨U,sub,shape⟩ := triple_locus (V := Space) (by simp [Space])
    (hp.ne (Option.some_ne_none i).symm) (hp.ne (Option.some_ne_none j).symm)
    (hp.ne (mt Option.some.inj ij)) (g.infinite.mono (subset_union_left (t := T)))
    (both i hi) (both j hj)
  exact (maximal g.shape shape (subset_union_left.trans sub)).trans
    (maximal h.shape shape (subset_union_right.trans sub)).symm

include g in
theorem separate (hp : Function.Injective p) (h : ProfileGroup p q T A)
    (hx : x ∈ S) (hy : y ∈ T)
    (ds : ∀ i, dist x (keep A p i) = dist y (keep A p i)) : S = T := by
  apply g.unique hp h hx hy
  intro i hi
  have eq : dist x (p (some i)) = dist y (p (some i)) := ds (some ⟨i,hi⟩)
  have eq' : dist x (p none) = dist y (p none) := ds none
  rw [eq,eq']

include g in
theorem separate_inverted (hp : Function.Injective p) (h : ProfileGroup p q T A)
    (hx : x ∈ inverted p S) (hy : y ∈ inverted p T)
    (ds : ∀ i, dist x (sites (keep A p) i) = dist y (sites (keep A p) i)) : S = T := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  apply g.unique hp h hu hv
  intro i hi
  have eq : dist (inversion (p none) 1 u) (sites p i) ^ 2 =
      dist (inversion (p none) 1 v) (sites p i) ^ 2 :=
    congrArg (fun t : ℝ => t^2) (ds ⟨i,hi⟩)
  rw [distance u (g.away u hu none) i hp,distance v (h.away v hv none) i hp,
    ← div_div,← div_div] at eq
  exact (div_left_inj' (pow_ne_zero _ (dist_ne_zero.mpr (hp.ne (Option.some_ne_none i))))).mp eq

end
end Max.Hypotheses.PolyMax.MarkedSite.Components.ProfileGroup
