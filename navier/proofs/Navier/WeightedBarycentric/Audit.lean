import Lean
import Navier.WeightedBarycentric.Regressions

/-! All mathematical declarations are audited through types, values, opaque bodies and kernel metadata. -/

section

set_option pp.universes true
set_option pp.unicode.fun false

/-- info: Navier.WeightedBarycentric.Slope : Type -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.Slope

/-- info: 'Navier.WeightedBarycentric.Slope' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.Slope

/-- info: @Navier.WeightedBarycentric.line_second : ∀ {U : Set.{0} Navier.WeightedBarycentric.Slope}
  {f : Navier.WeightedBarycentric.Slope → ℝ},
  IsOpen.{0} U →
    ContDiffOn.{0, 0, 0} ℝ 2 f U →
      ∀ {x y : Navier.WeightedBarycentric.Slope} {t : ℝ},
        Membership.mem.{0, 0} U ((AffineMap.lineMap.{0, 0, 0} x y) t) →
          Eq.{1} (iteratedDeriv.{0, 0} 2 (Function.comp.{1, 1, 1} f ⇑(AffineMap.lineMap.{0, 0, 0} x y)) t)
            (((fderiv.{0, 0, 0} ℝ (fderiv.{0, 0, 0} ℝ f) ((AffineMap.lineMap.{0, 0, 0} x y) t))
                (HSub.hSub.{0, 0, 0} y x))
              (HSub.hSub.{0, 0, 0} y x)) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.line_second

/-- info: 'Navier.WeightedBarycentric.line_second' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.line_second

/-- info: @Navier.WeightedBarycentric.sharp_response : ∀ {K U : Set.{0} Navier.WeightedBarycentric.Slope}
  {f : Navier.WeightedBarycentric.Slope → ℝ} {H : ℝ},
  Convex.{0, 0} ℝ K →
    Subset.{0} K U →
      IsOpen.{0} U →
        ContDiffOn.{0, 0, 0} ℝ 2 f U →
          (∀ (z : Navier.WeightedBarycentric.Slope),
              Membership.mem.{0, 0} K z → LE.le.{0} (norm.{0} (fderiv.{0, 0, 0} ℝ (fderiv.{0, 0, 0} ℝ f) z)) H) →
            ∀ {x y : Navier.WeightedBarycentric.Slope},
              Membership.mem.{0, 0} K x →
                Membership.mem.{0, 0} K y →
                  LE.le.{0}
                    (abs.{0}
                      (HSub.hSub.{0, 0, 0} (HSub.hSub.{0, 0, 0} (f y) (f x))
                        ((fderiv.{0, 0, 0} ℝ f x) (HSub.hSub.{0, 0, 0} y x))))
                    (HMul.hMul.{0, 0, 0} (HDiv.hDiv.{0, 0, 0} H 2)
                      (HPow.hPow.{0, 0, 0} (norm.{0} (HSub.hSub.{0, 0, 0} y x)) 2)) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.sharp_response

/-- info: 'Navier.WeightedBarycentric.sharp_response' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.sharp_response

/-- info: @Navier.WeightedBarycentric.weighted_center_relation.{u_1} : ∀ {ι : Type u_1} (s : Finset.{u_1} ι) (a : ι → ℝ)
  (X : ι → Navier.WeightedBarycentric.Slope) (c : Navier.WeightedBarycentric.Slope),
  Ne.{1} (∑ i ∈ s, a i) 0 →
    Eq.{1} (∑ i ∈ s, HSMul.hSMul.{0, 0, 0} (a i) (HSub.hSub.{0, 0, 0} (X i) c))
      (HSMul.hSMul.{0, 0, 0} (∑ i ∈ s, a i) (HSub.hSub.{0, 0, 0} (Finset.centerMass.{0, 0, u_1} s a X) c)) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.weighted_center_relation

/-- info: 'Navier.WeightedBarycentric.weighted_center_relation' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.weighted_center_relation

/-- info: @Navier.WeightedBarycentric.response_lipschitz_of_gradient : ∀ {K U : Set.{0} Navier.WeightedBarycentric.Slope}
  {f : Navier.WeightedBarycentric.Slope → ℝ} {L : ℝ},
  Convex.{0, 0} ℝ K →
    Subset.{0} K U →
      IsOpen.{0} U →
        ContDiffOn.{0, 0, 0} ℝ 2 f U →
          (∀ (z : Navier.WeightedBarycentric.Slope),
              Membership.mem.{0, 0} K z → LE.le.{0} (norm.{0} (fderiv.{0, 0, 0} ℝ f z)) L) →
            ∀ {x y : Navier.WeightedBarycentric.Slope},
              Membership.mem.{0, 0} K x →
                Membership.mem.{0, 0} K y →
                  LE.le.{0} (abs.{0} (HSub.hSub.{0, 0, 0} (f y) (f x)))
                    (HMul.hMul.{0, 0, 0} L (norm.{0} (HSub.hSub.{0, 0, 0} y x))) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.response_lipschitz_of_gradient

/-- info: 'Navier.WeightedBarycentric.response_lipschitz_of_gradient' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.response_lipschitz_of_gradient

/-- info: @Navier.WeightedBarycentric.finite_weighted_response.{u_1} : ∀ {ι : Type u_1} (s : Finset.{u_1} ι) (a : ι → ℝ)
  (X : ι → Navier.WeightedBarycentric.Slope) {K U : Set.{0} Navier.WeightedBarycentric.Slope}
  {f : Navier.WeightedBarycentric.Slope → ℝ} {H L : ℝ},
  (∀ (i : ι), Membership.mem.{u_1, u_1} s i → LE.le.{0} 0 (a i)) →
    LT.lt.{0} 0 (∑ i ∈ s, a i) →
      Convex.{0, 0} ℝ K →
        Subset.{0} K U →
          IsOpen.{0} U →
            ContDiffOn.{0, 0, 0} ℝ 2 f U →
              (∀ (z : Navier.WeightedBarycentric.Slope),
                  Membership.mem.{0, 0} K z → LE.le.{0} (norm.{0} (fderiv.{0, 0, 0} ℝ (fderiv.{0, 0, 0} ℝ f) z)) H) →
                (∀ (x : Navier.WeightedBarycentric.Slope),
                    Membership.mem.{0, 0} K x →
                      ∀ (y : Navier.WeightedBarycentric.Slope),
                        Membership.mem.{0, 0} K y →
                          LE.le.{0} (abs.{0} (HSub.hSub.{0, 0, 0} (f y) (f x)))
                            (HMul.hMul.{0, 0, 0} L (norm.{0} (HSub.hSub.{0, 0, 0} y x)))) →
                  (∀ (i : ι), Membership.mem.{u_1, u_1} s i → Membership.mem.{0, 0} K (X i)) →
                    ∀ {c : Navier.WeightedBarycentric.Slope},
                      Membership.mem.{0, 0} K c →
                        have A := ∑ i ∈ s, a i;
                        have b := Finset.centerMass.{0, 0, u_1} s a X;
                        have W :=
                          ∑ i ∈ s,
                            HMul.hMul.{0, 0, 0} (a i) (HPow.hPow.{0, 0, 0} (norm.{0} (HSub.hSub.{0, 0, 0} (X i) b)) 2);
                        have r := ∑ i ∈ s, HSMul.hSMul.{0, 0, 0} (a i) (HSub.hSub.{0, 0, 0} (X i) c);
                        LE.le.{0}
                          (abs.{0}
                            (HSub.hSub.{0, 0, 0} (∑ i ∈ s, HMul.hMul.{0, 0, 0} (a i) (f (X i)))
                              (HMul.hMul.{0, 0, 0} A (f c))))
                          (HAdd.hAdd.{0, 0, 0} (HDiv.hDiv.{0, 0, 0} (HMul.hMul.{0, 0, 0} H W) 2)
                            (HMul.hMul.{0, 0, 0} L (norm.{0} r))) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.finite_weighted_response

/-- info: 'Navier.WeightedBarycentric.finite_weighted_response' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.finite_weighted_response

/-- info: @Navier.WeightedBarycentric.weighted_zero_mass.{u_1} : ∀ {ι : Type u_1} (s : Finset.{u_1} ι) (a : ι → ℝ)
  (X : ι → Navier.WeightedBarycentric.Slope) (f : Navier.WeightedBarycentric.Slope → ℝ)
  (c : Navier.WeightedBarycentric.Slope),
  (∀ (i : ι), Membership.mem.{u_1, u_1} s i → LE.le.{0} 0 (a i)) →
    Eq.{1} (∑ i ∈ s, a i) 0 →
      Eq.{1} (∑ i ∈ s, HMul.hMul.{0, 0, 0} (a i) (f (X i))) 0 ∧
        Eq.{1} (∑ i ∈ s, HSMul.hSMul.{0, 0, 0} (a i) (HSub.hSub.{0, 0, 0} (X i) c)) 0 ∧
          Eq.{1} (∑ i ∈ s, HMul.hMul.{0, 0, 0} (a i) (HPow.hPow.{0, 0, 0} (norm.{0} (HSub.hSub.{0, 0, 0} (X i) c)) 2)) 0 -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.weighted_zero_mass

/-- info: 'Navier.WeightedBarycentric.weighted_zero_mass' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.weighted_zero_mass

/-- info: @Navier.WeightedBarycentric.central_moment_identity.{u_1} : ∀ {ι : Type u_1} (s : Finset.{u_1} ι) (a : ι → ℝ)
  (X : ι → Navier.WeightedBarycentric.Slope) (c : Navier.WeightedBarycentric.Slope),
  LT.lt.{0} 0 (∑ i ∈ s, a i) →
    have A := ∑ i ∈ s, a i;
    have b := Finset.centerMass.{0, 0, u_1} s a X;
    have T := ∑ i ∈ s, HMul.hMul.{0, 0, 0} (a i) (HPow.hPow.{0, 0, 0} (norm.{0} (HSub.hSub.{0, 0, 0} (X i) c)) 2);
    have W := ∑ i ∈ s, HMul.hMul.{0, 0, 0} (a i) (HPow.hPow.{0, 0, 0} (norm.{0} (HSub.hSub.{0, 0, 0} (X i) b)) 2);
    have r := ∑ i ∈ s, HSMul.hSMul.{0, 0, 0} (a i) (HSub.hSub.{0, 0, 0} (X i) c);
    Eq.{1} (HMul.hMul.{0, 0, 0} A T)
      (HAdd.hAdd.{0, 0, 0} (HMul.hMul.{0, 0, 0} A W) (HPow.hPow.{0, 0, 0} (norm.{0} r) 2)) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.central_moment_identity

/-- info: 'Navier.WeightedBarycentric.central_moment_identity' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.central_moment_identity

/-- info: @Navier.WeightedBarycentric.central_moment_sub_residual.{u_1} : ∀ {ι : Type u_1} (s : Finset.{u_1} ι) (a : ι → ℝ)
  (X : ι → Navier.WeightedBarycentric.Slope) (c : Navier.WeightedBarycentric.Slope),
  LT.lt.{0} 0 (∑ i ∈ s, a i) →
    Eq.{1}
      (∑ i ∈ s,
        HMul.hMul.{0, 0, 0} (a i)
          (HPow.hPow.{0, 0, 0} (norm.{0} (HSub.hSub.{0, 0, 0} (X i) (Finset.centerMass.{0, 0, u_1} s a X))) 2))
      (HSub.hSub.{0, 0, 0}
        (∑ i ∈ s, HMul.hMul.{0, 0, 0} (a i) (HPow.hPow.{0, 0, 0} (norm.{0} (HSub.hSub.{0, 0, 0} (X i) c)) 2))
        (HDiv.hDiv.{0, 0, 0}
          (HPow.hPow.{0, 0, 0} (norm.{0} (∑ i ∈ s, HSMul.hSMul.{0, 0, 0} (a i) (HSub.hSub.{0, 0, 0} (X i) c))) 2)
          (∑ i ∈ s, a i))) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.central_moment_sub_residual

/-- info: 'Navier.WeightedBarycentric.central_moment_sub_residual' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.central_moment_sub_residual

/-- info: @Navier.WeightedBarycentric.moment_witness_bounds : ∀ {A T W v e : ℝ} {r : Navier.WeightedBarycentric.Slope},
  LT.lt.{0} 0 A →
    Eq.{1} (HMul.hMul.{0, 0, 0} A T)
        (HAdd.hAdd.{0, 0, 0} (HMul.hMul.{0, 0, 0} A W) (HPow.hPow.{0, 0, 0} (norm.{0} r) 2)) →
      LE.le.{0} 0 v ∧ LE.le.{0} v T →
        LE.le.{0} (HMul.hMul.{0, 0, 0} A (HSub.hSub.{0, 0, 0} T v)) (HPow.hPow.{0, 0, 0} (norm.{0} r) 2) →
          LE.le.{0} 0 e →
            LE.le.{0} (HPow.hPow.{0, 0, 0} (norm.{0} r) 2) (HPow.hPow.{0, 0, 0} e 2) →
              LE.le.{0} W v ∧ LE.le.{0} (norm.{0} r) e -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.moment_witness_bounds

/-- info: 'Navier.WeightedBarycentric.moment_witness_bounds' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.moment_witness_bounds

/-- info: @Navier.WeightedBarycentric.finite_weighted_witness_response.{u_1} : ∀ {ι : Type u_1} (s : Finset.{u_1} ι) (a : ι → ℝ)
  (X : ι → Navier.WeightedBarycentric.Slope) {K U : Set.{0} Navier.WeightedBarycentric.Slope}
  {f : Navier.WeightedBarycentric.Slope → ℝ} {H L v e : ℝ},
  (∀ (i : ι), Membership.mem.{u_1, u_1} s i → LE.le.{0} 0 (a i)) →
    LT.lt.{0} 0 (∑ i ∈ s, a i) →
      Convex.{0, 0} ℝ K →
        Subset.{0} K U →
          IsOpen.{0} U →
            ContDiffOn.{0, 0, 0} ℝ 2 f U →
              (∀ (z : Navier.WeightedBarycentric.Slope),
                  Membership.mem.{0, 0} K z → LE.le.{0} (norm.{0} (fderiv.{0, 0, 0} ℝ (fderiv.{0, 0, 0} ℝ f) z)) H) →
                (∀ (x : Navier.WeightedBarycentric.Slope),
                    Membership.mem.{0, 0} K x →
                      ∀ (y : Navier.WeightedBarycentric.Slope),
                        Membership.mem.{0, 0} K y →
                          LE.le.{0} (abs.{0} (HSub.hSub.{0, 0, 0} (f y) (f x)))
                            (HMul.hMul.{0, 0, 0} L (norm.{0} (HSub.hSub.{0, 0, 0} y x)))) →
                  LE.le.{0} 0 H →
                    LE.le.{0} 0 L →
                      (∀ (i : ι), Membership.mem.{u_1, u_1} s i → Membership.mem.{0, 0} K (X i)) →
                        ∀ {c : Navier.WeightedBarycentric.Slope},
                          Membership.mem.{0, 0} K c →
                            LE.le.{0} 0 v ∧
                                LE.le.{0} v
                                  (∑ i ∈ s,
                                    HMul.hMul.{0, 0, 0} (a i)
                                      (HPow.hPow.{0, 0, 0} (norm.{0} (HSub.hSub.{0, 0, 0} (X i) c)) 2)) →
                              LE.le.{0}
                                  (HMul.hMul.{0, 0, 0} (∑ i ∈ s, a i)
                                    (HSub.hSub.{0, 0, 0}
                                      (∑ i ∈ s,
                                        HMul.hMul.{0, 0, 0} (a i)
                                          (HPow.hPow.{0, 0, 0} (norm.{0} (HSub.hSub.{0, 0, 0} (X i) c)) 2))
                                      v))
                                  (HPow.hPow.{0, 0, 0}
                                    (norm.{0} (∑ i ∈ s, HSMul.hSMul.{0, 0, 0} (a i) (HSub.hSub.{0, 0, 0} (X i) c))) 2) →
                                LE.le.{0} 0 e →
                                  LE.le.{0}
                                      (HPow.hPow.{0, 0, 0}
                                        (norm.{0} (∑ i ∈ s, HSMul.hSMul.{0, 0, 0} (a i) (HSub.hSub.{0, 0, 0} (X i) c)))
                                        2)
                                      (HPow.hPow.{0, 0, 0} e 2) →
                                    LE.le.{0}
                                      (abs.{0}
                                        (HSub.hSub.{0, 0, 0} (∑ i ∈ s, HMul.hMul.{0, 0, 0} (a i) (f (X i)))
                                          (HMul.hMul.{0, 0, 0} (∑ i ∈ s, a i) (f c))))
                                      (HAdd.hAdd.{0, 0, 0} (HDiv.hDiv.{0, 0, 0} (HMul.hMul.{0, 0, 0} H v) 2)
                                        (HMul.hMul.{0, 0, 0} L e)) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.finite_weighted_witness_response

/-- info: 'Navier.WeightedBarycentric.finite_weighted_witness_response' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.finite_weighted_witness_response

/-- info: @Navier.WeightedBarycentric.zero_mass_witness_response.{u_1} : ∀ {ι : Type u_1} (s : Finset.{u_1} ι) (a : ι → ℝ)
  (X : ι → Navier.WeightedBarycentric.Slope) (f : Navier.WeightedBarycentric.Slope → ℝ)
  (c : Navier.WeightedBarycentric.Slope) {H L v e : ℝ},
  (∀ (i : ι), Membership.mem.{u_1, u_1} s i → LE.le.{0} 0 (a i)) →
    Eq.{1} (∑ i ∈ s, a i) 0 →
      LE.le.{0} 0 H →
        LE.le.{0} 0 L →
          LE.le.{0} 0 v →
            LE.le.{0} 0 e →
              LE.le.{0}
                (abs.{0}
                  (HSub.hSub.{0, 0, 0} (∑ i ∈ s, HMul.hMul.{0, 0, 0} (a i) (f (X i)))
                    (HMul.hMul.{0, 0, 0} (∑ i ∈ s, a i) (f c))))
                (HAdd.hAdd.{0, 0, 0} (HDiv.hDiv.{0, 0, 0} (HMul.hMul.{0, 0, 0} H v) 2) (HMul.hMul.{0, 0, 0} L e)) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.zero_mass_witness_response

/-- info: 'Navier.WeightedBarycentric.zero_mass_witness_response' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.zero_mass_witness_response

/-- info: @Navier.WeightedBarycentric.scaled_residual.{u_1} : ∀ {ι : Type u_1} (s : Finset.{u_1} ι) (a : ι → ℝ)
  (X : ι → Navier.WeightedBarycentric.Slope) (c : Navier.WeightedBarycentric.Slope) (t : ℝ),
  Eq.{1}
    (∑ i ∈ s,
      HSMul.hSMul.{0, 0, 0} (a i) (HSub.hSub.{0, 0, 0} (HSMul.hSMul.{0, 0, 0} t (X i)) (HSMul.hSMul.{0, 0, 0} t c)))
    (HSMul.hSMul.{0, 0, 0} t (∑ i ∈ s, HSMul.hSMul.{0, 0, 0} (a i) (HSub.hSub.{0, 0, 0} (X i) c))) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.scaled_residual

/-- info: 'Navier.WeightedBarycentric.scaled_residual' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.scaled_residual

/-- info: @Navier.WeightedBarycentric.scaled_total_moment.{u_1} : ∀ {ι : Type u_1} (s : Finset.{u_1} ι) (a : ι → ℝ)
  (X : ι → Navier.WeightedBarycentric.Slope) (c : Navier.WeightedBarycentric.Slope) {S : ℝ},
  LT.lt.{0} 0 S →
    Eq.{1}
      (∑ i ∈ s,
        HMul.hMul.{0, 0, 0} (a i)
          (HPow.hPow.{0, 0, 0}
            (norm.{0}
              (HSub.hSub.{0, 0, 0} (HSMul.hSMul.{0, 0, 0} (Inv.inv.{0} S) (X i))
                (HSMul.hSMul.{0, 0, 0} (Inv.inv.{0} S) c)))
            2))
      (HDiv.hDiv.{0, 0, 0}
        (∑ i ∈ s, HMul.hMul.{0, 0, 0} (a i) (HPow.hPow.{0, 0, 0} (norm.{0} (HSub.hSub.{0, 0, 0} (X i) c)) 2))
        (HPow.hPow.{0, 0, 0} S 2)) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.scaled_total_moment

/-- info: 'Navier.WeightedBarycentric.scaled_total_moment' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.scaled_total_moment

/-- info: @Navier.WeightedBarycentric.scaled_residual_norm_sq.{u_1} : ∀ {ι : Type u_1} (s : Finset.{u_1} ι) (a : ι → ℝ)
  (X : ι → Navier.WeightedBarycentric.Slope) (c : Navier.WeightedBarycentric.Slope) {S : ℝ},
  LT.lt.{0} 0 S →
    Eq.{1}
      (HPow.hPow.{0, 0, 0}
        (norm.{0}
          (∑ i ∈ s,
            HSMul.hSMul.{0, 0, 0} (a i)
              (HSub.hSub.{0, 0, 0} (HSMul.hSMul.{0, 0, 0} (Inv.inv.{0} S) (X i))
                (HSMul.hSMul.{0, 0, 0} (Inv.inv.{0} S) c))))
        2)
      (HDiv.hDiv.{0, 0, 0}
        (HPow.hPow.{0, 0, 0} (norm.{0} (∑ i ∈ s, HSMul.hSMul.{0, 0, 0} (a i) (HSub.hSub.{0, 0, 0} (X i) c))) 2)
        (HPow.hPow.{0, 0, 0} S 2)) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.scaled_residual_norm_sq

/-- info: 'Navier.WeightedBarycentric.scaled_residual_norm_sq' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.scaled_residual_norm_sq

/-- info: @Navier.WeightedBarycentric.scaled_original_mass_response.{u_1} : ∀ {ι : Type u_1} (s : Finset.{u_1} ι) (a : ι → ℝ)
  (X : ι → Navier.WeightedBarycentric.Slope) {K U : Set.{0} Navier.WeightedBarycentric.Slope}
  {f : Navier.WeightedBarycentric.Slope → ℝ} {H L v e D S : ℝ},
  (∀ (i : ι), Membership.mem.{u_1, u_1} s i → LE.le.{0} 0 (a i)) →
    LT.lt.{0} 0 D →
      LT.lt.{0} 0 S →
        Convex.{0, 0} ℝ K →
          Subset.{0} K U →
            IsOpen.{0} U →
              ContDiffOn.{0, 0, 0} ℝ 2 f U →
                (∀ (z : Navier.WeightedBarycentric.Slope),
                    Membership.mem.{0, 0} K z → LE.le.{0} (norm.{0} (fderiv.{0, 0, 0} ℝ (fderiv.{0, 0, 0} ℝ f) z)) H) →
                  (∀ (x : Navier.WeightedBarycentric.Slope),
                      Membership.mem.{0, 0} K x →
                        ∀ (y : Navier.WeightedBarycentric.Slope),
                          Membership.mem.{0, 0} K y →
                            LE.le.{0} (abs.{0} (HSub.hSub.{0, 0, 0} (f y) (f x)))
                              (HMul.hMul.{0, 0, 0} L (norm.{0} (HSub.hSub.{0, 0, 0} y x)))) →
                    LE.le.{0} 0 H →
                      LE.le.{0} 0 L →
                        (∀ (i : ι),
                            Membership.mem.{u_1, u_1} s i →
                              Membership.mem.{0, 0} K (HSMul.hSMul.{0, 0, 0} (Inv.inv.{0} S) (X i))) →
                          ∀ {c : Navier.WeightedBarycentric.Slope},
                            Membership.mem.{0, 0} K (HSMul.hSMul.{0, 0, 0} (Inv.inv.{0} S) c) →
                              LE.le.{0} 0 v ∧
                                  LE.le.{0} v
                                    (∑ i ∈ s,
                                      HMul.hMul.{0, 0, 0} (a i)
                                        (HPow.hPow.{0, 0, 0} (norm.{0} (HSub.hSub.{0, 0, 0} (X i) c)) 2)) →
                                LE.le.{0}
                                    (HMul.hMul.{0, 0, 0} (∑ i ∈ s, a i)
                                      (HSub.hSub.{0, 0, 0}
                                        (∑ i ∈ s,
                                          HMul.hMul.{0, 0, 0} (a i)
                                            (HPow.hPow.{0, 0, 0} (norm.{0} (HSub.hSub.{0, 0, 0} (X i) c)) 2))
                                        v))
                                    (HPow.hPow.{0, 0, 0}
                                      (norm.{0} (∑ i ∈ s, HSMul.hSMul.{0, 0, 0} (a i) (HSub.hSub.{0, 0, 0} (X i) c)))
                                      2) →
                                  LE.le.{0} 0 e →
                                    LE.le.{0}
                                        (HPow.hPow.{0, 0, 0}
                                          (norm.{0}
                                            (∑ i ∈ s, HSMul.hSMul.{0, 0, 0} (a i) (HSub.hSub.{0, 0, 0} (X i) c)))
                                          2)
                                        (HPow.hPow.{0, 0, 0} e 2) →
                                      LE.le.{0}
                                        (abs.{0}
                                          (HSub.hSub.{0, 0, 0}
                                            (HDiv.hDiv.{0, 0, 0}
                                              (∑ i ∈ s,
                                                HMul.hMul.{0, 0, 0} (a i)
                                                  (f (HSMul.hSMul.{0, 0, 0} (Inv.inv.{0} S) (X i))))
                                              D)
                                            (HMul.hMul.{0, 0, 0} (HDiv.hDiv.{0, 0, 0} (∑ i ∈ s, a i) D)
                                              (f (HSMul.hSMul.{0, 0, 0} (Inv.inv.{0} S) c)))))
                                        (HAdd.hAdd.{0, 0, 0}
                                          (HDiv.hDiv.{0, 0, 0} (HMul.hMul.{0, 0, 0} L e) (HMul.hMul.{0, 0, 0} D S))
                                          (HDiv.hDiv.{0, 0, 0} (HMul.hMul.{0, 0, 0} H v)
                                            (HMul.hMul.{0, 0, 0} (HMul.hMul.{0, 0, 0} 2 D) (HPow.hPow.{0, 0, 0} S 2)))) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.scaled_original_mass_response

/-- info: 'Navier.WeightedBarycentric.scaled_original_mass_response' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.scaled_original_mass_response

/-- info: @Navier.WeightedBarycentric.coordinate_uncertainty : ∀ {X y : Navier.WeightedBarycentric.Slope} {u : Fin 2 → ℝ} {S : ℝ},
  LT.lt.{0} 0 S →
    (∀ (j : Fin 2),
        LE.le.{0} (abs.{0} (HSub.hSub.{0, 0, 0} (HMul.hMul.{0, 0, 0} S (WithLp.ofLp.{0} y j)) (WithLp.ofLp.{0} X j)))
          (u j)) →
      LE.le.{0} (norm.{0} (HSub.hSub.{0, 0, 0} y (HSMul.hSMul.{0, 0, 0} (Inv.inv.{0} S) X)))
        (HDiv.hDiv.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (u 0) (u 1)) S) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.coordinate_uncertainty

/-- info: 'Navier.WeightedBarycentric.coordinate_uncertainty' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.coordinate_uncertainty

/-- info: @Navier.WeightedBarycentric.coordinate_uncertainty_response.{u_1} : ∀ {ι : Type u_1} (s : Finset.{u_1} ι) (a : ι → ℝ)
  (X Y : ι → Navier.WeightedBarycentric.Slope) (u : ι → Fin 2 → ℝ) {K : Set.{0} Navier.WeightedBarycentric.Slope}
  {f : Navier.WeightedBarycentric.Slope → ℝ} {L D S : ℝ},
  (∀ (i : ι), Membership.mem.{u_1, u_1} s i → LE.le.{0} 0 (a i)) →
    LT.lt.{0} 0 D →
      LT.lt.{0} 0 S →
        LE.le.{0} 0 L →
          (∀ (x : Navier.WeightedBarycentric.Slope),
              Membership.mem.{0, 0} K x →
                ∀ (y : Navier.WeightedBarycentric.Slope),
                  Membership.mem.{0, 0} K y →
                    LE.le.{0} (abs.{0} (HSub.hSub.{0, 0, 0} (f y) (f x)))
                      (HMul.hMul.{0, 0, 0} L (norm.{0} (HSub.hSub.{0, 0, 0} y x)))) →
            (∀ (i : ι),
                Membership.mem.{u_1, u_1} s i → Membership.mem.{0, 0} K (HSMul.hSMul.{0, 0, 0} (Inv.inv.{0} S) (X i))) →
              (∀ (i : ι), Membership.mem.{u_1, u_1} s i → Membership.mem.{0, 0} K (Y i)) →
                (∀ (i : ι),
                    Membership.mem.{u_1, u_1} s i →
                      ∀ (j : Fin 2),
                        LE.le.{0}
                          (abs.{0}
                            (HSub.hSub.{0, 0, 0} (HMul.hMul.{0, 0, 0} S (WithLp.ofLp.{0} (Y i) j))
                              (WithLp.ofLp.{0} (X i) j)))
                          (u i j)) →
                  LE.le.{0}
                    (abs.{0}
                      (HSub.hSub.{0, 0, 0} (HDiv.hDiv.{0, 0, 0} (∑ i ∈ s, HMul.hMul.{0, 0, 0} (a i) (f (Y i))) D)
                        (HDiv.hDiv.{0, 0, 0}
                          (∑ i ∈ s, HMul.hMul.{0, 0, 0} (a i) (f (HSMul.hSMul.{0, 0, 0} (Inv.inv.{0} S) (X i)))) D)))
                    (HDiv.hDiv.{0, 0, 0}
                      (HMul.hMul.{0, 0, 0} L (∑ i ∈ s, HMul.hMul.{0, 0, 0} (a i) (HAdd.hAdd.{0, 0, 0} (u i 0) (u i 1))))
                      (HMul.hMul.{0, 0, 0} D S)) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.coordinate_uncertainty_response

/-- info: 'Navier.WeightedBarycentric.coordinate_uncertainty_response' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.coordinate_uncertainty_response

/-- info: @Navier.WeightedBarycentric.retained_to_grouped_response.{u_1,
    u_2} : ∀ {ι : Type u_1} {β : Type u_2} [inst : DecidableEq.{u_1 + 1} ι] (s : Finset.{u_1} ι) (bs : Finset.{u_2} β)
  (members : β → Finset.{u_1} ι) (a : ι → ℝ) (X Y : ι → Navier.WeightedBarycentric.Slope)
  (c : β → Navier.WeightedBarycentric.Slope) (v e : β → ℝ) (u : ι → Fin 2 → ℝ)
  {K U : Set.{0} Navier.WeightedBarycentric.Slope} {f : Navier.WeightedBarycentric.Slope → ℝ} {L H D S : ℝ},
  Set.PairwiseDisjoint.{u_1, u_2} (↑bs) members →
    Eq.{u_1 + 1} (Finset.biUnion.{u_2, u_1} bs members) s →
      (∀ (i : ι), Membership.mem.{u_1, u_1} s i → LE.le.{0} 0 (a i)) →
        LT.lt.{0} 0 D →
          LT.lt.{0} 0 S →
            LE.le.{0} 0 L →
              LE.le.{0} 0 H →
                Convex.{0, 0} ℝ K →
                  Subset.{0} K U →
                    IsOpen.{0} U →
                      ContDiffOn.{0, 0, 0} ℝ 2 f U →
                        (∀ (z : Navier.WeightedBarycentric.Slope),
                            Membership.mem.{0, 0} K z → LE.le.{0} (norm.{0} (fderiv.{0, 0, 0} ℝ f z)) L) →
                          (∀ (z : Navier.WeightedBarycentric.Slope),
                              Membership.mem.{0, 0} K z →
                                LE.le.{0} (norm.{0} (fderiv.{0, 0, 0} ℝ (fderiv.{0, 0, 0} ℝ f) z)) H) →
                            (∀ (i : ι),
                                Membership.mem.{u_1, u_1} s i →
                                  Membership.mem.{0, 0} K (HSMul.hSMul.{0, 0, 0} (Inv.inv.{0} S) (X i))) →
                              (∀ (i : ι), Membership.mem.{u_1, u_1} s i → Membership.mem.{0, 0} K (Y i)) →
                                (∀ (b : β),
                                    Membership.mem.{u_2, u_2} bs b →
                                      Membership.mem.{0, 0} K (HSMul.hSMul.{0, 0, 0} (Inv.inv.{0} S) (c b))) →
                                  (∀ (i : ι),
                                      Membership.mem.{u_1, u_1} s i →
                                        ∀ (j : Fin 2),
                                          LE.le.{0}
                                            (abs.{0}
                                              (HSub.hSub.{0, 0, 0} (HMul.hMul.{0, 0, 0} S (WithLp.ofLp.{0} (Y i) j))
                                                (WithLp.ofLp.{0} (X i) j)))
                                            (u i j)) →
                                    (∀ (b : β),
                                        Membership.mem.{u_2, u_2} bs b →
                                          LE.le.{0} 0 (v b) ∧
                                            LE.le.{0} (v b)
                                              (∑ i ∈ members b,
                                                HMul.hMul.{0, 0, 0} (a i)
                                                  (HPow.hPow.{0, 0, 0} (norm.{0} (HSub.hSub.{0, 0, 0} (X i) (c b)))
                                                    2))) →
                                      (∀ (b : β),
                                          Membership.mem.{u_2, u_2} bs b →
                                            LE.le.{0}
                                              (HMul.hMul.{0, 0, 0} (∑ i ∈ members b, a i)
                                                (HSub.hSub.{0, 0, 0}
                                                  (∑ i ∈ members b,
                                                    HMul.hMul.{0, 0, 0} (a i)
                                                      (HPow.hPow.{0, 0, 0} (norm.{0} (HSub.hSub.{0, 0, 0} (X i) (c b)))
                                                        2))
                                                  (v b)))
                                              (HPow.hPow.{0, 0, 0}
                                                (norm.{0}
                                                  (∑ i ∈ members b,
                                                    HSMul.hSMul.{0, 0, 0} (a i) (HSub.hSub.{0, 0, 0} (X i) (c b))))
                                                2)) →
                                        (∀ (b : β), Membership.mem.{u_2, u_2} bs b → LE.le.{0} 0 (e b)) →
                                          (∀ (b : β),
                                              Membership.mem.{u_2, u_2} bs b →
                                                LE.le.{0}
                                                  (HPow.hPow.{0, 0, 0}
                                                    (norm.{0}
                                                      (∑ i ∈ members b,
                                                        HSMul.hSMul.{0, 0, 0} (a i) (HSub.hSub.{0, 0, 0} (X i) (c b))))
                                                    2)
                                                  (HPow.hPow.{0, 0, 0} (e b) 2)) →
                                            LE.le.{0}
                                              (abs.{0}
                                                (HSub.hSub.{0, 0, 0}
                                                  (HDiv.hDiv.{0, 0, 0} (∑ i ∈ s, HMul.hMul.{0, 0, 0} (a i) (f (Y i))) D)
                                                  (HDiv.hDiv.{0, 0, 0}
                                                    (∑ b ∈ bs,
                                                      HMul.hMul.{0, 0, 0} (∑ i ∈ members b, a i)
                                                        (f (HSMul.hSMul.{0, 0, 0} (Inv.inv.{0} S) (c b))))
                                                    D)))
                                              (HAdd.hAdd.{0, 0, 0}
                                                (HDiv.hDiv.{0, 0, 0}
                                                  (HMul.hMul.{0, 0, 0} L
                                                    (HAdd.hAdd.{0, 0, 0} (∑ b ∈ bs, e b)
                                                      (∑ i ∈ s,
                                                        HMul.hMul.{0, 0, 0} (a i)
                                                          (HAdd.hAdd.{0, 0, 0} (u i 0) (u i 1)))))
                                                  (HMul.hMul.{0, 0, 0} D S))
                                                (HDiv.hDiv.{0, 0, 0} (HMul.hMul.{0, 0, 0} H (∑ b ∈ bs, v b))
                                                  (HMul.hMul.{0, 0, 0} (HMul.hMul.{0, 0, 0} 2 D)
                                                    (HPow.hPow.{0, 0, 0} S 2)))) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.retained_to_grouped_response

/-- info: 'Navier.WeightedBarycentric.retained_to_grouped_response' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.retained_to_grouped_response

/-- info: Navier.WeightedBarycentric.Regressions.asymmetric_center : Eq.{1}
  (Finset.centerMass.{0, 0, 0} Finset.univ.{0} (fun x => 1) Navier.WeightedBarycentric.Regressions.pair✝)
  (Navier.WeightedBarycentric.Regressions.axis✝ 1) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.Regressions.asymmetric_center

/-- info: 'Navier.WeightedBarycentric.Regressions.asymmetric_center' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.Regressions.asymmetric_center

/-- info: Navier.WeightedBarycentric.Regressions.asymmetric_moments : Eq.{1} (∑ _i, 1) 2 ∧
  Eq.{1}
      (∑ i,
        HMul.hMul.{0, 0, 0} 1
          (HPow.hPow.{0, 0, 0}
            (norm.{0}
              (HSub.hSub.{0, 0, 0} (Navier.WeightedBarycentric.Regressions.pair✝ i)
                (Navier.WeightedBarycentric.Regressions.axis✝ 0)))
            2))
      4 ∧
    Eq.{1}
        (∑ i,
          HMul.hMul.{0, 0, 0} 1
            (HPow.hPow.{0, 0, 0}
              (norm.{0}
                (HSub.hSub.{0, 0, 0} (Navier.WeightedBarycentric.Regressions.pair✝ i)
                  (Finset.centerMass.{0, 0, 0} Finset.univ.{0} (fun x => 1)
                    Navier.WeightedBarycentric.Regressions.pair✝)))
              2))
        2 ∧
      Eq.{1}
        (HPow.hPow.{0, 0, 0}
          (norm.{0}
            (∑ i,
              HSMul.hSMul.{0, 0, 0} 1
                (HSub.hSub.{0, 0, 0} (Navier.WeightedBarycentric.Regressions.pair✝ i)
                  (Navier.WeightedBarycentric.Regressions.axis✝ 0))))
          2)
        4 -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.Regressions.asymmetric_moments

/-- info: 'Navier.WeightedBarycentric.Regressions.asymmetric_moments' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.Regressions.asymmetric_moments

/-- info: Navier.WeightedBarycentric.Regressions.asymmetric_variance_strictly_below_stored : LT.lt.{0}
  (∑ i,
    HMul.hMul.{0, 0, 0} 1
      (HPow.hPow.{0, 0, 0}
        (norm.{0}
          (HSub.hSub.{0, 0, 0} (Navier.WeightedBarycentric.Regressions.pair✝ i)
            (Finset.centerMass.{0, 0, 0} Finset.univ.{0} (fun x => 1) Navier.WeightedBarycentric.Regressions.pair✝)))
        2))
  (∑ i,
    HMul.hMul.{0, 0, 0} 1
      (HPow.hPow.{0, 0, 0}
        (norm.{0}
          (HSub.hSub.{0, 0, 0} (Navier.WeightedBarycentric.Regressions.pair✝ i)
            (Navier.WeightedBarycentric.Regressions.axis✝ 0)))
        2)) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.Regressions.asymmetric_variance_strictly_below_stored

/-- info: 'Navier.WeightedBarycentric.Regressions.asymmetric_variance_strictly_below_stored' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.Regressions.asymmetric_variance_strictly_below_stored

/-- info: Navier.WeightedBarycentric.Regressions.asymmetric_certificate_uses_cancellation : Eq.{1}
    (HMul.hMul.{0, 0, 0} (∑ _i, 1)
      (HSub.hSub.{0, 0, 0}
        (∑ i,
          HMul.hMul.{0, 0, 0} 1
            (HPow.hPow.{0, 0, 0}
              (norm.{0}
                (HSub.hSub.{0, 0, 0} (Navier.WeightedBarycentric.Regressions.pair✝ i)
                  (Navier.WeightedBarycentric.Regressions.axis✝ 0)))
              2))
        2))
    (HPow.hPow.{0, 0, 0}
      (norm.{0}
        (∑ i,
          HSMul.hSMul.{0, 0, 0} 1
            (HSub.hSub.{0, 0, 0} (Navier.WeightedBarycentric.Regressions.pair✝ i)
              (Navier.WeightedBarycentric.Regressions.axis✝ 0))))
      2) ∧
  Eq.{1}
    (HPow.hPow.{0, 0, 0}
      (norm.{0}
        (∑ i,
          HSMul.hSMul.{0, 0, 0} 1
            (HSub.hSub.{0, 0, 0} (Navier.WeightedBarycentric.Regressions.pair✝ i)
              (Navier.WeightedBarycentric.Regressions.axis✝ 0))))
      2)
    (HPow.hPow.{0, 0, 0} 2 2) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.Regressions.asymmetric_certificate_uses_cancellation

/-- info: 'Navier.WeightedBarycentric.Regressions.asymmetric_certificate_uses_cancellation' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.Regressions.asymmetric_certificate_uses_cancellation

/-- info: Navier.WeightedBarycentric.Regressions.diagonal_residual_refuses_one : ¬LE.le.{0}
    (HPow.hPow.{0, 0, 0}
      (norm.{0} (WithLp.toLp.{0} 2 (Matrix.vecCons.{0} 1 (Matrix.vecCons.{0} 1 Matrix.vecEmpty.{0})))) 2)
    (HPow.hPow.{0, 0, 0} 1 2) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.Regressions.diagonal_residual_refuses_one

/-- info: 'Navier.WeightedBarycentric.Regressions.diagonal_residual_refuses_one' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.Regressions.diagonal_residual_refuses_one

/-- info: Navier.WeightedBarycentric.Regressions.diagonal_residual_accepts_two : LE.le.{0}
  (HPow.hPow.{0, 0, 0} (norm.{0} (WithLp.toLp.{0} 2 (Matrix.vecCons.{0} 1 (Matrix.vecCons.{0} 1 Matrix.vecEmpty.{0}))))
    2)
  (HPow.hPow.{0, 0, 0} 2 2) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.Regressions.diagonal_residual_accepts_two

/-- info: 'Navier.WeightedBarycentric.Regressions.diagonal_residual_accepts_two' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.Regressions.diagonal_residual_accepts_two

/-- info: Navier.WeightedBarycentric.Regressions.zero_mass_nonempty : ∀ (X : Fin 2 → Navier.WeightedBarycentric.Slope)
  (f : Navier.WeightedBarycentric.Slope → ℝ) (c : Navier.WeightedBarycentric.Slope),
  Eq.{1} (∑ i, HMul.hMul.{0, 0, 0} 0 (f (X i))) 0 ∧
    Eq.{1} (∑ i, HSMul.hSMul.{0, 0, 0} 0 (HSub.hSub.{0, 0, 0} (X i) c)) 0 ∧
      Eq.{1} (∑ i, HMul.hMul.{0, 0, 0} 0 (HPow.hPow.{0, 0, 0} (norm.{0} (HSub.hSub.{0, 0, 0} (X i) c)) 2)) 0 -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.Regressions.zero_mass_nonempty

/-- info: 'Navier.WeightedBarycentric.Regressions.zero_mass_nonempty' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.Regressions.zero_mass_nonempty

/-- info: Navier.WeightedBarycentric.Regressions.coordinate_shift_scaled : LE.le.{0}
  (norm.{0}
    (HSub.hSub.{0, 0, 0} (Navier.WeightedBarycentric.Regressions.axis✝ (1 / 2))
      (HSMul.hSMul.{0, 0, 0} (Inv.inv.{0} 2) (Navier.WeightedBarycentric.Regressions.axis✝ 0))))
  (1 / 2) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.Regressions.coordinate_shift_scaled

/-- info: 'Navier.WeightedBarycentric.Regressions.coordinate_shift_scaled' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.Regressions.coordinate_shift_scaled

/-- info: Navier.WeightedBarycentric.Regressions.affine_original_denominator : LE.le.{0}
  (abs.{0}
    (HSub.hSub.{0, 0, 0}
      (HDiv.hDiv.{0, 0, 0}
        (∑ i,
          HMul.hMul.{0, 0, 0} 1
            (WithLp.ofLp.{0} (HSMul.hSMul.{0, 0, 0} (Inv.inv.{0} 2) (Navier.WeightedBarycentric.Regressions.pair✝ i))
              0))
        8)
      (HMul.hMul.{0, 0, 0} (HDiv.hDiv.{0, 0, 0} (∑ _i, 1) 8)
        (WithLp.ofLp.{0} (HSMul.hSMul.{0, 0, 0} (Inv.inv.{0} 2) (Navier.WeightedBarycentric.Regressions.axis✝ 0)) 0))))
  (1 / 8) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.Regressions.affine_original_denominator

/-- info: 'Navier.WeightedBarycentric.Regressions.affine_original_denominator' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.Regressions.affine_original_denominator

/-- info: Navier.WeightedBarycentric.Regressions.affine_residual_term_is_exact : Eq.{1}
  (abs.{0}
    (HSub.hSub.{0, 0, 0}
      (HDiv.hDiv.{0, 0, 0}
        (∑ i,
          HMul.hMul.{0, 0, 0} 1
            (WithLp.ofLp.{0} (HSMul.hSMul.{0, 0, 0} (Inv.inv.{0} 2) (Navier.WeightedBarycentric.Regressions.pair✝ i))
              0))
        8)
      (HMul.hMul.{0, 0, 0} (HDiv.hDiv.{0, 0, 0} (∑ _i, 1) 8)
        (WithLp.ofLp.{0} (HSMul.hSMul.{0, 0, 0} (Inv.inv.{0} 2) (Navier.WeightedBarycentric.Regressions.axis✝ 0)) 0))))
  (HDiv.hDiv.{0, 0, 0} (HMul.hMul.{0, 0, 0} 1 2) (HMul.hMul.{0, 0, 0} 8 2)) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.Regressions.affine_residual_term_is_exact

/-- info: 'Navier.WeightedBarycentric.Regressions.affine_residual_term_is_exact' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.Regressions.affine_residual_term_is_exact

/-- info: Navier.WeightedBarycentric.Regressions.affine_uncertainty_term_is_exact : Eq.{1}
  (abs.{0}
    (HSub.hSub.{0, 0, 0}
      (HDiv.hDiv.{0, 0, 0} (WithLp.ofLp.{0} (Navier.WeightedBarycentric.Regressions.axis✝ (1 / 2)) 0) 8)
      (HDiv.hDiv.{0, 0, 0}
        (WithLp.ofLp.{0} (HSMul.hSMul.{0, 0, 0} (Inv.inv.{0} 2) (Navier.WeightedBarycentric.Regressions.axis✝ 0)) 0)
        8)))
  (HDiv.hDiv.{0, 0, 0} (HMul.hMul.{0, 0, 0} 1 1) (HMul.hMul.{0, 0, 0} 8 2)) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.Regressions.affine_uncertainty_term_is_exact

/-- info: 'Navier.WeightedBarycentric.Regressions.affine_uncertainty_term_is_exact' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.Regressions.affine_uncertainty_term_is_exact

/-- info: Navier.WeightedBarycentric.Regressions.central_residual_correction_is_exact : Eq.{1}
  (∑ i,
    HMul.hMul.{0, 0, 0} 1
      (HPow.hPow.{0, 0, 0}
        (norm.{0}
          (HSub.hSub.{0, 0, 0} (Navier.WeightedBarycentric.Regressions.pair✝ i)
            (Finset.centerMass.{0, 0, 0} Finset.univ.{0} (fun x => 1) Navier.WeightedBarycentric.Regressions.pair✝)))
        2))
  (HSub.hSub.{0, 0, 0}
    (∑ i,
      HMul.hMul.{0, 0, 0} 1
        (HPow.hPow.{0, 0, 0}
          (norm.{0}
            (HSub.hSub.{0, 0, 0} (Navier.WeightedBarycentric.Regressions.pair✝ i)
              (Navier.WeightedBarycentric.Regressions.axis✝ 0)))
          2))
    (HDiv.hDiv.{0, 0, 0}
      (HPow.hPow.{0, 0, 0}
        (norm.{0}
          (∑ i,
            HSMul.hSMul.{0, 0, 0} 1
              (HSub.hSub.{0, 0, 0} (Navier.WeightedBarycentric.Regressions.pair✝ i)
                (Navier.WeightedBarycentric.Regressions.axis✝ 0))))
        2)
      (∑ _i, 1))) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.Regressions.central_residual_correction_is_exact

/-- info: 'Navier.WeightedBarycentric.Regressions.central_residual_correction_is_exact' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.Regressions.central_residual_correction_is_exact

/-- info: Navier.WeightedBarycentric.Regressions.zero_mass_response : ∀ (X : Fin 2 → Navier.WeightedBarycentric.Slope)
  (f : Navier.WeightedBarycentric.Slope → ℝ) (c : Navier.WeightedBarycentric.Slope),
  LE.le.{0} (abs.{0} (HSub.hSub.{0, 0, 0} (∑ i, HMul.hMul.{0, 0, 0} 0 (f (X i))) (HMul.hMul.{0, 0, 0} (∑ _i, 0) (f c))))
    (HAdd.hAdd.{0, 0, 0} (HDiv.hDiv.{0, 0, 0} (HMul.hMul.{0, 0, 0} 2 0) 2) (HMul.hMul.{0, 0, 0} 3 0)) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.Regressions.zero_mass_response

/-- info: 'Navier.WeightedBarycentric.Regressions.zero_mass_response' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.Regressions.zero_mass_response

/-- info: Navier.WeightedBarycentric.Regressions.grouped_affine_with_empty_group : LE.le.{0}
  (abs.{0}
    (HSub.hSub.{0, 0, 0}
      (HDiv.hDiv.{0, 0, 0}
        (∑ i,
          HMul.hMul.{0, 0, 0} 1
            (WithLp.ofLp.{0} (HSMul.hSMul.{0, 0, 0} (Inv.inv.{0} 2) (Navier.WeightedBarycentric.Regressions.pair✝ i))
              0))
        8)
      (HMul.hMul.{0, 0, 0} (HDiv.hDiv.{0, 0, 0} (∑ _i, 1) 8)
        (WithLp.ofLp.{0} (HSMul.hSMul.{0, 0, 0} (Inv.inv.{0} 2) (Navier.WeightedBarycentric.Regressions.axis✝ 0)) 0))))
  (1 / 8) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.Regressions.grouped_affine_with_empty_group

/-- info: 'Navier.WeightedBarycentric.Regressions.grouped_affine_with_empty_group' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.Regressions.grouped_affine_with_empty_group

/-- info: Navier.WeightedBarycentric.Regressions.quadratic_sharp_remainder : LE.le.{0}
  (abs.{0}
    (HSub.hSub.{0, 0, 0}
      (HSub.hSub.{0, 0, 0}
        (Navier.WeightedBarycentric.Regressions.quadratic✝ (Navier.WeightedBarycentric.Regressions.axis✝ 2))
        (Navier.WeightedBarycentric.Regressions.quadratic✝ (Navier.WeightedBarycentric.Regressions.axis✝ 0)))
      ((fderiv.{0, 0, 0} ℝ Navier.WeightedBarycentric.Regressions.quadratic✝
          (Navier.WeightedBarycentric.Regressions.axis✝ 0))
        (HSub.hSub.{0, 0, 0} (Navier.WeightedBarycentric.Regressions.axis✝ 2)
          (Navier.WeightedBarycentric.Regressions.axis✝ 0)))))
  (HMul.hMul.{0, 0, 0} (2 / 2)
    (HPow.hPow.{0, 0, 0}
      (norm.{0}
        (HSub.hSub.{0, 0, 0} (Navier.WeightedBarycentric.Regressions.axis✝ 2)
          (Navier.WeightedBarycentric.Regressions.axis✝ 0)))
      2)) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.Regressions.quadratic_sharp_remainder

/-- info: 'Navier.WeightedBarycentric.Regressions.quadratic_sharp_remainder' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.Regressions.quadratic_sharp_remainder

/-- info: Navier.WeightedBarycentric.Regressions.quadratic_half_coefficient_is_exact : Eq.{1}
  (abs.{0}
    (HSub.hSub.{0, 0, 0}
      (HSub.hSub.{0, 0, 0}
        (Navier.WeightedBarycentric.Regressions.quadratic✝ (Navier.WeightedBarycentric.Regressions.axis✝ 2))
        (Navier.WeightedBarycentric.Regressions.quadratic✝ (Navier.WeightedBarycentric.Regressions.axis✝ 0)))
      ((fderiv.{0, 0, 0} ℝ Navier.WeightedBarycentric.Regressions.quadratic✝
          (Navier.WeightedBarycentric.Regressions.axis✝ 0))
        (HSub.hSub.{0, 0, 0} (Navier.WeightedBarycentric.Regressions.axis✝ 2)
          (Navier.WeightedBarycentric.Regressions.axis✝ 0)))))
  (HMul.hMul.{0, 0, 0} (2 / 2)
    (HPow.hPow.{0, 0, 0}
      (norm.{0}
        (HSub.hSub.{0, 0, 0} (Navier.WeightedBarycentric.Regressions.axis✝ 2)
          (Navier.WeightedBarycentric.Regressions.axis✝ 0)))
      2)) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.Regressions.quadratic_half_coefficient_is_exact

/-- info: 'Navier.WeightedBarycentric.Regressions.quadratic_half_coefficient_is_exact' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.Regressions.quadratic_half_coefficient_is_exact

/-- info: Navier.WeightedBarycentric.Regressions.quadratic_central_variance_term_is_exact : Eq.{1}
  (abs.{0}
    (HSub.hSub.{0, 0, 0}
      (HDiv.hDiv.{0, 0, 0}
        (∑ i,
          HMul.hMul.{0, 0, 0} 1
            (Navier.WeightedBarycentric.Regressions.quadratic✝ (Navier.WeightedBarycentric.Regressions.pair✝ i)))
        8)
      (HMul.hMul.{0, 0, 0} (HDiv.hDiv.{0, 0, 0} (∑ _i, 1) 8)
        (Navier.WeightedBarycentric.Regressions.quadratic✝ (Navier.WeightedBarycentric.Regressions.axis✝ 1)))))
  (HDiv.hDiv.{0, 0, 0} (HMul.hMul.{0, 0, 0} 2 2)
    (HMul.hMul.{0, 0, 0} (HMul.hMul.{0, 0, 0} 2 8) (HPow.hPow.{0, 0, 0} 1 2))) -/
#guard_msgs (whitespace := lax) in
#check @Navier.WeightedBarycentric.Regressions.quadratic_central_variance_term_is_exact

/-- info: 'Navier.WeightedBarycentric.Regressions.quadratic_central_variance_term_is_exact' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.WeightedBarycentric.Regressions.quadratic_central_variance_term_is_exact

end

section

open Navier.WeightedBarycentric

example : Slope = EuclideanSpace ℝ (Fin 2) := rfl

example : ∀ {U : Set Slope} {f : Slope → ℝ}
    (_hU : IsOpen U) (_hf : ContDiffOn ℝ 2 f U) {x y : Slope} {t : ℝ}
    (_ht : AffineMap.lineMap x y t ∈ U),
    iteratedDeriv 2 (f ∘ AffineMap.lineMap x y) t =
      fderiv ℝ (fderiv ℝ f) (AffineMap.lineMap x y t) (y - x) (y - x) :=
  @Navier.WeightedBarycentric.line_second

example : ∀ {K U : Set Slope} {f : Slope → ℝ} {H : ℝ}
    (_hK : Convex ℝ K) (_hKU : K ⊆ U) (_hU : IsOpen U)
    (_hf : ContDiffOn ℝ 2 f U) (_hH : ∀ z ∈ K, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ H)
    {x y : Slope} (_hx : x ∈ K) (_hy : y ∈ K),
    |f y - f x - fderiv ℝ f x (y - x)| ≤ (H / 2) * ‖y - x‖ ^ 2 :=
  @Navier.WeightedBarycentric.sharp_response

example : ∀ {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (X : ι → Slope) (c : Slope) (_hA : (∑ i ∈ s, a i) ≠ 0),
    ∑ i ∈ s, a i • (X i - c) =
      (∑ i ∈ s, a i) • (s.centerMass a X - c) :=
  @Navier.WeightedBarycentric.weighted_center_relation

example : ∀ {K U : Set Slope} {f : Slope → ℝ} {L : ℝ}
    (_hK : Convex ℝ K) (_hKU : K ⊆ U) (_hU : IsOpen U)
    (_hf : ContDiffOn ℝ 2 f U) (_hL : ∀ z ∈ K, ‖fderiv ℝ f z‖ ≤ L)
    {x y : Slope} (_hx : x ∈ K) (_hy : y ∈ K),
    |f y - f x| ≤ L * ‖y - x‖ :=
  @Navier.WeightedBarycentric.response_lipschitz_of_gradient

example : ∀ {ι : Type*} (s : Finset ι) (a : ι → ℝ) (X : ι → Slope)
    {K U : Set Slope} {f : Slope → ℝ} {H L : ℝ}
    (_ha : ∀ i ∈ s, 0 ≤ a i) (_hA : 0 < ∑ i ∈ s, a i)
    (_hK : Convex ℝ K) (_hKU : K ⊆ U) (_hU : IsOpen U)
    (_hf : ContDiffOn ℝ 2 f U) (_hH : ∀ z ∈ K, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ H)
    (_hLip : ∀ x ∈ K, ∀ y ∈ K, |f y - f x| ≤ L * ‖y - x‖)
    (_hX : ∀ i ∈ s, X i ∈ K) {c : Slope} (_hc : c ∈ K),
    let A := ∑ i ∈ s, a i
    let b := s.centerMass a X
    let W := ∑ i ∈ s, a i * ‖X i - b‖ ^ 2
    let r := ∑ i ∈ s, a i • (X i - c)
    |(∑ i ∈ s, a i * f (X i)) - A * f c| ≤ H * W / 2 + L * ‖r‖ :=
  @Navier.WeightedBarycentric.finite_weighted_response

example : ∀ {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (X : ι → Slope) (f : Slope → ℝ) (c : Slope)
    (_ha : ∀ i ∈ s, 0 ≤ a i) (_hA : ∑ i ∈ s, a i = 0),
    (∑ i ∈ s, a i * f (X i)) = 0 ∧
      (∑ i ∈ s, a i • (X i - c)) = 0 ∧
      (∑ i ∈ s, a i * ‖X i - c‖ ^ 2) = 0 :=
  @Navier.WeightedBarycentric.weighted_zero_mass

example : ∀ {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (X : ι → Slope) (c : Slope) (_hA : 0 < ∑ i ∈ s, a i),
    let A := ∑ i ∈ s, a i
    let b := s.centerMass a X
    let T := ∑ i ∈ s, a i * ‖X i - c‖ ^ 2
    let W := ∑ i ∈ s, a i * ‖X i - b‖ ^ 2
    let r := ∑ i ∈ s, a i • (X i - c)
    A * T = A * W + ‖r‖ ^ 2 :=
  @Navier.WeightedBarycentric.central_moment_identity

example : ∀ {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (X : ι → Slope) (c : Slope) (_hA : 0 < ∑ i ∈ s, a i),
    (∑ i ∈ s, a i * ‖X i - s.centerMass a X‖ ^ 2) =
      (∑ i ∈ s, a i * ‖X i - c‖ ^ 2) -
        ‖∑ i ∈ s, a i • (X i - c)‖ ^ 2 / (∑ i ∈ s, a i) :=
  @Navier.WeightedBarycentric.central_moment_sub_residual

example : ∀ {A T W v e : ℝ} {r : Slope}
    (_hA : 0 < A) (_hidentity : A * T = A * W + ‖r‖ ^ 2)
    (_hv : 0 ≤ v ∧ v ≤ T) (_hvariance : A * (T - v) ≤ ‖r‖ ^ 2)
    (_he : 0 ≤ e) (_hresidual : ‖r‖ ^ 2 ≤ e ^ 2),
    W ≤ v ∧ ‖r‖ ≤ e :=
  @Navier.WeightedBarycentric.moment_witness_bounds

example : ∀ {ι : Type*} (s : Finset ι) (a : ι → ℝ) (X : ι → Slope)
    {K U : Set Slope} {f : Slope → ℝ} {H L v e : ℝ}
    (_ha : ∀ i ∈ s, 0 ≤ a i) (_hA : 0 < ∑ i ∈ s, a i)
    (_hK : Convex ℝ K) (_hKU : K ⊆ U) (_hU : IsOpen U)
    (_hf : ContDiffOn ℝ 2 f U) (_hH : ∀ z ∈ K, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ H)
    (_hLip : ∀ x ∈ K, ∀ y ∈ K, |f y - f x| ≤ L * ‖y - x‖)
    (_hH0 : 0 ≤ H) (_hL0 : 0 ≤ L)
    (_hX : ∀ i ∈ s, X i ∈ K) {c : Slope} (_hc : c ∈ K)
    (_hv : 0 ≤ v ∧ v ≤ ∑ i ∈ s, a i * ‖X i - c‖ ^ 2)
    (_hvariance : (∑ i ∈ s, a i) * ((∑ i ∈ s, a i * ‖X i - c‖ ^ 2) - v) ≤
      ‖∑ i ∈ s, a i • (X i - c)‖ ^ 2)
    (_he : 0 ≤ e) (_hresidual : ‖∑ i ∈ s, a i • (X i - c)‖ ^ 2 ≤ e ^ 2),
    |(∑ i ∈ s, a i * f (X i)) - (∑ i ∈ s, a i) * f c| ≤ H * v / 2 + L * e :=
  @Navier.WeightedBarycentric.finite_weighted_witness_response

example : ∀ {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (X : ι → Slope) (f : Slope → ℝ) (c : Slope) {H L v e : ℝ}
    (_ha : ∀ i ∈ s, 0 ≤ a i) (_hA : ∑ i ∈ s, a i = 0)
    (_hH : 0 ≤ H) (_hL : 0 ≤ L) (_hv : 0 ≤ v) (_he : 0 ≤ e),
    |(∑ i ∈ s, a i * f (X i)) - (∑ i ∈ s, a i) * f c| ≤ H * v / 2 + L * e :=
  @Navier.WeightedBarycentric.zero_mass_witness_response

example : ∀ {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (X : ι → Slope) (c : Slope) (t : ℝ),
    (∑ i ∈ s, a i • (t • X i - t • c)) =
      t • (∑ i ∈ s, a i • (X i - c)) :=
  @Navier.WeightedBarycentric.scaled_residual

example : ∀ {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (X : ι → Slope) (c : Slope) {S : ℝ} (_hS : 0 < S),
    (∑ i ∈ s, a i * ‖S⁻¹ • X i - S⁻¹ • c‖ ^ 2) =
      (∑ i ∈ s, a i * ‖X i - c‖ ^ 2) / S ^ 2 :=
  @Navier.WeightedBarycentric.scaled_total_moment

example : ∀ {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (X : ι → Slope) (c : Slope) {S : ℝ} (_hS : 0 < S),
    ‖∑ i ∈ s, a i • (S⁻¹ • X i - S⁻¹ • c)‖ ^ 2 =
      ‖∑ i ∈ s, a i • (X i - c)‖ ^ 2 / S ^ 2 :=
  @Navier.WeightedBarycentric.scaled_residual_norm_sq

example : ∀ {ι : Type*} (s : Finset ι) (a : ι → ℝ) (X : ι → Slope)
    {K U : Set Slope} {f : Slope → ℝ} {H L v e D S : ℝ}
    (_ha : ∀ i ∈ s, 0 ≤ a i) (_hD : 0 < D) (_hS : 0 < S)
    (_hK : Convex ℝ K) (_hKU : K ⊆ U) (_hU : IsOpen U)
    (_hf : ContDiffOn ℝ 2 f U) (_hH : ∀ z ∈ K, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ H)
    (_hLip : ∀ x ∈ K, ∀ y ∈ K, |f y - f x| ≤ L * ‖y - x‖)
    (_hH0 : 0 ≤ H) (_hL0 : 0 ≤ L)
    (_hX : ∀ i ∈ s, S⁻¹ • X i ∈ K) {c : Slope} (_hc : S⁻¹ • c ∈ K)
    (_hv : 0 ≤ v ∧ v ≤ ∑ i ∈ s, a i * ‖X i - c‖ ^ 2)
    (_hvariance : (∑ i ∈ s, a i) * ((∑ i ∈ s, a i * ‖X i - c‖ ^ 2) - v) ≤
      ‖∑ i ∈ s, a i • (X i - c)‖ ^ 2)
    (_he : 0 ≤ e) (_hresidual : ‖∑ i ∈ s, a i • (X i - c)‖ ^ 2 ≤ e ^ 2),
    |(∑ i ∈ s, a i * f (S⁻¹ • X i)) / D -
      ((∑ i ∈ s, a i) / D) * f (S⁻¹ • c)| ≤
      L * e / (D * S) + H * v / (2 * D * S ^ 2) :=
  @Navier.WeightedBarycentric.scaled_original_mass_response

example : ∀ {X y : Slope} {u : Fin 2 → ℝ} {S : ℝ}
    (_hS : 0 < S) (_hcoord : ∀ j, |S * y j - X j| ≤ u j),
    ‖y - S⁻¹ • X‖ ≤ (u 0 + u 1) / S :=
  @Navier.WeightedBarycentric.coordinate_uncertainty

example : ∀ {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (X Y : ι → Slope) (u : ι → Fin 2 → ℝ) {K : Set Slope} {f : Slope → ℝ}
    {L D S : ℝ} (_ha : ∀ i ∈ s, 0 ≤ a i) (_hD : 0 < D) (_hS : 0 < S)
    (_hL : 0 ≤ L) (_hLip : ∀ x ∈ K, ∀ y ∈ K, |f y - f x| ≤ L * ‖y - x‖)
    (_hX : ∀ i ∈ s, S⁻¹ • X i ∈ K) (_hY : ∀ i ∈ s, Y i ∈ K)
    (_hcoord : ∀ i ∈ s, ∀ j, |S * Y i j - X i j| ≤ u i j),
    |(∑ i ∈ s, a i * f (Y i)) / D - (∑ i ∈ s, a i * f (S⁻¹ • X i)) / D| ≤
      L * (∑ i ∈ s, a i * (u i 0 + u i 1)) / (D * S) :=
  @Navier.WeightedBarycentric.coordinate_uncertainty_response

example : ∀ {ι β : Type*} [DecidableEq ι]
    (s : Finset ι) (bs : Finset β) (members : β → Finset ι)
    (a : ι → ℝ) (X Y : ι → Slope) (c : β → Slope) (v e : β → ℝ)
    (u : ι → Fin 2 → ℝ) {K U : Set Slope} {f : Slope → ℝ} {L H D S : ℝ}
    (_hdisjoint : Set.PairwiseDisjoint (↑bs) members)
    (_hcover : bs.biUnion members = s)
    (_ha : ∀ i ∈ s, 0 ≤ a i) (_hD : 0 < D) (_hS : 0 < S)
    (_hL0 : 0 ≤ L) (_hH0 : 0 ≤ H)
    (_hK : Convex ℝ K) (_hKU : K ⊆ U) (_hU : IsOpen U) (_hf : ContDiffOn ℝ 2 f U)
    (_hL : ∀ z ∈ K, ‖fderiv ℝ f z‖ ≤ L)
    (_hH : ∀ z ∈ K, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ H)
    (_hX : ∀ i ∈ s, S⁻¹ • X i ∈ K) (_hY : ∀ i ∈ s, Y i ∈ K)
    (_hc : ∀ b ∈ bs, S⁻¹ • c b ∈ K)
    (_hcoord : ∀ i ∈ s, ∀ j, |S * Y i j - X i j| ≤ u i j)
    (_hv : ∀ b ∈ bs, 0 ≤ v b ∧ v b ≤ ∑ i ∈ members b, a i * ‖X i - c b‖ ^ 2)
    (_hvariance : ∀ b ∈ bs,
      (∑ i ∈ members b, a i) * ((∑ i ∈ members b, a i * ‖X i - c b‖ ^ 2) - v b) ≤
        ‖∑ i ∈ members b, a i • (X i - c b)‖ ^ 2)
    (_he : ∀ b ∈ bs, 0 ≤ e b)
    (_hresidual : ∀ b ∈ bs, ‖∑ i ∈ members b, a i • (X i - c b)‖ ^ 2 ≤ (e b) ^ 2),
    |(∑ i ∈ s, a i * f (Y i)) / D -
      (∑ b ∈ bs, (∑ i ∈ members b, a i) * f (S⁻¹ • c b)) / D| ≤
        L * ((∑ b ∈ bs, e b) + (∑ i ∈ s, a i * (u i 0 + u i 1))) / (D * S) +
          H * (∑ b ∈ bs, v b) / (2 * D * S ^ 2) :=
  @Navier.WeightedBarycentric.retained_to_grouped_response

end

namespace Navier.WeightedBarycentric.Audit

open Lean Elab Command

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

private def typeValue (c : ConstantInfo) : NameSet :=
  c.type.getUsedConstantsAsSet ++ match c.value? (allowOpaque := true) with
    | some value => value.getUsedConstantsAsSet
    | none => {}

private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

private partial def closure (edges : ConstantInfo → NameSet) (env : Environment)
    (pending : List Name) (seen : NameSet := {}) : Except String NameSet :=
  match pending with
  | [] => .ok seen
  | n :: rest =>
    if seen.contains n then closure edges env rest seen
    else match env.find? n with
      | none => .error s!"missing dependency: {n}"
      | some c => closure edges env ((edges c).toList ++ rest) (seen.insert n)

syntax "#audit_weighted_barycentric" : command

elab_rules : command
  | `(#audit_weighted_barycentric) => do
    let env ← getEnv
    let modules := [
      "Navier.WeightedBarycentric.Taylor", "Navier.WeightedBarycentric.Finite",
      "Navier.WeightedBarycentric.Moments", "Navier.WeightedBarycentric.Transport",
      "Navier.WeightedBarycentric.Response", "Navier.WeightedBarycentric.Regressions"]
    let owned := env.constants.toList.filterMap fun (n, _) => do
      let index ← env.getModuleIdxFor? n
      if modules.contains env.header.moduleNames[index.toNat]!.toString then some n else none
    unless !owned.isEmpty do throwError "empty weighted barycentric audit"
    for moduleName in modules do
      unless owned.any (fun n => match env.getModuleIdxFor? n with
        | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
        | none => false) do throwError "owned module absent: {moduleName}"
    let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
    let explicit ← match closure typeValue env owned with
      | .ok names => pure names
      | .error error => throwError error
    let broad ← match closure ConstantInfo.getUsedConstantsAsSet env owned with
      | .ok names => pure names
      | .error error => throwError error
    for n in explicit.toList do
      unless broad.contains n do throwError "kernel API omitted explicit dependency: {n}"
    let contacts : List Name := [
      ``Navier.WeightedBarycentric.sharp_response,
      ``Navier.WeightedBarycentric.central_moment_identity,
      ``Navier.WeightedBarycentric.response_lipschitz_of_gradient,
      ``Navier.WeightedBarycentric.scaled_original_mass_response,
      ``Navier.WeightedBarycentric.coordinate_uncertainty]
    let target ← match closure typeValue env [``Navier.WeightedBarycentric.retained_to_grouped_response] with
      | .ok names => pure names
      | .error error => throwError error
    for n in contacts do
      unless target.contains n do throwError "response proof contact absent: {n}"
    let mut ownedRows : Array Json := #[]
    for n in owned do
      let some c := env.find? n | throwError "missing owned declaration: {n}"
      unless !c.isUnsafe && !c.isPartial do throwError "unsafe or partial owned declaration: {n}"
      unless kind c != "axiom" do throwError "owned axiom: {n}"
      match c with
      | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
        unless (c.value? (allowOpaque := true)).isSome do throwError "owned value unavailable: {n}"
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throwError "unexpected owned kernel kind: {n}"
      let some index := env.getModuleIdxFor? n | throwError "missing owner: {n}"
      let statement ← liftTermElabM <| Meta.ppExpr c.type
      ownedRows := ownedRows.push (Json.mkObj [
        ("name", toJson n.toString), ("kind", toJson (kind c)),
        ("module", toJson env.header.moduleNames[index.toNat]!.toString),
        ("statement", toJson statement.pretty),
        ("value_available", toJson (c.value? (allowOpaque := true)).isSome)])
    let mut edges : Array Json := #[]
    let mut opaques : Array Json := #[]
    let mut metadata : Array Json := #[]
    let mut metadataRoots : List Name := []
    let mut axioms : List Name := []
    for n in broad.toList do
      let some c := env.find? n | throwError "missing reached declaration: {n}"
      if kind c == "axiom" then
        unless allowed.contains n do throwError "unapproved axiom: {n}"
        axioms := n :: axioms
      let value := c.value? (allowOpaque := true)
      edges := edges.push (Json.mkObj [
        ("name", toJson n.toString), ("kind", toJson (kind c)),
        ("type_constants", toJson (c.type.getUsedConstantsAsSet.toList.map Name.toString)),
        ("value_available", toJson value.isSome),
        ("value_constants", toJson (match value with
          | some body => body.getUsedConstantsAsSet.toList.map Name.toString
          | none => []))])
      if kind c == "opaque" then
        let some body := value | throwError "reached opaque body unavailable: {n}"
        let rendered ← liftTermElabM <| withOptions (fun options => options.setBool `pp.proofs true)
          (Meta.ppExpr body)
        opaques := opaques.push (Json.mkObj [
          ("name", toJson n.toString), ("body", toJson rendered.pretty),
          ("body_constants", toJson (body.getUsedConstantsAsSet.toList.map Name.toString))])
      let direct := typeValue c
      for child in c.getUsedConstantsAsSet.toList do
        unless direct.contains child do
          let lawful := match c with
            | .inductInfo data => data.ctors.contains child
            | .ctorInfo data => data.name == child
            | .recInfo data => data.all.contains child
            | _ => false
          unless lawful do throwError "unexplained kernel metadata edge: {n} -> {child}"
          metadataRoots := child :: metadataRoots
          metadata := metadata.push (Json.mkObj [
            ("parent", toJson n.toString), ("kind", toJson (kind c)), ("child", toJson child.toString)])
    let causal ← match closure typeValue env metadataRoots with
      | .ok names => pure names
      | .error error => throwError error
    for n in broad.toList do
      unless explicit.contains n || causal.contains n do
        throwError "unexplained transitive kernel metadata: {n}"
    unless axioms.length == 3 && allowed.all axioms.contains do
      throwError "unexpected complete axiom set"
    let mut imports : Array Json := #[]
    for moduleName in env.header.moduleNames do
      if moduleName.toString.startsWith "Navier." && !modules.contains moduleName.toString then
        throwError "import outside mathematical boundary: {moduleName}"
      let file ← liftIO (Lean.findOLean moduleName)
      imports := imports.push (Json.mkObj [
        ("module", toJson moduleName.toString), ("artifact", toJson file.toString)])
    let report := Json.mkObj [
      ("status", toJson "pass"), ("qualification", toJson "pure-weighted-barycentric-mathematics-only"),
      ("modules", toJson modules), ("owned_count", toJson owned.length), ("owned", Json.arr ownedRows),
      ("required_contacts", toJson (contacts.map Name.toString)),
      ("explicit_count", toJson explicit.size), ("kernel_api_count", toJson broad.size),
      ("explicit_names", toJson (explicit.toList.map Name.toString)),
      ("kernel_api_names", toJson (broad.toList.map Name.toString)),
      ("axioms", toJson (axioms.map Name.toString)), ("dependency_edges", Json.arr edges),
      ("opaque_bodies", Json.arr opaques), ("causal_metadata_edges", Json.arr metadata),
      ("actual_import_modules", Json.arr imports)]
    if let some destination ← liftIO (IO.getEnv "NAVIER_WEIGHTED_BARYCENTRIC_AUDIT") then
      let file := System.FilePath.mk destination
      unless file.isAbsolute do throwError "audit report path must be absolute"
      if ← liftIO file.pathExists then throwError "audit report path already exists"
      liftIO (IO.FS.writeFile file (report.pretty ++ "\n"))

#audit_weighted_barycentric

end Navier.WeightedBarycentric.Audit
