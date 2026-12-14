import Mhd.Certificates.Polynomial.ProductBounds
import Mhd.Certificates.Polynomial.ComplementOptimum
import Mhd.Certificates.Polynomial.Endpoint
import Mhd.Certificates.Polynomial.TensorExamples

/-! Independent checks for finite polynomial sampling. -/

/-- info: 'Mhd.Certificates.Polynomial.chebyshev_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.chebyshev_growth

/-- info: 'Mhd.Certificates.Polynomial.Product.Interaction.shell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.Product.Interaction.shell

/-- info: 'Mhd.Certificates.Polynomial.Product.admits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.Product.admits_iff

/-- info: 'Mhd.Certificates.Polynomial.Product.admits_iff_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.Product.admits_iff_mass

/-- info: 'Mhd.Certificates.Polynomial.Product.Interaction.sensitivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.Product.Interaction.sensitivity

/-- info: 'Mhd.Certificates.Polynomial.Product.Interaction.block_sensitivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.Product.Interaction.block_sensitivity

/-- info: 'Mhd.Certificates.Polynomial.Product.Interaction.block_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.Product.Interaction.block_count

/-- info: 'Mhd.Certificates.Polynomial.Product.Admits.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.Product.Admits.lower

/-- info: 'Mhd.Certificates.Polynomial.Product.Admits.sixth_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.Product.Admits.sixth_lower

/-- info: 'Mhd.Certificates.Polynomial.Product.admits_chebyshev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.Product.admits_chebyshev

/-- info: 'Mhd.Certificates.Polynomial.Product.admits_sixth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.Product.admits_sixth

/-- info: 'Mhd.Certificates.Polynomial.SignedMoments.Exchange.moments_iff_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.SignedMoments.Exchange.moments_iff_complement

/-- info: 'Mhd.Certificates.Polynomial.SignedMoments.Exchange.moments_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.SignedMoments.Exchange.moments_ext

/-- info: 'Mhd.Certificates.Polynomial.SignedMoments.Exchange.moments_contact_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.SignedMoments.Exchange.moments_contact_iff

/-- info: 'Mhd.Certificates.Polynomial.SignedMoments.Exchange.moments_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.SignedMoments.Exchange.moments_rigidity

/-- info: 'Mhd.Certificates.Polynomial.SignedMoments.Exchange.complement_minimax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.SignedMoments.Exchange.complement_minimax

/-- info: 'Mhd.Certificates.Polynomial.SignedMoments.Exchange.endpoint_stability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.SignedMoments.Exchange.endpoint_stability

/-- info: 'Mhd.Certificates.Polynomial.Product.block_minimizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.Product.block_minimizer

/-- info: 'Mhd.Certificates.Polynomial.Product.blockError_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.Product.blockError_eq_zero_iff

/-- info: 'Mhd.Certificates.Polynomial.Product.Separate.pattern_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.Product.Separate.pattern_lower

/-- info: 'Mhd.Certificates.Polynomial.Product.pattern_minimizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.Product.pattern_minimizer

/-- info: 'Mhd.Certificates.Polynomial.Product.pattern_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.Product.pattern_iff

/-- info: 'Mhd.Certificates.Polynomial.Product.pattern_caps_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.Product.pattern_caps_iff

/-- info: 'Mhd.Certificates.Polynomial.Product.pattern_strict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.Product.pattern_strict_iff

/-- info: 'Mhd.Certificates.Polynomial.Product.threshold_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.Product.threshold_iff

/-- info: 'Mhd.Certificates.Polynomial.Product.Separate.panel_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.Product.Separate.panel_bound

/-- info: 'Mhd.Certificates.Polynomial.Product.Separate.panel_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.Product.Separate.panel_rigidity

/-- info: 'Mhd.Certificates.Polynomial.Product.panel_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.Product.panel_iff

/-- info: 'Mhd.Certificates.Polynomial.Product.unique_full_pattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.Product.unique_full_pattern

/-- info: 'Mhd.Certificates.Polynomial.Product.binomial_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.Product.binomial_moments

/-- info: 'Mhd.Certificates.Polynomial.Product.blockError_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.Product.blockError_succ

/-- info: 'Mhd.Certificates.Polynomial.Product.unique_binomial_pattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.Product.unique_binomial_pattern
