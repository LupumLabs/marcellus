use super::primal_words::{accumulate_residual_square, extend_path_bound, scale_residual_norm};
use super::{
    GroundedTree, LocalVelocityError, LocalVelocityImpedance, LocalVelocityImpedanceError,
    LocalVelocityTrace, OUTLET_WEIGHT, Observation, VelocityComponent, active_trace_index,
    add_energy, filled, paired_trace_indices, primal_face_numerator,
};
use crate::domain::FaceConnection;
use crate::local_velocity_interval::{
    check_local_velocity_interval, exact_local_velocity_interval, subtract_local_velocity_bounds,
};
use crate::{Domain, Face, LocalVelocityBounds};

/// A residual-norm bound prepared for the grounded graph of one immutable [`Domain`].
///
/// The tree is constructed once in linear time. Only its scalar bound and the
/// domain reference are retained, for use with any number of primal candidates.
#[derive(Debug)]
pub struct LocalVelocityTree<'domain> {
    domain: &'domain Domain,
    bound_twice: u64,
}

/// A shared residual energy bound tied to one domain and one set of primal words.
///
/// Each probe evaluates its two faces and can use either their direct row-current
/// bound or a tighter prepared impedance. The primal residual is recomputed
/// only when preparing a new candidate.
#[derive(Debug)]
pub struct LocalVelocityPrimal<'domain, 'words> {
    domain: &'domain Domain,
    words: &'words [i64],
    energy_twice: Option<u128>,
}

impl Domain {
    /// Prepares the geometry for repeated local velocity certification.
    pub fn prepare_local_velocity(&self) -> Result<LocalVelocityTree<'_>, LocalVelocityError> {
        let bound_twice = GroundedTree::build(self)?.path_bound_twice()?;
        Ok(LocalVelocityTree {
            domain: self,
            bound_twice,
        })
    }
}

impl<'domain> LocalVelocityTree<'domain> {
    /// Recomputes the exact residual from correction numerators over
    /// [`crate::LOCAL_VELOCITY_SCALE`] in X-fast order, ignoring inactive cells.
    /// Its squared norm gives an energy bound for every probe of this candidate.
    /// If that bound exceeds the word range, probes with zero row load can
    /// still return exact intervals. Other probes report `ArithmeticRange`.
    pub fn prepare_primal<'words>(
        &self,
        words: &'words [i64],
    ) -> Result<LocalVelocityPrimal<'domain, 'words>, LocalVelocityError> {
        if words.len() != self.domain.grid.cell_count() {
            return Err(LocalVelocityError::WrongCandidateLength);
        }
        let energy_twice = squared_residual_norm(self.domain, words)
            .and_then(|norm| scale_residual_norm(self.bound_twice, norm));
        Ok(LocalVelocityPrimal {
            domain: self.domain,
            words,
            energy_twice,
        })
    }
}

impl LocalVelocityPrimal<'_, '_> {
    pub(crate) fn matches_domain(&self, domain: &Domain) -> bool {
        core::ptr::eq(self.domain, domain)
    }

    /// Checks a radius over [`crate::LOCAL_VELOCITY_SCALE`] and encloses a signed
    /// component at the named trace, divided by the positive inlet speed.
    pub fn certify(
        &self,
        trace: LocalVelocityTrace,
        component: VelocityComponent,
        radius: u32,
    ) -> Result<LocalVelocityBounds, LocalVelocityError> {
        let index = active_trace_index(self.domain, trace)?;
        self.certify_at(trace, component, radius, index, None)
    }

    /// Checks a radius using a prepared impedance for this probe's domain, cell
    /// and component. The direct bound is also available if it is tighter.
    pub fn certify_with_impedance(
        &self,
        trace: LocalVelocityTrace,
        component: VelocityComponent,
        radius: u32,
        impedance: &LocalVelocityImpedance<'_>,
    ) -> Result<LocalVelocityBounds, LocalVelocityImpedanceError> {
        let index = active_trace_index(self.domain, trace)?;
        self.certify_with_impedance_at(trace, component, radius, index, Some(impedance))
    }

    /// Checks both radii and encloses the signed coarse-minus-fine component
    /// divided by the common positive inlet speed. `self` supplies the coarse
    /// candidate. The traces must select the same exact physical point.
    pub fn certify_difference(
        &self,
        fine: &LocalVelocityPrimal<'_, '_>,
        coarse_trace: LocalVelocityTrace,
        fine_trace: LocalVelocityTrace,
        component: VelocityComponent,
        coarse_radius: u32,
        fine_radius: u32,
    ) -> Result<LocalVelocityBounds, LocalVelocityError> {
        let (coarse_index, fine_index) =
            paired_trace_indices(self.domain, coarse_trace, fine.domain, fine_trace)?;
        let coarse = self.certify_at(coarse_trace, component, coarse_radius, coarse_index, None)?;
        let fine = fine.certify_at(fine_trace, component, fine_radius, fine_index, None)?;
        Ok(subtract_local_velocity_bounds(coarse, fine))
    }

    /// Checks a same-point coarse-minus-fine interval with optional prepared
    /// impedances. Radii and impedances are in coarse, fine order.
    pub fn certify_difference_with_impedance(
        &self,
        fine: &LocalVelocityPrimal<'_, '_>,
        coarse_trace: LocalVelocityTrace,
        fine_trace: LocalVelocityTrace,
        component: VelocityComponent,
        radii: [u32; 2],
        impedances: [Option<&LocalVelocityImpedance<'_>>; 2],
    ) -> Result<LocalVelocityBounds, LocalVelocityImpedanceError> {
        let (coarse_index, fine_index) =
            paired_trace_indices(self.domain, coarse_trace, fine.domain, fine_trace)?;
        let coarse = self.certify_with_impedance_at(
            coarse_trace,
            component,
            radii[0],
            coarse_index,
            impedances[0],
        )?;
        let fine = fine.certify_with_impedance_at(
            fine_trace,
            component,
            radii[1],
            fine_index,
            impedances[1],
        )?;
        Ok(subtract_local_velocity_bounds(coarse, fine))
    }

    fn certify_with_impedance_at(
        &self,
        trace: LocalVelocityTrace,
        component: VelocityComponent,
        radius: u32,
        index: usize,
        impedance: Option<&LocalVelocityImpedance<'_>>,
    ) -> Result<LocalVelocityBounds, LocalVelocityImpedanceError> {
        let energy = match impedance {
            Some(impedance) => impedance.energy_at(self.domain, index, trace, component)?,
            None => None,
        };
        Ok(self.certify_at(trace, component, radius, index, energy)?)
    }

    fn certify_at(
        &self,
        trace: LocalVelocityTrace,
        component: VelocityComponent,
        radius: u32,
        index: usize,
        impedance_energy: Option<u128>,
    ) -> Result<LocalVelocityBounds, LocalVelocityError> {
        let observation = Observation::new(trace, component, index);
        let center = i64::try_from(observation.evaluate(self.domain, self.words, None))
            .map_err(|_| LocalVelocityError::ArithmeticRange)?;
        let direct_energy = observation.direct_energy(self.domain)?;
        let goal_energy =
            impedance_energy.map_or(direct_energy, |energy| energy.min(direct_energy));
        if goal_energy == 0 || self.energy_twice == Some(0) {
            return Ok(exact_local_velocity_interval(center));
        }
        let primal_energy = self
            .energy_twice
            .ok_or(LocalVelocityError::ArithmeticRange)?;
        check_local_velocity_interval(center, primal_energy, goal_energy, radius)
            .ok_or(LocalVelocityError::RadiusTooSmall)
    }
}

impl Observation {
    // The observation load is the divergence of this two-face current.
    // Changing the orientation of a shared edge leaves its energy unchanged.
    fn direct_energy(&self, domain: &Domain) -> Result<u128, LocalVelocityError> {
        let mut energy = Some(0);
        for (face, weight) in self.faces.into_iter().zip(self.weights) {
            match domain.face_connection(self.index, face) {
                FaceConnection::Shared(_) => energy = add_energy(energy, -weight, false),
                FaceConnection::Outlet => {
                    energy = add_energy(energy, -OUTLET_WEIGHT * weight, true);
                }
                FaceConnection::Inlet | FaceConnection::Sealed => {}
            }
        }
        energy.ok_or(LocalVelocityError::ArithmeticRange)
    }
}

impl GroundedTree {
    fn path_bound_twice(&self) -> Result<u64, LocalVelocityError> {
        let ground = self.parent.len();
        let mut bounds = filled(ground, 1_u64)?;
        // At this stage each active word counts the vertices in its subtree.
        for &index in self.order.iter().rev() {
            let parent = self.parent[index];
            if parent != ground {
                bounds[parent] = bounds[parent]
                    .checked_add(bounds[index])
                    .ok_or(LocalVelocityError::ArithmeticRange)?;
            }
        }

        let mut maximum = 0;
        // Parent-first order lets each cell replace its subtree count with
        // the sum of 2 * resistance * subtree size on its path to ground.
        for &index in &self.order {
            let parent = self.parent[index];
            let outlet_edge = parent == ground;
            let parent_bound = if outlet_edge { 0 } else { bounds[parent] };
            let bound = extend_path_bound(parent_bound, bounds[index], outlet_edge)
                .ok_or(LocalVelocityError::ArithmeticRange)?;
            bounds[index] = bound;
            maximum = maximum.max(bound);
        }
        Ok(maximum)
    }
}

fn squared_residual_norm(domain: &Domain, words: &[i64]) -> Option<u128> {
    let mut norm = 0;
    for (index, &stencil) in domain.stencils.iter().enumerate() {
        if stencil == 0 {
            continue;
        }
        let center = i128::from(words[index]);
        let mut residual = 0;
        for face in Face::ALL {
            let connection = domain.face_connection(index, face);
            residual += primal_face_numerator(&connection, face, center, words);
        }
        norm = accumulate_residual_square(norm, residual.unsigned_abs())?;
    }
    Some(norm)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Grid, LOCAL_VELOCITY_SCALE as D};

    fn open_domain(dimensions: [usize; 3]) -> Domain {
        let grid = Grid::new([0.0; 3], dimensions, 1.0).unwrap();
        Domain::new(grid, vec![false; grid.cell_count()]).unwrap()
    }

    #[test]
    fn subtree_multiplicity_and_half_resistance_are_both_required() {
        let domain = open_domain([2, 1, 1]);
        let tree = domain.prepare_local_velocity().unwrap();
        assert_eq!(tree.bound_twice, 4);

        // The exact correction is zero. These words give loads (28, 12),
        // tree currents (28, 40), and doubled tree energy 3168.
        let words = [-48, -20];
        let primal = tree.prepare_primal(&words).unwrap();
        assert_eq!(primal.energy_twice, Some(3712));
        let trace = LocalVelocityTrace {
            cell: [1, 0, 0],
            fractions: [5 * D / 12, D / 2, D / 2],
        };
        let denominator = LocalVelocityBounds::DENOMINATOR;
        let scale = i128::from(D);
        assert_eq!(
            primal.certify(trace, VelocityComponent::X, 35),
            Err(LocalVelocityError::RadiusTooSmall)
        );
        assert_eq!(
            primal
                .certify(trace, VelocityComponent::X, 36)
                .unwrap()
                .numerators(),
            [denominator - 3 * scale, denominator + 69 * scale]
        );

        // Omitting the subtree sizes would give a path weight of three
        // and falsely certify this interval wholly above the exact value.
        let missing_multiplicity = LocalVelocityPrimal {
            energy_twice: Some(3 * 928),
            ..primal
        };
        assert_eq!(
            missing_multiplicity
                .certify(trace, VelocityComponent::X, 31)
                .unwrap()
                .numerators(),
            [denominator + 2 * scale, denominator + 64 * scale]
        );
    }

    #[test]
    fn multiple_outlet_branches_are_rooted_at_separate_ground_edges() {
        let domain = open_domain([2, 2, 1]);
        let tree = domain.prepare_local_velocity().unwrap();
        assert_eq!(tree.bound_twice, 4);
    }

    #[test]
    fn overflow_cannot_certify_a_nonzero_row() {
        let domain = open_domain([2, 1, 1]);
        let tree = domain.prepare_local_velocity().unwrap();
        // The squared norm 4 * i64::MAX² fits u128, but its scaling does not.
        let primal = tree.prepare_primal(&[i64::MAX; 2]).unwrap();
        assert_eq!(primal.energy_twice, None);
        let trace = LocalVelocityTrace {
            cell: [0, 0, 0],
            fractions: [D / 2; 3],
        };
        assert_eq!(
            primal.certify(trace, VelocityComponent::X, u32::MAX),
            Err(LocalVelocityError::ArithmeticRange)
        );
        assert_eq!(
            primal
                .certify(trace, VelocityComponent::Z, 0)
                .unwrap()
                .numerators(),
            [0, 0]
        );
        assert_eq!(accumulate_residual_square(0, 1 << 64), None);
        assert_eq!(accumulate_residual_square(u128::MAX, 1), None);
    }
}
