//! Named premises and grounds, each with stable printable text, and their
//! sets. A set prints in declaration order, so equal sets print alike.

use super::Authority;
use core::fmt;

/// One premise a bound rests on. None is checked by the ledger or by the
/// kernel that produced the bound: a kernel checks the form of a premise
/// word at most. [`Premise::name`] is the printed label,
/// [`Premise::statement`] the premise itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Premise {
    /// The weak equation in the Piola variable is the physical drift problem.
    Piola,
    /// The actual solution is a weak solution of the closed problem.
    WeakSolution,
    /// The paired added-mass problem has a solution, the actual one.
    PairedSolution,
    /// The drift profile is self-similar on every radius cell.
    Slice,
    /// The basis's shear word is the drag law's at the closure's wind.
    DragLaw,
    /// The perturbation's viscosity is molecular.
    MolecularViscosity,
    /// The air's added mass is `rho_a / q` on every mode.
    AddedMass,
    /// The law's coefficients are constant over each cell.
    ConstantCoefficients,
    /// Lean `StepProfilePremise`, on the sharp cells `CellProfilePremise`.
    StepProfile,
    /// The drift coefficients are those of the laminar step profile.
    StepCoefficients,
    /// The stress is a nonnegative history of the named class.
    StressHistory,
    /// The history's moment word bounds the profile moment.
    HistoryMoment,
    /// The diffusivity lies in a sourced box, uniform in depth.
    DiffusivityBox,
    /// The post-transition layer inherits the laminar state.
    InheritedState,
    /// No unresolved turbulent stress acts on the perturbation.
    UnresolvedStress,
    /// Measured profile words are per-cell suprema with envelopes.
    ProfileEnvelope,
    /// The basis's pi words enclose pi.
    PiWords,
    /// The caller's layer words bound the profile functionals.
    LayerWords,
    /// The caller's declared layers bound the difference of the true drift
    /// and the surrogate, and the true surface speed.
    DeclaredLayer,
    /// The caller's allowance words bound the drift allowance they assume.
    AssumedAllowance,
    /// The caller's remainder words bound the projection mismatch.
    ProjectionRemainder,
    /// The response corners bound the law's response.
    ResponseCorners,
    /// The allowance words bound the reference's normal-load defect.
    NormalDefect,
    /// The external words are the true prescribed normal load.
    ExternalLoad,
    /// The admitted law lies within the reference law's spreads.
    LawSpreads,
    /// The residual words bound every defect the allowance omits.
    OmittedDefect,
    /// The prior bounds the joint error root at the window's start.
    CellEntry,
    /// The stored prior bounds the stored root at the window's start.
    StoredEntry,
    /// The actual solution starts at the reference's source state.
    ExactStart,
    /// The joint error root at `t = 0` is at most the entry discrepancy.
    HistoryEntry,
    /// Per-mode strong regularity of the continuum solution.
    Regularity,
    /// The continuum starts at rest.
    RestStart,
    /// The continuum's initial state error is at most the supplied radius.
    SuppliedState,
    /// The continuum's initial rate error is at most the supplied radius.
    SuppliedRate,
    /// Held-out and fresh starts are IID draws of one population.
    IidStarts,
    /// Each held-out integral word bounds its measured residual.
    IntegralWords,
    /// Each held-out start scores its three wind speeds jointly.
    TripletScore,
}

impl Premise {
    /// Every premise, in declaration order.
    pub const ALL: [Self; 37] = [
        Self::Piola,
        Self::WeakSolution,
        Self::PairedSolution,
        Self::Slice,
        Self::DragLaw,
        Self::MolecularViscosity,
        Self::AddedMass,
        Self::ConstantCoefficients,
        Self::StepProfile,
        Self::StepCoefficients,
        Self::StressHistory,
        Self::HistoryMoment,
        Self::DiffusivityBox,
        Self::InheritedState,
        Self::UnresolvedStress,
        Self::ProfileEnvelope,
        Self::PiWords,
        Self::LayerWords,
        Self::DeclaredLayer,
        Self::AssumedAllowance,
        Self::ProjectionRemainder,
        Self::ResponseCorners,
        Self::NormalDefect,
        Self::ExternalLoad,
        Self::LawSpreads,
        Self::OmittedDefect,
        Self::CellEntry,
        Self::StoredEntry,
        Self::ExactStart,
        Self::HistoryEntry,
        Self::Regularity,
        Self::RestStart,
        Self::SuppliedState,
        Self::SuppliedRate,
        Self::IidStarts,
        Self::IntegralWords,
        Self::TripletScore,
    ];

    /// The printed label.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Piola => "Piola denotation",
            Self::WeakSolution => "weak solution",
            Self::PairedSolution => "paired added-mass solution",
            Self::Slice => "self-similar slice",
            Self::DragLaw => "drag law",
            Self::MolecularViscosity => "molecular perturbation viscosity",
            Self::AddedMass => "added mass rho_a/q",
            Self::ConstantCoefficients => "time-invariant coefficients",
            Self::StepProfile => "step profile",
            Self::StepCoefficients => "step coefficients",
            Self::StressHistory => "stress history",
            Self::HistoryMoment => "history moment",
            Self::DiffusivityBox => "diffusivity box",
            Self::InheritedState => "inherited state",
            Self::UnresolvedStress => "no unresolved stress",
            Self::ProfileEnvelope => "profile envelope",
            Self::PiWords => "pi words",
            Self::LayerWords => "layer words",
            Self::DeclaredLayer => "declared layer",
            Self::AssumedAllowance => "assumed drift allowance",
            Self::ProjectionRemainder => "projection remainder",
            Self::ResponseCorners => "response corners",
            Self::NormalDefect => "normal-load defect",
            Self::ExternalLoad => "external load",
            Self::LawSpreads => "law spreads",
            Self::OmittedDefect => "omitted defect",
            Self::CellEntry => "cell entry",
            Self::StoredEntry => "stored entry",
            Self::ExactStart => "exact start",
            Self::HistoryEntry => "history entry",
            Self::Regularity => "strong regularity",
            Self::RestStart => "rest start",
            Self::SuppliedState => "supplied state radius",
            Self::SuppliedRate => "supplied rate radius",
            Self::IidStarts => "IID starts",
            Self::IntegralWords => "integral words",
            Self::TripletScore => "triplet score",
        }
    }

    /// The premise, with the Lean hypothesis it stands for where one does.
    pub const fn statement(self) -> &'static str {
        match self {
            Self::Piola => {
                "the weak equation in the Piola variable is the physical drift problem: \
                 denotation, phase convention, coefficient formulas and slab profile"
            }
            Self::WeakSolution => {
                "the actual solution is a weak solution of the closed slab problem on the \
                 window, with its state-dependent load, continuous in the energy space"
            }
            Self::PairedSolution => {
                "the paired added-mass problem of the three-term air law has a solution, \
                 and it is the actual one"
            }
            Self::Slice => {
                "the drift profile is self-similar on every radius cell (Lean SharpSlice)"
            }
            Self::DragLaw => {
                "the basis's shear word bounds tau/mu of the laminar step of the drag law at \
                 the closure's U10, with c_tr = 2, along the wind axis"
            }
            Self::MolecularViscosity => {
                "the viscosity of the perturbation is molecular; an eddy viscosity enters the \
                 base state only"
            }
            Self::AddedMass => "the air's added mass is rho_a/q on every mode",
            Self::ConstantCoefficients => {
                "the law's coefficients Hc, G, beta and Gam are constant over each cell, and \
                 rho_a over the history"
            }
            Self::StepProfile => {
                "Lean StepProfilePremise, on the sharp cells CellProfilePremise: the erfc \
                 moments, profile integrals and power-sum majorants of the step layer on every \
                 cell"
            }
            Self::StepCoefficients => {
                "the drift coefficients of every along-wind mode are the model coefficients of \
                 the laminar step profile at the basis's shear word, at almost every time of \
                 every sharp cell (Lean profile of route_step_checked_height_bound)"
            }
            Self::StressHistory => {
                "the interfacial stress is a nonnegative history of the named class, its impulse \
                 word above the integrated stress"
            }
            Self::HistoryMoment => {
                "the history's moment word bounds the profile moment: M <= Q^2/pi for a laminar \
                 heat-kernel superposition"
            }
            Self::DiffusivityBox => {
                "the diffusivity is uniform in depth and lies in a sourced box [nu, r+ nu] \
                 (modelled)"
            }
            Self::InheritedState => {
                "the post-transition layer starts from the laminar state at the transition \
                 (modelled)"
            }
            Self::UnresolvedStress => {
                "no unresolved wave-turbulence stress acts on the perturbation; unbounded at R3"
            }
            Self::ProfileEnvelope => {
                "the measured profile words are per-cell suprema with derivative and tail \
                 envelopes from the same start population"
            }
            Self::PiWords => "the basis's pi words enclose pi",
            Self::LayerWords => {
                "the caller's layer words bound the profile functionals of every along-wind \
                 mode on every radius cell (Lean PhysicalLayerAt, LayerAt)"
            }
            Self::DeclaredLayer => {
                "the caller's difference-layer words bound the physical difference of the true \
                 drift coefficients and the stepper's surrogate, and its surface words bound the \
                 true surface speed, on every time of each declared radius step (Lean \
                 layerAt_model, surfaceWord of cellTraction_le_of_rows)"
            }
            Self::AssumedAllowance => {
                "the caller's allowance words bound the drift allowance of each step that \
                 assumed them (Lean allowed, hBa)"
            }
            Self::ProjectionRemainder => {
                "the caller's remainder words bound the surrogate's projection mismatch on \
                 every step (Lean projection of cellMismatch_le_of_rows)"
            }
            Self::ResponseCorners => {
                "each corner's response word bounds the law's response over the cell, \
                 sqrt(Hc^2 + G^2) or on the stored route sqrt((Hc - Hs)^2 + G^2), and its \
                 velocity word lies below beta"
            }
            Self::NormalDefect => {
                "the reference's normal-load defect against the law is continuous and the \
                 allowance words bound it over the cell (Lean continuousN, allowed, \
                 allowanceBound)"
            }
            Self::ExternalLoad => {
                "the external words are the true prescribed normal load of the cell, affine \
                 between its endpoints"
            }
            Self::LawSpreads => {
                "every admitted (Hc, G) and Gam lies within the spreads of the reference law, \
                 which has no velocity coefficient"
            }
            Self::OmittedDefect => {
                "the residual words bound every defect the allowance omits, -beta v on the \
                 reference among them"
            }
            Self::CellEntry => "the prior words bound the joint error root at the window's start",
            Self::StoredEntry => {
                "the prior stored radius bounds the stored joint root at the window's start"
            }
            Self::ExactStart => "the actual solution starts at the reference's source state",
            Self::HistoryEntry => {
                "the joint error root at t = 0 is at most the entry premise's discrepancy word"
            }
            Self::Regularity => {
                "per-mode strong form of the continuum solution: W in H^2, and the rate in \
                 the energy space where a rate radius is used"
            }
            Self::RestStart => "the continuum starts at rest",
            Self::SuppliedState => {
                "the continuum's initial state error root is at most the supplied radius"
            }
            Self::SuppliedRate => {
                "the continuum's initial rate error root is at most the supplied radius"
            }
            Self::IidStarts => {
                "the held-out starts and a fresh start are IID draws of one population given \
                 the frozen design: fitting starts, scales, wave-number words, score"
            }
            Self::IntegralWords => {
                "each held-out integral word bounds the time integral of its measured modal \
                 residual norm"
            }
            Self::TripletScore => {
                "each held-out start scores its three wind speeds jointly: its cells are its \
                 runs at the three speeds, in order, one third each"
            }
        }
    }

    const fn bit(self) -> u64 {
        1 << self as u8
    }
}

impl fmt::Display for Premise {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// A set of premises; combinations take the union.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Premises(u64);

impl Premises {
    pub const NONE: Self = Self(0);

    pub(super) const fn of(premises: &[Premise]) -> Self {
        let mut bits = 0;
        let mut index = 0;
        while index < premises.len() {
            bits |= premises[index].bit();
            index += 1;
        }
        Self(bits)
    }

    pub(super) const fn with(self, premise: Premise) -> Self {
        Self(self.0 | premise.bit())
    }

    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// The premises of `self` that `other` does not hold.
    pub(super) const fn without(self, other: Self) -> Self {
        Self(self.0 & !other.0)
    }

    pub const fn contains(self, premise: Premise) -> bool {
        self.0 & premise.bit() != 0
    }

    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// In declaration order.
    pub fn iter(self) -> impl Iterator<Item = Premise> {
        Premise::ALL.into_iter().filter(move |p| self.contains(*p))
    }
}

impl fmt::Display for Premises {
    /// The names joined by `"; "`, or `none`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_empty() {
            return f.write_str("none");
        }
        for (index, premise) in self.iter().enumerate() {
            if index > 0 {
                f.write_str("; ")?;
            }
            f.write_str(premise.name())?;
        }
        Ok(())
    }
}

/// What establishes a bound, with the authority it carries: an extraction
/// contact theorem (the Lean theorem holds of the extracted kernel), a
/// Lean theorem stating what a kernel's acceptance means (the kernel is
/// not extracted, so the theorem is the meaning, not the authority), or a
/// written derivation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Ground {
    /// Lean `PortProducer.port_cell_successful`, contact of the extracted
    /// port radius kernel and the cell call, on the source the port lane's
    /// capture records (its README lists the source refreshes since).
    PortCellSuccessful,
    /// Lean `MassWindEnvelope.mass_wind_outward_cell_bound` with
    /// `mass_readout`: the stored step and readout.
    MassWindCell,
    /// Lean `DriftFamilyRoutes.route_height_bound`: some step's allowance
    /// assumed, on any route.
    RouteHeight,
    /// Lean `DriftFamilyHeight.family_checked_height_bound` over
    /// `DriftFamilyRoutes.portFamily_of_route`: every step's allowance
    /// checked, on assumed layer words, on any route.
    FamilyCheckedHeight,
    /// Lean `DriftFamilyRoutes.route_step_checked_height_bound`: every
    /// step's allowance checked on step layers, on any route.
    RouteStepCheckedHeight,
    /// Lean `DriftFamilyHeight.family_declared_height_bound` over
    /// `DriftFamilyRoutes.portFamily_of_route`: a declared load, on any
    /// route.
    FamilyDeclaredHeight,
    /// The written continuum linear-slab tube derivation (not mechanised in Lean).
    TubeDerivation,
}

impl Ground {
    const ALL: [Self; 7] = [
        Self::PortCellSuccessful,
        Self::MassWindCell,
        Self::RouteHeight,
        Self::FamilyCheckedHeight,
        Self::RouteStepCheckedHeight,
        Self::FamilyDeclaredHeight,
        Self::TubeDerivation,
    ];

    /// Lean theorem for a contact theorem, certified computation otherwise.
    pub const fn authority(self) -> Authority {
        match self {
            Self::PortCellSuccessful => Authority::LeanTheorem,
            Self::MassWindCell
            | Self::RouteHeight
            | Self::FamilyCheckedHeight
            | Self::RouteStepCheckedHeight
            | Self::FamilyDeclaredHeight
            | Self::TubeDerivation => Authority::CertifiedComputation,
        }
    }

    /// The printed text: the kind of ground and its source.
    pub const fn name(self) -> &'static str {
        match self {
            Self::PortCellSuccessful => "contact PortProducer.port_cell_successful",
            Self::MassWindCell => {
                "meaning MassWindEnvelope.mass_wind_outward_cell_bound, mass_readout"
            }
            Self::RouteHeight => "meaning DriftFamilyRoutes.route_height_bound",
            Self::FamilyCheckedHeight => {
                "meaning DriftFamilyHeight.family_checked_height_bound over \
                 DriftFamilyRoutes.portFamily_of_route"
            }
            Self::RouteStepCheckedHeight => {
                "meaning DriftFamilyRoutes.route_step_checked_height_bound"
            }
            Self::FamilyDeclaredHeight => {
                "meaning DriftFamilyHeight.family_declared_height_bound over \
                 DriftFamilyRoutes.portFamily_of_route"
            }
            Self::TubeDerivation => "written continuum linear-slab tube derivation",
        }
    }

    const fn bit(self) -> u8 {
        1 << self as u8
    }
}

impl fmt::Display for Ground {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// A set of grounds; a sum takes the union.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Grounds(u8);

impl Grounds {
    pub(super) const fn of(ground: Ground) -> Self {
        Self(ground.bit())
    }

    pub(super) const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    pub const fn contains(self, ground: Ground) -> bool {
        self.0 & ground.bit() != 0
    }

    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// In declaration order.
    pub fn iter(self) -> impl Iterator<Item = Ground> {
        Ground::ALL.into_iter().filter(move |g| self.contains(*g))
    }
}

impl fmt::Display for Grounds {
    /// The names joined by `", "`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (index, ground) in self.iter().enumerate() {
            if index > 0 {
                f.write_str(", ")?;
            }
            f.write_str(ground.name())?;
        }
        Ok(())
    }
}
