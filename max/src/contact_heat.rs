use std::fmt;
use std::num::{NonZeroU16, NonZeroU32, NonZeroU64};

mod kernel;

const MAX_CAPACITORS: usize = 16;
const MAX_CONTACTS: usize = 64;

/// One capacitor from its contact node to the shared reference conductor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ContactCapacitor {
    /// Positive capacitance numerator, in farads over the event scale.
    pub capacitance: NonZeroU16,
    /// Signed voltage numerator relative to the shared reference, in volts over the event scale.
    pub voltage: i32,
}

/// One link between two nonreference capacitor terminals, in caller-supplied order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Contact {
    /// First capacitor index.
    pub tail: usize,
    /// Second capacitor index, distinct from `tail`.
    pub head: usize,
}

/// Evidence about the fast contact law, supplied by the model that owns the event.
#[derive(Clone, Copy, Debug)]
pub enum ContactClosingLaw<'a> {
    /// All registered contacts close together and have constant, positive relative
    /// conductances from then on. The words follow the registered contact order.
    SimultaneousConstant(&'a [NonZeroU16]),
    /// The closing dynamics are unspecified or include unresolved relative delays.
    UnresolvedTiming,
}

/// Candidate quadratic potential for the integrated heat of a particular contact.
///
/// Representability of the matrix and of the heat are separate conditions.
/// Some registered models require wider matrix words. A symmetric candidate
/// outside the solution set fails the dissipation equation.
#[derive(Clone, Copy, Debug)]
pub struct ContactHeatWitness<'a> {
    /// Square symmetric matrix in row-major capacitor order, acting on centered charges.
    pub coefficients: &'a [i64],
    /// Common denominator of the coefficients.
    pub denominator: NonZeroU64,
}

/// Exact nonnegative event heat in joules.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ContactJoules {
    numerator: u128,
    denominator: u128,
}

impl ContactJoules {
    /// Return the numerator and positive denominator in lowest terms.
    pub const fn fraction(self) -> (u128, u128) {
        (self.numerator, self.denominator)
    }

    fn reduced(numerator: u128, denominator: u128) -> Self {
        let (numerator, denominator) = kernel::reduce(numerator, denominator);
        Self {
            numerator,
            denominator,
        }
    }
}

/// Refusal to register a contact event or attribute its heat.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ContactEventError {
    /// The event has too few or too many capacitors or contacts.
    Size,
    /// A contact endpoint is out of range or the contact is a self-loop.
    Endpoints {
        /// Contact index in the declared order.
        contact: usize,
    },
    /// The contacts do not join all capacitors in one connected component.
    Disconnected,
    /// Named-contact heat requires a resolved simultaneous law.
    UnresolvedTiming,
    /// The law does not supply one relative conductance per contact.
    RateShape,
    /// The requested contact index is outside the registered contact order.
    ContactIndex,
    /// The candidate matrix does not supply one entry per ordered capacitor pair.
    WitnessShape,
    /// The candidate matrix is asymmetric at this entry.
    Asymmetry {
        /// Capacitor row.
        row: usize,
        /// Capacitor column.
        column: usize,
    },
    /// The quadratic dissipation equation fails at this entry.
    Equation {
        /// Capacitor row.
        row: usize,
        /// Capacitor column.
        column: usize,
    },
    /// The exact heat readout exceeds the supported integer arithmetic.
    Arithmetic,
}

impl fmt::Display for ContactEventError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Size => write!(
                f,
                "contact event requires 2 to {MAX_CAPACITORS} capacitors and 1 to {MAX_CONTACTS} contacts"
            ),
            Self::Endpoints { contact } => write!(f, "invalid endpoints at contact {contact}"),
            Self::Disconnected => f.write_str("contact event must join all its capacitors"),
            Self::UnresolvedTiming => f.write_str("contact closing law has unresolved timing"),
            Self::RateShape => f.write_str("contact law requires one rate word per contact"),
            Self::ContactIndex => f.write_str("marked contact is outside the registered event"),
            Self::WitnessShape => f.write_str("contact heat witness must be a square matrix"),
            Self::Asymmetry { row, column } => {
                write!(f, "contact heat witness is asymmetric at ({row}, {column})")
            }
            Self::Equation { row, column } => {
                write!(f, "contact heat equation fails at ({row}, {column})")
            }
            Self::Arithmetic => f.write_str("contact heat readout exceeds the exact word bounds"),
        }
    }
}

impl std::error::Error for ContactEventError {}

/// Ideal reset of a source-free capacitor component with one shared reference conductor.
///
/// Each capacitor has one terminal on the shared reference. Its other terminal
/// has the supplied initial voltage relative to that reference and participates
/// in the contact graph. The contacts close and relax to a common voltage with
/// no external work. Contact attribution requires a resolved fast law.
#[derive(Debug)]
pub struct CapacitorContactEvent<'a> {
    capacitors: &'a [ContactCapacitor],
    contacts: &'a [Contact],
    capacitance_denominator: NonZeroU32,
    voltage_denominator: NonZeroU32,
    total_capacity: u32,
    total_charge: i64,
    heat: ContactJoules,
}

impl<'a> CapacitorContactEvent<'a> {
    /// Register 2 to 16 capacitors and 1 to 64 contacts in one connected component.
    /// The same capacitance and voltage denominators apply to all input measurements.
    /// Parallel contacts are allowed and retain their separate indices.
    pub fn new(
        capacitors: &'a [ContactCapacitor],
        contacts: &'a [Contact],
        capacitance_denominator: NonZeroU32,
        voltage_denominator: NonZeroU32,
    ) -> Result<Self, ContactEventError> {
        if !(2..=MAX_CAPACITORS).contains(&capacitors.len())
            || !(1..=MAX_CONTACTS).contains(&contacts.len())
        {
            return Err(ContactEventError::Size);
        }
        for (contact, edge) in contacts.iter().enumerate() {
            if edge.tail >= capacitors.len()
                || edge.head >= capacitors.len()
                || edge.tail == edge.head
            {
                return Err(ContactEventError::Endpoints { contact });
            }
        }
        let mut reached = 1_u16;
        loop {
            let before = reached;
            for edge in contacts {
                let endpoints = (1_u16 << edge.tail) | (1_u16 << edge.head);
                if reached & endpoints != 0 {
                    reached |= endpoints;
                }
            }
            if reached == before {
                break;
            }
        }
        if reached.count_ones() as usize != capacitors.len() {
            return Err(ContactEventError::Disconnected);
        }

        let mut total_capacity = 0_u32;
        let mut total_charge = 0_i64;
        let mut stored = 0_i128;
        for capacitor in capacitors {
            let capacity = capacitor.capacitance.get();
            let charge = i64::from(capacity) * i64::from(capacitor.voltage);
            total_capacity += u32::from(capacity);
            total_charge += charge;
            stored += i128::from(charge) * i128::from(capacitor.voltage);
        }
        let numerator = i128::from(total_capacity) * stored - i128::from(total_charge).pow(2);
        let denominator = 2
            * u128::from(total_capacity)
            * u128::from(capacitance_denominator.get())
            * u128::from(voltage_denominator.get()).pow(2);
        let heat = ContactJoules::reduced(
            u128::try_from(numerator).map_err(|_| ContactEventError::Arithmetic)?,
            denominator,
        );
        Ok(Self {
            capacitors,
            contacts,
            capacitance_denominator,
            voltage_denominator,
            total_capacity,
            total_charge,
            heat,
        })
    }

    /// Return the common final voltage as a signed numerator and positive denominator.
    pub fn final_voltage(&self) -> (i64, u64) {
        let denominator =
            u64::from(self.total_capacity) * u64::from(self.voltage_denominator.get());
        let divisor = kernel::gcd(
            u128::from(self.total_charge.unsigned_abs()),
            u128::from(denominator),
        ) as u64;
        (self.total_charge / divisor as i64, denominator / divisor)
    }

    /// Return the exact loss of capacitor energy at the ideal reset.
    pub const fn total_heat(&self) -> ContactJoules {
        self.heat
    }

    /// Bind an explicitly simultaneous, constant law to this immutable event.
    /// Simultaneity is a property of the supplied fast model. Coalesced
    /// simulation timestamps alone provide only unresolved timing.
    pub fn prepare_heat<'event>(
        &'event self,
        law: ContactClosingLaw<'event>,
    ) -> Result<SimultaneousContactHeat<'event>, ContactEventError> {
        let ContactClosingLaw::SimultaneousConstant(rates) = law else {
            return Err(ContactEventError::UnresolvedTiming);
        };
        if rates.len() != self.contacts.len() {
            return Err(ContactEventError::RateShape);
        }
        let mut laplacian = [[0; MAX_CAPACITORS]; MAX_CAPACITORS];
        for (edge, rate) in self.contacts.iter().zip(rates) {
            let rate = i32::from(rate.get());
            laplacian[edge.tail][edge.tail] += rate;
            laplacian[edge.head][edge.head] += rate;
            laplacian[edge.tail][edge.head] -= rate;
            laplacian[edge.head][edge.tail] -= rate;
        }
        Ok(SimultaneousContactHeat {
            event: self,
            rates,
            laplacian,
        })
    }
}

/// Heat attribution for an immutable event with a declared simultaneous contact law.
#[derive(Debug)]
pub struct SimultaneousContactHeat<'a> {
    event: &'a CapacitorContactEvent<'a>,
    rates: &'a [NonZeroU16],
    laplacian: [[i32; MAX_CAPACITORS]; MAX_CAPACITORS],
}

impl SimultaneousContactHeat<'_> {
    /// Check the quadratic dissipation identity for a named contact and read its heat.
    /// Matrix symmetry is checked before any dissipation equation.
    /// A common positive rescaling of the registered rates leaves the answer unchanged.
    /// A different witness can reduce the size of intermediate heat products.
    pub fn contact_heat(
        &self,
        contact: usize,
        witness: ContactHeatWitness<'_>,
    ) -> Result<ContactJoules, ContactEventError> {
        let marked = self
            .event
            .contacts
            .get(contact)
            .ok_or(ContactEventError::ContactIndex)?;
        let capacitors = self.event.capacitors;
        let width = capacitors.len();
        if witness.coefficients.len() != width * width {
            return Err(ContactEventError::WitnessShape);
        }
        let rows = witness.coefficients.chunks_exact(width);
        for (i, row) in rows.clone().enumerate() {
            for (j, column) in rows.clone().take(i).enumerate() {
                if row[j] != column[i] {
                    return Err(ContactEventError::Asymmetry { row: i, column: j });
                }
            }
        }
        // Rate, capacitance scale, and witness scale use at most 112 bits together.
        let scale = i128::from(self.rates[contact].get())
            * i128::from(self.event.capacitance_denominator.get())
            * i128::from(witness.denominator.get());
        for (i, row) in rows.clone().enumerate() {
            for (j, column) in rows.clone().take(i + 1).enumerate() {
                let required = scale * incidence(marked, i) * incidence(marked, j);
                if !kernel::equation_matches(
                    &self.laplacian[i][..width],
                    &self.laplacian[j][..width],
                    row,
                    column,
                    capacitors[i].capacitance.get(),
                    capacitors[j].capacitance.get(),
                    required,
                ) {
                    return Err(ContactEventError::Equation { row: i, column: j });
                }
            }
        }

        let mut charges = [0; MAX_CAPACITORS];
        for (charge, cap) in charges.iter_mut().zip(capacitors) {
            let centered = i128::from(self.event.total_capacity) * i128::from(cap.voltage)
                - i128::from(self.event.total_charge);
            *charge = i128::from(cap.capacitance.get()) * centered;
        }
        let mut numerator = 0;
        for (i, row) in rows.enumerate() {
            for (j, &coefficient) in row.iter().enumerate() {
                numerator = kernel::accumulate_heat(numerator, charges[i], charges[j], coefficient)
                    .ok_or(ContactEventError::Arithmetic)?;
            }
        }
        let numerator = u128::try_from(numerator).map_err(|_| ContactEventError::Arithmetic)?;
        let charge_denominator = u128::from(self.event.total_capacity)
            * u128::from(self.event.voltage_denominator.get())
            * u128::from(self.event.capacitance_denominator.get());
        let (numerator, denominator) =
            kernel::heat_fraction(numerator, charge_denominator, witness.denominator.get())
                .ok_or(ContactEventError::Arithmetic)?;
        Ok(ContactJoules {
            numerator,
            denominator,
        })
    }
}

fn incidence(edge: &Contact, capacitor: usize) -> i128 {
    i128::from(edge.tail == capacitor) - i128::from(edge.head == capacitor)
}
