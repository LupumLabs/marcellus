//! Sealed authoritative premise wrappers for [`BranchVerifier`].
//!
//! [`BranchVerifier`] accepts plain-data evidence structs (`SlabEvidence`,
//! `QuadraticSlabEvidence`, `PointAttachmentEvidence`, `PointWorkEvidence`,
//! `FoldObstructionEvidence`) whose fields are public and therefore constructible
//! by any caller. This module enforces premise provenance through Rust types:
//!
//! - [`PremiseChannel`] is a non-`Clone`, non-`Copy` capability handle minted via a
//!   single auditable constructor [`PremiseChannel::open_trusted`] and permanently
//!   bound to one process-unique [`AuthorityId`], one [`BranchSubject`], and one
//!   [`BranchScale`].
//! - Only a [`PremiseChannel`] holder can mint [`AuthoritativeAnchor`] and
//!   [`SealedPremise<P>`] values; neither type exposes public fields or `From<P>`.
//! - [`AuthoritativeBranchVerifier`] accepts only sealed premises from the same
//!   [`AuthorityId`] as its anchor, fails closed with
//!   [`AuthoritativeBranchError::AuthorityMismatch`] on any cross-channel mix-up
//!   without mutating state, delegates every scalar contraction, seam-gluing,
//!   fold-bracket, and zero-Hall inequality to [`BranchVerifier`], and returns
//!   private-field authoritative receipts and readouts tagged with that authority.
//!
//! # Trust boundary
//!
//! Opening a [`PremiseChannel`] via [`PremiseChannel::open_trusted`] is the sole
//! trust boundary for mathematical premises that lie outside `BranchVerifier`'s
//! scalar inequalities (such as within-slab center-curve continuity, chart lift
//! constants, and uniform derivative caps). Callers must obtain those premises
//! from an independently verified producer before sealing them, and consumers
//! accepting standalone authoritative receipts or readouts must verify their
//! [`AuthorityId`] against the trusted channel that issued them.

use std::{
    error::Error,
    fmt,
    num::{NonZeroU64, NonZeroU128},
    sync::atomic::{AtomicU64, Ordering},
};

use super::{
    AttachedPointReceipt, BranchError, BranchScale, BranchSubject, BranchVerifier, CenterId,
    FoldObstructionEvidence, FoldReceipt, MarginPolicy, PointAttachmentEvidence, PointWorkEvidence,
    QuadraticSlabEvidence, QueryDisposition, ReadoutInterval, SlabEvidence, SlabReceipt, SubjectId,
};

static NEXT_AUTHORITY_ID: AtomicU64 = AtomicU64::new(1);

fn allocate_authority_id(counter: &AtomicU64) -> Result<AuthorityId, AuthoritativeBranchError> {
    let mut current = counter.load(Ordering::Relaxed);
    let raw = loop {
        let next = if current > 0 {
            current
                .checked_add(1)
                .ok_or(AuthoritativeBranchError::ChannelIdExhausted)?
        } else {
            return Err(AuthoritativeBranchError::ChannelIdExhausted);
        };
        match counter.compare_exchange_weak(current, next, Ordering::Relaxed, Ordering::Relaxed) {
            Ok(prev) => break prev,
            Err(observed) => current = observed,
        }
    };
    let id = NonZeroU64::new(raw).ok_or(AuthoritativeBranchError::ChannelIdExhausted)?;
    Ok(AuthorityId(id))
}

/// Process-unique opaque identifier of one [`PremiseChannel`].
///
/// Two distinct channels always receive distinct `AuthorityId`s even when they
/// describe the same [`BranchSubject`] and [`BranchScale`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AuthorityId(NonZeroU64);

impl AuthorityId {
    /// Numeric value of this process-unique authority identifier for logging or auditing.
    pub const fn raw(self) -> u64 {
        self.0.get()
    }
}

/// Why an authoritative premise attestation or branch verification step was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum AuthoritativeBranchError {
    /// The process-wide authority counter reached saturation and no fresh channel can be opened.
    ChannelIdExhausted,
    /// A sealed premise or receipt came from a different [`PremiseChannel`] than the verifier.
    AuthorityMismatch {
        /// Authority bound to the verifier's anchor.
        expected: AuthorityId,
        /// Authority stamped on the rejected premise or receipt.
        actual: AuthorityId,
    },
    /// The underlying exact scalar, seam, fold, or readout check failed.
    Branch(BranchError),
}

impl From<BranchError> for AuthoritativeBranchError {
    fn from(error: BranchError) -> Self {
        Self::Branch(error)
    }
}

impl fmt::Display for AuthoritativeBranchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::ChannelIdExhausted => f.write_str("authoritative premise channel IDs exhausted"),
            Self::AuthorityMismatch { expected, actual } => write!(
                f,
                "premise authority {} does not match verifier authority {}",
                actual.raw(),
                expected.raw()
            ),
            Self::Branch(error) => fmt::Display::fmt(&error, f),
        }
    }
}

impl Error for AuthoritativeBranchError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Branch(error) => Some(error),
            _ => None,
        }
    }
}

/// Sealed, channel-bound evidence payload that can only be minted by a [`PremiseChannel`].
///
/// The wrapped payload can be inspected via [`Self::payload`], but cannot be mutated or
/// forged without holding the originating [`PremiseChannel`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SealedPremise<P> {
    authority: AuthorityId,
    payload: P,
}

impl<P> SealedPremise<P> {
    /// Authority of the [`PremiseChannel`] that attested this premise.
    pub const fn authority(&self) -> AuthorityId {
        self.authority
    }

    /// Borrow the attested inner evidence payload for inspection or auditing.
    pub const fn payload(&self) -> &P {
        &self.payload
    }
}

/// Sealed anchor premise minted by a [`PremiseChannel`] to initialize an
/// [`AuthoritativeBranchVerifier`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AuthoritativeAnchor {
    authority: AuthorityId,
    subject: BranchSubject,
    scale: BranchScale,
    anchor_center: CenterId,
    anchor_error_num: u128,
    anchor_radius_num: NonZeroU128,
}

impl AuthoritativeAnchor {
    /// Authority of the [`PremiseChannel`] that attested this anchor.
    pub const fn authority(&self) -> AuthorityId {
        self.authority
    }

    /// Full physical subject declaration bound to this anchor.
    pub const fn subject_declaration(&self) -> BranchSubject {
        self.subject
    }

    /// Exact scales bound to this anchor.
    pub const fn scale(&self) -> BranchScale {
        self.scale
    }

    /// Initial chart center digest at `h = 0`.
    pub const fn anchor_center(&self) -> CenterId {
        self.anchor_center
    }

    /// Certified initial coordinate error bound at `h = 0`.
    pub const fn anchor_error_num(&self) -> u128 {
        self.anchor_error_num
    }

    /// Certified initial uniqueness radius at `h = 0`.
    pub const fn anchor_radius_num(&self) -> NonZeroU128 {
        self.anchor_radius_num
    }
}

/// Non-clonable trust-boundary capability for attesting verified premises for one
/// `(BranchSubject, BranchScale)` continuation chain.
///
/// Callers should create this capability only at the boundary where external
/// mathematical premises are independently verified.
#[derive(Debug)]
pub struct PremiseChannel {
    authority: AuthorityId,
    subject: BranchSubject,
    scale: BranchScale,
}

impl PremiseChannel {
    /// Open a new trusted premise attestation channel for one immutable `(subject, scale)`.
    ///
    /// Trust obligation: the holder of the returned `PremiseChannel` is responsible for
    /// ensuring every premise sealed through its `attest_*` methods satisfies the
    /// mathematical hypotheses documented on the corresponding evidence struct.
    pub fn open_trusted(
        subject: BranchSubject,
        scale: BranchScale,
    ) -> Result<Self, AuthoritativeBranchError> {
        let authority = allocate_authority_id(&NEXT_AUTHORITY_ID)?;
        Ok(Self {
            authority,
            subject,
            scale,
        })
    }

    /// Process-unique identifier stamped onto every premise sealed by this channel.
    pub const fn authority(&self) -> AuthorityId {
        self.authority
    }

    /// Full physical subject declaration bound to this channel.
    pub const fn subject_declaration(&self) -> BranchSubject {
        self.subject
    }

    /// Exact scales bound to this channel.
    pub const fn scale(&self) -> BranchScale {
        self.scale
    }

    fn check_subject_and_scale(
        &self,
        subject: SubjectId,
        scale: BranchScale,
    ) -> Result<(), AuthoritativeBranchError> {
        if subject != self.subject.id {
            return Err(BranchError::SubjectMismatch {
                expected: self.subject.id,
                actual: subject,
            }
            .into());
        }
        if scale != self.scale {
            return Err(BranchError::ScaleMismatch {
                expected: self.scale,
                actual: scale,
            }
            .into());
        }
        Ok(())
    }

    /// Seal an attested anchor premise at `h = 0`.
    ///
    /// Trust obligation: sealing records channel provenance only and does not establish the
    /// physical initial-state binding. Following [`BranchVerifier::anchor`], write `P` for
    /// the chart lift bound to `subject` and `scale`, so the initial physical fluctuation `z_0`
    /// has regular chart coordinate `x_0 = P^{-1} z_0`. Before calling this method, the channel
    /// holder must independently verify that `anchor_center` identifies the initial chart center
    /// `c_0`, `anchor_error_num` bounds `scale.coord_den * |c_0 - P^{-1} z_0|_X` in the regular
    /// chart norm `|.|_X`, and `anchor_radius_num` is the certified anchor uniqueness radius in
    /// the same `scale.coord_den` units.
    pub const fn attest_anchor(
        &self,
        anchor_center: CenterId,
        anchor_error_num: u128,
        anchor_radius_num: NonZeroU128,
    ) -> AuthoritativeAnchor {
        AuthoritativeAnchor {
            authority: self.authority,
            subject: self.subject,
            scale: self.scale,
            anchor_center,
            anchor_error_num,
            anchor_radius_num,
        }
    }

    /// Seal an attested linear contraction slab after checking subject and scale binding.
    pub fn attest_slab(
        &self,
        evidence: SlabEvidence,
    ) -> Result<SealedPremise<SlabEvidence>, AuthoritativeBranchError> {
        self.check_subject_and_scale(evidence.subject, evidence.scale)?;
        Ok(SealedPremise {
            authority: self.authority,
            payload: evidence,
        })
    }

    /// Seal an attested quadratic radii-polynomial slab after checking subject and scale binding.
    pub fn attest_quadratic_slab(
        &self,
        evidence: QuadraticSlabEvidence,
    ) -> Result<SealedPremise<QuadraticSlabEvidence>, AuthoritativeBranchError> {
        self.check_subject_and_scale(evidence.subject, evidence.scale)?;
        Ok(SealedPremise {
            authority: self.authority,
            payload: evidence,
        })
    }

    /// Seal an attested pointwise frontier attachment after checking subject and scale binding.
    pub fn attest_point_attachment(
        &self,
        evidence: PointAttachmentEvidence,
    ) -> Result<SealedPremise<PointAttachmentEvidence>, AuthoritativeBranchError> {
        self.check_subject_and_scale(evidence.subject, evidence.scale)?;
        Ok(SealedPremise {
            authority: self.authority,
            payload: evidence,
        })
    }

    /// Seal an attested direct signed guide-work bound after checking full subject declaration
    /// (including `hall_coeff_sup`) and scale binding.
    ///
    /// Trust obligation: following [`PointWorkEvidence`], `work_center`, `slope_bound`, and
    /// `quad_bound` must bound the unscaled functional `<E_k(g + P x), g>` around `point_center`
    /// in regular chart coordinates; [`AuthoritativeBranchVerifier`] applies the `2 h` step factor
    /// exactly once when forming [`AuthoritativeReadout`]. Interpreting the resulting scaled guide
    /// work `2 h <E_k(g + P x), g>` as periodic fluctuation helicity change additionally requires
    /// independently established exact zero discrete divergence of the initial field.
    pub fn attest_point_work(
        &self,
        evidence: PointWorkEvidence,
    ) -> Result<SealedPremise<PointWorkEvidence>, AuthoritativeBranchError> {
        self.check_subject_and_scale(evidence.subject.id, evidence.scale)?;
        if evidence.subject.hall_coeff_sup != self.subject.hall_coeff_sup {
            return Err(BranchError::HallCoeffMismatch {
                expected: self.subject.hall_coeff_sup,
                actual: evidence.subject.hall_coeff_sup,
            }
            .into());
        }
        Ok(SealedPremise {
            authority: self.authority,
            payload: evidence,
        })
    }

    /// Seal an attested transverse simple-fold obstruction after checking subject and scale binding.
    pub fn attest_fold(
        &self,
        evidence: FoldObstructionEvidence,
    ) -> Result<SealedPremise<FoldObstructionEvidence>, AuthoritativeBranchError> {
        self.check_subject_and_scale(evidence.subject, evidence.scale)?;
        Ok(SealedPremise {
            authority: self.authority,
            payload: evidence,
        })
    }
}

/// Sealed slab receipt produced only by [`AuthoritativeBranchVerifier`].
///
/// Pairs the accepted slab error bounds with the exact `frontier_center` they certify so
/// two continuations from the same channel reaching the same tick with different centers
/// cannot be conflated. Consumers accepting a standalone receipt must verify
/// [`Self::authority`] against an independently trusted [`PremiseChannel::authority`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AuthoritativeSlabReceipt {
    authority: AuthorityId,
    policy: MarginPolicy,
    frontier_center: CenterId,
    receipt: SlabReceipt,
}

impl AuthoritativeSlabReceipt {
    /// Authority bound to the verifier that issued this receipt.
    pub const fn authority(&self) -> AuthorityId {
        self.authority
    }

    /// Margin policy enforced by the certifying verifier.
    pub const fn policy(&self) -> MarginPolicy {
        self.policy
    }

    /// Frontier center digest paired with this slab's midpoint and endpoint error bounds.
    pub const fn frontier_center(&self) -> CenterId {
        self.frontier_center
    }

    /// Underlying scalar slab summary.
    pub const fn receipt(&self) -> SlabReceipt {
        self.receipt
    }
}

/// Sealed pointwise frontier attachment receipt produced only by [`AuthoritativeBranchVerifier`].
///
/// Consumers accepting a standalone receipt must verify [`Self::authority`] against an
/// independently trusted [`PremiseChannel::authority`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AuthoritativeAttachedPointReceipt {
    authority: AuthorityId,
    receipt: AttachedPointReceipt,
}

impl AuthoritativeAttachedPointReceipt {
    /// Authority bound to the verifier that issued this receipt.
    pub const fn authority(&self) -> AuthorityId {
        self.authority
    }

    /// Underlying attached point receipt.
    pub const fn receipt(&self) -> AttachedPointReceipt {
        self.receipt
    }
}

/// Sealed simple-fold obstruction receipt produced only by [`AuthoritativeBranchVerifier`].
///
/// Consumers accepting a standalone receipt must verify [`Self::authority`] against an
/// independently trusted [`PremiseChannel::authority`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AuthoritativeFoldReceipt {
    authority: AuthorityId,
    policy: MarginPolicy,
    receipt: FoldReceipt,
}

impl AuthoritativeFoldReceipt {
    /// Authority bound to the verifier that issued this receipt.
    pub const fn authority(&self) -> AuthorityId {
        self.authority
    }

    /// Margin policy enforced by the certifying verifier.
    pub const fn policy(&self) -> MarginPolicy {
        self.policy
    }

    /// Underlying scalar fold summary.
    pub const fn receipt(&self) -> FoldReceipt {
        self.receipt
    }
}

/// Sealed conditional signed guide-work readout produced only by [`AuthoritativeBranchVerifier`].
///
/// Encloses `2 h <E_k(g + P x), g>` at the certified exact branch endpoint conditional on the
/// channel's attested premises. Interpreting this signed guide work as a periodic fluctuation
/// helicity change additionally requires independently established exact zero discrete divergence
/// of the initial field. Consumers accepting a standalone readout must verify [`Self::authority`]
/// against an independently trusted [`PremiseChannel::authority`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AuthoritativeReadout {
    authority: AuthorityId,
    subject: BranchSubject,
    scale: BranchScale,
    policy: MarginPolicy,
    tick: u64,
    center: CenterId,
    interval: ReadoutInterval,
}

impl AuthoritativeReadout {
    /// Authority bound to the verifier that certified this readout.
    pub const fn authority(&self) -> AuthorityId {
        self.authority
    }

    /// Full physical subject declaration bound to this readout.
    pub const fn subject_declaration(&self) -> BranchSubject {
        self.subject
    }

    /// Exact scales bound to this readout.
    pub const fn scale(&self) -> BranchScale {
        self.scale
    }

    /// Margin policy enforced by the certifying verifier.
    pub const fn policy(&self) -> MarginPolicy {
        self.policy
    }

    /// Certified step tick at which this readout holds.
    pub const fn tick(&self) -> u64 {
        self.tick
    }

    /// Chart center digest at which guide work was enclosed.
    pub const fn center(&self) -> CenterId {
        self.center
    }

    /// Outward conditional signed guide-work interval and sign classification.
    pub const fn interval(&self) -> ReadoutInterval {
        self.interval
    }
}

/// Provenance-enforcing wrapper around [`BranchVerifier`] that accepts only
/// channel-sealed premises minted by the same [`PremiseChannel`] as its anchor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AuthoritativeBranchVerifier {
    authority: AuthorityId,
    verifier: BranchVerifier,
}

impl AuthoritativeBranchVerifier {
    /// Anchor a new authoritative continuation verifier from a channel-sealed anchor.
    pub fn anchor(
        anchor: AuthoritativeAnchor,
        policy: MarginPolicy,
    ) -> Result<Self, AuthoritativeBranchError> {
        let verifier = BranchVerifier::anchor(
            anchor.subject,
            anchor.scale,
            policy,
            anchor.anchor_center,
            anchor.anchor_error_num,
            anchor.anchor_radius_num,
        )?;
        Ok(Self {
            authority: anchor.authority,
            verifier,
        })
    }

    /// Authority identifier of the [`PremiseChannel`] bound to this verifier.
    pub const fn authority(&self) -> AuthorityId {
        self.authority
    }

    /// Margin policy enforced by this verifier.
    pub const fn policy(&self) -> MarginPolicy {
        self.verifier.policy
    }

    /// Borrow the underlying [`BranchVerifier`] for read-only inspection.
    pub const fn inner(&self) -> &BranchVerifier {
        &self.verifier
    }

    /// Attached authoritative fold receipt, if one has been certified.
    pub const fn attached_fold(&self) -> Option<AuthoritativeFoldReceipt> {
        match self.verifier.attached_fold() {
            Some(receipt) => Some(AuthoritativeFoldReceipt {
                authority: self.authority,
                policy: self.verifier.policy,
                receipt,
            }),
            None => None,
        }
    }

    fn check_authority(&self, actual: AuthorityId) -> Result<(), AuthoritativeBranchError> {
        if actual != self.authority {
            return Err(AuthoritativeBranchError::AuthorityMismatch {
                expected: self.authority,
                actual,
            });
        }
        Ok(())
    }

    /// Verify and advance the regular prefix across one sealed linear contraction slab.
    ///
    /// On error (including authority mismatch), the verifier state is unchanged.
    pub fn push_slab(
        &mut self,
        premise: SealedPremise<SlabEvidence>,
    ) -> Result<AuthoritativeSlabReceipt, AuthoritativeBranchError> {
        self.check_authority(premise.authority)?;
        let receipt = self.verifier.push_slab(premise.payload)?;
        Ok(AuthoritativeSlabReceipt {
            authority: self.authority,
            policy: self.verifier.policy,
            frontier_center: self.verifier.frontier_center(),
            receipt,
        })
    }

    /// Verify and advance the regular prefix across one sealed quadratic radii-polynomial slab.
    ///
    /// On error (including authority mismatch), the verifier state is unchanged.
    pub fn push_quadratic_slab(
        &mut self,
        premise: SealedPremise<QuadraticSlabEvidence>,
    ) -> Result<AuthoritativeSlabReceipt, AuthoritativeBranchError> {
        self.check_authority(premise.authority)?;
        let receipt = self.verifier.push_quadratic_slab(premise.payload)?;
        Ok(AuthoritativeSlabReceipt {
            authority: self.authority,
            policy: self.verifier.policy,
            frontier_center: self.verifier.frontier_center(),
            receipt,
        })
    }

    /// Attach a sealed high-precision pointwise enclosure to the current certified frontier.
    pub fn attach_frontier_point(
        &self,
        premise: SealedPremise<PointAttachmentEvidence>,
    ) -> Result<AuthoritativeAttachedPointReceipt, AuthoritativeBranchError> {
        self.check_authority(premise.authority)?;
        let receipt = self.verifier.attach_frontier_point(premise.payload)?;
        Ok(AuthoritativeAttachedPointReceipt {
            authority: self.authority,
            receipt,
        })
    }

    /// Enclose conditional signed guide work `2 h <E_k(g + P x), g>` for the exact branch
    /// endpoint at an authoritative attached point.
    ///
    /// Requires both `attached` and `work` to carry this verifier's [`AuthorityId`], in addition
    /// to all subject, scale, policy-strength, center, tick, and slab-count checks. Interpreting
    /// the returned guide-work interval as periodic fluctuation helicity change additionally
    /// requires independently established exact zero discrete divergence of the initial field.
    pub fn enclose_attached_point_readout(
        &self,
        attached: &AuthoritativeAttachedPointReceipt,
        work: SealedPremise<PointWorkEvidence>,
    ) -> Result<AuthoritativeReadout, AuthoritativeBranchError> {
        self.check_authority(attached.authority)?;
        self.check_authority(work.authority)?;
        let interval = self
            .verifier
            .enclose_attached_point_readout(&attached.receipt, work.payload)?;
        Ok(AuthoritativeReadout {
            authority: self.authority,
            subject: self.verifier.subject_declaration(),
            scale: self.verifier.scale(),
            policy: self.verifier.policy,
            tick: attached.receipt.tick(),
            center: attached.receipt.point_center(),
            interval,
        })
    }

    /// Enclose conditional signed guide work `2 h <E_k(g + P x), g>` for the exact branch
    /// endpoint at the current certified frontier.
    ///
    /// Interpreting the returned guide-work interval as periodic fluctuation helicity change
    /// additionally requires independently established exact zero discrete divergence of the
    /// initial field.
    pub fn enclose_frontier_readout(
        &self,
        work: SealedPremise<PointWorkEvidence>,
    ) -> Result<AuthoritativeReadout, AuthoritativeBranchError> {
        self.check_authority(work.authority)?;
        let interval = self.verifier.enclose_frontier_readout(work.payload)?;
        Ok(AuthoritativeReadout {
            authority: self.authority,
            subject: self.verifier.subject_declaration(),
            scale: self.verifier.scale(),
            policy: self.verifier.policy,
            tick: self.verifier.frontier_tick(),
            center: self.verifier.frontier_center(),
            interval,
        })
    }

    /// Attach a sealed transverse simple-fold obstruction to the current frontier.
    ///
    /// On error (including authority mismatch), the verifier state is unchanged.
    pub fn attach_fold(
        &mut self,
        premise: SealedPremise<FoldObstructionEvidence>,
    ) -> Result<AuthoritativeFoldReceipt, AuthoritativeBranchError> {
        self.check_authority(premise.authority)?;
        let receipt = self.verifier.attach_fold(premise.payload)?;
        Ok(AuthoritativeFoldReceipt {
            authority: self.authority,
            policy: self.verifier.policy,
            receipt,
        })
    }

    /// Query the branch-identity disposition at a requested step size `target_tick / step_den`.
    pub const fn query(&self, target_tick: u64) -> QueryDisposition {
        self.verifier.query(target_tick)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn nz64(v: u64) -> NonZeroU64 {
        NonZeroU64::new(v).expect("nonzero u64")
    }

    fn nz128(v: u128) -> NonZeroU128 {
        NonZeroU128::new(v).expect("nonzero u128")
    }

    fn sample_subject(id: u64) -> BranchSubject {
        BranchSubject {
            id: SubjectId(id),
            hall_coeff_sup: 2,
        }
    }

    fn sample_scale() -> BranchScale {
        BranchScale {
            step_den: nz64(100),
            coord_den: nz64(1_000_000),
            contraction_den: nz64(1_000),
            lift_num: nz64(3),
            lift_den: nz64(2),
        }
    }

    #[test]
    fn authoritative_channel_seals_chain_and_rejects_cross_channel_mixing() {
        let subject = sample_subject(77);
        let scale = sample_scale();
        let ch_a = PremiseChannel::open_trusted(subject, scale).unwrap();
        let ch_b = PremiseChannel::open_trusted(subject, scale).unwrap();
        assert_ne!(ch_a.authority(), ch_b.authority());

        let anchor_a = ch_a.attest_anchor(CenterId(0), 0, nz128(100_000));
        let mut verifier_a =
            AuthoritativeBranchVerifier::anchor(anchor_a, MarginPolicy::Strict).unwrap();
        let mut raw = BranchVerifier::anchor(
            subject,
            scale,
            MarginPolicy::Strict,
            CenterId(0),
            0,
            nz128(100_000),
        )
        .unwrap();

        let slab = SlabEvidence {
            subject: subject.id,
            scale,
            start_tick: 0,
            end_tick: 10,
            prev_center: CenterId(0),
            end_center: CenterId(1),
            beta_num: 1_000,
            gamma_num: 100,
            radius_num: nz128(50_000),
            endpoint_residual_num: 500,
            seam_center_gap_num: 0,
        };
        let slab_b = ch_b.attest_slab(slab).unwrap();
        assert_eq!(
            verifier_a.push_slab(slab_b).unwrap_err(),
            AuthoritativeBranchError::AuthorityMismatch {
                expected: ch_a.authority(),
                actual: ch_b.authority(),
            }
        );
        // Failed cross-channel push leaves frontier untouched.
        assert_eq!(verifier_a.inner().frontier_tick(), 0);

        let slab_a = ch_a.attest_slab(slab).unwrap();
        let sealed_receipt = verifier_a.push_slab(slab_a).unwrap();
        let raw_receipt = raw.push_slab(slab).unwrap();
        assert_eq!(sealed_receipt.authority(), ch_a.authority());
        assert_eq!(sealed_receipt.policy(), MarginPolicy::Strict);
        assert_eq!(sealed_receipt.frontier_center(), CenterId(1));
        assert_eq!(sealed_receipt.receipt(), raw_receipt);
        assert_eq!(verifier_a.query(10), raw.query(10));

        // Quadratic slab parity plus foreign quadratic slab refusal with rollback check.
        let qslab = QuadraticSlabEvidence {
            subject: subject.id,
            scale,
            start_tick: 10,
            end_tick: 20,
            prev_center: CenterId(1),
            end_center: CenterId(2),
            beta_num: 500,
            z0_num: 100,
            z1_rho_num: 50,
            radius_num: nz128(50_000),
            endpoint_residual_num: 200,
            seam_center_gap_num: 0,
        };
        let snap_before_q = verifier_a.clone();
        assert_eq!(
            verifier_a
                .push_quadratic_slab(ch_b.attest_quadratic_slab(qslab).unwrap())
                .unwrap_err(),
            AuthoritativeBranchError::AuthorityMismatch {
                expected: ch_a.authority(),
                actual: ch_b.authority(),
            }
        );
        assert_eq!(verifier_a, snap_before_q);

        // Two same-channel continuations to the same tick with different end centers produce
        // distinct receipts paired to their respective frontier centers.
        let mut alt_verifier = verifier_a.clone();
        let alt_qslab = QuadraticSlabEvidence {
            end_center: CenterId(22),
            ..qslab
        };
        let sealed_alt_q = alt_verifier
            .push_quadratic_slab(ch_a.attest_quadratic_slab(alt_qslab).unwrap())
            .unwrap();
        let sealed_q = verifier_a
            .push_quadratic_slab(ch_a.attest_quadratic_slab(qslab).unwrap())
            .unwrap();
        let raw_q = raw.push_quadratic_slab(qslab).unwrap();
        assert_eq!(sealed_q.policy(), MarginPolicy::Strict);
        assert_eq!(sealed_q.frontier_center(), CenterId(2));
        assert_eq!(sealed_alt_q.frontier_center(), CenterId(22));
        assert_ne!(sealed_q, sealed_alt_q);
        assert_eq!(sealed_q.receipt(), raw_q);

        // Build an identically advanced verifier on channel B to test foreign receipt refusal.
        let anchor_b = ch_b.attest_anchor(CenterId(0), 0, nz128(100_000));
        let mut verifier_b =
            AuthoritativeBranchVerifier::anchor(anchor_b, MarginPolicy::Strict).unwrap();
        verifier_b.push_slab(slab_b).unwrap();
        verifier_b
            .push_quadratic_slab(ch_b.attest_quadratic_slab(qslab).unwrap())
            .unwrap();

        // Attach point and verify cross-channel receipt and work rejection.
        let point = PointAttachmentEvidence {
            subject: subject.id,
            scale,
            tick: 20,
            frontier_center: CenterId(2),
            point_center: CenterId(20),
            center_gap_num: 10,
            point_coord_error_num: 5,
            point_uniqueness_radius_num: nz128(20_000),
        };
        let attached_a = verifier_a
            .attach_frontier_point(ch_a.attest_point_attachment(point).unwrap())
            .unwrap();
        let attached_b = verifier_b
            .attach_frontier_point(ch_b.attest_point_attachment(point).unwrap())
            .unwrap();
        assert_eq!(
            verifier_a
                .attach_frontier_point(ch_b.attest_point_attachment(point).unwrap())
                .unwrap_err(),
            AuthoritativeBranchError::AuthorityMismatch {
                expected: ch_a.authority(),
                actual: ch_b.authority(),
            }
        );

        let work = PointWorkEvidence {
            subject,
            scale,
            point_center: CenterId(20),
            work_center: 5_000,
            slope_bound: 10,
            quad_bound: 1,
        };
        // Reject foreign attached receipt even with matching subject, scale, tick, center, and work_a.
        assert_eq!(
            verifier_a
                .enclose_attached_point_readout(&attached_b, ch_a.attest_point_work(work).unwrap())
                .unwrap_err(),
            AuthoritativeBranchError::AuthorityMismatch {
                expected: ch_a.authority(),
                actual: ch_b.authority(),
            }
        );
        assert_eq!(
            verifier_a
                .enclose_attached_point_readout(&attached_a, ch_b.attest_point_work(work).unwrap())
                .unwrap_err(),
            AuthoritativeBranchError::AuthorityMismatch {
                expected: ch_a.authority(),
                actual: ch_b.authority(),
            }
        );
        let readout = verifier_a
            .enclose_attached_point_readout(&attached_a, ch_a.attest_point_work(work).unwrap())
            .unwrap();
        let raw_attached = raw.attach_frontier_point(point).unwrap();
        let raw_readout = raw
            .enclose_attached_point_readout(&raw_attached, work)
            .unwrap();
        assert_eq!(readout.authority(), ch_a.authority());
        assert_eq!(readout.tick(), 20);
        assert_eq!(readout.center(), CenterId(20));
        assert_eq!(readout.policy(), MarginPolicy::Strict);
        assert_eq!(readout.interval(), raw_readout);

        // Frontier readout parity and cross-channel refusal.
        let frontier_work = PointWorkEvidence {
            point_center: CenterId(2),
            ..work
        };
        assert_eq!(
            verifier_a
                .enclose_frontier_readout(ch_b.attest_point_work(frontier_work).unwrap())
                .unwrap_err(),
            AuthoritativeBranchError::AuthorityMismatch {
                expected: ch_a.authority(),
                actual: ch_b.authority(),
            }
        );
        let f_readout = verifier_a
            .enclose_frontier_readout(ch_a.attest_point_work(frontier_work).unwrap())
            .unwrap();
        assert_eq!(
            f_readout.interval(),
            raw.enclose_frontier_readout(frontier_work).unwrap()
        );
    }

    #[test]
    fn channel_rejects_mismatched_subject_hall_coeff_and_scale_at_attestation() {
        let subject = sample_subject(11);
        let scale = sample_scale();
        let ch = PremiseChannel::open_trusted(subject, scale).unwrap();

        let bad_subject_slab = SlabEvidence {
            subject: SubjectId(12),
            scale,
            start_tick: 0,
            end_tick: 1,
            prev_center: CenterId(0),
            end_center: CenterId(1),
            beta_num: 1,
            gamma_num: 1,
            radius_num: nz128(10),
            endpoint_residual_num: 1,
            seam_center_gap_num: 0,
        };
        assert_eq!(
            ch.attest_slab(bad_subject_slab).unwrap_err(),
            AuthoritativeBranchError::Branch(BranchError::SubjectMismatch {
                expected: SubjectId(11),
                actual: SubjectId(12),
            })
        );

        let other_scale = BranchScale {
            lift_num: nz64(5),
            ..scale
        };
        let bad_scale_slab = SlabEvidence {
            subject: subject.id,
            scale: other_scale,
            ..bad_subject_slab
        };
        assert_eq!(
            ch.attest_slab(bad_scale_slab).unwrap_err(),
            AuthoritativeBranchError::Branch(BranchError::ScaleMismatch {
                expected: scale,
                actual: other_scale,
            })
        );

        let bad_hall_work = PointWorkEvidence {
            subject: BranchSubject {
                id: subject.id,
                hall_coeff_sup: 9,
            },
            scale,
            point_center: CenterId(0),
            work_center: 10,
            slope_bound: 1,
            quad_bound: 0,
        };
        assert_eq!(
            ch.attest_point_work(bad_hall_work).unwrap_err(),
            AuthoritativeBranchError::Branch(BranchError::HallCoeffMismatch {
                expected: 2,
                actual: 9,
            })
        );
    }

    #[test]
    fn policy_strength_and_authority_counter_exhaustion_fail_closed() {
        let subject = sample_subject(99);
        let scale = sample_scale();
        let ch = PremiseChannel::open_trusted(subject, scale).unwrap();
        let anchor = ch.attest_anchor(CenterId(0), 0, nz128(100));
        let closed_v = AuthoritativeBranchVerifier::anchor(anchor, MarginPolicy::Closed).unwrap();
        let strict_v = AuthoritativeBranchVerifier::anchor(anchor, MarginPolicy::Strict).unwrap();

        let point = PointAttachmentEvidence {
            subject: subject.id,
            scale,
            tick: 0,
            frontier_center: CenterId(0),
            point_center: CenterId(1),
            center_gap_num: 0,
            point_coord_error_num: 0,
            point_uniqueness_radius_num: nz128(50),
        };
        let closed_attached = closed_v
            .attach_frontier_point(ch.attest_point_attachment(point).unwrap())
            .unwrap();
        let work = PointWorkEvidence {
            subject,
            scale,
            point_center: CenterId(1),
            work_center: 100,
            slope_bound: 0,
            quad_bound: 0,
        };
        assert_eq!(
            strict_v
                .enclose_attached_point_readout(
                    &closed_attached,
                    ch.attest_point_work(work).unwrap()
                )
                .unwrap_err(),
            AuthoritativeBranchError::Branch(BranchError::PolicyMismatch {
                expected: MarginPolicy::Strict,
                actual: MarginPolicy::Closed,
            })
        );

        let exhausted = AtomicU64::new(u64::MAX);
        assert_eq!(
            allocate_authority_id(&exhausted).unwrap_err(),
            AuthoritativeBranchError::ChannelIdExhausted
        );
        let zeroed = AtomicU64::new(0);
        assert_eq!(
            allocate_authority_id(&zeroed).unwrap_err(),
            AuthoritativeBranchError::ChannelIdExhausted
        );
    }

    #[test]
    fn authoritative_fold_attachment_and_cross_channel_refusal() {
        let subject = sample_subject(0x5251_3434);
        let scale = BranchScale {
            step_den: nz64(100_000_000),
            coord_den: nz64(1_000_000_000),
            contraction_den: nz64(1_000_000),
            lift_num: nz64(12),
            lift_den: nz64(1),
        };
        let ch_a = PremiseChannel::open_trusted(subject, scale).unwrap();
        let ch_b = PremiseChannel::open_trusted(subject, scale).unwrap();
        let anchor = ch_a.attest_anchor(CenterId(0), 0, nz128(2_000_000_000));
        let mut v = AuthoritativeBranchVerifier::anchor(anchor, MarginPolicy::Strict).unwrap();
        let s1 = SlabEvidence {
            subject: subject.id,
            scale,
            start_tick: 0,
            end_tick: 47_500_000,
            prev_center: CenterId(0),
            end_center: CenterId(2),
            beta_num: 5_000,
            gamma_num: 160_068,
            radius_num: nz128(15_259),
            endpoint_residual_num: 4,
            seam_center_gap_num: 0,
        };
        v.push_slab(ch_a.attest_slab(s1).unwrap()).unwrap();

        let fold = FoldObstructionEvidence {
            subject: subject.id,
            scale,
            seam_center: CenterId(2),
            attachment: super::super::FoldAttachment::MonotoneBridge {
                bridge_start_tick: 47_500_000,
                bridge_beta_num: 6,
                bridge_gamma_num: 527_122,
                bridge_radius_num: nz128(1_000),
                frontier_bridge_residual_num: 2,
                bridge_slope_lower_num: nz128(8_434),
                fold_seam_center_gap_num: 1,
                fold_to_bridge_norm_num: nz64(1),
                fold_to_bridge_norm_den: nz64(1),
            },
            chart_beta_num: 1,
            chart_gamma_num: 1_340,
            left_endpoint_residual_num: 1,
            left_endpoint_lower_tick: 47_566_362,
            left_endpoint_upper_tick: 47_566_366,
            right_endpoint_lower_tick: 47_566_400,
            right_endpoint_upper_tick: 47_566_403,
            slope_scale: nz128(10_000_000_000),
            left_slope_lower_num: nz128(8_442),
            left_slope_upper_num: nz128(8_443),
            right_slope_neg_lower_num: nz128(7_283),
            right_slope_neg_upper_num: nz128(7_284),
            concavity_lower_num: nz128(2_594),
            chart_width_num: nz128(60_000_000_000),
            seam_center_gap_num: 5,
            full_state_seam_gap_num: 10,
            state_projection_num: nz64(1),
            state_projection_den: nz64(1),
            lipschitz_num: 1_200,
            lipschitz_den: nz64(1_000),
            target_radius_num: nz128(10_000),
        };
        assert_eq!(
            v.attach_fold(ch_b.attest_fold(fold).unwrap()).unwrap_err(),
            AuthoritativeBranchError::AuthorityMismatch {
                expected: ch_a.authority(),
                actual: ch_b.authority(),
            }
        );
        assert!(v.attached_fold().is_none());

        let receipt = v.attach_fold(ch_a.attest_fold(fold).unwrap()).unwrap();
        assert_eq!(receipt.authority(), ch_a.authority());
        assert_eq!(receipt.policy(), MarginPolicy::Strict);
        assert_eq!(receipt.receipt().attached_frontier_tick, 47_500_000);
        assert_eq!(
            (
                receipt.receipt().fold_lower_tick,
                receipt.receipt().fold_upper_tick
            ),
            (47_566_400, 47_566_504)
        );
        assert_eq!(v.attached_fold(), Some(receipt));
    }
}
