mod footnote;
mod label;
mod reference;
mod text;

pub use footnote::{
    FootnoteNetwork, FootnoteRelationship, FootnoteResource, FootnoteResourceId, FootnoteTarget,
};
pub use label::{LabelNetwork, LabelRelationship, LabelResource, LabelResourceId};
pub use reference::{
    InvalidReferenceResource, ReferenceNetwork, ReferencePart, ReferencePartName,
    ReferenceRelationship, ReferenceResource, ReferenceResourceId,
};
pub use text::InvalidRelationshipText;
pub(in crate::relationship) use text::RelationshipText;
