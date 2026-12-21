use std::fmt;
use std::marker::PhantomData;

use serde::de::{Error as _, IgnoredAny, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer};

use crate::VendorStatement;

pub(crate) struct BoundedVendorStatements<const MAX: usize, const MAX_BYTES: usize>(
    pub(crate) Vec<VendorStatement>,
);

impl<'de, const MAX: usize, const MAX_BYTES: usize> Deserialize<'de>
    for BoundedVendorStatements<MAX, MAX_BYTES>
{
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        deserializer.deserialize_seq(BoundedVendorStatementsVisitor(PhantomData))
    }
}

struct BoundedVendorStatementsVisitor<const MAX: usize, const MAX_BYTES: usize>(
    PhantomData<VendorStatement>,
);

impl<'de, const MAX: usize, const MAX_BYTES: usize> Visitor<'de>
    for BoundedVendorStatementsVisitor<MAX, MAX_BYTES>
{
    type Value = BoundedVendorStatements<MAX, MAX_BYTES>;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "at most {MAX} vendor statements retaining at most {MAX_BYTES} bytes"
        )
    }

    fn visit_seq<A>(self, mut sequence: A) -> Result<Self::Value, A::Error>
    where
        A: SeqAccess<'de>,
    {
        let size_hint = sequence.size_hint().unwrap_or_default();
        if size_hint > MAX {
            return Err(A::Error::custom(format_args!(
                "vendor statement sequence exceeds its {MAX}-statement capacity"
            )));
        }
        let mut statements = Vec::with_capacity(size_hint);
        let mut retained_bytes = 0usize;
        while statements.len() < MAX {
            let Some(statement) = sequence.next_element::<VendorStatement>()? else {
                return Ok(BoundedVendorStatements(statements));
            };
            retained_bytes = retained_bytes
                .checked_add(statement.retained_bytes())
                .filter(|bytes| *bytes <= MAX_BYTES)
                .ok_or_else(|| {
                    A::Error::custom(format_args!(
                        "vendor statement sequence exceeds its {MAX_BYTES}-byte retained payload capacity"
                    ))
                })?;
            statements.push(statement);
        }
        if sequence.next_element::<IgnoredAny>()?.is_some() {
            return Err(A::Error::custom(format_args!(
                "vendor statement sequence exceeds its {MAX}-statement capacity"
            )));
        }
        Ok(BoundedVendorStatements(statements))
    }
}
