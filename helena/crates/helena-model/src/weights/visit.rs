use std::collections::HashMap;

use burn::module::{ModuleMapper, ModuleVisitor, Param};
use burn::prelude::*;
use burn::tensor::{Bool, DType, Int, Shape, TensorData, TensorReadError};

use helena::{Error, Result};

use super::format::{
    TensorRecord, WEIGHTS_MAGIC, WeightParseLimits, non_float_error, write_record,
};
use crate::MAX_WEIGHTS_BYTES;

fn checked_inventory(module: &impl Module) -> Result<WeightInventory> {
    let mut inventory = WeightInventory::new();
    module.visit(&mut inventory);
    if let Some(error) = inventory.error {
        return Err(Error::validation(format!(
            "invalid weight capacity ({error})"
        )));
    }
    Ok(inventory)
}

pub(crate) fn weight_elements(module: &impl Module) -> Result<usize> {
    Ok(checked_inventory(module)?.elements)
}

/// Check that a module's complete keyed F32 inventory fits the reload limit.
///
/// Uses lazy shapes only. Call before inspecting the device or dtype of a
/// parameter, either of which can initialize it.
pub fn validate_weight_capacity(module: &impl Module) -> Result<()> {
    check_capacity(&checked_inventory(module)?).map(drop)
}

/// Apply the writer's keyed F32 budget before constructing a module.
pub(crate) fn checked_weight_bytes(
    elements: usize,
    ranks: impl Iterator<Item = u8>,
) -> Result<usize> {
    let mut inventory = WeightInventory {
        elements,
        ..WeightInventory::new()
    };
    for rank in ranks {
        inventory.add_header(rank)?;
    }
    check_capacity(&inventory)
}

fn check_capacity(inventory: &WeightInventory) -> Result<usize> {
    let bytes = inventory
        .elements
        .checked_mul(size_of::<f32>())
        .and_then(|payload| payload.checked_add(inventory.header_bytes));
    // The complete blob must also fit in a single Vec<u8> on this target.
    let limit = MAX_WEIGHTS_BYTES.min(isize::MAX as u64);
    bytes.filter(|&n| n as u64 <= limit).ok_or_else(|| {
        Error::validation(format!(
            "module exceeds the checkpoint weight capacity of {limit} bytes"
        ))
    })
}

/// Architecture inventory collected without materializing parameter values.
pub(super) struct WeightInventory {
    records: usize,
    maximum_rank: usize,
    elements: usize,
    header_bytes: usize,
    // Only the writer needs a snapshot for the second, materializing visit.
    shapes: Option<Vec<Shape>>,
    error: Option<Error>,
}

impl WeightInventory {
    pub(super) const fn new() -> Self {
        Self {
            records: 0,
            maximum_rank: 0,
            elements: 0,
            header_bytes: WEIGHTS_MAGIC.len() + size_of::<u64>(),
            shapes: None,
            error: None,
        }
    }

    fn add_header(&mut self, rank: u8) -> Result<()> {
        // HELW stores the decimal visit index, rank and dimensions per record.
        let key_len = self.records.checked_ilog10().unwrap_or(0) as usize + 1;
        let rank = usize::from(rank);
        let header = size_of::<u32>() + key_len + size_of::<u8>() + rank * size_of::<u64>();
        let bytes = self
            .header_bytes
            .checked_add(header)
            .ok_or_else(|| Error::Checkpoint("module weight headers overflow usize".into()))?;
        self.records = self.records.checked_add(1).ok_or_else(|| {
            Error::Checkpoint("module tensor record count overflows usize".into())
        })?;
        self.header_bytes = bytes;
        self.maximum_rank = self.maximum_rank.max(rank);
        Ok(())
    }

    pub(super) fn finish(self) -> Result<WeightParseLimits> {
        if let Some(error) = self.error {
            return Err(error);
        }
        Ok(WeightParseLimits::new(
            self.records,
            self.maximum_rank,
            self.elements,
        ))
    }
}

impl ModuleVisitor for WeightInventory {
    fn visit_float<const D: usize>(&mut self, param: &Param<Tensor<D>>) {
        if self.error.is_some() {
            return;
        }
        let shape = param.lazy_shape();
        if shape.rank() != D || D > u8::MAX as usize {
            self.error = Some(Error::Checkpoint("invalid module tensor rank".into()));
            return;
        }
        let elements = shape.iter().copied().try_fold(1usize, usize::checked_mul);
        let Some(elements) = elements else {
            self.error = Some(Error::Checkpoint(
                "module tensor element count overflows usize".into(),
            ));
            return;
        };
        let Some(total) = self.elements.checked_add(elements) else {
            self.error = Some(Error::Checkpoint(
                "module cumulative tensor element count overflows usize".into(),
            ));
            return;
        };
        if let Err(error) = self.add_header(D as u8) {
            self.error = Some(error);
            return;
        }
        if let Some(shapes) = &mut self.shapes {
            shapes.push(shape);
        }
        self.elements = total;
    }

    fn visit_int<const D: usize>(&mut self, _param: &Param<Tensor<D, Int>>) {
        self.error.get_or_insert_with(non_float_error);
    }

    fn visit_bool<const D: usize>(&mut self, _param: &Param<Tensor<D, Bool>>) {
        self.error.get_or_insert_with(non_float_error);
    }
}

// Burn init_mapper can change dimensions (e.g. a column-major linear weight).
// Rank and element count determine the HELW storage budget before initialization.
fn same_storage_size(a: &[usize], b: &[usize]) -> bool {
    let elements = |dims: &[usize]| dims.iter().copied().try_fold(1usize, usize::checked_mul);
    a.len() == b.len() && elements(a).is_some_and(|n| elements(b) == Some(n))
}

/// Visits a module's float parameters in order, collecting a keyed record per
/// tensor (key = the zero-based visit index). A non-float parameter poisons the
/// visitor with an error rather than silently omitting a leaf.
pub(super) struct WeightCollector {
    pub(super) shapes: Vec<Shape>,
    pub(super) records: Vec<(String, Vec<usize>, Vec<f32>)>,
    pub(super) error: Option<Error>,
}

impl WeightCollector {
    pub(super) fn for_module(module: &impl Module) -> Result<Self> {
        let mut inventory = WeightInventory {
            shapes: Some(Vec::new()),
            ..WeightInventory::new()
        };
        module.visit(&mut inventory);
        if let Some(error) = inventory.error {
            return Err(error);
        }
        check_capacity(&inventory).map_err(|error| Error::Checkpoint(error.to_string()))?;
        Ok(Self {
            shapes: inventory.shapes.unwrap_or_default(),
            records: Vec::new(),
            error: None,
        })
    }
}

impl ModuleVisitor for WeightCollector {
    fn visit_float<const D: usize>(&mut self, param: &Param<Tensor<D>>) {
        if self.error.is_some() {
            return;
        }
        let index = self.records.len();
        let expected = self.shapes.get(index);
        if !expected.is_some_and(|shape| same_storage_size(shape, &param.lazy_shape())) {
            self.error = Some(Error::Checkpoint(format!(
                "weight {index} changed before encoding"
            )));
            return;
        }
        let tensor = param.base();
        if !expected.is_some_and(|shape| same_storage_size(shape, &tensor.shape())) {
            self.error = Some(Error::Checkpoint(format!(
                "weight {index} realized a different shape"
            )));
            return;
        }
        let dims = tensor.dims().to_vec();
        let key = index.to_string();
        if tensor.dtype() != DType::F32 {
            self.error = Some(Error::Checkpoint(format!(
                "module tensor {key:?} must be F32, got {:?}",
                tensor.dtype()
            )));
            return;
        }
        let values = match tensor
            .try_into_data()
            .map_err(TensorReadError::from)
            .and_then(|data| data.try_into_vec::<f32>().map_err(Into::into))
        {
            Ok(values) => values,
            Err(error) => {
                self.error = Some(Error::Checkpoint(format!(
                    "cannot read module tensor {key:?}: {error}"
                )));
                return;
            }
        };
        if let Some(index) = values.iter().position(|value| !value.is_finite()) {
            self.error = Some(Error::Checkpoint(format!(
                "module tensor {key:?} value {index} is not finite"
            )));
            return;
        }
        self.records.push((key, dims, values));
    }

    fn visit_int<const D: usize>(&mut self, _param: &Param<Tensor<D, Int>>) {
        self.error.get_or_insert_with(non_float_error);
    }

    fn visit_bool<const D: usize>(&mut self, _param: &Param<Tensor<D, Bool>>) {
        self.error.get_or_insert_with(non_float_error);
    }
}

/// Serialize a keyed record buffer from an in-order collection: the count, then
/// each `(key, dims, payload)` record.
pub(super) fn encode_records(magic: &[u8], records: &[(String, Vec<usize>, Vec<f32>)]) -> Vec<u8> {
    let mut buf = magic.to_vec();
    buf.extend_from_slice(&(records.len() as u64).to_le_bytes());
    for (key, dims, values) in records {
        write_record(&mut buf, key, dims, values);
    }
    buf
}

// Burn does not expose whether a lazy initializer changes the logical shape.
pub(super) enum LazyShapes {
    Declared,
    Mapped,
}

/// Installs each skeleton parameter from the keyed records by its visit-order
/// key, enforcing exact one-to-one coverage: a key the skeleton needs but the
/// blob lacks (missing), or a dim mismatch, is a named error here; extra keys the
/// skeleton never asks for are caught by [`WeightInstaller::finish`].
pub(super) struct WeightInstaller {
    shapes: LazyShapes,
    by_key: HashMap<String, (Vec<usize>, Vec<f32>)>,
    consumed: Vec<String>,
    next_index: usize,
    pub(super) result: Result<()>,
}

impl WeightInstaller {
    pub(super) fn new(records: Vec<TensorRecord>, shapes: LazyShapes) -> Result<Self> {
        let mut by_key = HashMap::with_capacity(records.len());
        for record in records {
            if by_key
                .insert(record.key.clone(), (record.dims, record.values))
                .is_some()
            {
                return Err(Error::Checkpoint(format!(
                    "checkpoint has a duplicate tensor key {:?}",
                    record.key
                )));
            }
        }
        Ok(Self {
            by_key,
            shapes,
            consumed: Vec::new(),
            next_index: 0,
            result: Ok(()),
        })
    }

    /// After mapping, confirm every record was consumed: an unclaimed key is an
    /// *extra* tensor the skeleton has no home for, a named error (the coverage
    /// check the positional format could not perform).
    pub(super) fn finish(self) -> Result<()> {
        self.result?;
        if self.by_key.len() != self.consumed.len() {
            let extra: Vec<&String> = self
                .by_key
                .keys()
                .filter(|k| !self.consumed.contains(k))
                .collect();
            return Err(Error::Checkpoint(format!(
                "checkpoint has {} tensor(s) with no matching parameter in this architecture: \
                 keys {extra:?}",
                extra.len()
            )));
        }
        Ok(())
    }

    // Reject missing keys and incompatible budgets across all leaves before initialization.
    pub(super) fn preflight(&mut self, skeleton: &impl Module) -> Result<()> {
        skeleton.visit(self);
        std::mem::replace(&mut self.result, Ok(()))?;
        if self.next_index != self.by_key.len() {
            return Err(Error::Checkpoint(
                "checkpoint has tensors with no matching parameter".into(),
            ));
        }
        self.next_index = 0;
        Ok(())
    }

    fn checked_record<const D: usize>(
        &mut self,
        param: &Param<Tensor<D>>,
    ) -> Option<(String, &[usize], &[f32])> {
        if self.result.is_err() {
            return None;
        }
        let key = self.next_index.to_string();
        self.next_index += 1;
        let expected = param.lazy_shape();
        let Some((dims, values)) = self.by_key.get(&key) else {
            self.result = Err(Error::Checkpoint(format!(
                "checkpoint is missing tensor {key:?} that this architecture requires"
            )));
            return None;
        };
        if expected.rank() != D
            || !same_storage_size(&expected, dims)
            || (matches!(self.shapes, LazyShapes::Declared) && expected.iter().ne(dims))
            || (param.is_initialized() && param.dims().as_slice() != dims.as_slice())
        {
            self.result = Err(Error::Checkpoint(format!(
                "checkpoint tensor {key:?} has dims {dims:?} but this architecture declares \
                 {expected:?}"
            )));
            return None;
        }
        Some((key, dims, values))
    }
}

impl ModuleVisitor for WeightInstaller {
    fn visit_float<const D: usize>(&mut self, param: &Param<Tensor<D>>) {
        let _ = self.checked_record(param);
    }
}

impl ModuleMapper for WeightInstaller {
    fn map_float<const D: usize>(&mut self, param: Param<Tensor<D>>) -> Param<Tensor<D>> {
        let Some((key, dims, values)) = self.checked_record(&param) else {
            return param;
        };
        // HELW stores the realized base tensor, independent of Burn's record mappers.
        let expected = param.dims();
        if dims != expected.as_slice() {
            self.result = Err(Error::Checkpoint(format!(
                "checkpoint tensor {key:?} has dims {dims:?} but the parameter realizes {expected:?}"
            )));
            return param;
        }
        if param.dtype() != DType::F32 {
            self.result = Err(Error::Checkpoint(format!(
                "checkpoint tensor {key:?} requires an F32 skeleton, got {:?}",
                param.dtype()
            )));
            return param;
        }
        // Map raw values to preserve each parameter's identity and training policy.
        // A plain device temporarily disables gradients even for trainable leaves.
        let loaded = param.map(|old| {
            Tensor::from_data(
                TensorData::new(values.to_vec(), expected),
                (&old.device(), DType::F32),
            )
            .set_require_grad(old.is_require_grad())
        });
        self.consumed.push(key);
        loaded
    }

    fn map_int<const D: usize>(&mut self, param: Param<Tensor<D, Int>>) -> Param<Tensor<D, Int>> {
        if self.result.is_ok() {
            self.result = Err(non_float_error());
        }
        param
    }

    fn map_bool<const D: usize>(
        &mut self,
        param: Param<Tensor<D, Bool>>,
    ) -> Param<Tensor<D, Bool>> {
        if self.result.is_ok() {
            self.result = Err(non_float_error());
        }
        param
    }
}
