//! The host-side tensor carries row-major values and a checked shape.
//!
//! Domain types such as [`FrameSeq`](crate::latent::FrameSeq) and
//! [`Pcm`](crate::signal::Pcm) establish rank, axis semantics and finiteness.

use serde::{Deserialize, Serialize, Serializer};

use crate::error::Error;

/// A host-side tensor with exactly `product(shape)` row-major `f32` elements.
///
/// The product must fit in `usize`. Deserialization checks the shape, dtype
/// and byte count before decoding any elements.
#[derive(Clone, PartialEq, Deserialize)]
#[serde(try_from = "TensorData")]
pub struct Tensor {
    shape: Vec<usize>,
    values: Vec<f32>,
}

impl std::fmt::Debug for Tensor {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Tensor")
            .field("rank", &self.shape.len())
            .field("elements", &self.len())
            .finish()
    }
}

/// Row-major element count, shared with the domain newtypes.
pub(crate) fn checked_shape_len(shape: &[usize]) -> Option<usize> {
    shape
        .iter()
        .try_fold(1usize, |acc, &dim| acc.checked_mul(dim))
}

fn shape_len(shape: &[usize]) -> Result<usize, Error> {
    checked_shape_len(shape)
        .ok_or_else(|| Error::validation(format!("tensor shape {shape:?} overflows usize")))
}

fn check_len(shape: &[usize], actual: usize) -> Result<(), Error> {
    if shape_len(shape)? != actual {
        return Err(Error::shape(shape, vec![actual]));
    }
    Ok(())
}

impl Tensor {
    /// Build a tensor from a shape and its row-major data.
    ///
    /// Returns [`Error::Shape`] on a length mismatch or [`Error::Validation`]
    /// if the product of the dimensions overflows `usize`.
    pub fn new(shape: impl Into<Vec<usize>>, data: impl Into<Vec<f32>>) -> Result<Self, Error> {
        let shape = shape.into();
        let values = data.into();
        check_len(&shape, values.len())?;
        Ok(Self { shape, values })
    }

    /// A zero-filled tensor. Rejects shapes that overflow the element count
    /// or the byte capacity of a vector.
    pub fn zeros(shape: impl Into<Vec<usize>>) -> Result<Self, Error> {
        let shape = shape.into();
        let len = shape_len(&shape)?;
        std::alloc::Layout::array::<f32>(len)
            .map_err(|_| Error::validation(format!("tensor shape {shape:?} exceeds capacity")))?;
        Ok(Self {
            shape,
            values: vec![0.0; len],
        })
    }

    /// A 1-D tensor wrapping a vector of values.
    pub fn vector(data: impl Into<Vec<f32>>) -> Self {
        let values = data.into();
        Self {
            shape: vec![values.len()],
            values,
        }
    }

    /// The tensor's shape.
    pub fn shape(&self) -> &[usize] {
        &self.shape
    }

    /// The flat, row-major data.
    pub fn data(&self) -> &[f32] {
        &self.values
    }

    /// Consume the tensor, moving out its row-major data.
    pub fn into_values(self) -> Vec<f32> {
        self.values
    }

    /// Number of elements.
    pub fn len(&self) -> usize {
        self.values.len()
    }

    /// Whether the tensor has no elements.
    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }

    /// Whether every element is finite.
    pub fn is_finite(&self) -> bool {
        self.values.iter().all(|x| x.is_finite())
    }
}

// The 0.1 wire uses native-endian bytes, then shape, then a unit variant.
// F64 reserves index 0 so index-based serializers keep encoding F32 as 1.
#[derive(Serialize, Deserialize)]
struct TensorData {
    #[serde(with = "serde_bytes")]
    bytes: Vec<u8>,
    shape: Vec<usize>,
    dtype: DType,
}

#[derive(Serialize, Deserialize)]
enum DType {
    F64,
    F32,
}

impl Serialize for Tensor {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        TensorData {
            bytes: self.values.iter().flat_map(|x| x.to_ne_bytes()).collect(),
            shape: self.shape.clone(),
            dtype: DType::F32,
        }
        .serialize(serializer)
    }
}

impl TryFrom<TensorData> for Tensor {
    type Error = Error;

    fn try_from(data: TensorData) -> Result<Self, Error> {
        let DType::F32 = data.dtype else {
            return Err(Error::validation("helena tensors must store f32 data"));
        };
        let (words, trailing) = data.bytes.as_chunks::<4>();
        if !trailing.is_empty() {
            return Err(Error::validation("tensor payload ends in a partial f32"));
        }
        check_len(&data.shape, words.len())?;
        Ok(Self {
            shape: data.shape,
            values: words.iter().copied().map(f32::from_ne_bytes).collect(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn debug_is_bounded_and_independent_of_tensor_values() {
        let mut shape = vec![1; 1_024];
        shape[0] = 4_096;
        let filled = Tensor::new(shape.clone(), vec![f32::MAX; 4_096]).unwrap();
        let zeros = Tensor::zeros(shape).unwrap();
        for (summary, reference) in [
            (format!("{filled:?}"), format!("{zeros:?}")),
            (format!("{filled:#?}"), format!("{zeros:#?}")),
        ] {
            assert!(summary.len() < 96);
            assert_eq!(summary, reference);
            assert!(summary.contains("1024") && summary.contains("4096"));
        }
    }

    #[test]
    fn new_rejects_shape_mismatch() {
        let err = Tensor::new([2, 3], vec![1.0, 2.0]).unwrap_err();
        assert!(matches!(err, Error::Shape { expected, actual }
            if expected == vec![2, 3] && actual == vec![2]));
    }

    #[test]
    fn new_rejects_overflowing_shape() {
        let err = Tensor::new([usize::MAX, 2], vec![0.0]).unwrap_err();
        assert!(matches!(err, Error::Validation(_)));
    }

    #[test]
    fn zeros_has_expected_len() {
        let t = Tensor::zeros([2, 3]).unwrap();
        assert_eq!(t.shape(), &[2, 3]);
        assert_eq!(t.len(), 6);
        assert!(t.data().iter().all(|&x| x == 0.0));
        assert!(matches!(
            Tensor::zeros([usize::MAX, 2]),
            Err(Error::Validation(_))
        ));
        assert!(matches!(
            Tensor::zeros([usize::MAX]),
            Err(Error::Validation(_))
        ));
    }

    #[test]
    fn finiteness_is_observable() {
        assert!(Tensor::vector([1.0, -2.0]).is_finite());
        assert!(!Tensor::vector([1.0, f32::NAN]).is_finite());
        assert!(!Tensor::vector([f32::INFINITY]).is_finite());
    }

    #[test]
    fn round_trips_through_tensor_data() {
        let t = Tensor::new([2, 2], vec![1.0, 2.0, 3.0, 4.0]).unwrap();
        let data: TensorData = serde_json::from_value(serde_json::to_value(&t).unwrap()).unwrap();
        assert_eq!(Tensor::try_from(data).unwrap(), t);
        assert_eq!(t.into_values(), [1.0, 2.0, 3.0, 4.0]);
    }

    #[test]
    fn legacy_index_one_decodes_as_f32() {
        use serde::de::value::{Error, U32Deserializer};

        let index = U32Deserializer::<Error>::new(1);
        assert!(matches!(DType::deserialize(index), Ok(DType::F32)));
    }

    #[test]
    fn from_data_rejects_non_f32() {
        let data = TensorData {
            bytes: vec![0; 8],
            shape: vec![1],
            dtype: DType::F64,
        };
        assert!(matches!(Tensor::try_from(data), Err(Error::Validation(_))));
    }

    #[test]
    fn try_from_rejects_length_mismatch() {
        let ragged = TensorData {
            bytes: vec![0; 4],
            shape: vec![5],
            dtype: DType::F32,
        };
        assert!(matches!(Tensor::try_from(ragged), Err(Error::Shape { .. })));
    }

    #[test]
    fn deserialize_rejects_non_f32() {
        let json = r#"{"bytes":[0,0,0,0],"shape":[1],"dtype":"I32"}"#;
        assert!(serde_json::from_str::<Tensor>(json).is_err());
    }

    #[test]
    fn serde_round_trip() {
        let t = Tensor::vector([1.0, -2.0, 3.5]);
        let json = serde_json::to_string(&t).unwrap();
        let back: Tensor = serde_json::from_str(&json).unwrap();
        assert_eq!(t, back);
    }
}
