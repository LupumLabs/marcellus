//! Strict Python-to-Rust numeric and bounded-sequence conversion helpers.
//!
//! Rejects `bool` and `int` subclasses wherever an exact integer is expected so
//! untrusted Python overrides never spoof or panic across the FFI boundary.

use navier_arith::hom_poly::{I256, I256_ZERO};
use num_bigint::BigInt;
use num_rational::BigRational;
use pyo3::{
    exceptions::{
        PyAttributeError, PyImportError, PyMemoryError, PyOverflowError, PyTypeError, PyValueError,
    },
    prelude::*,
    sync::PyOnceLock,
    types::{
        PyBool, PyByteArray, PyBytes, PyDict, PyFrozenSet, PyInt, PyList, PySet, PyString, PyTuple,
        PyType,
    },
};

struct CachedTypes {
    mapping: Py<PyAny>,
    set_abc: Py<PyAny>,
    fraction_cls: Py<PyAny>,
}

static CACHED_TYPES: PyOnceLock<CachedTypes> = PyOnceLock::new();

fn cached_types(py: Python<'_>) -> PyResult<&'static CachedTypes> {
    if let Some(cached) = CACHED_TYPES.get(py) {
        return Ok(cached);
    }
    // Resolve Python imports and attributes before acquiring `CACHED_TYPES` so a reentrant import
    // hook loading an alias of `navier._native` cannot deadlock waiting on the outer init lock.
    let abc = py.import("collections.abc")?;
    let mapping = abc.getattr("Mapping")?.unbind();
    let set_abc = abc.getattr("Set")?.unbind();
    let fractions = py.import("fractions")?;
    let fraction_cls = fractions.getattr("Fraction")?.unbind();
    let resolved = CachedTypes {
        mapping,
        set_abc,
        fraction_cls,
    };
    Ok(CACHED_TYPES.get_or_init(py, || resolved))
}

fn is_shutdown_import_error(py: Python<'_>, err: &PyErr) -> bool {
    err.is_instance_of::<PyImportError>(py) || err.is_instance_of::<PyAttributeError>(py)
}

fn resolve_abc_types<'py>(py: Python<'py>) -> PyResult<(Bound<'py, PyAny>, Bound<'py, PyAny>)> {
    match py
        .import("collections.abc")
        .and_then(|abc| Ok((abc.getattr("Mapping")?, abc.getattr("Set")?)))
    {
        Ok((mapping, set_abc))
            if mapping.is_instance_of::<PyType>() && set_abc.is_instance_of::<PyType>() =>
        {
            Ok((mapping, set_abc))
        }
        Ok(_) => {
            if let Some(cached) = CACHED_TYPES.get(py) {
                Ok((
                    cached.mapping.bind(py).clone(),
                    cached.set_abc.bind(py).clone(),
                ))
            } else {
                Err(PyTypeError::new_err(
                    "collections.abc.Mapping and collections.abc.Set must be classes",
                ))
            }
        }
        Err(err) if is_shutdown_import_error(py, &err) => {
            if let Some(cached) = CACHED_TYPES.get(py) {
                Ok((
                    cached.mapping.bind(py).clone(),
                    cached.set_abc.bind(py).clone(),
                ))
            } else {
                Err(err)
            }
        }
        Err(err) => Err(err),
    }
}

fn resolve_fraction_cls<'py>(py: Python<'py>) -> PyResult<Bound<'py, PyAny>> {
    // Prefer the live `fractions.Fraction` class so a reentrant import cannot pin a stale class
    // identity; fall back to `CACHED_TYPES` when CPython shutdown clears `sys.meta_path` or globals.
    match py.import("fractions").and_then(|m| m.getattr("Fraction")) {
        Ok(cls) if cls.is_instance_of::<PyType>() => Ok(cls),
        Ok(_) => {
            if let Some(cached) = CACHED_TYPES.get(py) {
                Ok(cached.fraction_cls.bind(py).clone())
            } else {
                Err(PyTypeError::new_err("fractions.Fraction must be a class"))
            }
        }
        Err(err) if is_shutdown_import_error(py, &err) => {
            if let Some(cached) = CACHED_TYPES.get(py) {
                Ok(cached.fraction_cls.bind(py).clone())
            } else {
                Err(err)
            }
        }
        Err(err) => Err(err),
    }
}

/// Resolve and cache standard-library Python types during guarded module initialization so
/// runtime conversions retain a shutdown fallback after `sys.meta_path` is cleared.
pub(crate) fn init_cached_types(py: Python<'_>) -> PyResult<()> {
    cached_types(py)?;
    Ok(())
}

fn require_exact_int(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<()> {
    if !obj.is_exact_instance_of::<PyInt>() {
        return Err(PyTypeError::new_err(format!("{name} must be an exact int")));
    }
    Ok(())
}

fn reject_non_sequence_iterable(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<()> {
    if obj.is_instance_of::<PyString>()
        || obj.is_instance_of::<PyBytes>()
        || obj.is_instance_of::<PyByteArray>()
    {
        return Err(PyTypeError::new_err(format!(
            "{name} must be an ordered sequence or iterator, not str/bytes"
        )));
    }
    if obj.is_instance_of::<PyDict>()
        || obj.is_instance_of::<PySet>()
        || obj.is_instance_of::<PyFrozenSet>()
    {
        return Err(PyTypeError::new_err(format!(
            "{name} must be an ordered sequence or iterator, not a mapping or set"
        )));
    }
    if obj.is_exact_instance_of::<PyList>() || obj.is_exact_instance_of::<PyTuple>() {
        return Ok(());
    }
    let (mapping, set_abc) = resolve_abc_types(obj.py())?;
    if obj.is_instance(&mapping)? || obj.is_instance(&set_abc)? {
        return Err(PyTypeError::new_err(format!(
            "{name} must be an ordered sequence or iterator, not a mapping or set"
        )));
    }
    Ok(())
}

pub(crate) fn try_clone_slice<T: Copy>(slice: &[T], name: &str) -> PyResult<Vec<T>> {
    let mut out = Vec::new();
    out.try_reserve_exact(slice.len())
        .map_err(|_| PyMemoryError::new_err(format!("failed to allocate {name}")))?;
    out.extend_from_slice(slice);
    Ok(out)
}

fn try_push<T>(vec: &mut Vec<T>, item: T, name: &str) -> PyResult<()> {
    vec.try_reserve(1)
        .map_err(|_| PyMemoryError::new_err(format!("failed to allocate {name}")))?;
    vec.push(item);
    Ok(())
}

fn check_builtin_len_cap(obj: &Bound<'_, PyAny>, name: &str, max_len: usize) -> PyResult<()> {
    // Only preflight exact built-in list/tuple lengths so untrusted __len__ overrides
    // cannot raise and have exceptions (including KeyboardInterrupt) swallowed.
    if obj.is_exact_instance_of::<PyList>() || obj.is_exact_instance_of::<PyTuple>() {
        let len = obj.len()?;
        if len > max_len {
            return Err(PyValueError::new_err(format!(
                "{name} length {len} exceeds cap {max_len}"
            )));
        }
    }
    Ok(())
}

/// Converts each item as it comes, so that no more than one Python object is held.
pub(crate) fn extract_bounded_vec<'py, T>(
    obj: &Bound<'py, PyAny>,
    name: &str,
    max_len: usize,
    mut convert: impl FnMut(Bound<'py, PyAny>) -> PyResult<T>,
) -> PyResult<Vec<T>> {
    reject_non_sequence_iterable(obj, name)?;
    check_builtin_len_cap(obj, name, max_len)?;
    let iter = obj.try_iter()?;
    let mut out = Vec::new();
    for item in iter {
        let item = item?;
        if out.len() >= max_len {
            return Err(PyValueError::new_err(format!(
                "{name} length exceeds cap {max_len}"
            )));
        }
        try_push(&mut out, convert(item)?, name)?;
    }
    Ok(out)
}

pub(crate) fn extract_bounded_any_vec<'py>(
    obj: &Bound<'py, PyAny>,
    name: &str,
    max_len: usize,
) -> PyResult<Vec<Bound<'py, PyAny>>> {
    extract_bounded_vec(obj, name, max_len, Ok)
}

pub(crate) fn extract_bounded_f64_vec(
    obj: &Bound<'_, PyAny>,
    name: &str,
    max_len: usize,
) -> PyResult<Vec<f64>> {
    extract_bounded_vec(obj, name, max_len, |item| item.extract())
}

/// The entries that `dict` has now. Converting one can run Python code that changes the
/// dictionary, which ends an iteration over it in a panic; collecting them runs none.
pub(crate) fn extract_bounded_entries<'py>(
    dict: &Bound<'py, PyDict>,
    name: &str,
    max_len: usize,
) -> PyResult<Vec<(Bound<'py, PyAny>, Bound<'py, PyAny>)>> {
    let len = dict.len();
    if len > max_len {
        return Err(PyValueError::new_err(format!(
            "{name} length {len} exceeds cap {max_len}"
        )));
    }
    let mut out = Vec::new();
    for entry in dict {
        try_push(&mut out, entry, name)?;
    }
    Ok(out)
}

pub(crate) fn extract_bounded_i128_vec(
    obj: &Bound<'_, PyAny>,
    name: &str,
    max_len: usize,
) -> PyResult<Vec<i128>> {
    let items = extract_bounded_any_vec(obj, name, max_len)?;
    items
        .iter()
        .enumerate()
        .map(|(idx, item)| extract_i128(item, &format!("{name}[{idx}]")))
        .collect()
}

pub(crate) fn extract_bounded_pyref_vec<'py, T: pyo3::PyClass>(
    obj: &Bound<'py, PyAny>,
    name: &str,
    max_len: usize,
) -> PyResult<Vec<PyRef<'py, T>>> {
    let items = extract_bounded_any_vec(obj, name, max_len)?;
    items
        .into_iter()
        .map(|item| item.extract::<PyRef<'py, T>>().map_err(PyErr::from))
        .collect()
}

pub(crate) fn extract_f64_strict(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<f64> {
    if obj.is_instance_of::<PyBool>() {
        return Err(PyTypeError::new_err(format!(
            "{name} must be a float or int, not bool"
        )));
    }
    obj.extract::<f64>()
}

pub(crate) fn extract_bool(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<bool> {
    if !obj.is_exact_instance_of::<PyBool>() {
        return Err(PyTypeError::new_err(format!("{name} must be a bool")));
    }
    obj.extract::<bool>()
}

pub(crate) fn extract_i16(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<i16> {
    require_exact_int(obj, name)?;
    obj.extract::<i16>()
        .map_err(|_| PyOverflowError::new_err(format!("{name} out of i16 range")))
}

pub(crate) fn extract_i64(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<i64> {
    require_exact_int(obj, name)?;
    obj.extract::<i64>()
        .map_err(|_| PyOverflowError::new_err(format!("{name} out of i64 range")))
}

pub(crate) fn extract_u32(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<u32> {
    require_exact_int(obj, name)?;
    obj.extract::<u32>()
        .map_err(|_| PyOverflowError::new_err(format!("{name} out of u32 range")))
}

pub(crate) fn extract_u64(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<u64> {
    require_exact_int(obj, name)?;
    obj.extract::<u64>()
        .map_err(|_| PyOverflowError::new_err(format!("{name} out of u64 range")))
}

pub(crate) fn extract_usize(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<usize> {
    require_exact_int(obj, name)?;
    obj.extract::<usize>()
        .map_err(|_| PyOverflowError::new_err(format!("{name} out of usize range")))
}

pub(crate) fn extract_u128(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<u128> {
    require_exact_int(obj, name)?;
    // Preflight sign and bit_length before ABI3 128-bit extraction so huge ints
    // are rejected without right-shift copies under the GIL.
    if obj.lt(0)? {
        return Err(PyOverflowError::new_err(format!(
            "{name} out of u128 range"
        )));
    }
    let bit_len: usize = obj.call_method0("bit_length")?.extract()?;
    if bit_len > 128 {
        return Err(PyOverflowError::new_err(format!(
            "{name} out of u128 range"
        )));
    }
    obj.extract::<u128>()
}

pub(crate) fn extract_i128(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<i128> {
    require_exact_int(obj, name)?;
    // Preflight bit_length before ABI3 128-bit extraction; `(-2**127).bit_length() == 128`
    // is preserved and passed through to exact `i128` extraction, while >128-bit inputs
    // fail immediately without allocating shifted copies.
    let bit_len: usize = obj.call_method0("bit_length")?.extract()?;
    if bit_len > 128 {
        return Err(PyOverflowError::new_err(format!(
            "{name} out of i128 range"
        )));
    }
    obj.extract::<i128>()
}

pub(crate) fn extract_u256_limbs(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<[u64; 4]> {
    require_exact_int(obj, name)?;
    let is_neg: bool = obj.lt(0)?;
    if is_neg {
        return Err(PyOverflowError::new_err(format!(
            "{name} out of 256-bit unsigned range"
        )));
    }
    let bit_len: usize = obj.call_method0("bit_length")?.extract()?;
    if bit_len > 256 {
        return Err(PyOverflowError::new_err(format!(
            "{name} exceeds 256-bit unsigned range"
        )));
    }
    let bytes: Vec<u8> = obj
        .call_method1("to_bytes", (32usize, "little"))?
        .extract()?;
    limbs_from_32_le(&bytes, name)
}

pub(crate) fn extract_i256(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<I256> {
    require_exact_int(obj, name)?;
    // Check bit_length before negating so oversized negative integers are rejected without copying.
    let bit_len: usize = obj.call_method0("bit_length")?.extract()?;
    if bit_len > 256 {
        return Err(PyOverflowError::new_err(format!(
            "{name} magnitude exceeds 256-bit I256 range"
        )));
    }
    let negative: bool = obj.lt(0)?;
    let mag = if negative { obj.neg()? } else { obj.clone() };
    let bytes: Vec<u8> = mag
        .call_method1("to_bytes", (32usize, "little"))?
        .extract()?;
    let limbs = limbs_from_32_le(&bytes, name)?;
    if limbs == [0, 0, 0, 0] {
        Ok(I256_ZERO)
    } else {
        Ok(I256 { negative, limbs })
    }
}

pub(crate) fn i256_to_py(py: Python<'_>, val: I256) -> PyResult<Py<PyAny>> {
    let mut bytes = [0u8; 32];
    for (idx, limb) in val.limbs.into_iter().enumerate() {
        bytes[idx * 8..(idx + 1) * 8].copy_from_slice(&limb.to_le_bytes());
    }
    let int_ty = py.get_type::<PyInt>();
    let py_mag = int_ty.call_method1("from_bytes", (bytes.as_slice(), "little"))?;
    if val.negative && val.limbs != [0, 0, 0, 0] {
        Ok(py_mag.neg()?.unbind())
    } else {
        Ok(py_mag.unbind())
    }
}

fn bigint_to_py(py: Python<'_>, value: &BigInt) -> PyResult<Py<PyAny>> {
    let bytes = value.to_signed_bytes_le();
    let int_ty = py.get_type::<PyInt>();
    let kwargs = pyo3::types::PyDict::new(py);
    kwargs.set_item("signed", true)?;
    let py_int = int_ty.call_method("from_bytes", (bytes.as_slice(), "little"), Some(&kwargs))?;
    Ok(py_int.unbind())
}

pub(crate) fn extract_big_int(
    obj: &Bound<'_, PyAny>,
    name: &str,
    max_bits: usize,
) -> PyResult<BigInt> {
    require_exact_int(obj, name)?;
    let bit_len: usize = obj.call_method0("bit_length")?.extract()?;
    if bit_len > max_bits {
        return Err(PyOverflowError::new_err(format!(
            "{name} bit length {bit_len} exceeds cap {max_bits}"
        )));
    }
    let byte_len = (bit_len / 8) + 1;
    let kwargs = PyDict::new(obj.py());
    kwargs.set_item("signed", true)?;
    let bytes: Vec<u8> = obj
        .call_method("to_bytes", (byte_len, "little"), Some(&kwargs))?
        .extract()?;
    Ok(BigInt::from_signed_bytes_le(&bytes))
}

/// Maximum character length allowed for short discriminator/tag strings before
/// copying them into Rust.
pub(crate) const MAX_TAG_STR_LEN: usize = 64;

/// Extracts a short exact Python `str` (`<= MAX_TAG_STR_LEN` chars) without
/// dispatching to subclass `__len__` or allocating oversized strings.
pub(crate) fn extract_tag_str(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<String> {
    if !obj.is_exact_instance_of::<PyString>() {
        return Err(PyTypeError::new_err(format!("{name} must be an exact str")));
    }
    let py_str = obj.cast::<PyString>()?;
    let len = py_str.len()?;
    if len > MAX_TAG_STR_LEN {
        return Err(PyValueError::new_err(format!(
            "{name} exceeds maximum tag length of {MAX_TAG_STR_LEN} characters"
        )));
    }
    py_str.extract::<String>()
}

/// Unnormalized rational components extracted under the GIL without running
/// expensive GCD reduction. Exact `int` and exact `fractions.Fraction` values
/// are already canonical (`needs_reduce == false`); `(num, den)` tuples and
/// `Fraction` subclasses carry `needs_reduce == true` and are reduced off-GIL
/// only after budget checks.
#[derive(Clone, Debug)]
pub(crate) struct RawRational {
    pub(crate) num: BigInt,
    pub(crate) den: BigInt,
    pub(crate) needs_reduce: bool,
}

impl RawRational {
    /// Conservative 64-bit word count of numerator and denominator magnitudes.
    pub(crate) fn words(&self) -> u64 {
        let nw = self.num.bits().div_ceil(64).max(1);
        let dw = self.den.bits().div_ceil(64).max(1);
        nw.saturating_add(dw)
    }

    /// Conservative quadratic GCD work bound (`0` when already canonical).
    pub(crate) fn gcd_work(&self) -> u64 {
        if !self.needs_reduce {
            return 0;
        }
        let w = self.words();
        w.saturating_mul(w)
    }

    /// Converts into a canonical `BigRational`, performing GCD reduction only
    /// when `needs_reduce` is `true` (intended to run off the GIL).
    pub(crate) fn into_canonical(self) -> BigRational {
        if self.needs_reduce {
            BigRational::new(self.num, self.den)
        } else {
            BigRational::new_raw(self.num, self.den)
        }
    }
}

/// Extracts exact rational components without running GCD under the GIL.
pub(crate) fn extract_raw_rational(
    obj: &Bound<'_, PyAny>,
    name: &str,
    max_bits: usize,
) -> PyResult<RawRational> {
    if obj.is_exact_instance_of::<PyInt>() {
        return Ok(RawRational {
            num: extract_big_int(obj, name, max_bits)?,
            den: BigInt::from(1u8),
            needs_reduce: false,
        });
    }
    if obj.is_exact_instance_of::<PyTuple>() {
        let tup = obj.cast::<PyTuple>()?;
        if tup.len() != 2 {
            return Err(PyValueError::new_err(format!(
                "{name} tuple must have length 2 (numerator, denominator)"
            )));
        }
        let num = extract_big_int(&tup.get_item(0)?, &format!("{name}.numerator"), max_bits)?;
        let den = extract_big_int(&tup.get_item(1)?, &format!("{name}.denominator"), max_bits)?;
        if den == BigInt::from(0u8) {
            return Err(PyValueError::new_err(format!(
                "{name} denominator must be nonzero"
            )));
        }
        return Ok(RawRational {
            num,
            den,
            needs_reduce: true,
        });
    }
    let fraction_cls = resolve_fraction_cls(obj.py())?;
    if obj.is_instance(&fraction_cls)? {
        let exact_fraction = obj.get_type().is(&fraction_cls);
        let num_obj = obj.getattr("numerator")?;
        let den_obj = obj.getattr("denominator")?;
        let num = extract_big_int(&num_obj, &format!("{name}.numerator"), max_bits)?;
        let den = extract_big_int(&den_obj, &format!("{name}.denominator"), max_bits)?;
        if den == BigInt::from(0u8) {
            return Err(PyValueError::new_err(format!(
                "{name} denominator must be nonzero"
            )));
        }
        let positive_den = den > BigInt::from(0u8);
        return Ok(RawRational {
            num,
            den,
            needs_reduce: !(exact_fraction && positive_den),
        });
    }
    Err(PyTypeError::new_err(format!(
        "{name} must be an exact int, fractions.Fraction, or (num, den) tuple"
    )))
}

pub(crate) fn big_rational_to_fraction(py: Python<'_>, value: &BigRational) -> PyResult<Py<PyAny>> {
    let fraction_cls = resolve_fraction_cls(py)?;
    let num = bigint_to_py(py, value.numer())?;
    let den = bigint_to_py(py, value.denom())?;
    Ok(fraction_cls.call1((num, den))?.unbind())
}

fn limbs_from_32_le(bytes: &[u8], name: &str) -> PyResult<[u64; 4]> {
    if bytes.len() != 32 {
        return Err(PyValueError::new_err(format!(
            "{name} integer serialization produced {} bytes instead of 32",
            bytes.len()
        )));
    }
    let mut limbs = [0u64; 4];
    for (idx, slot) in limbs.iter_mut().enumerate() {
        let mut chunk = [0u8; 8];
        chunk.copy_from_slice(&bytes[idx * 8..(idx + 1) * 8]);
        *slot = u64::from_le_bytes(chunk);
    }
    Ok(limbs)
}
