//! What each operation gives, as the interpreter has it: on the low bits of words, which gives one whose high bits are 0.

#![expect(clippy::inline_always, reason = "the operation and the type are constants where a step calls these, and little is left")]

use crate::bytecode::Trap;
use crate::op::{Binary, Compare, Convert, Overflowing, Rep, Unary};

/// The low bits of `x` that a value of `ty` has.
#[inline(always)]
pub(crate) fn low(ty: Rep, x: u64) -> u64 {
    match ty {
        Rep::Bool => x & 1,
        Rep::I32 | Rep::F32 => x & 0xFFFF_FFFF,
        _ => x,
    }
}

#[inline(always)]
#[expect(clippy::cast_possible_truncation, reason = "the low half is what is wanted")]
fn signed(ty: Rep, x: u64) -> i64 {
    if ty == Rep::I32 { (x as u32).cast_signed().into() } else { x.cast_signed() }
}

/// Exact.
#[inline(always)]
#[expect(clippy::cast_possible_truncation, reason = "the low half is the value")]
fn float(ty: Rep, x: u64) -> f64 {
    if ty == Rep::F32 { f32::from_bits(x as u32).into() } else { f64::from_bits(x) }
}

/// `f64` has more than twice the digits of `f32`: one operation in it, rounded, is the operation in `f32`.
#[inline(always)]
#[expect(clippy::cast_possible_truncation, reason = "it is rounded")]
fn rounded(ty: Rep, x: f64) -> u64 {
    if ty == Rep::F32 { (x as f32).to_bits().into() } else { x.to_bits() }
}

#[inline(always)]
fn width(ty: Rep) -> u32 {
    if ty == Rep::I32 { 32 } else { 64 }
}

#[inline(always)]
pub(crate) fn binary(op: Binary, ty: Rep, a: u64, b: u64) -> Result<u64, Trap> {
    let (a, b) = (low(ty, a), low(ty, b));
    if ty.is_float() {
        let (x, y) = (float(ty, a), float(ty, b));
        // Total order puts -0 below 0
        let least = |x: f64, y: f64| {
            if x.is_nan() || y.is_nan() {
                f64::NAN
            } else if x.total_cmp(&y).is_lt() {
                x
            } else {
                y
            }
        };
        return Ok(rounded(
            ty,
            match op {
                Binary::Add => x + y,
                Binary::Sub => x - y,
                Binary::Mul => x * y,
                Binary::Div => x / y,
                Binary::Min => least(x, y),
                Binary::Max => -least(-x, -y),
                Binary::CopySign => {
                    // On the bits: a NaN keeps its payload
                    let sign = 1 << (if ty == Rep::F32 { 31 } else { 63 });
                    return Ok(a & !sign | b & sign);
                }
                _ => unreachable!("{op:?} of floats"),
            },
        ));
    }
    let (x, y) = (signed(ty, a), signed(ty, b));
    let w = width(ty);
    let n = u32::try_from(b % u64::from(w)).expect("less than 64");
    let r = match op {
        Binary::Add => a.wrapping_add(b),
        Binary::Sub => a.wrapping_sub(b),
        Binary::Mul => a.wrapping_mul(b),
        Binary::Div | Binary::DivU | Binary::Rem | Binary::RemU if b == 0 => return Err(Trap::DivideByZero),
        Binary::Div => {
            let q = x.checked_div(y).ok_or(Trap::Overflow)?;
            if q == 1 << 31 && ty == Rep::I32 {
                return Err(Trap::Overflow);
            }
            q.cast_unsigned()
        }
        Binary::DivU => a / b,
        Binary::Rem => x.wrapping_rem(y).cast_unsigned(),
        Binary::RemU => a % b,
        Binary::And => a & b,
        Binary::Or => a | b,
        Binary::Xor => a ^ b,
        Binary::Shl => a << n,
        Binary::Shr => (x >> n).cast_unsigned(),
        Binary::ShrU => a >> n,
        Binary::Rotl => a << n | a.checked_shr(w - n).unwrap_or(0),
        Binary::Rotr => a >> n | a.checked_shl(w - n).unwrap_or(0),
        Binary::Min => x.min(y).cast_unsigned(),
        Binary::Max => x.max(y).cast_unsigned(),
        Binary::CopySign => unreachable!("{op:?} of integers"),
    };
    Ok(low(ty, r))
}

/// `None` when the result does not fit.
#[inline(always)]
pub(crate) fn overflowing(op: Overflowing, ty: Rep, a: u64, b: u64) -> Option<u64> {
    let (x, y) = (signed(ty, a), signed(ty, b));
    let r = match op {
        Overflowing::Add => x.checked_add(y),
        Overflowing::Sub => x.checked_sub(y),
        Overflowing::Mul => x.checked_mul(y),
    }?;
    (ty == Rep::I64 || i32::try_from(r).is_ok()).then(|| low(ty, r.cast_unsigned()))
}

#[inline(always)]
pub(crate) fn unary(op: Unary, ty: Rep, a: u64) -> u64 {
    let a = low(ty, a);
    if ty.is_float() {
        let sign = 1 << (if ty == Rep::F32 { 31 } else { 63 });
        let x = float(ty, a);
        return rounded(
            ty,
            match op {
                Unary::Neg => return a ^ sign,
                Unary::Abs => return a & !sign,
                Unary::Sqrt => x.sqrt(),
                Unary::Ceil => x.ceil(),
                Unary::Floor => x.floor(),
                Unary::Trunc => x.trunc(),
                Unary::Nearest => x.round_ties_even(),
                _ => unreachable!("{op:?} of floats"),
            },
        );
    }
    let x = signed(ty, a);
    let extended = |bits: u32| (x << (64 - bits) >> (64 - bits)).cast_unsigned();
    let r = match op {
        Unary::Neg => a.wrapping_neg(),
        Unary::Abs => x.wrapping_abs().cast_unsigned(),
        Unary::Clz => u64::from(a.leading_zeros() - (64 - width(ty))),
        Unary::Ctz => u64::from(a.trailing_zeros().min(width(ty))),
        Unary::Popcnt => u64::from(a.count_ones()),
        Unary::Sext8 => extended(8),
        Unary::Sext16 => extended(16),
        Unary::Sext32 => extended(32),
        _ => unreachable!("{op:?} of integers"),
    };
    low(ty, r)
}

#[inline(always)]
#[expect(clippy::float_cmp, reason = "that is the operation")]
pub(crate) fn compare(op: Compare, ty: Rep, a: u64, b: u64) -> bool {
    let (a, b) = (low(ty, a), low(ty, b));
    if ty.is_float() {
        let (x, y) = (float(ty, a), float(ty, b));
        return match op {
            Compare::Eq => x == y,
            Compare::Ne => x != y,
            Compare::Lt => x < y,
            Compare::Le => x <= y,
            Compare::LtU | Compare::LeU => unreachable!("{op:?} of floats"),
        };
    }
    let (x, y) = (signed(ty, a), signed(ty, b));
    match op {
        Compare::Eq => a == b,
        Compare::Ne => a != b,
        Compare::Lt => x < y,
        Compare::LtU => a < b,
        Compare::Le => x <= y,
        Compare::LeU => a <= b,
    }
}

#[inline(always)]
#[expect(clippy::cast_possible_truncation, clippy::cast_precision_loss, clippy::cast_sign_loss, reason = "that is what is asked for: they saturate and round")]
pub(crate) fn convert(op: Convert, from: Rep, to: Rep, a: u64) -> u64 {
    let a = low(from, a);
    let (x, f) = (signed(from, a), float(from, a));
    match (op, to) {
        (Convert::Bits, _) => low(to, a),
        (Convert::Sext, _) => x.cast_unsigned(),
        // Not by way of the other float: that would round twice
        (Convert::IntToFloat, Rep::F32) => (x as f32).to_bits().into(),
        (Convert::IntToFloat, _) => (x as f64).to_bits(),
        (Convert::UintToFloat, Rep::F32) => (a as f32).to_bits().into(),
        (Convert::UintToFloat, _) => (a as f64).to_bits(),
        (Convert::FloatToInt | Convert::Truncate, Rep::I32) => (f as i32).cast_unsigned().into(),
        (Convert::FloatToInt | Convert::Truncate, _) => (f as i64).cast_unsigned(),
        (Convert::FloatToUint, Rep::I32) => (f as u32).into(),
        (Convert::FloatToUint, _) => f as u64,
        (Convert::Float, _) => rounded(to, f),
    }
}

/// The value of `ty` that these bytes, as many as were read and the high ones 0, are in memory.
#[inline(always)]
pub(crate) fn loaded(ty: Rep, bytes: u8, sign: bool, x: u64) -> u64 {
    let unused = 64 - 8 * u32::from(bytes);
    low(ty, if sign && ty.is_integer() { (x.cast_signed() << unused >> unused).cast_unsigned() } else { x })
}
