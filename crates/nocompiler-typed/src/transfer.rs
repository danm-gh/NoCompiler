//! ISA-independent transfer of lowered integer expressions.

use crate::formula::Formula;
use crate::lin::Lin;

pub(crate) enum Operand<R> {
    Register(R),
    ScaledRegister(R, i128),
    Immediate(i128),
}

impl<R> Operand<R> {
    pub(crate) fn read(self, register: &mut impl FnMut(R) -> Option<Lin>) -> Option<Lin> {
        match self {
            Self::Register(key) => register(key),
            Self::ScaledRegister(key, scale) => register(key)?.scale(scale),
            Self::Immediate(value) => Some(Lin::konst(value)),
        }
    }
}

/// A shared integer datapath operation. Register write policy, flags, and the
/// target's extension of narrow results are applied by the ISA.
pub(crate) struct AddSub<R> {
    pub(crate) lhs: Operand<R>,
    pub(crate) rhs: Operand<R>,
    pub(crate) subtract: bool,
}

pub(crate) struct Arithmetic {
    pub(crate) lhs: Lin,
    pub(crate) rhs: Lin,
    pub(crate) value: Lin,
}

#[derive(Debug)]
pub(crate) struct ArithmeticOverflow;

impl<R> AddSub<R> {
    pub(crate) fn evaluate(
        self,
        mut register: impl FnMut(R) -> Option<Lin>,
    ) -> Result<Option<Arithmetic>, ArithmeticOverflow> {
        let lhs = self.lhs.read(&mut register);
        let rhs = self.rhs.read(&mut register);
        let (Some(lhs), Some(rhs)) = (lhs, rhs) else {
            return Ok(None);
        };
        let value = if self.subtract {
            lhs.sub(&rhs)
        } else {
            lhs.add(&rhs)
        }
        .ok_or(ArithmeticOverflow)?;
        Ok(Some(Arithmetic { lhs, rhs, value }))
    }
}

/// Two outgoing Typed edges, in instruction order. The ISA supplies the
/// conditions and decides where facts enter its point and whether to prune.
pub(crate) fn branch<S>(
    source: &S,
    successors: [(usize, Option<Formula>); 2],
    requirements: &[Formula],
    mut assume: impl FnMut(&S, Vec<Formula>) -> Option<S>,
) -> Vec<(usize, S)> {
    successors
        .into_iter()
        .filter_map(|(target, guard)| {
            let mut facts = requirements.to_vec();
            facts.extend(guard);
            assume(source, facts).map(|point| (target, point))
        })
        .collect()
}
