//! `nocompiler-rel` replacement (split out of `prove.rs`, P10).

pub mod context;

// The replacement generators and deployment, under their layout names.
pub use crate::deploy as deployment;
pub use crate::l4gen as generate;
pub use crate::l4multi as multi;
