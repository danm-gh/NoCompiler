//! `nocompiler-rel` checker (split out of `prove.rs`, P10).

pub mod bv;
pub mod dag;
pub mod general;

// The Rust relational checker, under its layout name.
pub use crate::check as rust;
