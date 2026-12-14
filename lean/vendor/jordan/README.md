# Jordan curve theorem dependency

`JordanCurveTheorem/Section*.lean` comes from the `HOLLight-Lean` development in
[epfl-lara/jordan-curve-theorem](https://github.com/epfl-lara/jordan-curve-theorem/tree/e442525a662e9e3beb8205b9fa1fc99509076ded/HOLLight-Lean)
at revision `e442525a662e9e3beb8205b9fa1fc99509076ded`. The authors are LARA,
EPFL (2025), and the development is based on Thomas C. Hales's HOL Light proof.
The original copyright notices and [Apache 2.0 license](LICENSE) are included.

Only the 30 modules needed for `JordanCurveTheorem.jordan_curve_theorem` are
included. Changes backport the proof to Lean and Mathlib v4.24.0: they adjust
imports, classical decidability, lemma names, and proof elaboration. The
definition of `IsSimpleClosedCurve` and the final theorem statement are unchanged.
