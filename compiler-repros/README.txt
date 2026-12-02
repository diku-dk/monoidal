Nested functor argument compiler failure
=======================================
Reproduced with native ARM64 Futhark 0.29.1 (GHC 9.14.1) on the development Mac.
The reproducer is standalone: it does not import monoidal or any other file.

  futhark check compiler-repros/nested_functor_argument.fut
  futhark c -v compiler-repros/nested_functor_argument.fut -o /tmp/nested-functor

The check succeeds. Compilation fails during Monomorphising with:

  Internal compiler error (unhandled IO exception).
  typeSubstsM: mismatched types:
  (i64, i64)
  t

The only change in nested_functor_argument_workaround.fut is to bind Body E
to a module before passing it to Use. That version compiles and prints 0i64:

  futhark c compiler-repros/nested_functor_argument_workaround.fut -o /tmp/nested-functor-ok
  /tmp/nested-functor-ok

This was reduced from an M5 pair-array parser. Larger forms stalled during
monomorphisation instead of producing this diagnostic. The small reproducer
shows a module/type-substitution failure; it is not evidence that every
larger compilation problem has the same cause. Keep these files outside lib
so the expected compiler failure is not part of the ordinary regression suite.
