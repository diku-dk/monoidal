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

Nightly forwarding-functor regression
====================================
functor_forwarding.fut is a 13-line standalone reduction of the nightly
failure in the M5 NestingArrays tests. No imports, JSON, arrays, reductions,
sum types, or nonempty module arguments are needed. The input/output function
is simply the i64 identity function.

Reproduced on 2026-12-02 with the official native macOS aarch64 nightly:
Futhark 0.30.0 prerelease, compiled with GHC 9.14.1. The original CI failure
used Linux nightly commit 580f1c25c2c4b51337a2c0e5909d711995bbe497 (GHC 9.12.3).
The local nightly version output does not include a Git revision, so these
are not asserted to be identical compiler builds.

  futhark check --Werror compiler-repros/functor_forwarding.fut
  futhark dev --defunctionalise compiler-repros/functor_forwarding.fut
  futhark c --Werror compiler-repros/functor_forwarding.fut -o /tmp/forwarding

The check succeeds without warnings. Both compilation commands fail with:

  Internal compiler error (unhandled IO exception).
  defuncApplyArg: cannot apply StaticVal
  Dynamic (Scalar (Prim (Signed Int64)))
  Function name: defunc_0_select
  Argument: x

The immediate symptom is visible one stage earlier:

  futhark dev --monomorphise compiler-repros/functor_forwarding.fut

Its output contains a call to select but no definition of select. The
workaround's monomorphised output contains both. This points to a missing
function definition during/before monomorphisation; it does not establish
which compiler transformation first introduces the defect.

functor_forwarding_workaround.fut changes only:

  module Make (E:{}) = Builder E

to:

  module Make = Builder

The workaround checks and compiles on nightly. With input 42i64 its executable
prints 42i64. Removing the enclosing Library signature also avoided the
failure in the larger reduction.

The library uses the complementary workaround: NestingArrays.View explicitly
binds each functor's arguments and applies the shared ViewBuilder functor to
those arguments, rather than forwarding the whole functor-containing module.
This preserves the public signature and shares the existing implementation.
All five formerly failing programs pass defunctionalisation with this change
on both 0.29.1 and the local nightly.

Both files check and compile with native Futhark 0.29.1 (GHC 9.14.1), and both
executables return 42i64 for input 42i64. All four checks/compilations were
performed with --Werror. Thus this example demonstrates a nightly regression,
unlike the separate nested_functor_argument example above.

These expected-failure compiler reproducers intentionally remain outside lib
and the ordinary regression suite. No upstream issue has been filed.
