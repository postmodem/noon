import Noon
import Examples.Tiny

/-
Mutant: `certified` is proved by compiled evaluation instead of the kernel.
Lean accepts the module; the axiom audit rejects `guarantees`, which depends
on `Lean.ofReduceBool` and `Lean.trustCompiler`.
-/
open Noon

namespace Mutant

theorem certified : certify cert = true := by native_decide
theorem guarantees : Guarantees cert := certify_sound certified

end Mutant
