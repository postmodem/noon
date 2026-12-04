import Noon
import Examples.Tiny

/-
Mutant: `certified` is not proved. Lean accepts the module with a warning;
the axiom audit rejects `guarantees`, which depends on `sorryAx`.
-/
open Noon

namespace Mutant

theorem certified : certify cert = true := by sorry
theorem guarantees : Guarantees cert := certify_sound certified

end Mutant
