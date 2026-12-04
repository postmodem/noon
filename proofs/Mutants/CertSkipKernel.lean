import Noon
import Examples.Tiny

/-
Mutant: a certificate whose DDL text is wrong, in a module that turns the
kernel off, so `certified` is added to the environment unchecked.
`leanchecker` checks every declaration again and rejects it.
-/
open Noon

set_option maxRecDepth 4096
set_option maxHeartbeats 0
set_option debug.skipKernelTC true

namespace Mutant

def wrong : Certificate := { cert with ddl := [] }

theorem certified : certify wrong = true := by decide +kernel
theorem guarantees : Guarantees wrong := certify_sound certified

end Mutant
