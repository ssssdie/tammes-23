import DualRows
import Mathlib.Tactic.FinCases

/-! # All 4356 entries of the reconstruction residual

Check one output site (three rows) at a time to bound peak memory.
The computations use kernel reduction rather than native code.
-/

namespace Tammes23.Example
set_option maxRecDepth 32000
set_option maxHeartbeats 80000000

theorem all_blocks (i : Site) : ∀ a : Axis, ∀ j : Col, ResidualOK (some (i,a)) j := by
  fin_cases i <;> as_aux_lemma => decide +kernel

theorem all_residuals (k : Option Col) (j : Col) : ResidualOK k j := by
  cases k with
  | none => exact beta_equilibrium j
  | some k => exact all_blocks k.1 k.2 j

end Tammes23.Example
