import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
Anti-correlated tree-noise cancellation for DP-FTRL incremental weights.

Each step publishes `w_t = w0 - eta * (G_t + Z_t)`, where `Z_t` is the tree
noise on the prefix sum `G_t`. The one-step difference subtracts the previous
tree noise, so intermediate noises cancel in a telescope and only the final
tree noise remains.
-/

namespace VerifiedDPFTRL.FTRLPrefixStateUpdate

/-- Linear FTRL weight on a noisy prefix sum. -/
def ftrlWeight (w0 eta prefixG treeNoise : ℝ) : ℝ :=
  w0 - eta * (prefixG + treeNoise)

/-- One incremental step removes the previous tree noise and adds the new gradient and noise. -/
theorem incremental_step_subtracts_previous_tree_noise
    (w0 eta Gprev gt Zcurr Zprev : ℝ) :
    ftrlWeight w0 eta (Gprev + gt) Zcurr - ftrlWeight w0 eta Gprev Zprev =
      -eta * (gt + (Zcurr - Zprev)) := by
  unfold ftrlWeight
  ring

/-- Starting from zero prefix and zero tree noise, three steps equal the final weight minus `w0`. -/
theorem telescope_from_zero_noise_equals_final_weight
    (w0 eta g1 g2 g3 Z1 Z2 Z3 : ℝ) :
    (ftrlWeight w0 eta g1 Z1 - ftrlWeight w0 eta 0 0) +
        (ftrlWeight w0 eta (g1 + g2) Z2 - ftrlWeight w0 eta g1 Z1) +
        (ftrlWeight w0 eta (g1 + g2 + g3) Z3 - ftrlWeight w0 eta (g1 + g2) Z2) =
      ftrlWeight w0 eta (g1 + g2 + g3) Z3 - w0 := by
  unfold ftrlWeight
  ring

/-- Three incremental updates from a zero initial weight leave only the step-3 tree noise. -/
theorem telescoping_three_steps_leaves_only_final_tree_noise
    (w0 eta g1 g2 g3 Z1 Z2 Z3 : ℝ) :
    (w0 - eta * (g1 + Z1) - w0) +
        ((w0 - eta * (g1 + g2 + Z2)) - (w0 - eta * (g1 + Z1))) +
        ((w0 - eta * (g1 + g2 + g3 + Z3)) - (w0 - eta * (g1 + g2 + Z2))) =
      -eta * (g1 + g2 + g3 + Z3) := by
  ring

end VerifiedDPFTRL.FTRLPrefixStateUpdate
