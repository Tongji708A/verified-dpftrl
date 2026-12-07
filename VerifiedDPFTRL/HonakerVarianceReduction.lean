import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Honaker's `(2/3, 1/3)` inverse-variance fusion of a parent tree-noise
estimator with the sum of two independent children.

The parent noise has variance `sigSq`. The sum of the two child noises has
variance `2 * sigSq`. Weights proportional to inverse variance are `2/3` on
the parent and `1/3` on the children. The fused estimator stays unbiased for
the true subtree sum and has variance `(2/3) * sigSq`.
-/

namespace VerifiedDPFTRL.HonakerVarianceReduction

/-- The `(2/3, 1/3)` weights recover the true subtree sum `S`. -/
theorem honaker_two_thirds_weight_is_unbiased (S : ℝ) :
    (2 / 3 : ℝ) * S + (1 / 3 : ℝ) * S = S := by
  ring

/-- Inverse-variance fusion cuts parent variance from `sigSq` to `(2/3) * sigSq`. -/
theorem honaker_fusion_cuts_parent_variance_to_two_thirds (sigSq : ℝ) :
    ((2 / 3 : ℝ) ^ 2) * sigSq + ((1 / 3 : ℝ) ^ 2) * (2 * sigSq) =
      (2 / 3 : ℝ) * sigSq := by
  ring

/-- For positive parent variance the fused variance is strictly smaller. -/
theorem honaker_strictly_reduces_variance (sigSq : ℝ) (h : 0 < sigSq) :
    (2 / 3 : ℝ) * sigSq < sigSq := by
  linarith

end VerifiedDPFTRL.HonakerVarianceReduction
