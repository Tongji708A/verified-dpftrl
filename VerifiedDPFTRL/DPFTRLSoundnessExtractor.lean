import Mathlib.Tactic.NormNum

/-!
Two concrete ICML 2021 counterexamples for differentially private FTRL.

Independent per-step noise of variance `1` over `T = 2^12 = 4096` steps
has final-iterate variance `4096`. A binary-tree root of height `k = 12`
has variance `(k + 1) * 1 = 13`. The ratio `4096 / 13` is just over `315`,
so the uncorrelated walk is strictly more than `315` times noisier:
`4096 > 315 * 13`.

Equal-weight `(1/2, 1/2)` fusion of a parent estimator of variance `1`
with the sum of two children of variance `2` yields variance `3/4`.
Honaker inverse-variance fusion yields variance `2/3`, which is strictly
smaller.
-/

namespace VerifiedDPFTRL.DPFTRLSoundnessExtractor

/-- Binary-tree root variance at height `k = 12` with unit leaf noise is `13`. -/
theorem tree_root_variance_at_height_twelve :
    (12 + 1) * (1 : ℕ) = 13 := by
  decide

/-- Uncorrelated step noise of variance `1` over `T = 4096` steps is more than
`315` times the binary-tree root variance `(12 + 1) * 1 = 13`. -/
theorem uncorrelated_step_noise_accumulates_linearly_in_T :
    (4096 : ℕ) > 315 * 13 := by
  decide

/-- Equal-weight parent/child fusion has variance `3/4`, strictly above
Honaker's fused variance `2/3`. -/
theorem naive_half_half_parent_child_fusion_worse_than_honaker :
    ((1 / 2 : ℚ) ^ 2) * 1 + ((1 / 2 : ℚ) ^ 2) * 2 = 3 / 4 ∧ (2 / 3 : ℚ) < 3 / 4 := by
  norm_num

end VerifiedDPFTRL.DPFTRLSoundnessExtractor
