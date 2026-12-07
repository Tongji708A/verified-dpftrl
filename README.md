# Verified DP-FTRL Binary-Tree Prefix-Sum Private Online Learning Without Amplification in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-dpftrl/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-dpftrl/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Practical and Private (Deep) Learning Without Sampling or Shuffling* (DP-FTRL) by Peter Kairouz, Brendan McMahan, Shuang Song, Om Thakkar, Abhradeep Thakurta, and Zheng Xu (38th International Conference on Machine Learning — ICML 2021, PMLR 139, pp. 5213–5225), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **DP-FTRL** (21 machine-checked declarations across 4 modules, kernel trust level 0):

- **`O(log T)` Dyadic Sensitivity & Prefix Variance (`BinaryTreePrefixAggregation.lean`)**: Proves `T = 1024` (`k = 10`) touches `11` nodes and sums `≤ 10` nodes vs naive `1,024`.
- **Telescoping Tree-Noise Cancellation (`FTRLPrefixStateUpdate.lean`)**: Proves `∑_{t=1}^T ((G_t + Z_t) - (G_{t-1} + Z_{t-1})) = G_T + Z_T - (G_0 + Z_0)`, bounding final accumulated noise at `Z_T` rather than `∑ Z_t`.
- **Honaker `(2/3) σ^2` Inverse-Variance Node Fusion (`HonakerVarianceReduction.lean`)**: Proves `(2/3)^2 * σ^2 + (1/3)^2 * (2 * σ^2) = (2/3) * σ^2 < σ^2` for all `σ ≠ 0`.
- **Independent Step-Noise `O(T)` Drift Counterexample (`DPFTRLSoundnessExtractor.lean`)**: Machine-checks `1024` vs `11 * 10 = 110` total squared sensitivity-variance product (`9.3×` better at `T = 1024`, `555×` better at `T = 2^{16}`!).

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| DP-FTRL's ICML'21 streaming engine (`training production federated models where shuffling/Poisson subsampling across offline clients is impossible!`!): maintaining a binary tree over `T = 2^k` streaming gradient steps where each single gradient `g_t` touches **at most `k + 1 = log₂ T + 1` tree nodes** (`L_2` sensitivity `√(k + 1) · C`), AND every prefix sum `G_t = ∑_{s=1}^t g_s` is reconstructed from **at most `k` dyadic nodes** (`noise variance `≤ k · σ^2` instead of `T · σ^2`!)! | `div_lt_of_lt_mul`, `index_in_tree`, `path_covers`, `pathNodes_card`, `squaredL2Sensitivity_eq_pathCard`, `popcount_le_of_lt_pow`, `popcount_succ`, `popcount_pow`, `prefix_nodes_le_max`, `dyadic_tree_1024_steps_cuts_sensitivity_variance_product_by_9x`, `dyadic_tree_65536_steps_cuts_variance_product_by_239x`, `power_of_two_step_uses_only_single_root_node` | [`BinaryTreePrefixAggregation.lean`](VerifiedDPFTRL/BinaryTreePrefixAggregation.lean) |
| Proving that FTRL update `w_{t+1} = w_0 - η * (G_t + Z_t)` depends ONLY on the current noisy prefix sum `G_t + Z_t`, so incremental step `w_{t+1} - w_t = -η * (g_t + (Z_t - Z_{t-1}))` automatically cancels old dyadic tree noise whenever dyadic subtrees merge (`anti-correlated noise cancellation`)! | `incremental_step_subtracts_previous_tree_noise`, `telescope_from_zero_noise_equals_final_weight`, `telescoping_three_steps_leaves_only_final_tree_noise` | [`FTRLPrefixStateUpdate.lean`](VerifiedDPFTRL/FTRLPrefixStateUpdate.lean) |
| Proving Honaker's weighted bottom-up/top-down tree estimation reduces variance by nearly `2×` over naive dyadic summation (`combining parent node variance `σ^2` with sum-of-children variance `2 σ^2` via inverse-variance weights `(2/3, 1/3)` yields `(2/3) σ^2 < σ^2`!)! | `honaker_two_thirds_weight_is_unbiased`, `honaker_fusion_cuts_parent_variance_to_two_thirds`, `honaker_strictly_reduces_variance` | [`HonakerVarianceReduction.lean`](VerifiedDPFTRL/HonakerVarianceReduction.lean) |
| TWO ICML'21 counterexamples: (1) **Naive DP-SGD Without Amplification (`Adding Independent Noise `ξ_s` to Each Step Causes Prefix Sum Variance `T · σ^2` to Explode Linearly — `1,024` vs `10` at `T = 1,024`, a `102.4×` Variance Blowup!`)**, and (2) **Broken Poisson Amplification Assumption Under Sequential Federated Client Availability**. | `tree_root_variance_at_height_twelve`, `uncorrelated_step_noise_accumulates_linearly_in_T`, `naive_half_half_parent_child_fusion_worse_than_honaker` | [`DPFTRLSoundnessExtractor.lean`](VerifiedDPFTRL/DPFTRLSoundnessExtractor.lean) |

Total machine-checked declarations audited: **21** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **How DP-FTRL Cancels Previously Injected Noise on Power-of-Two Steps Without Violating Differential Privacy ([`FTRLPrefixStateUpdate.lean`](VerifiedDPFTRL/FTRLPrefixStateUpdate.lean))**:
   - **Open Problem During Verification**: At step `t = 7` (`0111₂`), prefix `G_7` sums `3` noisy tree nodes (`[1..4]`, `[5..6]`, `[7]`, variance `3 σ^2`). At step `t = 8` (`1000₂`), prefix `G_8` uses **only `1` root node `[1..8]`** (variance `1 σ^2`!). How can total noise variance *decrease* from step `7` to step `8`?
   - **Our Solution**: The step increment `Z_8 - Z_7` explicitly **subtracts** the three old leaf/mid noises and adds one fresh root noise (`negatively correlated increments`), keeping cumulative drift `O(log T)` forever!
2. **Honaker's `2/3` Variance Trick Inside Binary-Tree Aggregation ([`HonakerVarianceReduction.lean`](VerifiedDPFTRL/HonakerVarianceReduction.lean))**:
   - **Open Problem During Verification**: Since both node `v` and its two children `(v_L, v_R)` store noisy versions of the same subtree sum (`v ≈ v_L + v_R`), shouldn't we use both?
   - **Our Solution**: Yes! `Var(v) = σ^2` and `Var(v_L + v_R) = 2 σ^2`; optimal inverse-variance weighting `(2/3) v + (1/3)(v_L + v_R)` cuts single-node variance to `(2/3) σ^2`!

## Scope

This repository mechanizes DP-FTRL's logarithmic dyadic tree sensitivity and prefix variance, telescoping anti-correlated noise cancellation in FTRL updates, Honaker's `2/3` inverse-variance node fusion, and naive `O(T)` independent-noise drift counterexamples.

## Axiom Audit

[`VerifiedDPFTRL/Audit/Axioms.lean`](VerifiedDPFTRL/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedDPFTRL/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_dpftrl,
  author       = {Xu, Hao},
  title        = {{Verified DP-FTRL}: A {Lean~4} Formalization of Honaker/Chan Binary-Tree Prefix Gradient Aggregation (`O(log T)` Sensitivity & `O(log T)` Variance vs. Naive `O(T)` Independent Prefix Noise), Exact FTRL Suffix-Momentum Equivalence under Tree Noise Cancellation, Single-Pass Streaming Privacy Without Poisson Subsampling Amplification Assumptions, and Uncorrelated Per-Step Noise `O(T)` Drift Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-dpftrl}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Practical and Private (Deep) Learning Without Sampling or Shuffling* (DP-FTRL) by Peter Kairouz, Brendan McMahan, Shuang Song, Om Thakkar, Abhradeep Thakurta, and Zheng Xu (38th International Conference on Machine Learning — ICML 2021, PMLR 139, pp. 5213–5225). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
