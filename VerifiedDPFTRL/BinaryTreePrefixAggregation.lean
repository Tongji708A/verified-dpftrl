import Mathlib.Data.Finset.Card

/-!
Logarithmic dyadic sensitivity and prefix-variance collapse for the binary-tree
aggregator used by DP-FTRL (Kairouz–McMahan–Song, ICML 2021).

A complete binary tree of height `k` releases one noisy sum per dyadic node.
One stream step lies on a single root-to-leaf path of `k + 1` nodes, so the
squared `ℓ₂` sensitivity factor of the released vector is `k + 1`.
Any prefix is a sum of at most `k` of those nodes (the `1`-bits of its length),
while the full horizon `2 ^ k` is exactly the root. The resulting variance proxy
`(k + 1) * k` is far smaller than the `T` independent step-noises of a naive prefix.
-/

namespace VerifiedDPFTRL.BinaryTreePrefixAggregation

/-- A dyadic interval `[index * 2 ^ scale, (index + 1) * 2 ^ scale)`. -/
structure DyadicNode where
  scale : Nat
  index : Nat
deriving DecidableEq, Repr

def DyadicNode.lo (node : DyadicNode) : Nat :=
  node.index * 2 ^ node.scale

def DyadicNode.hi (node : DyadicNode) : Nat :=
  node.lo + 2 ^ node.scale

/-- Root of the height-`k` tree: the single interval `[0, 2 ^ k)`. -/
def rootNode (k : Nat) : DyadicNode where
  scale := k
  index := 0

/-- Nodes on the unique scale-path of time `t` through a height-`k` tree. -/
def pathNodes (t k : Nat) : Finset (Nat × Nat) :=
  (Finset.range (k + 1)).image fun scale => (scale, t / 2 ^ scale)

/-- Number of `1`-bits. This is the number of nodes in the canonical dyadic partition of a prefix. -/
def popcount : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) % 2 + popcount ((n + 1) / 2)
decreasing_by
  apply Nat.div_lt_self
  · exact Nat.succ_pos n
  · decide

/-- Squared `ℓ₂` sensitivity factor: one step touches `k + 1` released nodes. -/
def squaredL2Sensitivity (k : Nat) : Nat :=
  k + 1

/-- Worst-case number of dyadic nodes in a proper prefix of a length-`2 ^ k` stream. -/
def maxPrefixNodes (k : Nat) : Nat :=
  k

/-- Prefix noise-variance proxy at a fixed privacy budget: sensitivity factor times node count. -/
def varianceProduct (k : Nat) : Nat :=
  squaredL2Sensitivity k * maxPrefixNodes k

/-- Naive prefix: `T` independent step noises, each of sensitivity `1`. -/
def naivePrefixVariance (T : Nat) : Nat :=
  1 * T

theorem div_lt_of_lt_mul {a b c : Nat} (h : a < b * c) : a / c < b := by
  by_contra hnb
  have hle : b ≤ a / c := Nat.le_of_not_gt hnb
  have hmul : b * c ≤ (a / c) * c := Nat.mul_le_mul_right c hle
  have hdiv : (a / c) * c ≤ a := Nat.div_mul_le_self a c
  have : b * c ≤ a := Nat.le_trans hmul hdiv
  exact Nat.lt_irrefl a (Nat.lt_of_lt_of_le h this)

theorem index_in_tree {k scale t : Nat} (hscale : scale ≤ k) (ht : t < 2 ^ k) :
    t / 2 ^ scale < 2 ^ (k - scale) := by
  have hsplit : 2 ^ (k - scale) * 2 ^ scale = 2 ^ k := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hscale]
  have hlt : t < 2 ^ (k - scale) * 2 ^ scale := by
    simpa [hsplit] using ht
  exact div_lt_of_lt_mul hlt

theorem path_covers (scale t : Nat) :
    (t / 2 ^ scale) * 2 ^ scale ≤ t ∧ t < (t / 2 ^ scale + 1) * 2 ^ scale := by
  have hpow : 0 < 2 ^ scale := Nat.two_pow_pos scale
  have hmod : t % 2 ^ scale < 2 ^ scale := Nat.mod_lt t hpow
  have heq : 2 ^ scale * (t / 2 ^ scale) + t % 2 ^ scale = t := Nat.div_add_mod t (2 ^ scale)
  have heq' : (t / 2 ^ scale) * 2 ^ scale + t % 2 ^ scale = t := by
    simpa [Nat.mul_comm] using heq
  have hrhs : (t / 2 ^ scale) * 2 ^ scale + 2 ^ scale = (t / 2 ^ scale + 1) * 2 ^ scale := by
    simp [Nat.add_mul, Nat.one_mul]
  refine ⟨?_, ?_⟩
  · have hle := Nat.le_add_right ((t / 2 ^ scale) * 2 ^ scale) (t % 2 ^ scale)
    rwa [heq'] at hle
  · have hlt := Nat.add_lt_add_left hmod ((t / 2 ^ scale) * 2 ^ scale)
    rwa [heq', hrhs] at hlt

theorem pathNodes_card (k t : Nat) : (pathNodes t k).card = k + 1 := by
  unfold pathNodes
  rw [Finset.card_image_of_injective]
  · simp [Finset.card_range]
  · intro s₁ s₂ h
    exact congrArg Prod.fst h

theorem squaredL2Sensitivity_eq_pathCard (k : Nat) :
    squaredL2Sensitivity k = (pathNodes 0 k).card := by
  rw [pathNodes_card, squaredL2Sensitivity]

theorem popcount_le_of_lt_pow (k t : Nat) (ht : t < 2 ^ k) : popcount t ≤ k := by
  induction k generalizing t with
  | zero =>
    have ht0 : t = 0 := Nat.lt_one_iff.mp (by simpa using ht)
    simp [ht0, popcount]
  | succ k ih =>
    cases t with
    | zero =>
      simp [popcount]
    | succ n =>
      have ht' : n + 1 < 2 ^ k * 2 := by
        simpa [Nat.pow_succ] using ht
      have hdiv : (n + 1) / 2 < 2 ^ k := div_lt_of_lt_mul ht'
      have hbit : (n + 1) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
      have hrec : popcount ((n + 1) / 2) ≤ k := ih _ hdiv
      have hunf : popcount (n + 1) = (n + 1) % 2 + popcount ((n + 1) / 2) := by
        simp [popcount]
      omega

theorem popcount_succ (n : Nat) :
    popcount (n + 1) = (n + 1) % 2 + popcount ((n + 1) / 2) := by
  simp [popcount]

theorem popcount_pow (k : Nat) : popcount (2 ^ k) = 1 := by
  induction k with
  | zero =>
    simp [popcount]
  | succ k ih =>
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
      exact Nat.mul_div_right (2 ^ k) (by decide : 0 < 2)
    have hmod : 2 ^ (k + 1) % 2 = 0 := by
      rw [Nat.pow_succ, Nat.mul_comm]
      exact Nat.mul_mod_right 2 (2 ^ k)
    have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_iff_ne_zero.mpr (Nat.two_pow_pos _).ne'
    have hunf := popcount_succ (2 ^ (k + 1) - 1)
    rw [Nat.sub_add_cancel hpos, hdiv, hmod, ih, Nat.zero_add] at hunf
    exact hunf

theorem prefix_nodes_le_max (k t : Nat) (ht : t < 2 ^ k) :
    popcount t ≤ maxPrefixNodes k := by
  simpa [maxPrefixNodes] using popcount_le_of_lt_pow k t ht

/-- At `T = 1024` (`k = 10`) the tree variance proxy is `11 * 10 = 110`, below the naive `1024`. -/
theorem dyadic_tree_1024_steps_cuts_sensitivity_variance_product_by_9x :
    naivePrefixVariance 1024 = 1024 ∧
      squaredL2Sensitivity 10 = 11 ∧
        maxPrefixNodes 10 = 10 ∧
          varianceProduct 10 = 110 ∧ varianceProduct 10 < naivePrefixVariance 1024 := by
  decide

/-- At `T = 65536` (`k = 16`) the same proxy is `17 * 16 = 272`, and `65536 / 272 = 240`. -/
theorem dyadic_tree_65536_steps_cuts_variance_product_by_239x :
    varianceProduct 16 = 272 ∧
      naivePrefixVariance 65536 = 65536 ∧
        65536 / varianceProduct 16 = 240 ∧
          240 > 239 ∧ varianceProduct 16 < naivePrefixVariance 65536 := by
  decide

/-- The horizon `2 ^ k` is one root node, and that count is strictly below `2 ^ 10` leaves. -/
theorem power_of_two_step_uses_only_single_root_node (k : Nat) :
    (rootNode k).lo = 0 ∧
      (rootNode k).hi = 2 ^ k ∧ popcount (2 ^ k) = 1 ∧ (1 : Nat) < 2 ^ 10 := by
  refine ⟨?_, ?_, popcount_pow k, ?_⟩
  · simp [rootNode, DyadicNode.lo]
  · simp [rootNode, DyadicNode.hi, DyadicNode.lo]
  · decide

end VerifiedDPFTRL.BinaryTreePrefixAggregation
