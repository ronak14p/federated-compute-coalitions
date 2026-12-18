import FederatedComputeCoalitions.Verification

namespace FederatedComputeCoalitions
open Finset

theorem symmetricWitness :
    MergeTest 10 (-1) 1 4 (· ≥ ·) ∧ MergeTest 10 0 1 4 (· ≥ ·) ∧
    ¬ MergeTest 10 2 1 4 (· ≥ ·) ∧ ¬ MergeTest 10 2 1 4 (· ≤ ·) ∧ Super (range 4) (sync 10 3 1) ∧
    (¬ ∃ x, Core (range 4) (sync 10 3 1) x) ∧
    (∃ x, Core (range 4) (sync 10 4 1) x) ∧
    (∃ x, Core (range 4) (sync 10 5 1) x) ∧
    ¬ ConvexGame (range 4) (sync 10 5 1) ∧ ConvexGame (range 4) (sync 10 6 1) := by
  have h : 2 ≤ (range 4).card := by simp
  norm_num [mergeThreshold (by norm_num : (2:ℝ) ≤ 4) (by norm_num : (0:ℝ) ≤ 1),
    fragmentation (by norm_num : (2:ℝ) ≤ 4) (by norm_num : (0:ℝ) ≤ 1),
    syncSuper h (by norm_num : (0:ℝ) ≤ 1), syncCore h (by norm_num : (0:ℝ) ≤ 1),
    syncConvex h (by norm_num : (0:ℝ) ≤ 1)]

theorem speedWitness :
    ¬ Live 4 2 (throughput (1/2) 10 2) ∧ Live 4 2 (throughput (3/5) 10 2) ∧
    Live 4 2 (throughput (13/20) 10 2) ∧ ¬ InShare 4 2 (9/2) ∧
    throughput (7/10) 10 2 = 5 ∧ throughput (4/5) 10 2 = 6 ∧
    throughput (1/2) 10 2 = 3 ∧ throughput (3/5) 10 2 = 4 ∧ throughput (13/20) 10 2 = 9/2 ∧
    ¬ InShare 4 2 3 ∧ ¬ InShare 4 2 4 ∧ ¬ ConvexTri 4 2 3 ∧ ¬ ConvexTri 4 2 4 ∧
    ¬ ConvexTri 4 2 (9/2) ∧ Live 4 2 5 ∧ Live 4 2 6 ∧ InShare 4 2 6 ∧
    InShare 4 2 5 ∧ ¬ ConvexTri 4 2 5 ∧ ConvexTri 4 2 6 := by
  norm_num [triangleCore (by norm_num : (0:ℝ) ≤ 4), throughput, InShare, Feasible, W, E, ConvexTri]

theorem splitWitness :
    W 4 2 (9/2) = 11/6 ∧ E 4 2 (9/2) = 5/6 ∧
    4-2*W 4 2 (9/2) = 1/3 ∧ Best 4 2 (9/2) (17/8) (17/8) (1/4) (1/4) ∧
    Best 4 2 12 4 4 4 4 ∧ 4-2*W 4 2 4 = 2/3 := by
  have H := whaleNucleolus (by norm_num : (4:ℝ) ≤ 9/2) (by norm_num : 2*(2:ℝ) ≤ 4) (by norm_num)
  have L := largeNucleolus (by norm_num : 3*(4:ℝ) ≤ 12) (by norm_num : 3*(2:ℝ) ≤ 12)
  norm_num [W,E] at H L ⊢
  exact ⟨H,L⟩

theorem quotaWitness :
    Least (range 4) (quota 3 8) 2 ∧ Least (range 4) (quota 4 8) 0 ∧
    Best 0 6 6 0 0 6 0 ∧ W 0 6 6 = 1 ∧ E 0 6 6 = 4 := by
  have H := quotaLeast (by simp : 3 ≤ (range 4).card) (by simp) (by norm_num : (0:ℝ) ≤ 8)
  have L := quotaLeast (by simp : 4 ≤ (range 4).card) (by simp) (by norm_num : (0:ℝ) ≤ 8)
  norm_num [W,E] at H L ⊢
  exact ⟨H,L,starNucleolus (by norm_num)⟩

theorem inspectionWitness :
    Nash 4 2 6 3 (1/2) (1/2) ∧ Nash 1 2 6 3 1 1 ∧ Nash 2 2 6 3 (3/4) 1 ∧
    ¬ IC 1 3 2 (1/4) ∧ IC 1 3 2 (1/2) ∧ forge 1 3 (3/4) < honest 1 2 := by
  norm_num [Nash, BR, IC, forge, honest]

theorem bondWitness :
    bondFloor 1 2 3 1 = 5 ∧ ¬ Joint 1 4 2 3 1 ∧ Joint 1 5 2 3 1 ∧
    overhead 2 5 3 = 6/5 ∧ overhead 2 6 3 = 1 ∧ overhead 2 7 3 = 6/7 ∧ ¬ Joint 1 5 2 4 1 ∧
    bondFloor 1 2 1 2 = 1 ∧ bondFloor 3 2 1 2 = 0 := by
  norm_num [jointTest (by norm_num : (0:ℝ) < 1+4) (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (0:ℝ) ≤ 3), jointTest (by norm_num : (0:ℝ) < 1+5)
    (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 3),
    jointTest (by norm_num : (0:ℝ) < 1+5) (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (0:ℝ) ≤ 4), bondFloor, overhead, auditRate]
end FederatedComputeCoalitions
