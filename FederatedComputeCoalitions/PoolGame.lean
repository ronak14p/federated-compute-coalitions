import Mathlib.Tactic

namespace FederatedComputeCoalitions
open Finset
abbrev Team := Finset ℕ
abbrev Game := Team → ℝ
abbrev Pay := ℕ → ℝ
def cap (c : Pay) (S : Team) := ∑ i ∈ S, c i
def pool (c : Pay) (a b : ℝ) (barrier : Game) : Game := fun S ↦
  cap c S + a * (cap c S)^2 - b * S.card * (S.card - (1:ℝ)) - barrier S
def Efficient (N : Team) (v : Game) (x : Pay) := cap x N = v N
def Imputation (N : Team) (v : Game) (x : Pay) :=
  Efficient N v x ∧ ∀ i ∈ N, v {i} ≤ x i
def Stable (N : Team) (v : Game) (x : Pay) (d : ℝ) :=
  Efficient N v x ∧ ∀ S ⊆ N, v S ≤ cap x S + d
def Core (N : Team) (v : Game) (x : Pay) := Stable N v x 0
def Least (N : Team) (v : Game) (d : ℝ) :=
  (∃ x, Stable N v x d) ∧ ∀ e x, Stable N v x e → d ≤ e
def Super (N : Team) (v : Game) := ∀ S ⊆ N, ∀ T ⊆ N, Disjoint S T →
  v S + v T ≤ v (S ∪ T)
def ConvexGame (N : Team) (v : Game) := ∀ S ⊆ N, ∀ T ⊆ N,
  v S + v T ≤ v (S ∪ T) + v (S ∩ T)
def Balanced (N : Team) (w : Team → ℝ) :=
  (∀ S ∈ N.powerset, 0 ≤ w S) ∧ ∀ i ∈ N, (∑ S ∈ N.powerset, if i ∈ S then w S else 0) = 1

variable {N : Team} {v : Game} {x : Pay} {w : Team → ℝ} {d : ℝ}

theorem coreIR (h : Core N v x) : Imputation N v x := by
  refine ⟨h.1, fun i hi ↦ ?_⟩
  simpa [cap] using h.2 {i} (singleton_subset_iff.mpr hi)

theorem convexSuper (h : ConvexGame N v) (z : v ∅ = 0) : Super N v := by
  intro S hs T ht hd
  simpa [disjoint_iff_inter_eq_empty.mp hd, z] using h S hs T ht

theorem coverIdentity (h : Balanced N w) (y : Pay) :
    ∑ S ∈ N.powerset, w S * cap y S = cap y N := by
  calc
    _ = ∑ S ∈ N.powerset, ∑ i ∈ N, (if i ∈ S then w S else 0) * y i := by
      refine sum_congr rfl fun S hs ↦ ?_
      simp only [ite_mul, zero_mul, sum_ite_mem, inter_eq_right.mpr (mem_powerset.mp hs),
        cap, mul_sum]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun i hi ↦ by rw [← sum_mul, h.2 i hi, one_mul]

theorem balancedBound (h : Balanced N w) (hx : Stable N v x d) :
    ∑ S ∈ N.powerset, w S * v S ≤ v N + (∑ S ∈ N.powerset, w S) * d := by
  have H := sum_le_sum (s := N.powerset) fun S hs ↦
    mul_le_mul_of_nonneg_left (hx.2 S (mem_powerset.mp hs)) (h.1 S hs)
  simp only [mul_add, sum_add_distrib, coverIdentity h, ← sum_mul] at H
  rw [← hx.1]
  exact H

theorem balancedObstruction (h : Balanced N w)
    (bad : v N < ∑ S ∈ N.powerset, w S * v S) : ¬ ∃ y, Core N v y := by
  rintro ⟨y, hy⟩
  exact bad.not_ge (by simpa using balancedBound h hy)

theorem overheadPullback (f : Game) (t : Pay) (budget : cap t N = f N)
    (dom : ∀ S ⊆ N, f S ≤ cap t S) (h : Stable N (fun S ↦ v S - f S) x d) :
    Stable N v (fun i ↦ x i + t i) d := by
  have add (S : Team) : cap (fun i ↦ x i + t i) S = cap x S + cap t S := by
    simp [cap, sum_add_distrib]
  refine ⟨?_, fun S hs ↦ ?_⟩
  · unfold Efficient
    rw [add, h.1, budget]
    ring
  · rw [add]
    linarith [h.2 S hs, dom S hs]

theorem cheapSubset {N : Team} (y : Pay) (m : ℕ) (hm : m ≤ N.card) (r : ℝ)
    (avg : cap y N ≤ N.card * r) :
    ∃ S ⊆ N, S.card = m ∧ cap y S ≤ m * r := by
  by_cases he : m = N.card
  · exact ⟨N, Subset.rfl, he.symm, he.symm ▸ avg⟩
  have hn : N.Nonempty := card_pos.mp (by omega)
  obtain ⟨i, hi, hmax⟩ := exists_max_image N y hn
  have eq : cap y (N.erase i) + y i = cap y N := sum_erase_add N y hi
  have card := card_erase_of_mem hi
  have cast : ((N.erase i).card : ℝ) + 1 = N.card := by exact_mod_cast (by omega : (N.erase i).card + 1 = N.card)
  have bound : cap y (N.erase i) ≤ (N.erase i).card * r := by
    by_cases h : r ≤ y i
    · rw [← cast] at avg; linarith
    · calc
        _ ≤ ∑ _j ∈ N.erase i, r := sum_le_sum fun j hj ↦
          (hmax j (mem_of_mem_erase hj)).trans (le_of_not_ge h)
        _ = _ := by simp
  obtain ⟨S, hs, e, b⟩ := cheapSubset (N := N.erase i) y m (by omega) r bound
  exact ⟨S, hs.trans (erase_subset _ _), e, b⟩
termination_by N.card
decreasing_by omega

theorem symmetricMinimax (F : ℕ → ℝ) (r : ℝ) (hr : N.card * r = F N.card) :
    (∃ y, Stable N (fun S ↦ F S.card) y d) ↔
    ∀ m ≤ N.card, F m ≤ m * r + d := by
  constructor
  · rintro ⟨y, hy⟩ m hm
    obtain ⟨S, hs, e, b⟩ := cheapSubset (N := N) y m hm r (by rw [hy.1, hr])
    have H : F S.card ≤ cap y S + d := hy.2 S hs
    rw [e] at H
    linarith
  · intro h
    exact ⟨fun _ ↦ r, by simpa [Efficient, cap] using hr,
      fun S hs ↦ by simpa [cap] using h S.card (card_le_card hs)⟩

-- Recursive removal of the last rank specifies its entire marginal vector.
inductive Marginal (v : Game) (x : Pay) : Team → Prop
  | nil : Marginal v x ∅
  | step {S : Team} {i : ℕ} : i ∉ S → Marginal v x S →
      x i = v (insert i S) - v S → Marginal v x (insert i S)

theorem marginalCore (z : v ∅ = 0) (h : Marginal v x N) (cv : ConvexGame N v) :
    Core N v x := by
  induction h with
  | nil =>
    refine ⟨by simp [Efficient, cap, z], fun S hs ↦ ?_⟩
    have e : S = ∅ := by simpa using hs
    simp [e, z, cap]
  | @step S i hi _ eq ih =>
    have sub := subset_insert i S
    have H := ih (fun A ha B hb ↦ cv A (ha.trans sub) B (hb.trans sub))
    refine ⟨?_, fun T ht ↦ ?_⟩
    · change cap x (insert i S) = _
      rw [cap, sum_insert hi, ← show cap x S = ∑ j ∈ S, x j from rfl, H.1, eq]
      ring
    · by_cases hit : i ∈ T
      · have er : T.erase i ⊆ S := by intro j hj; have := ht (mem_of_mem_erase hj); simp_all only [mem_insert, mem_erase]; tauto
        have u : T ∪ S = insert i S := by
          apply Subset.antisymm (union_subset ht sub)
          exact insert_subset (mem_union_left _ hit) subset_union_right
        have e : T ∩ S = T.erase i := by ext j; have := @ht j; simp at *; grind
        have L := cv T ht S sub
        rw [u,e] at L
        have E : cap x (T.erase i) + x i = cap x T := sum_erase_add _ _ hit
        linarith [H.2 _ er]
      · exact H.2 T (by intro j hj; have := ht hj; simp at this; grind)

theorem convexAverage {m : ℕ} (hm : 0 < m) (z : v ∅ = 0) (cv : ConvexGame N v)
    (X : ℕ → Pay) (orders : ∀ k ∈ range m, Marginal v (X k) N) :
    Core N v (fun i ↦ (∑ k ∈ range m, X k i) / m) := by
  have pos : (0:ℝ) < m := by exact_mod_cast hm
  have E (S : Team) : cap (fun i ↦ (∑ k ∈ range m, X k i) / m) S =
      (∑ k ∈ range m, cap (X k) S) / m := by
    unfold cap
    rw [← sum_div, sum_comm]
  constructor
  · unfold Efficient
    rw [E, sum_congr rfl (fun k hk ↦ (marginalCore z (orders k hk) cv).1)]
    simp [mul_div_cancel_left₀ _ pos.ne']
  · intro S hs
    rw [E, add_zero, le_div_iff₀ pos, mul_comm]
    have H := sum_le_sum (s := range m) fun k hk ↦ (marginalCore z (orders k hk) cv).2 S hs
    simpa using H
end FederatedComputeCoalitions
