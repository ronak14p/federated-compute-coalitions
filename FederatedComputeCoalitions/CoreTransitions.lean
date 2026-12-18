import FederatedComputeCoalitions.PoolGame
namespace FederatedComputeCoalitions
open Finset
def rate (c a b k : ℝ) := c + (k-1)*(a-b*(k-2))
def output (c a b k : ℝ) := k * rate c a b k
def sync (c a b : ℝ) : Game := fun S ↦ output c a b S.card
variable {c a b n : ℝ} {N : Team}

theorem merger (c a b i j : ℝ) :
    output c a b (i+j) - output c a b i - output c a b j =
      i*j*(2*a-3*b*(i+j-2)) := by unfold output rate; ring

theorem crossGain (c a b i j k : ℝ) :
    output c a b (k+i+j) + output c a b k - output c a b (k+i) - output c a b (k+j) =
      i*j*(2*a-3*b*(2*k+i+j-2)) := by unfold output rate; ring

theorem rateGap (c a b n m : ℝ) :
    rate c a b n - rate c a b m = (n-m)*(a-b*(n+m-3)) := by unfold rate; ring

def MergeTest (c a b n : ℝ) (rel : ℝ → ℝ → Prop) :=
  ∀ i j : ℝ, 1 ≤ i → 1 ≤ j → i+j ≤ n →
    rel (output c a b i + output c a b j) (output c a b (i+j))

theorem fragmentation (hn : 2 ≤ n) (hb : 0 ≤ b) :
    MergeTest c a b n (· ≥ ·) ↔ a ≤ 0 := by
  constructor
  · intro h
    linarith [h 1 1 le_rfl le_rfl (by linarith), merger c a b 1 1]
  · intro h i j hi hj _
    have H := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ i*j by positivity)
      (show 2*a-3*b*(i+j-2) ≤ 0 by nlinarith)
    linarith [merger c a b i j]

theorem mergeThreshold (hn : 2 ≤ n) (hb : 0 ≤ b) :
    MergeTest c a b n (· ≤ ·) ↔ 3*b*(n-2) ≤ 2*a := by
  constructor
  · intro h
    have H := h 1 (n-1) le_rfl (by linarith) (by linarith)
    by_contra! bad
    have neg := mul_neg_of_pos_of_neg (show 0 < 1*(n-1) by linarith)
      (show 2*a-3*b*(1+(n-1)-2) < 0 by linarith)
    linarith [merger c a b 1 (n-1)]
  · intro h i j hi hj hij
    have H := mul_nonneg (show 0 ≤ i*j by positivity)
      (show 0 ≤ 2*a-3*b*(i+j-2) by nlinarith)
    linarith [merger c a b i j]

theorem syncSuper (hn : 2 ≤ N.card) (hb : 0 ≤ b) :
    Super N (sync c a b) ↔ 3*b*(N.card- (2:ℝ)) ≤ 2*a := by
  have hn' : (2:ℝ) ≤ N.card := by exact_mod_cast hn
  constructor
  · intro h
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < N.card by omega)
    have H := h {i} (singleton_subset_iff.mpr hi) (N.erase i) (erase_subset _ _)
      (by simp)
    simp only [sync, card_singleton, Nat.cast_one, singleton_union, insert_erase hi,
      card_erase_of_mem hi, Nat.cast_sub (show 1 ≤ N.card by omega)] at H
    by_contra! bad
    have neg := mul_neg_of_pos_of_neg (show 0 < 1*((N.card:ℝ)-1) by linarith)
      (show 2*a-3*b*(1+((N.card:ℝ)-1)-2) < 0 by linarith)
    have E := merger c a b 1 (N.card-1)
    rw [show (1:ℝ)+(N.card-1) = N.card by ring] at E
    linarith
  · intro h S hs T ht hd
    have u := card_le_card (union_subset hs ht)
    rw [card_union_of_disjoint hd] at u
    simp only [sync, card_union_of_disjoint hd, Nat.cast_add]
    by_cases z : S.card = 0
    · simp [z, output]
    by_cases w : T.card = 0
    · simp [w, output]
    exact (mergeThreshold hn' hb).mpr h _ _ (by exact_mod_cast (by omega : 1 ≤ S.card))
      (by exact_mod_cast (by omega : 1 ≤ T.card)) (by exact_mod_cast u)

theorem syncCore (hn : 2 ≤ N.card) (hb : 0 ≤ b) :
    (∃ x, Core N (sync c a b) x) ↔ 2*b*(N.card-(2:ℝ)) ≤ a := by
  have hn' : (2:ℝ) ≤ N.card := by exact_mod_cast hn
  unfold Core sync
  rw [symmetricMinimax (fun m ↦ output c a b m) (rate c a b N.card) rfl]
  constructor
  · intro h
    have H := h (N.card-1) (by omega)
    simp only [output, Nat.cast_sub (show 1 ≤ N.card by omega), Nat.cast_one, add_zero] at H
    have L := le_of_mul_le_mul_left H (show (0:ℝ) < N.card-1 by linarith)
    linarith [rateGap c a b N.card (N.card-1)]
  · intro h m hm
    rw [add_zero]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases e : m = N.card
    · rw [e]
    have lt : (m:ℝ)+1 ≤ N.card := by exact_mod_cast (by omega : m+1 ≤ N.card)
    rw [← sub_nonneg, rateGap]
    exact mul_nonneg (by linarith) (by nlinarith)

theorem syncConvex (hn : 2 ≤ N.card) (hb : 0 ≤ b) :
    ConvexGame N (sync c a b) ↔ 3*b*(N.card-(2:ℝ)) ≤ a := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < N.card by omega)
    obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (N.erase i).card by rw [card_erase_of_mem hi]; omega)
    obtain ⟨hne, hj'⟩ := mem_erase.mp hj
    have u : N.erase i ∪ N.erase j = N := by ext k; simp; grind
    have t : N.erase i ∩ N.erase j = (N.erase i).erase j := by ext k; simp; tauto
    have H := h _ (erase_subset i N) _ (erase_subset j N)
    simp only [sync, u, t, card_erase_of_mem hj, card_erase_of_mem hi, card_erase_of_mem hj',
      Nat.cast_sub (show 1 ≤ N.card-1 by omega), Nat.cast_sub (show 1 ≤ N.card by omega),
      Nat.cast_one] at H
    unfold output rate at H
    linarith
  · intro h S hs T ht
    let k : ℝ := (S ∩ T).card
    let i : ℝ := S.card - k
    let j : ℝ := T.card - k
    have eq : k+i+j = ((S ∪ T).card : ℝ) := by
      have E : ((S ∪ T).card : ℝ) + (S ∩ T).card = (S.card:ℝ) + T.card := by
        exact_mod_cast card_union_add_card_inter S T
      unfold i j k
      linarith
    have u : ((S ∪ T).card : ℝ) ≤ N.card := by exact_mod_cast card_le_card (union_subset hs ht)
    have step (X : Team) (hx : S ∩ T ⊆ X) :
        (X.card:ℝ) - k = 0 ∨ 1 ≤ (X.card:ℝ) - k := by
      have L := card_le_card hx
      rcases L.eq_or_lt with e|e
      · left; simp [k, e]
      · right; rw [le_sub_iff_add_le]; unfold k
        exact_mod_cast (by omega : 1 + (S ∩ T).card ≤ X.card)
    have E := crossGain c a b i j k
    rw [eq, show k+i = (S.card:ℝ) by unfold i; ring,
      show k+j = (T.card:ℝ) by unfold j; ring] at E
    change output _ _ _ _ + output _ _ _ _ ≤ output _ _ _ _ + output c a b k
    rcases (show i = 0 ∨ 1 ≤ i from step S inter_subset_left) with e|hi
    · rw [e] at E; linarith
    rcases (show j = 0 ∨ 1 ≤ j from step T inter_subset_right) with e|hj
    · rw [e] at E; linarith
    have L : 2*k+i+j-2 ≤ 2*((N.card:ℝ)-2) := by linarith
    have H := mul_nonneg (show 0 ≤ i*j by positivity)
      (show 0 ≤ 2*a-3*b*(2*k+i+j-2) by nlinarith)
    linarith

noncomputable def unlock (p : Pay) (t U : ℝ) : Game := fun S ↦ if t ≤ cap p S then U else 0
def Veto (N : Team) (p : Pay) (t : ℝ) (i : ℕ) :=
  i ∈ N ∧ ∀ S ⊆ N, t ≤ cap p S → i ∈ S
variable {i : ℕ} {p x : Pay} {t U : ℝ}

theorem vetoPayment (h : Veto N p t i) (win : t ≤ cap p N) (hu : 0 ≤ U) :
    Core N (unlock p t U) (fun j ↦ if j = i then U else 0) := by
  refine ⟨by simp [Efficient, cap, unlock, h.1, show t ≤ ∑ j ∈ N, p j from win], ?_⟩
  intro S hs
  unfold unlock
  by_cases w : t ≤ cap p S
  · rw [if_pos w]; simp [cap, h.2 S hs w]
  · rw [if_neg w, add_zero]
    exact sum_nonneg fun j _ ↦ by split <;> simp [hu]

theorem vetoSupport (win : t ≤ cap p N) (hu : 0 ≤ U) (hx : Core N (unlock p t U) x)
    (hi : i ∈ N) (pos : 0 < x i) : Veto N p t i := by
  refine ⟨hi, fun S hs w ↦ ?_⟩
  by_contra bad
  have H : cap x S ≤ cap x (N.erase i) := by
    apply sum_le_sum_of_subset_of_nonneg (subset_erase.mpr ⟨hs, bad⟩)
    intro j hj _
    exact le_trans (by unfold unlock; split <;> simp [hu]) ((coreIR hx).2 j (mem_of_mem_erase hj))
  have E : cap x (N.erase i) + x i = cap x N := sum_erase_add N x hi
  have B := hx.2 S hs
  rw [hx.1, unlock, if_pos win] at E
  rw [unlock, if_pos w] at B
  linarith

theorem vetoCriterion (win : t ≤ cap p N) (hu : 0 < U) :
    (∃ y, Core N (unlock p t U) y) ↔ ∃ i, Veto N p t i := by
  constructor
  · rintro ⟨y, hy⟩
    have H : (0:ℝ) < ∑ i ∈ N, y i := by change 0 < cap y N; rw [hy.1, unlock, if_pos win]; exact hu
    have ex : ∃ i ∈ N, 0 < y i := by
      by_contra! neg
      exact H.not_ge (sum_nonpos neg)
    obtain ⟨i, hi, pos⟩ := ex
    exact ⟨i, vetoSupport win hu.le hy hi pos⟩
  · rintro ⟨i, hi⟩
    exact ⟨_, vetoPayment hi win hu.le⟩

def quota (m : ℕ) (U : ℝ) : Game := fun S ↦ if m ≤ S.card then U else 0

theorem quotaLeast {m : ℕ} (hm : m ≤ N.card) (hn : 0 < N.card) (hu : 0 ≤ U) :
    Least N (quota m U) (U - m*(U/N.card)) := by
  have nz : (0:ℝ) < N.card := by exact_mod_cast hn
  have E : N.card * (U/(N.card:ℝ)) = (if m ≤ N.card then U else 0) := by
    rw [if_pos hm, mul_div_cancel₀ _ nz.ne']
  have H (d : ℝ) := symmetricMinimax (N := N) (d := d) (fun k ↦ if m ≤ k then U else 0)
    (U/N.card) E
  constructor
  · apply (H _).mpr
    intro k _
    split
    next h =>
      have L : (m:ℝ) ≤ k := by exact_mod_cast h
      linarith [mul_le_mul_of_nonneg_right L (show 0 ≤ U/N.card by positivity)]
    next =>
      rw [if_pos hm] at E
      have L : (m:ℝ) ≤ N.card := by exact_mod_cast hm
      linarith [mul_le_mul_of_nonneg_right L (show 0 ≤ U/N.card by positivity),
        show 0 ≤ (k:ℝ)*(U/N.card) by positivity]
  · intro d y hy
    have L := (H d).mp ⟨y, hy⟩ m hm
    rw [if_pos le_rfl] at L
    linarith

theorem quotaCore {m : ℕ} (hm : m ≤ N.card) (hn : 0 < N.card) (hu : 0 < U) :
    (∃ y, Core N (quota m U) y) ↔ m = N.card := by
  have nz : (0:ℝ) < N.card := by exact_mod_cast hn
  have H := quotaLeast hm hn hu.le
  constructor
  · rintro ⟨y, hy⟩
    by_contra bad
    have L : (m:ℝ) < N.card := by exact_mod_cast (by omega : m < N.card)
    have B := mul_lt_mul_of_pos_right L (div_pos hu nz)
    rw [mul_div_cancel₀ _ nz.ne'] at B
    linarith [H.2 0 y hy]
  · intro e
    rw [e, mul_div_cancel₀ _ nz.ne', sub_self] at H
    rw [e]
    exact H.1

-- Residual coordinates: two fast ranks and one slow rank.
def Feasible (a b g x y z d : ℝ) :=
  x+y+z = g ∧ d ≤ x ∧ d ≤ y ∧ d ≤ z ∧ a+d ≤ x+y ∧ b+d ≤ x+z ∧ b+d ≤ y+z
def Live (a b g : ℝ) := ∃ x y z, Feasible a b g x y z 0
def throughput (r D f : ℝ) := r*D-f

theorem triangleCore {g : ℝ} (ha : 0 ≤ a) :
    Live a b g ↔ a ≤ g ∧ b ≤ g ∧ a+2*b ≤ 2*g := by
  constructor
  · rintro ⟨x,y,z,H⟩
    unfold Feasible at H
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h,i,j⟩
    exact ⟨a/2,a/2,g-a, by unfold Feasible; constructor <;> [ring; repeat' first | constructor | linarith]⟩

theorem speedBoundary {r D f : ℝ} (ha : 0 ≤ a) (hb : 2*b ≤ a) (hd : 0 < D) :
    Live a b (throughput r D f) ↔ (a+f)/D ≤ r := by
  rw [triangleCore ha, div_le_iff₀ hd, throughput]
  constructor
  · intro h; linarith
  · intro h; exact ⟨by linarith, by linarith, by linarith⟩

theorem whaleBlock {r D f x y z : ℝ} (hd : 0 < D) (h : r < (a+f)/D)
    (eff : x+y+z = throughput r D f) (ir : 0 ≤ z) : x+y < a := by
  rw [lt_div_iff₀ hd] at h
  unfold throughput at eff
  linarith

theorem unrestrictedEscape {g : ℝ} (h : g < a) :
    ∃ x y z : ℝ, x+y+z = g ∧ a ≤ x+y ∧ z < 0 :=
  ⟨a,0,g-a, by ring, by linarith, by linarith⟩

theorem unlockCertificate {w : Team → ℝ} {K : ℝ} (hk : 0 < K)
    (win : t ≤ cap p N) (bal : Balanced N w) (mass : ∑ S ∈ N.powerset, w S = K)
    (wins : ∀ S ∈ N.powerset, w S ≠ 0 → t ≤ cap p S)
    (budget : cap x N = U) (nn : ∀ i ∈ N, 0 ≤ x i)
    (cover : ∀ S ⊆ N, t ≤ cap p S → U/K ≤ cap x S) :
    Least N (unlock p t U) (U-U/K) := by
  have E := cover N Subset.rfl win
  rw [budget] at E
  constructor
  · refine ⟨x, by rw [Efficient, budget, unlock, if_pos win], fun S hs ↦ ?_⟩
    unfold unlock
    split
    next h => linarith [cover S hs h]
    next => linarith [show 0 ≤ cap x S from sum_nonneg fun i hi ↦ nn i (hs hi)]
  · intro d y hy
    have H := balancedBound bal hy
    have A : ∑ S ∈ N.powerset, w S * unlock p t U S = K*U := by
      rw [← mass, sum_mul]
      refine sum_congr rfl fun S hs ↦ ?_
      by_cases z : w S = 0
      · simp [z]
      · rw [unlock, if_pos (wins S hs z)]
    rw [A, mass, unlock, if_pos win] at H
    apply le_of_mul_le_mul_left _ hk
    rw [mul_sub, mul_div_cancel₀ _ hk.ne']
    linarith
end FederatedComputeCoalitions
