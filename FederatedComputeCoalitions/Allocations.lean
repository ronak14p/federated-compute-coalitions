import FederatedComputeCoalitions.CoreTransitions
namespace FederatedComputeCoalitions
open Finset
noncomputable section

def rankMean (F : ℕ → ℝ) (n : ℕ) :=
  (∑ k ∈ range n, (F (k+1) - F k)) / n

theorem anonymousShapley (F : ℕ → ℝ) (n : ℕ) (z : F 0 = 0) :
    rankMean F n = F n / n := by rw [rankMean, sum_range_sub, z, sub_zero]

theorem syncShapley {N : Team} {a b c : ℝ} (hn : 2 ≤ N.card) (hb : 0 ≤ b) :
    Core N (sync c a b) (fun _ ↦ rankMean (fun k ↦ output c a b k) N.card) ↔
      2*b*(N.card-(2:ℝ)) ≤ a := by
  rw [← syncCore hn hb]
  constructor
  · exact fun h ↦ ⟨_,h⟩
  · intro h
    have nz : (N.card:ℝ) ≠ 0 := by exact_mod_cast (by omega : N.card ≠ 0)
    rw [anonymousShapley _ _ (by simp [output])]
    have E : N.card * (output c a b N.card / N.card) = output c a b N.card :=
      mul_div_cancel₀ _ nz
    have H := (symmetricMinimax (N := N) (d := 0) (fun k ↦ output c a b k) _ E).mp h
    exact ⟨by simpa [Efficient, cap, sync] using E,
      fun S hs ↦ by simpa [sync, cap] using H _ (card_le_card hs)⟩

theorem convexAnonymous {N : Team} {a b c : ℝ} (hn : 2 ≤ N.card) (hb : 0 ≤ b)
    (h : ConvexGame N (sync c a b)) :
    Core N (sync c a b) (fun _ ↦ rankMean (fun k ↦ output c a b k) N.card) := by
  rw [syncShapley hn hb]
  have H : (2:ℝ) ≤ N.card := by exact_mod_cast hn
  nlinarith [(syncConvex hn hb).mp h]

-- An interior tight size pins every coordinate, even outside the core.
theorem tightSize {N : Team} {m : ℕ} {x : Pay} {r : ℝ} (hm : 0 < m) (lt : m < N.card)
    (eff : cap x N = N.card*r) (floor : ∀ S ⊆ N, S.card = m → m*r ≤ cap x S) :
    ∀ i ∈ N, x i = r := by
  have upper (i : ℕ) (hi : i ∈ N) : x i ≤ r := by
    by_contra! bad
    let T := N.erase i
    have ct : T.card = N.card - 1 := card_erase_of_mem hi
    have nc : (T.card:ℝ) + 1 = N.card := by exact_mod_cast (by omega : T.card + 1 = N.card)
    have eq : cap x T + x i = cap x N := sum_erase_add N x hi
    have pos : (0:ℝ) < T.card := by exact_mod_cast (by omega : 0 < T.card)
    have small : cap x T / T.card < r := by
      rw [← nc] at eff
      rw [div_lt_iff₀ pos]
      linarith
    obtain ⟨S, hs, e, h⟩ := cheapSubset (N := T) x m (by omega) (cap x T/T.card)
      (by rw [mul_div_cancel₀ _ pos.ne'])
    exact (mul_lt_mul_of_pos_left small (show (0:ℝ) < m by exact_mod_cast hm)).not_ge
      ((floor S (hs.trans (erase_subset _ _)) e).trans h)
  intro i hi
  apply le_antisymm (upper i hi)
  by_contra! bad
  have H := sum_lt_sum upper ⟨i,hi,bad⟩
  simp only [sum_const, nsmul_eq_mul] at H
  exact H.ne eff

def phi (u v w g : ℝ) := (u+v+2*(g-w))/6
def W (a b g : ℝ) := g/3+(a-b)/6
def E (a b g : ℝ) := (g-a+b)/3
def InShare (a b g : ℝ) := Feasible a b g (W a b g) (W a b g) (E a b g) 0
def ConvexTri (a b g : ℝ) := 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ g ∧ 2*b ≤ g
theorem secondStage (s k X Y : ℝ) (h : X+Y = 2*s) :
    min s (s+k) ≤ min (min X Y) (min (X+k) (Y+k)) ↔ X = s ∧ Y = s := by
  simp only [le_min_iff, min_le_iff]
  constructor
  · intro H; rcases H with ⟨⟨u,v⟩,w,t⟩; rcases u with u|u <;> rcases v with v|v <;>
      rcases w with w|w <;> rcases t with t|t <;> constructor <;> linarith
  · rintro ⟨rfl,rfl⟩; simp

def residual (b x y z : ℝ) := min (min x y) (min (x+(z-b)) (y+(z-b)))
def Best (a b g x y z d : ℝ) :=
  Feasible a b g x y z d ∧ ∀ X Y Z D, Feasible a b g X Y Z D → d ≤ D →
    D = d ∧ Z = z ∧ (residual b x y z ≤ residual b X Y Z → X = x ∧ Y = y)
variable {a b g x y z d : ℝ}

theorem tierShapley (a b g : ℝ) :
    phi a b b g = W a b g ∧ phi b b a g = E a b g ∧ 2*W a b g + E a b g = g := by
  unfold phi W E
  constructor <;> [ring; constructor <;> ring]

theorem convexShare (h : ConvexTri a b g) : InShare a b g := by
  unfold ConvexTri at h
  unfold InShare Feasible W E
  repeat' first | constructor | (intro Hnew) | linarith

theorem shareBoundary (ha : 0 ≤ a) (hb : 0 ≤ b) (dom : 2*b ≤ a) :
    InShare a b g ↔ a+b/2 ≤ g := by
  unfold InShare Feasible W E
  constructor
  · intro h; linarith
  · intro h; repeat' first | constructor | (intro Hnew) | linarith

theorem shareBlock (h : g < a+b/2) : W a b g + W a b g < a := by unfold W; linarith

theorem marginCeiling (h : Feasible a b g x y z d) :
    d ≤ (g-a)/2 ∧ d ≤ g/3 ∧ d ≤ (2*g-a-2*b)/3 := by
  unfold Feasible at h
  exact ⟨by linarith, by linarith, by linarith⟩

theorem whaleNucleolus (ha : a ≤ g) (dom : 2*b ≤ a) (upper : g ≤ 3*a) :
    Best a b g ((g+a)/4) ((g+a)/4) ((g-a)/2) ((g-a)/2) := by
  constructor
  · unfold Feasible; repeat' first | constructor | (intro Hnew) | linarith
  · intro X Y Z D h hd
    unfold Feasible at h
    have ez : Z = (g-a)/2 := by linarith
    refine ⟨by linarith, ez, ?_⟩
    rw [ez, residual, residual, min_self, min_self]
    exact (secondStage _ _ X Y (by linarith)).mp

theorem largeNucleolus (ha : 3*a ≤ g) (hb : 3*b ≤ g) :
    Best a b g (g/3) (g/3) (g/3) (g/3) := by
  constructor
  · unfold Feasible; repeat' first | constructor | (intro Hnew) | linarith
  · intro X Y Z D h hd
    unfold Feasible at h
    repeat' first | constructor | (intro Hnew) | linarith

theorem starNucleolus (h : 0 ≤ b) : Best 0 b b 0 0 b 0 := by
  constructor
  · unfold Feasible; repeat' first | constructor | (intro Hnew) | linarith
  · intro X Y Z D H hd
    unfold Feasible at H
    repeat' first | constructor | (intro Hnew) | linarith

theorem starDeficit (h : 0 < b) :
    Live 0 b b ∧ ¬ InShare 0 b b ∧ b - (W 0 b b + E 0 b b) = b/6 := by
  rw [triangleCore le_rfl]
  unfold InShare Feasible W E
  exact ⟨⟨by linarith, le_rfl, by linarith⟩, by intro H; linarith, by ring⟩

theorem deficitFormula (h : a ≤ g) (hb : 0 ≤ b) (dom : 2*b ≤ a) {δ : ℝ} (hd : 0 ≤ δ) :
    Feasible a b g (W a b g) (W a b g) (E a b g) (-δ) ↔ (2*a+b-2*g)/3 ≤ δ := by
  unfold Feasible W E
  constructor
  · intro H; linarith
  · intro H; repeat' first | constructor | (intro Hnew) | linarith

theorem separation (hb : 0 < b) (dom : 2*b ≤ a) (low : a < g) (high : g < a+b/2) :
    ¬ InShare a b g ∧ Best a b g ((g+a)/4) ((g+a)/4) ((g-a)/2) ((g-a)/2) ∧
    0 < (g-a)/2 ∧ (2*a+b-2*g)/3 + 4/3*((g-a)/2) = b/3 := by
  rw [shareBoundary (by linarith) hb.le dom]
  exact ⟨high.not_ge, whaleNucleolus low.le dom (by linarith), by linarith, by ring⟩
end
end FederatedComputeCoalitions
