import FederatedComputeCoalitions.Allocations
namespace FederatedComputeCoalitions
noncomputable section
def honest (R e : ℝ) := R-e
def forge (R B q : ℝ) := (1-q)*R-q*B
def IC (R B e q : ℝ) := forge R B q ≤ honest R e
def auditRate (e T : ℝ) := e/T
def overhead (e T v : ℝ) := v*auditRate e T
def BR (p gain : ℝ) := 0 ≤ p ∧ p ≤ 1 ∧ (0 < gain → p = 1) ∧ (gain < 0 → p = 0)
def Nash (T e L v p q : ℝ) := BR p (e-q*T) ∧ BR q (p*L-v)
def Joint (R B e v s : ℝ) :=
  ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ IC R B e q ∧ v*q ≤ s
variable {R B e q p T v L s a b g : ℝ}

theorem incentiveGap (R B e q : ℝ) : forge R B q - honest R e = e-q*(R+B) := by
  unfold forge honest; ring

theorem auditMinimum (h : 0 < R+B) : IC R B e q ↔ auditRate e (R+B) ≤ q := by
  rw [IC, auditRate, div_le_iff₀ h]
  constructor <;> intro H <;> linarith [incentiveGap R B e q]

theorem strictDeterrence (h : 0 < R+B) :
    forge R B q < honest R e ↔ auditRate e (R+B) < q := by
  rw [auditRate, div_lt_iff₀ h]
  constructor <;> intro H <;> linarith [incentiveGap R B e q]

theorem auditCap (h : 0 < R+B) (he : 0 ≤ e) :
    (∃ Q : ℝ, 0 ≤ Q ∧ Q ≤ 1 ∧ IC R B e Q) ↔ e ≤ R+B := by
  constructor
  · rintro ⟨Q,_,hq,ic⟩
    have H := (auditMinimum h).mp ic
    simpa [auditRate, div_le_iff₀ h] using H.trans hq
  · intro H
    exact ⟨_, div_nonneg he h.le, (div_le_iff₀ h).mpr (by simpa using H),
      (auditMinimum h).mpr le_rfl⟩

theorem minOverhead (h : 0 < R+B) (hv : 0 ≤ v) (ic : IC R B e q) :
    overhead e (R+B) v ≤ v*q := mul_le_mul_of_nonneg_left ((auditMinimum h).mp ic) hv

theorem mixedNash (he : 0 < e) (ht : e < T) (hv : 0 < v) (hl : v < L) :
    Nash T e L v p q ↔ p = v/L ∧ q = e/T := by
  have t : 0 < T := he.trans ht
  have l : 0 < L := hv.trans hl
  constructor
  · rintro ⟨⟨p0,p1,pf,ph⟩,⟨q0,q1,qf,qh⟩⟩
    have P : p*L = v := by
      rcases lt_trichotomy (p*L) v with h|h|h
      · have Q := qh (by linarith)
        rw [Q] at pf
        rw [pf (by linarith)] at h
        linarith
      · exact h
      · have Q := qf (by linarith)
        rw [Q] at ph
        rw [ph (by linarith)] at h
        linarith
    have Q : q*T = e := by
      rcases lt_trichotomy (q*T) e with h|h|h
      · rw [pf (by linarith)] at P; linarith
      · exact h
      · rw [ph (by linarith)] at P; linarith
    exact ⟨(eq_div_iff l.ne').mpr P, (eq_div_iff t.ne').mpr Q⟩
  · rintro ⟨rfl,rfl⟩
    simp only [Nash, BR, div_mul_cancel₀ _ t.ne', div_mul_cancel₀ _ l.ne', sub_self,
      lt_self_iff_false, false_implies, and_true]
    exact ⟨⟨by positivity, (div_le_iff₀ l).mpr (by linarith)⟩,
      by positivity, (div_le_iff₀ t).mpr (by linarith)⟩

theorem weakBond (ht : 0 ≤ T) (bad : T < e) (hl : v < L) :
    Nash T e L v p q ↔ p = 1 ∧ q = 1 := by
  constructor
  · intro h
    have P := h.1.2.2.1 (by nlinarith [h.2.2.1])
    exact ⟨P, h.2.2.2.1 (by rw [P]; linarith)⟩
  · rintro ⟨rfl,rfl⟩
    unfold Nash BR
    repeat' first | constructor | (intro H) | linarith

theorem knifeNash (he : 0 < e) (hv : 0 < v) (hl : v < L) :
    Nash e e L v p q ↔ q = 1 ∧ v/L ≤ p ∧ p ≤ 1 := by
  have l := hv.trans hl
  rw [div_le_iff₀ l]
  constructor
  · intro h
    have Q : q = 1 := by
      by_contra bad
      have P := h.1.2.2.1 (by nlinarith [lt_of_le_of_ne h.2.2.1 bad])
      exact bad (h.2.2.2.1 (by rw [P]; linarith))
    exact ⟨Q, le_of_not_gt fun z ↦ by linarith [h.2.2.2.2 (by linarith)], h.1.2.1⟩
  · rintro ⟨rfl,H,I⟩
    have P : 0 ≤ p := le_of_mul_le_mul_right (by rw [zero_mul]; linarith) l
    unfold Nash BR
    repeat' first | constructor | (intro h) | linarith

theorem noHonestNash (he : 0 < e) (hv : 0 < v) (h : Nash T e L v p q) : 0 < p := by
  by_contra! bad
  have P : p = 0 := le_antisymm bad h.1.1
  have Q := h.2.2.2.2 (by rw [P]; linarith)
  linarith [h.1.2.2.1 (by rw [Q]; linarith)]

theorem adjustedCore (ha : 0 ≤ a) (dom : 2*b ≤ a) :
    Live a b (g-overhead e T v) ↔ overhead e T v ≤ g-a := by
  rw [triangleCore ha]
  constructor
  · intro H; linarith
  · intro H; exact ⟨by linarith, by linarith, by linarith⟩

theorem contraction (ha : 0 ≤ a) (dom : 2*b ≤ a) (cost : 0 < overhead e T v) :
    (∀ G, Live a b (G-overhead e T v) → Live a b G) ∧
    Live a b a ∧ ¬ Live a b (a-overhead e T v) := by
  simp only [adjustedCore ha dom, triangleCore ha]
  constructor
  · intro G H; exact ⟨by linarith, by linarith, by linarith⟩
  · exact ⟨⟨le_rfl, by linarith, by linarith⟩, by linarith⟩

theorem jointTest (h : 0 < R+B) (he : 0 ≤ e) (hv : 0 ≤ v) :
    Joint R B e v s ↔ e ≤ R+B ∧ overhead e (R+B) v ≤ s := by
  constructor
  · rintro ⟨Q,h0,h1,ic,cost⟩
    exact ⟨(auditCap h he).mp ⟨Q,h0,h1,ic⟩, (minOverhead h hv ic).trans cost⟩
  · rintro ⟨H,cost⟩
    exact ⟨_, div_nonneg he h.le, (div_le_iff₀ h).mpr (by simpa using H),
      (auditMinimum h).mpr le_rfl, cost⟩

def bondFloor (R e v s : ℝ) := max 0 (max (e-R) (v*e/s-R))

theorem collateral (h : 0 < R+B) (he : 0 ≤ e) (hv : 0 ≤ v) (hs : 0 < s) :
    (0 ≤ B ∧ Joint R B e v s) ↔ bondFloor R e v s ≤ B := by
  rw [jointTest h he hv, overhead, auditRate, ← mul_div_assoc, div_le_iff₀ h,
    bondFloor, max_le_iff, max_le_iff, sub_le_iff_le_add, sub_le_iff_le_add, div_le_iff₀ hs]
  constructor
  · rintro ⟨H,I,J⟩; exact ⟨H, by linarith, by linarith⟩
  · rintro ⟨H,I,J⟩; exact ⟨H, by linarith, by linarith⟩

theorem costLimit (h : 0 < R+B) (he : 0 < e) (hv : 0 ≤ v) (ok : e ≤ R+B) :
    ¬ Joint R B e v s ↔ s*(R+B)/e < v := by
  rw [jointTest h he.le hv, and_iff_right ok, not_le, overhead, auditRate, ← mul_div_assoc,
    lt_div_iff₀ h, div_lt_iff₀ he]

theorem strictJoint (h : 0 < R+B) (he : 0 ≤ e) (hv : 0 < v) :
    (∃ Q : ℝ, 0 ≤ Q ∧ Q ≤ 1 ∧ forge R B Q < honest R e ∧ v*Q ≤ s) ↔
    e < R+B ∧ overhead e (R+B) v < s := by
  have E : auditRate e (R+B) < 1 ↔ e < R+B := by simp [auditRate, div_lt_iff₀ h]
  rw [← E, overhead]
  constructor
  · rintro ⟨Q,_,hq,ic,H⟩
    have I := (strictDeterrence h).mp ic
    exact ⟨I.trans_le hq, (mul_lt_mul_of_pos_left I hv).trans_le H⟩
  · rintro ⟨A,C⟩
    have L := lt_min A ((lt_div_iff₀ hv).mpr (by linarith : auditRate e (R+B)*v < s))
    exact ⟨_, (div_nonneg he h.le).trans L.le, min_le_left _ _,
      (strictDeterrence h).mpr L, by rw [mul_comm]; exact (le_div_iff₀ hv).mp (min_le_right _ _)⟩
end
end FederatedComputeCoalitions
