import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Combinatorics.Hall.Finite
set_option maxHeartbeats 1600000

-- PrefixTree.lean

/-!
Finite continuation trees. F is the adversary's Bellman value including
the reference mass. assess adds the pointwise larger of the two leaf
masses, so when both masses are q the answer is q + q * TV.
-/
noncomputable section
open Finset
namespace Observer

variable {A : Type} [Fintype A] (p : A → ℝ) (c : ℝ)

def F : ℕ → ℝ → ℝ → ℝ
  | 0, z, y => max z y
  | n+1, z, y => max y (∑ i, F n (z*p i) (y*c))

def B (n : ℕ) (z y : ℝ) := ∑ i, F p c n (z*p i) (y*c)

theorem F_y (n : ℕ) (z y : ℝ) : y ≤ F p c n z y := by
  cases n with
  | zero => exact le_max_right _ _
  | succ n => exact le_max_left _ _

theorem F_z (hp : ∑ i, p i = 1) (n : ℕ) (z y : ℝ) : z ≤ F p c n z y := by
  induction n generalizing z y with
  | zero => exact le_max_left _ _
  | succ n ih =>
    refine le_trans ?_ (le_max_right _ _)
    calc
      z = ∑ i, z * p i := by rw [← mul_sum, hp, mul_one]
      _ ≤ _ := sum_le_sum fun i _ => ih _ _

theorem F_scale (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (z y : ℝ) :
    F p c n (t*z) (t*y) = t * F p c n z y := by
  induction n generalizing z y with
  | zero => simp only [F, mul_max_of_nonneg _ _ ht]
  | succ n ih =>
    simp only [F, mul_assoc, ih, mul_max_of_nonneg _ _ ht, mul_sum]

theorem F_mono (hp : ∀ i, 0 ≤ p i) (hc : 0 ≤ c) (n : ℕ)
    {x z y w : ℝ} (hx : x ≤ z) (hy : y ≤ w) : F p c n x y ≤ F p c n z w := by
  induction n generalizing x z y w with
  | zero => exact max_le_max hx hy
  | succ n ih =>
    exact max_le_max hy (sum_le_sum fun i _ => ih
      (mul_le_mul_of_nonneg_right hx (hp i)) (mul_le_mul_of_nonneg_right hy hc))

theorem F_time (hs : ∑ i, p i = 1) (n : ℕ) (z y : ℝ) :
    F p c n z y ≤ F p c (n+1) z y := by
  induction n generalizing z y with
  | zero => exact max_le (F_z p c hs 1 z y) (F_y p c 1 z y)
  | succ n ih =>
    simp only [F]
    exact max_le_max le_rfl (sum_le_sum fun i _ => ih _ _)

theorem F_cont (n : ℕ) (y : ℝ) : Continuous (fun z => F p c n z y) := by
  induction n generalizing y with
  | zero => exact continuous_id.max continuous_const
  | succ n ih =>
    simp only [F]
    exact continuous_const.max (continuous_finset_sum _ fun i _ =>
      (ih _).comp (continuous_id.mul continuous_const))

theorem F_zero (hc : 0 ≤ c) (hcap : (Fintype.card A : ℝ) * c ≤ 1)
    (n : ℕ) {y : ℝ} (hy : 0 ≤ y) : F p c n 0 y = y := by
  induction n generalizing y with
  | zero => exact max_eq_right hy
  | succ n ih =>
    rw [F, max_eq_left]
    simp only [zero_mul, ih (mul_nonneg hy hc), sum_const, card_univ, nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hcap hy]

theorem fill (hs : ∑ i, p i = 1) (hc : 0 ≤ c) (hcap : (Fintype.card A : ℝ) * c ≤ 1)
    (n : ℕ) {q y : ℝ} (hy : 0 ≤ y) (hq : y ≤ q) :
    ∃ t ∈ Set.Icc (0 : ℝ) q, B p c n t y = q := by
  have hcont : Continuous (fun t => B p c n t y) :=
    continuous_finset_sum _ fun i _ =>
      (F_cont p c n (y*c)).comp (continuous_id.mul continuous_const)
  have h0 : B p c n 0 y ≤ q := by
    apply le_trans _ hq
    have h := F_zero p c hc hcap (n+1) hy
    rw [F] at h
    exact (le_max_right _ _).trans_eq h
  have h1 : q ≤ B p c n q y := by
    calc
      q = ∑ i, q * p i := by rw [← mul_sum, hs, mul_one]
      _ ≤ _ := sum_le_sum fun i _ => F_z p c hs _ _ _
  exact intermediate_value_Icc (hy.trans hq) hcont.continuousOn ⟨h0, h1⟩

inductive Tree (A : Type)
  | tip (q : ℝ)
  | node (child : A → Tree A)

def assess : Tree A → ℝ → ℝ
  | .tip q, z => max q z
  | .node f, z => ∑ i, assess (f i) (z*p i)

-- Every prefix of depth k receives at least y*c^k. q is the actual mass.
def valid : ℕ → ℝ → ℝ → Tree A → Prop
  | 0, q, y, .tip v => v = q ∧ y ≤ q
  | n+1, q, y, .node f => y ≤ q ∧ ∃ m : A → ℝ, (∑ i, m i) = q ∧
      ∀ i, valid n (m i) (y*c) (f i)
  | _, _, _, _ => False

-- Exact equality for every comparison scale, recursively at every prefix.
def optimal : ℕ → ℝ → ℝ → Tree A → Prop
  | 0, q, y, .tip v => v = q ∧ y ≤ q
  | n+1, q, y, .node f => y ≤ q ∧ (∃ m : A → ℝ, (∑ i, m i) = q ∧
      ∀ i, optimal n (m i) (y*c) (f i)) ∧
      ∀ z, assess p (.node f) z = max q (F p c (n+1) z y)
  | _, _, _, _ => False

theorem lower {n : ℕ} {q y : ℝ} {T : Tree A} (h : valid c n q y T) (z : ℝ) :
    max q (F p c n z y) ≤ assess p T z := by
  induction n generalizing q y T z with
  | zero =>
    cases T with
    | node f => simp [valid] at h
    | tip v =>
      simp only [valid] at h
      rw [assess, h.1, F]
      exact max_le (le_max_left _ _) (max_le (le_max_right _ _) (h.2.trans (le_max_left _ _)))
  | succ n ih =>
    cases T with
    | tip v => simp [valid] at h
    | node f =>
      simp only [valid] at h
      obtain ⟨hy, m, hm, hv⟩ := h
      rw [assess, F]
      have hq : q ≤ ∑ i, assess p (f i) (z*p i) := by
        exact hm.symm.le.trans (sum_le_sum fun i _ =>
          (le_max_left _ _).trans (ih (hv i) _))
      exact max_le hq (max_le (hy.trans hq) (sum_le_sum fun i _ =>
        (le_max_right _ _).trans (ih (hv i) _)))

theorem optimal_valid {n : ℕ} {q y : ℝ} {T : Tree A} (h : optimal p c n q y T) :
    valid c n q y T ∧ ∀ z, assess p T z = max q (F p c n z y) := by
  induction n generalizing q y T with
  | zero =>
    cases T with
    | node f => simp [optimal] at h
    | tip v =>
      simp only [optimal] at h
      refine ⟨h, fun z => ?_⟩
      rw [F, assess, h.1, max_left_comm, max_eq_left h.2, max_comm]
  | succ n ih =>
    cases T with
    | tip v => simp [optimal] at h
    | node f =>
      simp only [optimal] at h
      obtain ⟨hy, ⟨m, hm, hv⟩, hz⟩ := h
      exact ⟨⟨hy, m, hm, fun i => (ih (hv i)).1⟩, hz⟩

theorem attain (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hc : 0 ≤ c) (hcap : (Fintype.card A : ℝ) * c ≤ 1)
    (n : ℕ) {q y : ℝ} (hy : 0 ≤ y) (hq : y ≤ q) :
    ∃ T : Tree A, optimal p c n q y T := by
  induction n generalizing q y with
  | zero => exact ⟨.tip q, rfl, hq⟩
  | succ n ih =>
    obtain ⟨t, _, ht⟩ := fill p c hs hc hcap n hy hq
    let m := fun i => F p c n (t*p i) (y*c)
    have hchild : ∀ i, ∃ T : Tree A, optimal p c n (m i) (y*c) T :=
      fun i => ih (mul_nonneg hy hc) (F_y p c n (t*p i) (y*c))
    choose f hf using hchild
    refine ⟨.node f, hq, ⟨m, ht, hf⟩, fun z => ?_⟩
    rw [assess, F, ← max_assoc, max_eq_left hq]
    have hstep : ∀ i, assess p (f i) (z*p i) = max (m i) (F p c n (z*p i) (y*c)) :=
      fun i => (optimal_valid p c (hf i)).2 _
    simp only [hstep]
    rcases le_total t z with h | h
    · have hi : ∀ i, m i ≤ F p c n (z*p i) (y*c) :=
        fun i => F_mono p c hp hc n (mul_le_mul_of_nonneg_right h (hp i)) le_rfl
      have he : q ≤ B p c n z y := ht.symm.le.trans (sum_le_sum fun i _ => hi i)
      unfold B at he
      rw [max_eq_right he]
      exact sum_congr rfl fun i _ => max_eq_right (hi i)
    · have hi : ∀ i, F p c n (z*p i) (y*c) ≤ m i :=
        fun i => F_mono p c hp hc n (mul_le_mul_of_nonneg_right h (hp i)) le_rfl
      have he : B p c n z y ≤ q := (sum_le_sum fun i _ => hi i).trans_eq ht
      unfold B at he
      rw [max_eq_left he]
      exact (sum_congr rfl fun i _ => max_eq_left (hi i)).trans ht

end Observer
end

-- History.lean
noncomputable section
open Finset
namespace Observer
variable {A : Type} [Fintype A] (p : A → ℝ) (c : ℝ)

-- A selected subtree inherits the scaled error bound.
theorem continuation (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hc : 0 ≤ c) {t h : ℕ} (ht : t ≤ h) {q y : ℝ} {T : Tree A}
    (hy : 0 ≤ y) (hq : y ≤ q) (ho : optimal p c t q y T) :
    assess p T q ≤ q * F p c h 1 1 := by
  have hh := hy.trans hq
  rw [(optimal_valid p c ho).2, max_eq_right (F_z p c hs _ _ _)]
  have htime : F p c t q q ≤ F p c h q q :=
    (monotone_nat_of_le_succ (fun k => F_time p c hs k q q)) ht
  refine (F_mono p c hp hc t le_rfl hq).trans (htime.trans ?_)
  simpa only [mul_one] using (F_scale p c h hh 1 1).le

-- Cylinder masses of words indexed in chronological order.
variable (m : List A → ℝ)
def consistent : Prop := ∀ s, ∑ i, m (s ++ [i]) = m s

def view : ℕ → List A → Tree A
  | 0, s => .tip (m s)
  | k+1, s => .node (fun i => view k (s ++ [i]))

theorem view_valid (hm : consistent m) (s : List A) (k : ℕ) (b : ℝ)
    (floor : ∀ u : List A, u.length ≤ k → b * c ^ u.length ≤ m (s ++ u)) :
    valid c k (m s) b (view m k s) := by
  have hb : b ≤ m s := by simpa using floor [] (Nat.zero_le _)
  induction k generalizing b s with
  | zero => exact ⟨rfl, hb⟩
  | succ k ih =>
    refine ⟨hb, fun i => m (s ++ [i]), hm s, fun i => ?_⟩
    have h1 : b*c ≤ m (s ++ [i]) := by simpa using floor [i] (by simp)
    have h2 : ∀ u : List A, u.length ≤ k → b*c * c^u.length ≤ m ((s ++ [i]) ++ u) := by
      intro u hu
      simpa [pow_succ', mul_assoc] using floor (i::u) (by simpa)
    exact ih _ _ h2 h1

-- A failed stopping test produces a nonempty extension with a strict loss.
theorem drop (hm : consistent m) (k : ℕ) (s : List A) (hs : 0 < m s)
    {e : ℝ} (cut : 1+e < F p c k 1 1)
    (err : assess p (view m k s) (m s) ≤ m s * (1+e)) :
    ∃ u : List A, 0 < u.length ∧ u.length ≤ k ∧ m (s ++ u) < m s * c ^ u.length := by
  by_contra! h
  have floor : ∀ u : List A, u.length ≤ k → m s * c ^ u.length ≤ m (s ++ u) := by
    rintro (_|⟨a,u⟩) hu
    · simp
    · exact h _ (Nat.succ_pos _) hu
  have hg := lower p c (view_valid c m hm s k _ floor) (m s)
  have hF : F p c k (m s) (m s) = m s * F p c k 1 1 := by
    simpa using F_scale p c k hs.le 1 1
  rw [hF] at hg
  exact (not_lt_of_ge ((le_max_right _ _).trans (hg.trans err))) (mul_lt_mul_of_pos_left cut hs)

theorem extend_small [Nonempty A] (hm : consistent m) (hn : ∀ s, 0 ≤ m s)
    (s : List A) (l : ℕ) : ∃ t : List A, t.length = s.length + l ∧ m t ≤ m s := by
  induction l generalizing s with
  | zero => exact ⟨s, by simp, le_rfl⟩
  | succ l ih =>
    let i : A := Classical.arbitrary A
    have h : m (s ++ [i]) ≤ m s := by
      calc
        _ ≤ ∑ j, m (s ++ [j]) := single_le_sum (fun j _ => hn _) (mem_univ i)
        _ = _ := hm s
    obtain ⟨t, ht, hle⟩ := ih (s ++ [i])
    exact ⟨t, by simp at ht; omega, hle.trans h⟩

theorem rare_prefix [Nonempty A] (hm : consistent m) (hn : ∀ s, 0 ≤ m s)
    (hc : 0 ≤ c) (r k : ℕ) {e : ℝ} (cut : 1+e < F p c k 1 1)
    (pos : ∀ s : List A, s.length ≤ r → 0 < m s)
    (err : ∀ s : List A, s.length ≤ r → assess p (view m k s) (m s) ≤ m s * (1+e))
    (root : m [] = 1) (hc1 : c ≤ 1) :
    ∃ t : List A, t.length = r ∧ m t ≤ c ^ (r-k) := by
  suffices ∀ l : ℕ, ∀ s : List A, s.length + l = r → m s ≤ c^s.length →
      ∃ t : List A, t.length = r ∧ m t ≤ c ^ (r-k) from
    this r [] (by simp) (by simp [root])
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro s hlen hmass
    by_cases h : l ≤ k
    · obtain ⟨t, ht, hw⟩ := extend_small m hm hn s l
      exact ⟨t, ht.trans hlen, hw.trans (hmass.trans
        (pow_le_pow_of_le_one hc hc1 (by omega)))⟩
    · obtain ⟨u, hu, huk, hd⟩ := drop p c m hm k s (pos s (by omega)) cut (err s (by omega))
      refine ih (l-u.length) (by omega) (s ++ u) (by rw [List.length_append]; omega) ?_
      rw [List.length_append, pow_add]
      exact hd.le.trans (mul_le_mul_of_nonneg_right hmass (pow_nonneg hc _))

end Observer
end

-- Stationary.lean
noncomputable section
open Finset
namespace Observer
variable {A : Type} [Fintype A] (p : A → ℝ) (m : List A → ℝ)

def stationary : Prop := ∀ s, ∑ i, m (i :: s) = m s

theorem project_one (hm : consistent m) (hs : ∑ i, p i = 1)
    (k : ℕ) (s : List A) (z : ℝ) :
    assess p (view m k s) z ≤ assess p (view m (k+1) s) z := by
  induction k generalizing s z with
  | zero =>
    simp only [view, assess]
    apply max_le
    · exact (hm s).symm.le.trans (sum_le_sum fun i _ => le_max_left _ _)
    · calc
        z = ∑ i, z*p i := by rw [← mul_sum, hs, mul_one]
        _ ≤ _ := sum_le_sum fun i _ => le_max_right _ _
  | succ k ih =>
    simp only [view, assess]
    exact sum_le_sum fun i _ => ih _ _

theorem mix (hm : stationary m) (k : ℕ) (s : List A) (z : A → ℝ) :
    assess p (view m k s) (∑ i, z i) ≤ ∑ i, assess p (view m k (i::s)) (z i) := by
  induction k generalizing s z with
  | zero =>
    simp only [view, assess]
    exact max_le ((hm s).symm.le.trans (sum_le_sum fun i _ => le_max_left _ _))
      (sum_le_sum fun i _ => le_max_right _ _)
  | succ k ih =>
    simp only [view, assess, List.cons_append, sum_mul]
    rw [sum_comm (f := fun i j => assess p (view m k (i :: (s ++ [j]))) (z i * p j))]
    exact sum_le_sum fun j _ => ih (s ++ [j]) (fun i => z i*p j)

theorem shorten (hm : stationary m) (n r : ℕ) (e : ℝ)
    (pass : ∀ s : List A, s.length = r →
      0 < m s ∧ assess p (view m n s) (m s) ≤ m s * (1+e))
    (s : List A) (h : s.length ≤ r) [Nonempty A] :
    0 < m s ∧ assess p (view m n s) (m s) ≤ m s * (1+e) := by
  suffices ∀ l : ℕ, ∀ w : List A, w.length + l = r →
      0 < m w ∧ assess p (view m n w) (m w) ≤ m w * (1+e) from
    this (r-s.length) s (by omega)
  intro l
  induction l with
  | zero => exact fun w hw => pass w (by omega)
  | succ l ih =>
    intro w hw
    have hx : ∀ i : A, (i::w).length + l = r := by intro i; simp; omega
    rw [← hm w]
    constructor
    · exact sum_pos (fun i _ => (ih _ (hx i)).1) univ_nonempty
    · rw [sum_mul]
      exact (mix p m hm n w (fun i => m (i::w))).trans
        (sum_le_sum fun i _ => (ih _ (hx i)).2)

-- The hypothesis concerns only the specified history length and future length.
theorem converse [Nonempty A] (hm : consistent m) (hst : stationary m)
    (hn : ∀ s, 0 ≤ m s) (root : m [] = 1) (hs : ∑ i, p i = 1)
    (c e : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) (r n k : ℕ) (hk : k ≤ n)
    (cut : 1+e < F p c k 1 1)
    (pass : ∀ s : List A, s.length = r →
      0 < m s ∧ assess p (view m n s) (m s) ≤ m s * (1+e)) :
    ∃ t : List A, t.length = r ∧ m t ≤ c ^ (r-k) := by
  have h := shorten p m hst n r e pass
  apply rare_prefix p c m hm hn hc r k cut (fun s l => (h s l).1) _ root hc1
  intro s l
  have hg : Monotone (fun j => assess p (view m j s) (m s)) :=
    monotone_nat_of_le_succ fun j => project_one p m hm hs j s (m s)
  exact (hg hk).trans (h s l).2

end Observer
end

-- Orbit.lean
noncomputable section
open Finset
namespace Observer

variable {A S : Type} [Fintype A] [DecidableEq A] [Fintype S]
    (advance : Equiv.Perm S) (symbol : S → A)
def hit : List A → S → ℝ
  | [], _ => 1
  | a::w, s => if symbol s = a then hit w (advance s) else 0

def freq (w : List A) : ℝ := (∑ s, hit advance symbol w s) / Fintype.card S

omit [Fintype A] in
theorem freq_root [Nonempty S] : freq advance symbol [] = 1 := by
  simp [freq, hit, Fintype.card_ne_zero]

omit [Fintype A] in
theorem freq_nonneg (w : List A) : 0 ≤ freq advance symbol w := by
  unfold freq
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro s _
  induction w generalizing s with
  | nil => simp [hit]
  | cons a w ih => rw [hit]; split; exact ih _ (mem_univ _); exact le_rfl

theorem freq_stationary : stationary (freq advance symbol) := by
  intro w
  unfold freq
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  simp only [hit, sum_ite_eq, mem_univ, if_true]
  rw [Equiv.sum_comp advance (hit advance symbol w)]

theorem freq_consistent : consistent (freq advance symbol) := by
  intro w
  unfold freq
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro s _
  induction w generalizing s with
  | nil => simp [hit]
  | cons a w ih =>
    by_cases he : symbol s = a
    · simpa only [List.cons_append, hit, he, if_true] using ih (advance s) (mem_univ _)
    · simp [hit, he]

theorem orbit_converse [Nonempty S] [Nonempty A] (p : A → ℝ) (hs : ∑ i, p i = 1)
    (c e : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) (r n k : ℕ) (hk : k ≤ n)
    (cut : 1+e < F p c k 1 1)
    (pass : ∀ s : List A, s.length = r →
      0 < freq advance symbol s ∧ assess p (view (freq advance symbol) n s)
        (freq advance symbol s) ≤ freq advance symbol s * (1+e)) :
    ∃ t : List A, t.length = r ∧ freq advance symbol t ≤ c ^ (r-k) :=
  converse p (freq advance symbol) (freq_consistent advance symbol) (freq_stationary advance symbol)
    (freq_nonneg advance symbol) (freq_root advance symbol) hs c e hc hc1 r n k hk cut pass

end Observer
end

-- Closed.lean
noncomputable section
namespace Observer

def biased (i : Bool) : ℝ := if i then 1/5 else 4/5

def powerValue (h : ℕ) (x : ℝ) := F biased (2/5) h 1 x

theorem value_step (h : ℕ) (x : ℝ) :
    powerValue (h+1) x =
      max x ((1/5) * powerValue h (2*x) + (4/5) * powerValue h (x/2)) := by
  unfold powerValue
  have hu := F_scale biased (2/5) h (show (0:ℝ) ≤ 1/5 by norm_num) 1 (2*x)
  have hd := F_scale biased (2/5) h (show (0:ℝ) ≤ 4/5 by norm_num) 1 (x/2)
  rw [F, Fintype.sum_bool, ← hu, ← hd]
  simp only [biased, if_true, Bool.false_eq_true, if_false, mul_one, one_mul]
  rw [show (1:ℝ)/5 * (2*x) = x*(2/5) by ring, show (4:ℝ)/5 * (x/2) = x*(2/5) by ring]

theorem quad_upper (h : ℕ) (x : ℝ) : powerValue h x ≤ 1 + x^2/4 := by
  have hx : x ≤ 1 + x^2/4 := by nlinarith [sq_nonneg (x-2)]
  induction h generalizing x with
  | zero => exact max_le (by nlinarith [sq_nonneg x]) hx
  | succ h ih =>
    rw [value_step]
    apply max_le hx
    have a := ih (2*x) (by nlinarith [sq_nonneg (2*x-2)])
    have b := ih (x/2) (by nlinarith [sq_nonneg (x/2-2)])
    linarith

theorem quad_lower (h j : ℕ) :
    let x : ℝ := (1/2)^j
    1 + x^2/4 - x/4*(4/5)^h ≤ powerValue h x := by
  induction h generalizing j with
  | zero =>
    dsimp
    have hx : ((1:ℝ)/2)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hz : 0 ≤ ((1:ℝ)/2)^j := by positivity
    refine le_trans ?_ (show 1 ≤ powerValue 0 ((1/2)^j) from le_max_left _ _)
    rw [pow_zero]
    nlinarith
  | succ h ih =>
    cases j with
    | zero =>
      simp only [pow_zero, value_step]
      apply le_trans _ (le_max_right _ _)
      have a : 2 * 1 ≤ powerValue h (2*1) := F_y biased (2/5) h 1 (2*1)
      have b := ih 1
      simp only [pow_one] at b
      rw [pow_succ (4/5 : ℝ) h]
      have hz : 0 ≤ (4/5 : ℝ)^h := by positivity
      norm_num at a b ⊢
      linarith only [a, b, hz]
    | succ j =>
      dsimp
      rw [value_step]
      apply le_trans _ (le_max_right _ _)
      have a := ih j
      have b := ih (j+2)
      rw [show (2:ℝ)*((1/2)^(j+1)) = (1/2)^j by rw [pow_succ]; ring,
          show ((1:ℝ)/2)^(j+1)/2 = (1/2)^(j+2) by rw [pow_succ _ (j+1)]; ring]
      simp only [pow_succ] at a b ⊢
      linarith

theorem closed_interval (h : ℕ) :
    1 + (1-(4/5)^h)/4 ≤ F biased (2/5) h 1 1 ∧
    F biased (2/5) h 1 1 ≤ 1 + 1/4 := by
  have a := quad_lower h 0
  have b := quad_upper h 1
  simp only [pow_zero, powerValue] at a b
  constructor <;> linarith
end Observer
end

-- Transfer.lean
noncomputable section
open Finset
namespace Observer

variable {V : Type} [Fintype V]
-- The finite counting step common to the two converse bounds. The
-- event of observations with probability at most a is the information tail.
theorem few_futures (P Q : V → ℝ) (a e : ℝ) (ha : 0 ≤ a)
    (cost : ∑ v, max (P v - Q v) 0 ≤ e)
    (seen tail : Finset V) (support : ∀ v ∉ seen, Q v = 0)
    (small : ∀ v ∈ tail, P v ≤ a) :
    ∑ v ∈ tail, P v ≤ e + seen.card * a := by
  classical
  calc
    _ ≤ ∑ v ∈ tail, (max (P v - Q v) 0 + if v ∈ seen then a else 0) := by
      apply sum_le_sum
      intro v hv
      split
      · exact (small v hv).trans (le_add_of_nonneg_left (le_max_right _ _))
      · rename_i hout
        simp [support v hout]
    _ ≤ ∑ v, (max (P v - Q v) 0 + if v ∈ seen then a else 0) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ =>
        add_nonneg (le_max_right _ _) (by split <;> first | exact ha | exact le_rfl)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter]
      simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
      exact add_le_add cost le_rfl

-- Convert additive/multiplicative errors in joint frequencies to a TV bound.
-- u denotes the model mass of a fixed past and w its measured mass.
theorem transfer [DecidableEq V] (P Q R : V → ℝ) (K : Finset V) {u w τ δ e : ℝ}
    (hu : 0 < u) (ht : 0 ≤ τ) (hd : 0 ≤ δ)
    (hP : ∀ i, 0 ≤ P i) (hs : ∀ i, 0 ≤ Q i) (hr : ∀ i, 0 ≤ R i) (hQ : ∑ i, Q i = 1)
    (hR : ∑ i, R i = 1)
    (hlarge : (K.card : ℝ) * τ ≤ u)
    (past : w ≤ (1+2*δ)*u)
    (joint : ∀ i ∈ K, (1-δ)*u*Q i - δ*τ ≤ w*R i)
    (tail : ∑ i ∈ Kᶜ, P i ≤ δ)
    (tv : ∑ i, max (P i - Q i) 0 ≤ e) :
    ∑ i, max (P i - R i) 0 ≤ e + 5*δ := by
  classical
  have step : ∀ i ∈ K, max (P i - R i) 0 ≤
      max (P i - Q i) 0 + (δ*Q i + 2*δ*R i + δ*τ/u) := by
    intro i hi
    have hv : Q i - R i ≤ δ*Q i + 2*δ*R i + δ*τ/u := by
      rw [add_comm (δ*Q i + 2*δ*R i), ← sub_le_iff_le_add, le_div_iff₀ hu]
      nlinarith only [joint i hi, mul_le_mul_of_nonneg_right past (hr i)]
    apply max_le
    · linarith [le_max_left (P i - Q i) (0:ℝ)]
    · exact add_nonneg (le_max_right _ _) (add_nonneg
        (add_nonneg (mul_nonneg hd (hs i)) (mul_nonneg (by positivity) (hr i)))
        (by positivity))
  have sum_le_full : ∀ f : V → ℝ, (∀ i, 0 ≤ f i) → ∑ i ∈ K, f i ≤ ∑ i, f i :=
    fun f h => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => h i
  have boundK : ∑ i ∈ K, max (P i - R i) 0 ≤ e + 4*δ := by
    apply (sum_le_sum step).trans
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
        sum_const, nsmul_eq_mul]
    have b₁ := (sum_le_full (fun i => max (P i - Q i) 0) fun _ => le_max_right _ _).trans tv
    have b₂ := mul_le_mul_of_nonneg_left ((sum_le_full Q hs).trans_eq hQ) hd
    have b₃ := mul_le_mul_of_nonneg_left ((sum_le_full R hr).trans_eq hR) (show 0 ≤ 2*δ by positivity)
    have b₄ : (K.card : ℝ) * (δ*τ/u) ≤ δ := by
      rw [← mul_div_assoc, div_le_iff₀ hu]
      nlinarith only [mul_le_mul_of_nonneg_left hlarge hd]
    linarith
  have boundC : ∑ i ∈ Kᶜ, max (P i - R i) 0 ≤ δ := by
    apply le_trans _ tail
    exact sum_le_sum fun i _ => max_le (sub_le_self _ (hr i)) (hP i)
  rw [← sum_add_sum_compl K]
  linarith

end Observer
end

-- Barrier.lean
noncomputable section
open Finset
namespace Observer
variable {A : Type} [Fintype A] (p : A → ℝ) (c : ℝ)
  (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hc : 0 ≤ c)
  (hcap : (Fintype.card A : ℝ) * c ≤ 1)

include hp hs hc hcap

theorem estimate (n : ℕ) {z y : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y) :
    F p c n z y ≤ z + y := by
  induction n generalizing z y with
  | zero => exact max_le (le_add_of_nonneg_right hy) (le_add_of_nonneg_left hz)
  | succ n ih =>
    rw [F]
    apply max_le (le_add_of_nonneg_left hz)
    have h : (∑ i, F p c n (z*p i) (y*c)) ≤ ∑ i, (z*p i + y*c) :=
      sum_le_sum fun i _ => ih (mul_nonneg hz (hp i)) (mul_nonneg hy hc)
    apply h.trans
    rw [sum_add_distrib, ← mul_sum, hs, mul_one, sum_const, card_univ, nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right hcap hy]

-- The bellman calculation through h letters brackets all later depths.
theorem truncation (h k : ℕ) {z y : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y) :
    F p c (k+h) z y ≤ F p c h z y + ((Fintype.card A : ℝ)*c)^(h+1)*y := by
  induction h generalizing z y with
  | zero =>
    rw [Nat.add_zero, pow_one]
    have hn : 0 ≤ (Fintype.card A : ℝ) * c * y := by positivity
    cases k with
    | zero => exact le_add_of_nonneg_right hn
    | succ k =>
      rw [F]
      apply max_le ((F_y p c 0 _ _).trans (le_add_of_nonneg_right hn))
      have ht : (∑ i, F p c k (z*p i) (y*c)) ≤ ∑ i, (z*p i + y*c) :=
        sum_le_sum fun i _ => estimate p c hp hs hc hcap k (mul_nonneg hz (hp i)) (mul_nonneg hy hc)
      apply ht.trans
      rw [sum_add_distrib, ← mul_sum, hs, mul_one, sum_const, card_univ, nsmul_eq_mul]
      linarith [F_z p c hs 0 z y]
  | succ h ih =>
    have hn : 0 ≤ ((Fintype.card A : ℝ) * c)^(h+1+1) * y := by positivity
    rw [Nat.add_succ, F]
    apply max_le ((F_y p c _ _ _).trans (le_add_of_nonneg_right hn))
    have ht := sum_le_sum (s := univ) fun (i : A) _ => ih (mul_nonneg hz (hp i)) (mul_nonneg hy hc)
    apply ht.trans
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,pow_succ _ (h+1)]
    rw [F]
    linarith [le_max_right y (∑ i, F p c h (z*p i) (y*c))]

end Observer
end

-- Scale.lean
noncomputable section
open Finset
namespace Observer
variable {A : Type} [Fintype A] (p : A → ℝ) (c : ℝ)
  (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hc : 0 ≤ c)
  (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1)

include hp hs hc ha ha1
theorem scaled (n : ℕ) {z y b : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y)
    (hb : 0 ≤ b) (hb' : b ≤ a*y) :
    F p (a*c) n z b ≤ (1-a)*z + a * F p c n z y := by
  induction n generalizing z y b with
  | zero =>
    rw [F]
    apply max_le
    · nlinarith [mul_le_mul_of_nonneg_left (F_z p c hs 0 z y) ha]
    · nlinarith [mul_le_mul_of_nonneg_left (F_y p c 0 z y) ha, mul_nonneg (sub_nonneg.mpr ha1) hz]
  | succ n ih =>
    have hz' : 0 ≤ (1-a)*z := mul_nonneg (sub_nonneg.mpr ha1) hz
    have h₁ (k : ℕ) : b ≤ (1-a)*z + a * F p c k z y := by
      exact hb'.trans ((mul_le_mul_of_nonneg_left (F_y p c k z y) ha).trans
        (le_add_of_nonneg_left hz'))
    rw [F]
    apply max_le (h₁ (n+1))
    have hbc : b*(a*c) ≤ a*(y*c) := by
      have hby : b ≤ y := hb'.trans (by nlinarith)
      nlinarith [mul_le_mul_of_nonneg_right hby (mul_nonneg ha hc)]
    have hsum : (∑ i, F p (a*c) n (z*p i) (b*(a*c))) ≤
        ∑ i, ((1-a)*(z*p i) + a * F p c n (z*p i) (y*c)) := by
      apply sum_le_sum
      intro i _
      apply ih (mul_nonneg hz (hp i)) (mul_nonneg hy hc) (by positivity) hbc
    apply hsum.trans
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hs, mul_one]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)

theorem margin (n : ℕ) :
    F p (a*c) n 1 1 - 1 ≤ a * (F p c n 1 1 - 1) := by
  cases n with
  | zero => simp [F]
  | succ n =>
    have hsum : (∑ i, F p (a*c) n (p i) (a*c)) ≤
        ∑ i, ((1-a)*p i + a * F p c n (p i) c) :=
      sum_le_sum fun i _ => scaled p c hp hs hc a ha ha1 n (hp i) hc (mul_nonneg ha hc) le_rfl
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hs, mul_one] at hsum
    simp only [F, one_mul]
    rw [sub_le_iff_le_add]
    refine max_le ?_ ?_
    · nlinarith [mul_le_mul_of_nonneg_left
        (le_max_left (1:ℝ) (∑ i, F p c n (p i) c)) ha]
    · linarith [mul_le_mul_of_nonneg_left
        (le_max_right (1:ℝ) (∑ i, F p c n (p i) c)) ha]

end Observer
end

-- Rate.lean
noncomputable section
open Finset
namespace Observer
variable {A : Type} [Fintype A] (p : A → ℝ)

def passes (e c : ℝ) := ∀ n, F p c n 1 1 ≤ 1+e

theorem cont_c (n : ℕ) (z : ℝ) (y : ℝ → ℝ) (hy : Continuous y) :
    Continuous (fun c => F p c n z (y c)) := by
  induction n generalizing z y with
  | zero => exact continuous_const.max hy
  | succ n ih =>
    simp only [F]
    exact hy.max (continuous_finset_sum _ fun i _ =>
      ih (z*p i) (fun c => y c*c) (hy.mul continuous_id))

theorem free_floor (hs : ∑ i, p i = 1) (c : ℝ) (hc : 0 ≤ c)
    (hmin : ∀ i, c ≤ p i) (n : ℕ) {z y : ℝ} (hy : 0 ≤ y) (h : y ≤ z) :
    F p c n z y = z := by
  induction n generalizing z y with
  | zero => exact max_eq_left h
  | succ n ih =>
    rw [F, sum_congr rfl (g := fun i => z * p i)
      (fun i _ => ih (mul_nonneg hy hc) (mul_le_mul h (hmin i) hc (hy.trans h))),
      ← mul_sum, hs, mul_one, max_eq_right h]

theorem greatest (hs : ∑ i, p i = 1) (a b e : ℝ) (ha : 0 < a)
    (hab : a ≤ b) (hmin : ∀ i, a ≤ p i) (he : 0 ≤ e) :
    ∃ c, a ≤ c ∧ c ≤ b ∧ passes p e c ∧
      ∀ x, c < x → x ≤ b → ∃ n, 1+e < F p x n 1 1 := by
  let S := Set.Icc 0 b ∩ ⋂ n : ℕ, {x : ℝ | F p x n 1 1 ≤ 1+e}
  have hm (x : ℝ) : x ∈ S ↔ (0 ≤ x ∧ x ≤ b) ∧ passes p e x := by
    simp only [S, Set.mem_inter_iff, Set.mem_Icc, Set.mem_iInter,
      Set.mem_setOf_eq, passes]
  have hS : IsCompact S := isCompact_Icc.inter_right
    (isClosed_iInter fun n => isClosed_le (cont_c p n 1 (fun _ => 1) continuous_const)
      continuous_const)
  have haS : a ∈ S := by
    refine (hm a).mpr ⟨⟨ha.le, hab⟩, fun n => ?_⟩
    rw [free_floor p hs a ha.le hmin n zero_le_one le_rfl]
    linarith
  obtain ⟨c, hc, htop⟩ := hS.exists_isGreatest ⟨a, haS⟩
  have h := (hm c).mp hc
  refine ⟨c, htop haS, h.1.2, h.2, ?_⟩
  intro x hx hb
  by_contra! hn
  exact (not_le.mpr hx) (htop ((hm x).mpr ⟨⟨h.1.1.trans hx.le, hb⟩, hn⟩))

theorem biased_cut : passes biased (1/4) (2/5) ∧
    ∀ c : ℝ, 2/5 < c → ∃ n, 1+1/4 < F biased c n 1 1 := by
  refine ⟨fun h => (closed_interval h).2, ?_⟩
  intro c hc
  have hpos : 0 < c := by linarith
  let a := (2/5)/c
  have ha : 0 < a := by unfold a; positivity
  have ha1 : a < 1 := (div_lt_one hpos).mpr hc
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 1-a by linarith)
    (show (4:ℝ)/5 < 1 by norm_num)
  have hm := margin biased c (by intro i; cases i <;> norm_num [biased])
    (by rw [Fintype.sum_bool]; norm_num [biased]) hpos.le a ha.le ha1.le n
  rw [show a*c=2/5 from div_mul_cancel₀ _ hpos.ne'] at hm
  refine ⟨n, ?_⟩
  by_contra! hbad
  linarith [(closed_interval n).1, mul_le_mul_of_nonneg_left hbad ha.le]

end Observer
end

-- Guard.lean
noncomputable section
open Finset
namespace Observer

-- s is the width of the region in which sampling error matters most.
def hazard (s : ℝ) (h : ℕ) : ℝ := (s/(s+h))^2/4

theorem hazard_range (s : ℝ) (hs : 0 < s) (h : ℕ) :
    0 < hazard s h ∧ hazard s h ≤ 1/4 := by
  have a : 0 ≤ s/(s+h) := by positivity
  have b : s/(s+h) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  unfold hazard
  exact ⟨by positivity, by nlinarith⟩

theorem hazard_sum (s : ℝ) (hs : 0 < s) (r : ℕ) :
    ∑ k ∈ range r, hazard s (k+1) ≤ s/4 - s^2/(4*(s+r)) := by
  induction r with
  | zero =>
    simp only [range_zero, sum_empty, Nat.cast_zero, add_zero]
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    exact le_of_eq (by ring)
  | succ r ih =>
    rw [sum_range_succ]
    have hh : hazard s (r+1) ≤ s^2/(4*(s+r)) - s^2/(4*(s+(↑(r+1) : ℝ))) := by
      unfold hazard
      push_cast
      field_simp
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [show 0 ≤ s^2 * (s+↑r+1) by positivity]
    linarith

theorem cost_stop (s : ℝ) (hs : 0 < s) (r : ℕ) :
    ∑ k ∈ range r, -Real.log (1-hazard s (k+1)) ≤ s/2 := by
  have h (k : ℕ) : -Real.log (1-hazard s (k+1)) ≤ 2*hazard s (k+1) := by
    obtain ⟨ha,hb⟩ := hazard_range s hs (k+1)
    have hu : 0 < 1-hazard s (k+1) := by linarith
    have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
    rw [Real.log_inv] at hi
    refine hi.trans ?_
    rw [sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ hu]
    nlinarith
  refine (sum_le_sum (s := range r) fun k _ => h k).trans ?_
  rw [← mul_sum]
  linarith [hazard_sum s hs r, show 0 ≤ s^2/(4*(s+r)) by positivity]

theorem tail_budget {v s b e : ℝ} (hv : 40*v ≤ e*s^2*b^2)
    (hs : 0 < s) (hb : 0 < b) (h : ℕ) :
    v / (b*(s+h))^2 ≤ e * hazard s h / 10 := by
  unfold hazard
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg (s+h))]

-- X is cumulative self-information minus A times the number of letters.
def good (X : ℕ → ℝ) (L : ℝ) (a b : ℕ) :=
  ∀ i j, a ≤ i → i ≤ j → j ≤ b → X j - X i ≤ L

theorem shield {X : ℕ → ℝ} {L : ℝ} {a b t : ℕ}
    (hl : 0 ≤ L)
    (left : good X L 0 a) (right : good X L b t)
    (pad : ∀ i j, a ≤ i → i ≤ j → j ≤ b → X j ≤ X i)
    (gap : X b - X a ≤ -L) : good X L 0 t := by
  intro i j hi hij hj
  by_cases h₁ : j ≤ a
  · exact left i j hi hij h₁
  by_cases h₂ : b ≤ i
  · exact right i j h₂ hij hj
  have hpre : X b ≤ X i := by
    by_cases h : i ≤ a
    · linarith [left i a hi h le_rfl]
    · exact pad i b (by omega) (by omega) le_rfl
  by_cases h₃ : b ≤ j
  · linarith [right b j le_rfl h₃ hj]
  by_cases h₄ : a ≤ i
  · linarith [pad i j h₄ hij (by omega)]
  · linarith [left i a hi (by omega) le_rfl, pad a j le_rfl (by omega) (by omega)]

end Observer
end

-- Support.lean
noncomputable section
open Finset
namespace Observer

-- For each visible prefix i, bound the target mass of the represented
-- continuations in its cylinder by a i. A single TV budget pays for
-- the positive deficits against these smaller reference masses.
theorem restricted_cost {I J : Type} [Fintype I] [Fintype J]
    (q t : I → J → ℝ) (a : I → ℝ)
    (cover : ∀ i, ∑ j, (if q i j = 0 then 0 else t i j) ≤ a i) :
    ∑ i, max (∑ j, q i j) (a i) ≤
      ∑ i, a i + ∑ i, ∑ j, max (q i j - t i j) 0 := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply max_le _ (le_add_of_nonneg_right (sum_nonneg fun _ _ => le_max_right _ _))
  apply le_trans _ (add_le_add (cover i) le_rfl)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  split
  · rename_i h
    simp [h]
  · linarith [le_max_left (q i j - t i j) (0:ℝ)]

variable {A : Type} [Fintype A] (p : A → ℝ) (c : ℝ) (m : List A → ℝ)

theorem restricted_drop (hm : consistent m) (k : ℕ) (s : List A) (hs : 0 < m s)
    {a e : ℝ} (cut : a+e < F p c k a 1)
    (err : assess p (view m k s) (m s*a) ≤ m s * (a+e)) :
    ∃ u : List A, 0 < u.length ∧ u.length ≤ k ∧ m (s ++ u) < m s * c ^ u.length := by
  by_contra! h
  have floor : ∀ u : List A, u.length ≤ k → m s * c ^ u.length ≤ m (s ++ u) := by
    rintro (_|⟨a,u⟩) hu
    · simp
    · exact h _ (Nat.succ_pos _) hu
  have hg := lower p c (view_valid c m hm s k _ floor) (m s*a)
  have hF : F p c k (m s*a) (m s) = m s * F p c k a 1 := by
    simpa only [mul_one] using F_scale p c k hs.le a 1
  rw [hF] at hg
  exact (not_lt_of_ge ((le_max_right _ _).trans (hg.trans err))) (mul_lt_mul_of_pos_left cut hs)

-- From any past below mass M, iterate the stronger test for l more steps.
theorem last_steps [Nonempty A] (hm : consistent m) (hn : ∀ s, 0 ≤ m s)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (r k : ℕ) {a e M : ℝ} (cut : a+e < F p c k a 1)
    (pos : ∀ s : List A, s.length ≤ r → 0 < m s)
    (err : ∀ s : List A, s.length ≤ r → m s ≤ M →
      assess p (view m k s) (m s*a) ≤ m s * (a+e))
    (l : ℕ) (s : List A) (hlen : s.length + l = r) (hmass : m s ≤ M) :
    ∃ t : List A, t.length = r ∧ m t ≤ m s * c^(l-k) := by
  induction l using Nat.strong_induction_on generalizing s with
  | h l ih =>
    by_cases h : l ≤ k
    · obtain ⟨t, ht, hw⟩ := extend_small m hm hn s l
      exact ⟨t, ht.trans hlen, by simpa [Nat.sub_eq_zero_of_le h] using hw⟩
    · obtain ⟨u, hu, huk, hd⟩ := restricted_drop p c m hm k s (pos s (by omega))
        cut (err s (by omega) hmass)
      have h₁ : m (s ++ u) ≤ M := hd.le.trans
        ((mul_le_of_le_one_right (hn s) (pow_le_one₀ hc hc1)).trans hmass)
      obtain ⟨t,ht,hw⟩ := ih (l-u.length) (by omega) (s ++ u)
        (by rw [List.length_append]; omega) h₁
      refine ⟨t,ht, hw.trans ?_⟩
      apply le_trans (mul_le_mul_of_nonneg_right hd.le (pow_nonneg hc _))
      rw [mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc hc1 (by omega)) (hn s)
end Observer
end

-- Stopped.lean
noncomputable section
open Finset
namespace Observer

-- Local choice between stopping now and all possible copying lengths.
-- The distinguished weight w represents immediate return to the target P.
theorem stopped {V I : Type} [Fintype V] [Fintype I]
    (P : V → ℝ) (Q : I → V → ℝ) (a : I → ℝ) {w e l : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hw : w + ∑ i, a i = 1)
    (he : 0 ≤ e) (hl : l ≤ w)
    (tv : ∀ i, ∑ v, max (P v - Q i v) 0 ≤ e) :
    ∑ v, max (P v - (w * P v + ∑ i, a i * Q i v)) 0 ≤ (1-l)*e := by
  have point (v : V) : max (P v - (w * P v + ∑ i, a i * Q i v)) 0 ≤
      ∑ i, a i * max (P v - Q i v) 0 := by
    apply max_le _ (sum_nonneg fun i _ => mul_nonneg (ha i) (le_max_right _ _))
    calc
      _ = ∑ i, a i * (P v - Q i v) := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul]
        linarith [congrArg (fun x => x * P v) hw]
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (ha i)
  apply (sum_le_sum fun v _ => point v).trans
  rw [sum_comm]
  simp only [← mul_sum]
  have h := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (tv i) (ha i)
  rw [← sum_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) he)

-- The test takes either a rare first letter or a common followed by two rare.
theorem two_words {a : ℝ} (ha : a ≤ 17/20) :
    a + 1/4 < F biased (39/100) 3 a 1 := by
  have hs : ∑ i, biased i = 1 := by rw [Fintype.sum_bool]; norm_num [biased]
  have step (n : ℕ) (x y : ℝ) :
      F biased (39/100) n (x*(1/5)) (y*(39/100)) +
      F biased (39/100) n (x*(4/5)) (y*(39/100)) ≤
      F biased (39/100) (n+1) x y := by
    rw [F, Fintype.sum_bool]
    simp [biased]
  let c : ℝ := 39/100
  have h₁ := step 2 a 1
  have h₂ := step 1 (a*(4/5)) (1*c)
  have h₃ := step 0 (a*(4/5)*(1/5)) (1*c*c)
  have h₄ := F_y biased c 2 (a*(1/5)) (1*c)
  have h₅ := F_z biased c hs 1 (a*(4/5)*(4/5)) (1*c*c)
  have h₆ := F_y biased c 0 (a*(4/5)*(1/5)*(1/5)) (1*c*c*c)
  have h₇ := F_z biased c hs 0 (a*(4/5)*(1/5)*(4/5)) (1*c*c*c)
  dsimp only [c] at *
  linarith only [ha, h₁, h₂, h₃, h₄, h₅, h₆, h₇]

end Observer
end

-- Audit.lean

#print axioms Observer.lower
#print axioms Observer.attain
#print axioms Observer.continuation
#print axioms Observer.rare_prefix
#print axioms Observer.converse
#print axioms Observer.orbit_converse
#print axioms Observer.closed_interval
#print axioms Observer.few_futures
#print axioms Observer.transfer
#print axioms Observer.truncation
#print axioms Observer.margin
#print axioms Observer.greatest
#print axioms Observer.biased_cut
#print axioms Observer.hazard_sum
#print axioms Observer.cost_stop
#print axioms Observer.tail_budget
#print axioms Observer.shield
#print axioms Observer.restricted_cost
#print axioms Observer.restricted_drop
#print axioms Observer.last_steps
#print axioms Observer.stopped
#print axioms Observer.two_words

-- RHReview.lean

noncomputable section
open Finset
namespace Observer

-- The last strict loss occurs after at least r - k + 1 letters.
variable {A : Type} [Fintype A] (p : A → ℝ) (c : ℝ) (m : List A → ℝ)

theorem strict_history [Nonempty A] (hm : consistent m) (hn : ∀ s, 0 ≤ m s)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (r k : ℕ) (hkr : k ≤ r)
    {e : ℝ} (cut : 1+e < F p c k 1 1)
    (pos : ∀ s : List A, s.length ≤ r → 0 < m s)
    (err : ∀ s : List A, s.length ≤ r → assess p (view m k s) (m s) ≤ m s * (1+e))
    (root : m [] = 1) :
    ∃ t : List A, t.length = r ∧ m t < c^(r-k+1) := by
  suffices ∀ l : ℕ, ∀ s : List A, s.length + l = r → k ≤ l → m s ≤ c^s.length →
      ∃ t : List A, t.length = r ∧ m t < c^(r-k+1) from
    this r [] (by simp) hkr (by simp [root])
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro s hlen hkl hmass
    obtain ⟨u, hu, huk, hd⟩ := drop p c m hm k s (pos s (by omega)) cut (err s (by omega))
    have hl : (s++u).length + (l-u.length) = r := by rw [List.length_append]; omega
    have loss : m (s++u) < c^(s++u).length := by
      rw [List.length_append, pow_add]
      exact hd.trans_le (mul_le_mul_of_nonneg_right hmass (pow_nonneg hc _))
    by_cases h : k ≤ l-u.length
    · exact ih (l-u.length) (by omega) (s++u) hl h loss.le
    · obtain ⟨t, ht, hw⟩ := extend_small m hm hn (s++u) (l-u.length)
      exact ⟨t, ht.trans hl, hw.trans_lt (loss.trans_le
        (pow_le_pow_of_le_one hc hc1 (by omega)))⟩

theorem strict_converse [Nonempty A] (hm : consistent m) (hst : stationary m)
    (hn : ∀ s, 0 ≤ m s) (root : m [] = 1) (hs : ∑ i, p i = 1)
    (e : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) (r n k : ℕ) (hk : k ≤ n) (hkr : k ≤ r)
    (cut : 1+e < F p c k 1 1)
    (pass : ∀ s : List A, s.length = r →
      0 < m s ∧ assess p (view m n s) (m s) ≤ m s * (1+e)) :
    ∃ t : List A, t.length = r ∧ m t < c^(r-k+1) := by
  have h := shorten p m hst n r e pass
  apply strict_history p c m hm hn hc hc1 r k hkr cut (fun s l => (h s l).1) _ root
  intro s l
  have hg : Monotone (fun j => assess p (view m j s) (m s)) :=
    monotone_nat_of_le_succ fun j => project_one p m hm hs j s (m s)
  exact (hg hk).trans (h s l).2

variable {S : Type} [Fintype S] [Nonempty S] [DecidableEq A] [Nonempty A]
    (advance : Equiv.Perm S) (symbol : S → A)

theorem strict_orbit (hs : ∑ i, p i = 1) (e : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (r n k : ℕ) (hk : k ≤ n) (hkr : k ≤ r) (cut : 1+e < F p c k 1 1)
    (pass : ∀ s : List A, s.length = r →
      0 < freq advance symbol s ∧ assess p (view (freq advance symbol) n s)
        (freq advance symbol s) ≤ freq advance symbol s * (1+e)) :
    ∃ t : List A, t.length = r ∧ freq advance symbol t < c^(r-k+1) :=
  strict_converse p c (freq advance symbol) (freq_consistent advance symbol)
    (freq_stationary advance symbol) (freq_nonneg advance symbol)
    (freq_root advance symbol) hs e hc hc1 r n k hk hkr cut pass

-- A direct comparison of the denominator is separate from the comparisons
-- of the likely joint words. This works even if one class never sees u.
theorem compare_classes {I : Type} [Fintype I] (w a f : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (ha : ∀ i, 0 ≤ a i)
    {δ τ : ℝ} (hd : 0 ≤ δ) (ht : 0 ≤ τ)
    (bound : ∀ i, |f i - a i| ≤ δ * max (a i) τ) :
    |(∑ i, w i * f i) - ∑ i, w i * a i| ≤ δ * ((∑ i, w i * a i) + τ) := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have b : ∀ i, |w i*f i - w i*a i| ≤ w i * (δ*(a i+τ)) := by
    intro i
    rw [← mul_sub, abs_mul, abs_of_nonneg (hw i)]
    exact mul_le_mul_of_nonneg_left ((bound i).trans
      (mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right ht)
        (le_add_of_nonneg_left (ha i))) hd)) (hw i)
  apply (sum_le_sum fun i _ => b i).trans
  have he (i : I) : w i * (δ*(a i+τ)) = δ * (w i*a i + w i*τ) := by ring
  simp only [he, ← mul_sum, sum_add_distrib, ← sum_mul, hw1, one_mul, le_refl]

theorem direct_past {u m δ τ : ℝ} (hu : 0 < u) (hd : 0 ≤ δ) (hd' : δ < 1/2)
    (ht : τ ≤ u) (bound : |m-u| ≤ δ*(u+τ)) :
    0 < m ∧ m ≤ (1+2*δ)*u := by
  have b := abs_le.mp bound
  have h := mul_le_mul_of_nonneg_left ht hd
  constructor
  · nlinarith [mul_lt_mul_of_pos_right hd' hu, b.1]
  · nlinarith [b.2]

#print axioms strict_orbit
#print axioms compare_classes
#print axioms direct_past
end Observer
end

-- RHRoot.lean

noncomputable section
open Finset
namespace Observer
variable {A : Type} [Fintype A] (p : A → ℝ) (b : ℝ)
  (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hb : 0 ≤ b)
  (hb1 : (Fintype.card A : ℝ)*b = 1)

def affinity := ∑ i, Real.sqrt (p i) * Real.sqrt b

include hp hs hb hb1 in
theorem affinity_lt (hne : ∃ i, p i ≠ b) : affinity p b < 1 := by
  have h : ∑ i, Real.sqrt (p i) * Real.sqrt b < ∑ i, (p i + b)/2 := by
    apply sum_lt_sum
    · intro i _
      nlinarith [Real.sq_sqrt (hp i), Real.sq_sqrt hb,
        sq_nonneg (Real.sqrt (p i) - Real.sqrt b)]
    · obtain ⟨i, hi⟩ := hne
      have hd : Real.sqrt (p i) - Real.sqrt b ≠ 0 := by
        intro he
        apply hi
        rw [← Real.sq_sqrt (hp i), ← Real.sq_sqrt hb, sub_eq_zero.mp he]
      refine ⟨i, mem_univ _, ?_⟩
      nlinarith [Real.sq_sqrt (hp i), Real.sq_sqrt hb, sq_pos_of_ne_zero hd]
  have hh : (∑ i, (p i + b)/2) = 1 := by
    simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, hs, sum_const, card_univ,
      nsmul_eq_mul, hb1]
    norm_num
  exact h.trans_eq hh

include hp hs hb hb1 in
theorem affinity_bound (n : ℕ) {z y : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y) :
    z + y - Real.sqrt z * Real.sqrt y * (affinity p b)^n ≤ F p b n z y := by
  induction n generalizing z y with
  | zero =>
    rw [F, pow_zero, mul_one]
    rcases le_total z y with h | h
    · rw [max_eq_right h]
      nlinarith [Real.sq_sqrt hz, mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg z)]
    · rw [max_eq_left h]
      nlinarith [Real.sq_sqrt hy, mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg y)]
  | succ n ih =>
    rw [F]
    apply le_trans _ (le_max_right _ _)
    have h (i : A) : z*p i + y*b -
        (Real.sqrt z * Real.sqrt y * (affinity p b)^n) * (Real.sqrt (p i) * Real.sqrt b)
        ≤ F p b n (z*p i) (y*b) := by
      have hi := ih (mul_nonneg hz (hp i)) (mul_nonneg hy hb)
      rw [Real.sqrt_mul hz, Real.sqrt_mul hy] at hi
      apply le_of_eq_of_le _ hi
      ring
    have ht := sum_le_sum (s := univ) fun i _ => h i
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hs, sum_const,
      card_univ, nsmul_eq_mul, ← mul_sum] at ht
    have hyb : (Fintype.card A : ℝ)*(y*b) = y := by nlinarith [congrArg (y * ·) hb1]
    rw [hyb, mul_one] at ht
    rw [pow_succ, ← mul_assoc]
    exact ht

include hp hs hb hb1 in
theorem endpoint (hne : ∃ i, p i ≠ b) :
    IsLUB (Set.range (fun n => F p b n 1 1 - 1)) 1 := by
  constructor
  · rintro _ ⟨n,rfl⟩
    have h := estimate p b hp hs hb hb1.le n zero_le_one zero_le_one
    change F p b n 1 1 - 1 ≤ 1
    linarith
  · intro x hx
    by_contra! h
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr h)
      (affinity_lt p b hp hs hb hb1 hne)
    have h1 : F p b n 1 1 - 1 ≤ x := hx ⟨n,rfl⟩
    have h2 := affinity_bound p b hp hs hb hb1 n zero_le_one zero_le_one
    simp only [Real.sqrt_one, one_mul] at h2
    linarith

-- A strict upper bound at every finite depth must be tight at the
-- greatest passing floor. Above it, some finite horizon already fails.
include hp hs hb1 in
theorem tight {x e : ℝ} (hx : 0 < x) (hxb : x < b) (ok : passes p e x)
    (fail : ∀ u, x < u → u ≤ b → ∃ n, 1+e < F p u n 1 1) :
    IsLUB (Set.range (fun n => F p x n 1 1 - 1)) e := by
  constructor
  · rintro _ ⟨n,rfl⟩
    change F p x n 1 1 - 1 ≤ e
    linarith [ok n]
  · intro y hy
    by_contra! he
    let d : ℝ := Fintype.card A
    have hd : 0 < d := by
      have hdn : 0 ≤ d := by unfold d; positivity
      exact lt_of_le_of_ne hdn (fun h => by
        change d*b = 1 at hb1
        rw [← h, zero_mul] at hb1
        exact zero_ne_one hb1)
    have cap : d*x < 1 := (mul_lt_mul_of_pos_left hxb hd).trans_eq hb1
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr he) cap
    have hk' : (d*x)^(k+1) < e-y := (pow_le_pow_of_le_one
      (mul_nonneg hd.le hx.le) cap.le (Nat.le_succ k)).trans_lt hk
    let f (u : ℝ) := F p u k 1 1 + (d*u)^(k+1)
    have cf : Continuous f := (cont_c p k 1 (fun _ => 1) continuous_const).add
      ((continuous_const.mul continuous_id).pow _)
    have fx : f x < 1+e := by
      have h : F p x k 1 1 - 1 ≤ y := hy ⟨k,rfl⟩
      unfold f
      linarith
    obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp (isOpen_lt cf continuous_const) x fx
    obtain ⟨u,hxu,hub⟩ := exists_between (lt_min hxb (lt_add_of_pos_right x hδ))
    have hu : f u < 1+e := hball (show u ∈ Metric.ball x δ from by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hxu)]
      linarith [(lt_min_iff.mp hub).2])
    have hub' := (lt_min_iff.mp hub).1
    have hu0 := hx.trans hxu
    obtain ⟨n,hn⟩ := fail u hxu hub'.le
    have mono : Monotone (fun j => F p u j 1 1) :=
      monotone_nat_of_le_succ fun j => F_time p u hs j 1 1
    have capu : d*u ≤ 1 := ((mul_lt_mul_of_pos_left hub' hd).trans_eq hb1).le
    have hh := truncation p u hp hs hu0.le capu k n zero_le_one zero_le_one
    have hl : F p u n 1 1 ≤ F p u (n+k) 1 1 := mono (Nat.le_add_right _ _)
    rw [mul_one] at hh
    change F p u k 1 1 + ((Fintype.card A : ℝ)*u)^(k+1) < 1+e at hu
    linarith

-- a is any positive lower bound on the letter probabilities, in
-- particular the smallest one. b is the uniform mass.
include hp hs hb hb1 in
theorem unique_floor (hne : ∃ i, p i ≠ b) (a e : ℝ) (ha : 0 < a)
    (hab : a ≤ b) (hmin : ∀ i, a ≤ p i) (he : 0 < e) (he1 : e < 1) :
    ∃ x, a < x ∧ x < b ∧ IsLUB (Set.range (fun n => F p x n 1 1 - 1)) e ∧
      ∀ u, 0 ≤ u → u ≤ b → IsLUB (Set.range (fun n => F p u n 1 1 - 1)) e → u = x := by
  obtain ⟨x,hax,hxb,ok,fail⟩ := greatest p hs a b e ha hab hmin he.le
  have hx := ha.trans_le hax
  have hxb' : x < b := by
    apply lt_of_le_of_ne hxb
    intro hEq
    subst b
    apply (not_le.mpr he1)
    apply (endpoint p x hp hs hb hb1 hne).2
    rintro _ ⟨n,rfl⟩
    change F p x n 1 1 - 1 ≤ e
    linarith [ok n]
  have ht := tight p b hp hs hb1 hx hxb' ok fail
  have hax' : a < x := by
    apply lt_of_le_of_ne hax
    intro heq
    apply (not_le.mpr he)
    apply ht.2
    rintro _ ⟨n,rfl⟩
    change F p x n 1 1 - 1 ≤ 0
    rw [← heq, free_floor p hs a ha.le hmin n zero_le_one le_rfl]
    simp
  refine ⟨x,hax',hxb',ht,?_⟩
  intro u hu hub huv
  rcases lt_trichotomy u x with h|h|h
  · have hu' : u/x < 1 := (div_lt_one hx).mpr h
    have hu0 := div_nonneg hu hx.le
    apply False.elim
    apply (not_le.mpr (mul_lt_of_lt_one_left he hu'))
    apply huv.2
    rintro _ ⟨n,rfl⟩
    change F p u n 1 1 - 1 ≤ u/x*e
    have h1 := margin p x hp hs hx.le (u/x) hu0 hu'.le n
    rw [div_mul_cancel₀ _ hx.ne'] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [ok n]) hu0)
  · exact h
  · obtain ⟨n,hn⟩ := fail u h hub
    have h1 : F p u n 1 1 - 1 ≤ e := huv.1 ⟨n,rfl⟩
    linarith

#print axioms endpoint
#print axioms unique_floor
end Observer
end

-- RHTests.lean

noncomputable section
open Finset
namespace Observer

variable {A : Type} [Fintype A] (p : A → ℝ) (c : ℝ)

-- A prefix-free test, as a literal set of words of depth at most n.
def test (n : ℕ) (S : Set (List A)) : Prop :=
  (∀ w ∈ S, w.length ≤ n) ∧ (∀ u ∈ S, ∀ v : List A, u ++ v ∈ S → v = [])

def branch (S : Set (List A)) (i : A) : Set (List A) := {w | i::w ∈ S}

def graft (T : A → Set (List A)) : Set (List A) :=
  {w | match w with
    | [] => False
    | i::v => v ∈ T i}

omit [Fintype A] in
theorem test_branch {n : ℕ} {S : Set (List A)} (h : test (n+1) S) (i : A) :
    test n (branch S i) := by
  constructor
  · intro w hw
    have m := h.1 (i::w) hw
    simp only [List.length_cons] at m
    omega
  · intro u hu v hv
    exact h.2 (i::u) hu v hv

omit [Fintype A] in
theorem test_graft {n : ℕ} {T : A → Set (List A)} (h : ∀ i, test n (T i)) :
    test (n+1) (graft T) := by
  constructor
  · rintro (_|⟨i,w⟩) hw
    · exact False.elim hw
    · exact Nat.succ_le_succ ((h i).1 w hw)
  · rintro (_|⟨i,w⟩) hw v hv
    · exact False.elim hw
    · exact (h i).2 w hw v hv

-- sum over S of y*c^length - z*P(word), evaluated by first-letter
-- decomposition. The empty word contributes y-z exactly when selected.
open Classical in
def gain : ℕ → ℝ → ℝ → Set (List A) → ℝ
  | 0, z, y, S => if [] ∈ S then y-z else 0
  | n+1, z, y, S => if [] ∈ S then y-z else
      ∑ i, gain n (z*p i) (y*c) (branch S i)

theorem test_upper (hs : ∑ i, p i = 1) (n : ℕ) (z y : ℝ)
    (S : Set (List A)) (h : test n S) : gain p c n z y S ≤ F p c n z y - z := by
  induction n generalizing z y S with
  | zero =>
    rw [gain, F]
    split
    · exact sub_le_sub (le_max_right _ _) le_rfl
    · exact sub_nonneg.mpr (le_max_left _ _)
  | succ n ih =>
    rw [gain, F]
    split
    · exact sub_le_sub (le_max_left _ _) le_rfl
    · have a := sum_le_sum (s := univ) fun i _ =>
        ih (z*p i) (y*c) _ (test_branch h i)
      rw [sum_sub_distrib, ← mul_sum, hs, mul_one] at a
      exact a.trans (sub_le_sub (le_max_right _ _) le_rfl)

theorem test_optimum (hs : ∑ i, p i = 1) (n : ℕ) (z y : ℝ) :
    IsGreatest {x : ℝ | ∃ S, test n S ∧ x = gain p c n z y S} (F p c n z y - z) := by
  classical
  constructor
  · change ∃ S, test n S ∧ F p c n z y - z = gain p c n z y S
    have single (j : ℕ) : test j ({[]} : Set (List A)) := by simp [test]
    induction n generalizing z y with
    | zero =>
      by_cases h : z ≤ y
      · exact ⟨{[]}, single _, by simp [F, gain, max_eq_right h]⟩
      · exact ⟨∅, by simp [test], by simp [F, gain, max_eq_left (le_of_not_ge h)]⟩
    | succ n ih =>
      by_cases h : ∑ i, F p c n (z*p i) (y*c) ≤ y
      · exact ⟨{[]}, single _, by rw [F, max_eq_left h]; simp [gain]⟩
      · choose T hv he using fun i => ih (z*p i) (y*c)
        refine ⟨graft T, test_graft hv, ?_⟩
        have h0 : [] ∉ graft T := by simp [graft]
        have hg (i : A) : branch (graft T) i = T i := rfl
        rw [F, max_eq_right (le_of_not_ge h), gain, if_neg h0]
        simp only [hg, ← he, sum_sub_distrib, ← mul_sum, hs, mul_one]
  · rintro x ⟨S, h, rfl⟩
    exact test_upper p c hs n z y S h

-- Splitting each symbol into k equal copies rescales the floor by 1/k.
theorem split_symbols {B : Type} [Fintype B] [Nonempty B] (n : ℕ) (z y : ℝ) :
    F (fun i : A × B => p i.1 / Fintype.card B) (c / Fintype.card B) n z y =
      F p c n z y := by
  let d : ℝ := Fintype.card B
  have hd : 0 < d := by unfold d; positivity
  induction n generalizing z y with
  | zero => rfl
  | succ n ih =>
    rw [F, F, Fintype.sum_prod_type]
    congr 1
    apply sum_congr rfl
    intro i _
    have aux : F p c n (z*(p i/d)) (y*(c/d)) = d⁻¹ * F p c n (z*p i) (y*c) := by
      rw [← F_scale p c n (inv_nonneg.mpr hd.le)]
      congr 1 <;> ring
    simp only [ih, sum_const, card_univ, nsmul_eq_mul]
    change d * F p c n (z*(p i/d)) (y*(c/d)) = _
    rw [aux]
    rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]

#print axioms test_optimum
#print axioms split_symbols
end Observer
end

-- RHWords.lean

noncomputable section
open Finset
namespace Observer

variable {A : Type} [Fintype A] (p : A → ℝ) (c : ℝ)

def wordMass : List A → ℝ
  | [] => 1
  | i :: w => p i * wordMass w

open Classical in
def leaves : ℕ → Set (List A) → Finset (List A)
  | 0, S => if [] ∈ S then {[]} else ∅
  | n+1, S => if [] ∈ S then {[]} else
      univ.biUnion fun i => (leaves n (branch S i)).image (List.cons i)

-- Every allowed set consists exactly of the words enumerated by the test.
theorem enumerate {n : ℕ} {S : Set (List A)} (h : test n S) : ↑(leaves n S) = S := by
  classical
  induction n generalizing S with
  | zero =>
    ext w
    cases w with
    | nil => by_cases hw : [] ∈ S <;> simp [leaves, hw]
    | cons i w =>
      have hn : i::w ∉ S := fun hm => by simpa using h.1 _ hm
      by_cases hw : [] ∈ S <;> simp [leaves, hw, hn]
  | succ n ih =>
    by_cases he : [] ∈ S
    · ext w
      rw [leaves, if_pos he, mem_coe, mem_singleton]
      exact ⟨fun hw => hw.symm ▸ he, fun hw => h.2 [] he w hw⟩
    · ext w
      rw [leaves, if_neg he, mem_coe, mem_biUnion]
      cases w with
      | nil => simp [he]
      | cons i w =>
        have hmem (j : A) (u : List A) : u ∈ leaves n (branch S j) ↔ j::u ∈ S := by
          change u ∈ (↑(leaves n (branch S j)) : Set (List A)) ↔ _
          rw [ih (test_branch h j)]
          rfl
        simp [mem_image, hmem]

theorem gain_sum (n : ℕ) (z y : ℝ) (S : Set (List A)) :
    gain p c n z y S =
      ∑ w ∈ leaves n S, (y*c^w.length - z*wordMass p w) := by
  classical
  induction n generalizing S z y with
  | zero => by_cases hw : [] ∈ S <;> simp [gain, leaves, hw, wordMass]
  | succ n ih =>
    by_cases he : [] ∈ S
    · simp [gain, leaves, he, wordMass]
    rw [gain, leaves, if_neg he, if_neg he, sum_biUnion]
    · apply sum_congr rfl
      intro i _
      rw [ih, sum_image]
      · apply sum_congr rfl
        intro w _
        rw [List.length_cons, wordMass, pow_succ]
        ring
      · intro a _ b _ h
        exact (List.cons.inj h).2
    · intro i _ j _ hij
      apply Finset.disjoint_left.mpr
      intro w hi hj
      obtain ⟨a, _, rfl⟩ := mem_image.mp hi
      obtain ⟨b, _, hb⟩ := mem_image.mp hj
      exact hij (List.cons.inj hb).1.symm

def gains (n : ℕ) (z y : ℝ) : Set ℝ :=
  {x | ∃ S : Finset (List A), test n (↑S : Set (List A)) ∧ x = ∑ w ∈ S, (y*c^w.length - z*wordMass p w)}

theorem stopping_formula (hs : ∑ i, p i = 1) (n : ℕ) (z y : ℝ) :
    IsGreatest (gains p c n z y) (F p c n z y - z) := by
  obtain ⟨⟨S,hS,hg⟩,hu⟩ := test_optimum p c hs n z y
  constructor
  · exact ⟨leaves n S, by rw [enumerate hS]; exact hS, hg.trans (gain_sum p c n z y S)⟩
  · rintro x ⟨T,hT,rfl⟩
    have he : leaves n (↑T : Set (List A)) = T := Finset.coe_injective (enumerate hT)
    apply hu
    exact ⟨(↑T : Set (List A)), hT, by rw [gain_sum, he]⟩

def allGains := ⋃ n : ℕ, gains p c n 1 1

theorem stopping_lub (hs : ∑ i, p i = 1) (e : ℝ) :
    IsLUB (allGains p c) e ↔ IsLUB (Set.range (fun n => F p c n 1 1 - 1)) e := by
  have hu : upperBounds (allGains p c) =
      upperBounds (Set.range (fun n => F p c n 1 1 - 1)) := by
    ext x
    constructor
    · intro h y hy
      obtain ⟨n,rfl⟩ := hy
      exact h (Set.mem_iUnion.mpr ⟨n, (stopping_formula p c hs n 1 1).1⟩)
    · intro h y hy
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
      exact ((stopping_formula p c hs n 1 1).2 hn).trans (h ⟨n,rfl⟩)
  unfold IsLUB
  rw [hu]

-- For b = 1/d and any positive lower bound a (in particular p_*),
-- the unique solution of the literal prefix-free stopping problem.
theorem unique_stopping_floor (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (a b e : ℝ) (hb : 0 ≤ b) (hb1 : (Fintype.card A : ℝ)*b = 1)
    (hne : ∃ i, p i ≠ b) (ha : 0 < a) (hab : a ≤ b) (hmin : ∀ i, a ≤ p i)
    (he : 0 < e) (he1 : e < 1) :
    ∃ x, a < x ∧ x < b ∧ IsLUB (allGains p x) e ∧
      ∀ u, 0 ≤ u → u ≤ b → IsLUB (allGains p u) e → u = x := by
  obtain ⟨x,h1,h2,h3,h4⟩ := unique_floor p b hp hs hb hb1 hne a e ha hab hmin he he1
  exact ⟨x,h1,h2,(stopping_lub p x hs e).mpr h3,
    fun u hu hub he' => h4 u hu hub ((stopping_lub p u hs e).mp he')⟩

#print axioms stopping_formula
#print axioms unique_stopping_floor
end Observer
end

-- RHCircle.lean

/-! Concrete rings and the printed TV criterion. Word sums always use a
finite set of lists of the specified length, including at length zero. -/
noncomputable section
namespace Observer
open Finset
variable {A : Type} [Fintype A] [DecidableEq A]

def words (A : Type) [Fintype A] [DecidableEq A] : ℕ → Finset (List A)
  | 0 => {[]}
  | n+1 => univ.biUnion (fun i => (words A n).image (List.cons i))

@[simp] theorem mem_words (n : ℕ) (w : List A) : w ∈ words A n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons i w => simp [words, ih]

theorem word_split (n : ℕ) (f : List A → ℝ) :
    ∑ w ∈ words A (n+1), f w = ∑ i : A, ∑ v ∈ words A n, f (i::v) := by
  rw [words, sum_biUnion]
  · apply sum_congr rfl
    intro i _
    rw [sum_image]
    intro x _ y _ h
    exact (List.cons.inj h).2
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro w hi hj
    obtain ⟨a, _, rfl⟩ := mem_image.mp hi
    obtain ⟨b, _, hb⟩ := mem_image.mp hj
    exact hij (List.cons.inj hb).1.symm

theorem word_append (r n : ℕ) (f : List A → ℝ) :
    ∑ w ∈ words A (r+n), f w =
      ∑ u ∈ words A r, ∑ v ∈ words A n, f (u++v) := by
  induction r generalizing f with
  | zero => simp [words]
  | succ r ih =>
    rw [Nat.succ_add, word_split, word_split r]
    apply sum_congr rfl
    intro i _
    simpa only [List.cons_append] using ih (fun w => f (i::w))

theorem word_count (n : ℕ) :
    ((words A n).card : ℝ) = (Fintype.card A : ℝ)^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    have h := word_split n (fun _ : List A => (1 : ℝ))
    simpa only [sum_const, card_univ, nsmul_eq_mul, mul_one, ih, pow_succ'] using h

variable (p : A → ℝ)

omit [Fintype A] [DecidableEq A] in
theorem wordMass_append (u v : List A) :
    wordMass p (u++v) = wordMass p u * wordMass p v := by
  induction u with
  | nil => simp [wordMass]
  | cons a u ih => simp [wordMass, ih, mul_assoc]

omit [Fintype A] [DecidableEq A] in
theorem wordMass_pos (hp : ∀ i, 0 < p i) (w : List A) : 0 < wordMass p w := by
  induction w with
  | nil => exact zero_lt_one
  | cons a w ih => exact mul_pos (hp a) ih

theorem word_total (hs : ∑ i, p i = 1) (n : ℕ) :
    ∑ w ∈ words A n, wordMass p w = 1 := by
  induction n with
  | zero => simp [words, wordMass]
  | succ n ih => rw [word_split]; simp only [wordMass, ← mul_sum, ih, mul_one, hs]

theorem cylinder_total (m : List A → ℝ) (hm : consistent m) (n : ℕ) (s : List A) :
    ∑ v ∈ words A n, m (s++v) = m s := by
  induction n generalizing s with
  | zero => simp [words]
  | succ n ih =>
    rw [word_split]
    have h (i : A) : ∑ v ∈ words A n, m (s++i::v) = m (s++[i]) := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using ih (s++[i])
    simp only [h, hm s]

theorem view_sum (m : List A → ℝ) (n : ℕ) (s : List A) (z : ℝ) :
    assess p (view m n s) z =
      ∑ v ∈ words A n, max (m (s++v)) (z * wordMass p v) := by
  induction n generalizing s z with
  | zero => simp [words, wordMass, view, assess]
  | succ n ih =>
    rw [word_split, view, assess]
    simp only [ih, List.append_assoc, List.cons_append, List.nil_append, wordMass, mul_assoc]

def fits (m : List A → ℝ) (r n : ℕ) (e : ℝ) : Prop :=
  ∀ u : List A, u.length = r → 0 < m u ∧
    (∑ v ∈ words A n, |m (u++v) / m u - wordMass p v|) / 2 ≤ e

theorem tv_iff (hs : ∑ i, p i = 1) (m : List A → ℝ) (hm : consistent m)
    (n : ℕ) (u : List A) (hu : 0 < m u) (e : ℝ) :
    (∑ v ∈ words A n, |m (u++v) / m u - wordMass p v|) / 2 ≤ e ↔
    assess p (view m n u) (m u) ≤ m u * (1+e) := by
  have h (v : List A) : |m (u++v) / m u - wordMass p v| * m u =
      2 * max (m (u++v)) (m u * wordMass p v) - m (u++v) - m u * wordMass p v := by
    conv_lhs => rhs; rw [← abs_of_pos hu]
    rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hu.ne', mul_comm (wordMass p v) (m u)]
    rcases le_total (m (u++v)) (m u * wordMass p v) with hv | hv
    · rw [abs_of_nonpos (sub_nonpos.mpr hv), max_eq_right hv]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hv), max_eq_left hv]; ring
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), ← mul_le_mul_iff_of_pos_right hu, sum_mul]
  simp only [h, sum_sub_distrib, ← mul_sum, cylinder_total m hm n u,
    word_total p hs n, mul_one, view_sum]
  constructor <;> intro h₁ <;> linarith

theorem fits_iff (hs : ∑ i, p i = 1) (m : List A → ℝ) (hm : consistent m)
    (r n : ℕ) (e : ℝ) :
    fits p m r n e ↔ ∀ u : List A, u.length = r → 0 < m u ∧
      assess p (view m n u) (m u) ≤ m u * (1+e) := by
  constructor <;> intro h u hl <;> obtain ⟨hu,hw⟩ := h u hl
  · exact ⟨hu,(tv_iff p hs m hm n u hu e).mp hw⟩
  · exact ⟨hu,(tv_iff p hs m hm n u hu e).mpr hw⟩

/-- A nonempty finite alphabet-labelled set of phases with one cycle.
The permutation is total, so words longer than the period wrap naturally. -/
structure Circle (A : Type) where
  Phase : Type
  fin : Fintype Phase
  ne : Nonempty Phase
  step : Equiv.Perm Phase
  cyclic : ∀ i j, step.SameCycle i j
  letter : Phase → A

attribute [instance] Circle.fin Circle.ne

namespace Circle
variable (C : Circle A)

def size := Fintype.card C.Phase
def mass := freq C.step C.letter

omit [Fintype A] [DecidableEq A] in
theorem positive : 0 < C.size := Fintype.card_pos
omit [Fintype A] in
theorem root : C.mass [] = 1 := freq_root C.step C.letter
theorem consis : consistent C.mass := freq_consistent C.step C.letter
theorem shifts : stationary C.mass := freq_stationary C.step C.letter
omit [Fintype A] in
theorem nonneg : ∀ w, 0 ≤ C.mass w := freq_nonneg C.step C.letter

omit [Fintype A] in
theorem quantum (w : List A) (hw : 0 < C.mass w) : 1 ≤ C.size * C.mass w := by
  have hpos : (C.size : ℝ) ≠ 0 := by exact_mod_cast C.positive.ne'
  have he : (C.size : ℝ)*C.mass w = ∑ s, hit C.step C.letter w s :=
    mul_div_cancel₀ _ hpos
  have hit01 (v : List A) (s : C.Phase) :
      hit C.step C.letter v s = 0 ∨ hit C.step C.letter v s = 1 := by
    induction v generalizing s with
    | nil => exact Or.inr rfl
    | cons a v ih =>
      rw [hit]
      split
      · exact ih _
      · exact Or.inl rfl
  have hne : (∑ s, hit C.step C.letter w s) ≠ 0 := by
    rw [← he]
    exact mul_ne_zero hpos hw.ne'
  obtain ⟨i,hi,hn⟩ := exists_ne_zero_of_sum_ne_zero hne
  rw [he, ← (hit01 w i).resolve_left hn]
  apply single_le_sum _ hi
  intro j _
  rcases hit01 w j with h|h <;> simp [h]

end Circle

def lengths (r n : ℕ) (e : ℝ) : Set ℕ :=
  {N | ∃ C : Circle A, C.size = N ∧ fits p C.mass r n e}

def Nfree (r n : ℕ) (e : ℝ) := sInf (lengths p r n e)

theorem minimum {r n : ℕ} {e : ℝ} (h : (lengths p r n e).Nonempty) :
    Nfree p r n e ∈ lengths p r n e := Nat.sInf_mem h

theorem Nfree_le {r n : ℕ} {e : ℝ} {C : Circle A} (h : fits p C.mass r n e) :
    Nfree p r n e ≤ C.size := Nat.sInf_le (show C.size ∈ lengths p r n e from ⟨C,rfl,h⟩)

end Observer
end

-- RHInformation.lean

/-! Finite information moments and a cardinality bound for one observed past.
We use natural logarithms internally. -/
noncomputable section
namespace Observer
open Finset Real
variable {A : Type} [Fintype A] [DecidableEq A] (p : A → ℝ)

def entropy := ∑ i, p i * (-log (p i))
def variance := ∑ i, p i * (-log (p i) - entropy p)^2
def info (v : List A) := -log (wordMass p v)
def deviation (n : ℕ) (v : List A) := info p v - n * entropy p

omit [DecidableEq A] in
theorem variance_nonneg (hp : ∀ i, 0 < p i) : 0 ≤ variance p :=
  sum_nonneg fun i _ => mul_nonneg (hp i).le (sq_nonneg _)

variable (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)

include hp in
omit [DecidableEq A] in
theorem dev_cons (n : ℕ) (i : A) (v : List A) :
    deviation p (n+1) (i::v) = (-log (p i) - entropy p) + deviation p n v := by
  unfold deviation info
  rw [wordMass, log_mul (hp i).ne' (wordMass_pos p hp v).ne', Nat.cast_add, Nat.cast_one]
  ring

include hp hs in
theorem moments (n : ℕ) :
    (∑ v ∈ words A n, wordMass p v * deviation p n v) = 0 ∧
    (∑ v ∈ words A n, wordMass p v * deviation p n v ^ 2) = n * variance p := by
  induction n with
  | zero => simp [words, wordMass, deviation, info]
  | succ n ih =>
    let d (i : A) := -log (p i) - entropy p
    have eq1 (i : A) :
        (∑ v ∈ words A n, wordMass p (i::v) * deviation p (n+1) (i::v)) =
          p i * d i := by
      have h (v : List A) : wordMass p (i::v) * deviation p (n+1) (i::v) =
          (p i*d i) * wordMass p v + p i*(wordMass p v * deviation p n v) := by
        rw [wordMass, dev_cons p hp]
        unfold d
        ring
      simp only [h, sum_add_distrib, ← mul_sum, word_total p hs, ih.1, mul_one, mul_zero, add_zero]
    have eq2 (i : A) :
        (∑ v ∈ words A n, wordMass p (i::v) * deviation p (n+1) (i::v)^2) =
          p i * d i^2 + p i * (n * variance p) := by
      have h (v : List A) : wordMass p (i::v) * deviation p (n+1) (i::v)^2 =
          (p i*d i^2)*wordMass p v + (2*p i*d i)*(wordMass p v * deviation p n v) +
            p i*(wordMass p v * deviation p n v^2) := by
        rw [wordMass, dev_cons p hp]
        unfold d
        ring
      simp only [h, sum_add_distrib, ← mul_sum, word_total p hs, ih.1, ih.2, mul_one, mul_zero, add_zero]
    constructor
    · rw [word_split]
      simp only [eq1, d, mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul]
      exact sub_self _
    · rw [word_split]
      simp only [eq2, sum_add_distrib, ← sum_mul, hs, one_mul]
      change variance p + n * variance p = _
      push_cast
      ring

/-- The overlap at a represented word is limited by its information or
by the second-moment penalty. This works for arbitrary cardinalities. -/
theorem cover_point {P w N q t L H : ℝ}
    (hP : 0 < P) (hw : 0 ≤ w) (hN : 0 ≤ N) (hq : 0 < q)
    (count : 0 < w → 1 ≤ N*w) (ht : 0 < t) (hL : L = H-t) :
    w + q*P ≤ max w (q*P) + (N*q*exp (-L))*w +
      (q/t^2)*(P * (-log P - H)^2) := by
  have hp : 0 ≤ (q/t^2)*(P * (-log P - H)^2) := by positivity
  have hq' : 0 ≤ N*q*exp (-L)*w := by positivity
  by_cases hb : P ≤ exp (-L)
  · rcases hw.eq_or_lt with h|h
    · linarith [le_max_right w (q*P)]
    · have h1 := mul_le_mul_of_nonneg_left hb hq.le
      have h2 := mul_le_mul_of_nonneg_right (count h) (show 0 ≤ q*exp (-L) by positivity)
      linarith only [h1, h2, hp, le_max_left w (q*P)]
  · have hh := log_lt_log (exp_pos (-L)) (lt_of_not_ge hb)
    rw [log_exp] at hh
    have hsq : t^2 ≤ (-log P-H)^2 := by nlinarith
    have h1 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ q/t^2*P by positivity)
    have h2 : q/t^2*P*t^2 = q*P := by field_simp
    linarith only [h1,h2,hq',le_max_left w (q*P)]

include hp hs in
theorem support_bound (C : Circle A) (n : ℕ) (s : List A) {e t : ℝ}
    (hs' : 0 < C.mass s) (ht : 0 < t)
    (pass : assess p (view C.mass n s) (C.mass s) ≤ C.mass s * (1+e)) :
    1 - e ≤ C.size * C.mass s * exp (-(n*entropy p-t)) + (n * variance p) / t^2 := by
  have h (v : List A) :
      C.mass (s++v) + C.mass s * wordMass p v ≤
        max (C.mass (s++v)) (C.mass s * wordMass p v) +
        (C.size * C.mass s * exp (-(n*entropy p-t))) * C.mass (s++v) +
        (C.mass s/t^2) * (wordMass p v * deviation p n v^2) :=
    cover_point (wordMass_pos p hp v) (C.nonneg _) (Nat.cast_nonneg _) hs'
      (C.quantum _) ht rfl
  have b := sum_le_sum (s := words A n) fun v _ => h v
  simp only [sum_add_distrib, ← mul_sum, cylinder_total C.mass C.consis,
    word_total p hs, mul_one, (moments p hp hs n).2] at b
  rw [view_sum] at pass
  apply le_of_mul_le_mul_left _ hs'
  rw [div_eq_mul_inv] at b
  rw [div_eq_mul_inv]
  linarith only [b,pass]

-- Uniform in the past, with no CLT.
include hp hs in
theorem log_support (C : Circle A) (n : ℕ) (hn : 1 ≤ n) (s : List A)
    {e K a : ℝ} (hk : 0 < K) (ha : 0 < a) (hae : a+a ≤ 1-e)
    (hK : variance p ≤ a*K^2) (hs' : 0 < C.mass s)
    (pass : assess p (view C.mass n s) (C.mass s) ≤ C.mass s * (1+e)) :
    n*entropy p - K*√(n:ℝ) + log a ≤ log C.size + log (C.mass s) := by
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have ht : 0 < K*√(n:ℝ) := by positivity
  have eq : (n * variance p) / (K*√(n:ℝ))^2 ≤ a := by
    rw [div_le_iff₀ (by positivity), mul_pow, sq_sqrt hpos.le]
    linarith only [mul_le_mul_of_nonneg_right hK hpos.le]
  have b := support_bound p hp hs C n s hs' ht pass
  have b' : a ≤ C.size * C.mass s * exp (-(n*entropy p-K*√(n:ℝ))) := by linarith
  have hn' : 0 < (C.size : ℝ) := by exact_mod_cast C.positive
  have h := log_le_log ha b'
  rw [log_mul (mul_pos hn' hs').ne' (exp_pos _).ne', log_exp,
    log_mul hn'.ne' hs'.ne'] at h
  linarith

end Observer
end

-- RHCut.lean

/-! Moving slightly above the stopping floor gives a finite failing test.
At the square-root scale we can use a reciprocal bound on the geometric tail. -/
noncomputable section
namespace Observer
open Real Finset

theorem geom_recip {q : ℝ} (hq : 0 ≤ q) (k : ℕ) :
    q^k * (1 + (k:ℝ)*(1-q)) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, Nat.cast_succ]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq k)
    linarith only [mul_nonneg (show 0 ≤ (k:ℝ)+1 by positivity) (sq_nonneg (1-q))]

theorem sqrt_depth (n : ℕ) (hn : 1 ≤ (n:ℝ)) :
    ⌈√(n:ℝ)⌉₊ ≤ n ∧ (⌈√(n:ℝ)⌉₊ : ℝ) ≤ 2*√(n:ℝ) ∧ 1 ≤ √(n:ℝ) := by
  have h : 1 ≤ √(n:ℝ) := le_sqrt_of_sq_le (by linarith)
  refine ⟨Nat.ceil_le.mpr ?_, ?_, h⟩
  · nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  · linarith [Nat.ceil_lt_add_one (sqrt_nonneg (n:ℝ))]

theorem geom_tail {q B e x : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hx : 0 < x)
    (hB : 1 < B*e*(1-q)) :
    q^(⌈x⌉₊+1) < (B/x)*e := by
  let k := ⌈x⌉₊+1
  have h1 : x ≤ (k:ℝ) := by dsimp [k]; push_cast; linarith [Nat.le_ceil x]
  have h2 : q^k*(x*(1-q)) ≤ 1 := by
    apply le_trans _ (geom_recip hq k)
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq k)
    linarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hq'.le)]
  rw [div_mul_eq_mul_div, lt_div_iff₀ hx]
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hq'.le)
  rw [mul_assoc (q^k)]
  exact h2.trans_lt hB

theorem scale_log {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    log (c / (1-t)) ≤ log c + 2*t := by
  have hu : 0 < 1-t := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [log_inv] at h
  have h1 : (1-t)⁻¹ ≤ 1+2*t := by
    rw [← one_div, div_le_iff₀ hu]
    nlinarith
  rw [log_div hc.ne' hu.ne']
  linarith

variable {A : Type} [Fintype A] (p : A → ℝ) {c e : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hc : 0 < c)
    (hcap : (Fintype.card A:ℝ)*c < 1) (hlub : IsLUB (allGains p c) e)
include hp hs hc hcap hlub

theorem root_deficit (k : ℕ) :
    e ≤ F p c k 1 1 - 1 + ((Fintype.card A:ℝ)*c)^(k+1) := by
  apply ((stopping_lub p c hs e).mp hlub).2
  rintro _ ⟨n,rfl⟩
  have ht : F p c n 1 1 ≤ F p c (n+k) 1 1 :=
    monotone_nat_of_le_succ (fun i => F_time p c hs i 1 1) (Nat.le_add_right n k)
  have h := truncation p c hp hs hc.le hcap.le k n (z:=1) (y:=1) zero_le_one zero_le_one
  rw [mul_one] at h
  change F p c n 1 1 - 1 ≤ _
  linarith only [ht, h]

theorem moving_cut (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (htail : ((Fintype.card A:ℝ)*c)^(k+1) < t*e) :
    1 + e < F p (c / (1-t)) k 1 1 := by
  have hu : 0 < 1-t := by linarith
  have ha := margin p (c/(1-t)) hp hs (by positivity)
    (1-t) hu.le (by linarith) k
  rw [mul_div_cancel₀ _ hu.ne'] at ha
  apply lt_of_mul_lt_mul_left _ hu.le
  linarith only [ha, htail, root_deficit p hp hs hc hcap hlub k]

end Observer
end

-- RHLower.lean

/-! A single estimate uniform over all lengths r ≤ R n and all feasible circles. -/
noncomputable section
namespace Observer
open Real Finset

theorem log_rare {n r k : ℕ} {c m B R : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hm : 0 < m) (hB : 0 < B)
    (hn : 1 ≤ √(n:ℝ)) (hr : (r:ℝ) ≤ R*n) (hk : (k:ℝ) ≤ 2*√(n:ℝ))
    (ht : B/√(n:ℝ) ≤ 1/2) (h : m ≤ (c/(1-B/√(n:ℝ)))^(r-k)) :
    log m ≤ r*log c + (2*B*R - 2*log c)*√(n:ℝ) := by
  have hx : 0 < √(n:ℝ) := by linarith
  have hu : 0 < 1-B/√(n:ℝ) := by linarith
  have hh := log_le_log hm h
  rw [log_pow] at hh
  have ht' : 0 ≤ B/√(n:ℝ) := by positivity
  have hu' := mul_le_mul_of_nonneg_left (scale_log hc ht' ht)
    (Nat.cast_nonneg (α := ℝ) (r-k))
  have hrc : (r:ℝ) - 2*√(n:ℝ) ≤ ((r-k:ℕ):ℝ) := by
    have h' : (r:ℝ) ≤ ((r-k:ℕ):ℝ) + k := by exact_mod_cast (show r ≤ r-k+k by omega)
    linarith
  have h1 := mul_le_mul_of_nonpos_right hrc (log_nonpos hc.le hc1)
  have h2 : ((r-k:ℕ):ℝ) * (B/√(n:ℝ)) ≤ B*R*√(n:ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ hx, mul_assoc (B*R), ← sq, sq_sqrt (Nat.cast_nonneg n)]
    have hr' : ((r-k:ℕ):ℝ) ≤ R*n := (Nat.cast_le.mpr (Nat.sub_le r k)).trans hr
    linarith only [mul_le_mul_of_nonneg_right hr' hB.le]
  linarith only [hh, hu', h1, h2]

theorem variance_scale {a V : ℝ} (ha : 0 < a) (hV : 0 ≤ V) :
    ∃ K : ℝ, 0 < K ∧ V ≤ a*K^2 := by
  refine ⟨√(V/a)+1, by positivity, ?_⟩
  rw [mul_comm, ← div_le_iff₀ ha]
  nlinarith [sqrt_nonneg (V/a), sq_sqrt (div_nonneg hV ha.le)]

variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (p : A → ℝ)

theorem lower_all (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    {e c : ℝ} (he : 0 < e) (he' : e < 1) (hc : 0 < c) (hc' : c ≤ 1/2)
    (hcap : (Fintype.card A:ℝ)*c < 1) (hlub : IsLUB (allGains p c) e)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ D : ℝ, 0 < D ∧ ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ (r : ℕ), (r:ℝ) ≤ R*n →
      ∀ C : Circle A, fits p C.mass r n e →
        n*entropy p - r*log c - D*√(n:ℝ) ≤ log C.size := by
  let q := (Fintype.card A:ℝ)*c
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q < 1 := hcap
  let B := 2 / (e*(1-q))
  have heq : 0 < e*(1-q) := mul_pos he (by linarith)
  have hB : 0 < B := by unfold B; positivity
  have hB' : 1 < B*e*(1-q) := by
    rw [mul_assoc, show B = 2 / (e*(1-q)) from rfl, div_mul_cancel₀ _ heq.ne']
    norm_num
  let a := (1-e)/2
  have ha : 0 < a := by unfold a; linarith
  have hloga : log a ≤ 0 := log_nonpos ha.le (by unfold a; linarith)
  have hlogc : log c ≤ 0 := log_nonpos hc.le (by linarith)
  obtain ⟨K,hK,hV⟩ := variance_scale ha (variance_nonneg p hp)
  obtain ⟨n₀,hn₀⟩ := exists_nat_ge ((2*B)^2)
  refine ⟨K + (2*B*R - 2*log c) - log a, ?_, n₀+1, ?_⟩
  · linarith [mul_nonneg hB.le hR]
  intro n hn r hr C hC
  have hn' : 1 ≤ n := by omega
  have hx := sqrt_depth n (by exact_mod_cast hn')
  have hx' : 0 < √(n:ℝ) := by linarith [hx.2.2]
  have ht : B/√(n:ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ hx']
    have h := le_sqrt_of_sq_le (hn₀.trans (Nat.cast_le.mpr (show n₀ ≤ n by omega)))
    linarith
  have cut := moving_cut p (fun i => (hp i).le) hs hc hcap hlub _
    (by positivity) ht (geom_tail hq hq' hx' hB')
  have pass := (fits_iff p hs C.mass C.consis r n e).mp hC
  have hu : 0 < 1-B/√(n:ℝ) := by linarith
  have h1 : c/(1-B/√(n:ℝ)) ≤ 1 := by rw [div_le_iff₀ hu]; linarith
  obtain ⟨s,hs',hm⟩ := orbit_converse C.step C.letter p hs _ e
    (by positivity) h1 r n _ hx.1 cut pass
  have b := pass s hs'
  have lo := log_support p hp hs C n hn' s hK ha (by unfold a; linarith) hV b.1 b.2
  have hi := log_rare hc (by linarith) b.1 hB hx.2.2 hr hx.2.1 ht hm
  linarith only [lo, hi, mul_le_mul_of_nonpos_left hx.2.2 hloga]

end Observer
end

-- RHJoin.lean

/-! Joining cycles at a common vertex, including loops and parallel edges. -/
noncomputable section
namespace Observer
open Finset Equiv Perm
variable {X : Type} [Fintype X] [DecidableEq X]

theorem cycle_join (f : Perm X) {a b : X} (h : ¬f.SameCycle a b) :
    (f * swap a b).SameCycle a b ∧
    ∀ x y, f.SameCycle x y → (f * swap a b).SameCycle x y := by
  let g := f * swap a b
  have ha : g.SameCycle a (f b) := by
    simpa [g] using (SameCycle.refl g a).apply_right
  have hb : g.SameCycle a b := by
    have H (k : ℕ) : g.SameCycle a ((f^(k+1)) b) := by
      induction k with
      | zero => simpa using ha
      | succ k ih =>
        rw [pow_succ' f (k+1), Perm.mul_apply]
        have he : (f^(k+1)) b ≠ a := by
          intro e
          have ht : f.SameCycle b ((f^(k+1)) b) := (SameCycle.refl f b).pow_right
          rw [e] at ht
          exact h ht.symm
        by_cases hh : (f^(k+1)) b = b
        · rw [hh]; exact ha
        have hh' := ih.apply_right
        rwa [show g ((f^(k+1)) b) = _ from
          (congrArg f (swap_apply_of_ne_of_ne he hh))] at hh'
    obtain ⟨k,hk,_,he⟩ := SameCycle.exists_pow_eq f (SameCycle.refl f b)
    cases k with
    | zero => omega
    | succ k => exact he ▸ H k
  refine ⟨hb, ?_⟩
  have step (x : X) : g.SameCycle x (f x) := by
    have hh : g.SameCycle x (swap a b x) := by
      by_cases hxa : x = a
      · rw [hxa, swap_apply_left]; exact hb
      by_cases hxb : x = b
      · rw [hxb, swap_apply_right]; exact hb.symm
      rw [swap_apply_of_ne_of_ne hxa hxb]
    simpa only [g, Perm.mul_apply, swap_apply_self] using hh.apply_right
  intro x y hxy
  obtain ⟨k,_,_,rfl⟩ := SameCycle.exists_pow_eq f hxy
  suffices ∀ i : ℕ, g.SameCycle x ((f^i) x) from this k
  intro i
  induction i with
  | zero => simpa using SameCycle.refl g x
  | succ i ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ih.trans (step _)

omit [DecidableEq X] in
theorem one_tour {V : Type} (src dst : X → V) (z : X)
    (balance : ∃ f : Perm X, ∀ x, dst x = src (f x))
    (reach : ∀ M : X → Prop, M z → (∀ x y, M x → dst x = src y → M y) → ∀ x, M x) :
    ∃ f : Perm X, (∀ x, dst x = src (f x)) ∧ ∀ x y, f.SameCycle x y := by
  classical
  let cand := univ.filter (fun f : Perm X => ∀ x, dst x = src (f x))
  let orbit (f : Perm X) := univ.filter (fun x => f.SameCycle z x)
  have hne : cand.Nonempty := by
    obtain ⟨f,hf⟩ := balance
    exact ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩⟩
  obtain ⟨f,hf,hmax⟩ := exists_max_image cand (fun f => (orbit f).card) hne
  have ok := (mem_filter.mp hf).2
  refine ⟨f,ok,?_⟩
  have all : ∀ x, f.SameCycle z x := by
    apply reach _ (SameCycle.refl f z)
    intro a y ha hy
    let b := f.symm y
    have hby : f b = y := f.apply_symm_apply _
    rw [← hby, sameCycle_apply_right]
    by_contra hn
    have h : ¬ f.SameCycle a b := fun hab => hn (ha.trans hab)
    have eq : dst a = dst b := by rw [hy,ok b,hby]
    let g := f * swap a b
    have hg : g ∈ cand := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro x
      rw [show g x = _ from Perm.mul_apply f (swap a b) x, ← ok]
      by_cases hxa : x = a
      · rw [hxa, swap_apply_left, eq]
      by_cases hxb : x = b
      · rw [hxb, swap_apply_right, eq]
      rw [swap_apply_of_ne_of_ne hxa hxb]
    obtain ⟨hab,sub⟩ := cycle_join f h
    have lt : orbit f ⊂ orbit g := by
      constructor
      · intro x hx
        exact mem_filter.mpr ⟨mem_univ _, sub _ _ (mem_filter.mp hx).2⟩
      · intro H
        apply hn
        exact (mem_filter.mp (H (show b ∈ orbit g from
          mem_filter.mpr ⟨mem_univ _,(sub _ _ ha).trans hab⟩))).2
    exact (not_lt_of_ge (hmax g hg)) (card_lt_card lt)
  exact fun x y => (all x).symm.trans (all y)

end Observer
end

-- RHDeBruijn.lean

/-! A cyclic word with one occurrence of each prescribed-length word. -/
noncomputable section
namespace Observer
open Finset Equiv
variable {A : Type} [Fintype A] [DecidableEq A] (m : ℕ)

abbrev Edges (A : Type) [Fintype A] [DecidableEq A] (m : ℕ) := ↥(words A (m+1))

theorem edge_len (x : Edges A m) : x.val.length = m+1 := (mem_words _ _).mp x.property

theorem edge_cons (x : Edges A m) : ∃ i v, x.val = i::v ∧ v.length = m := by
  have h := edge_len m x
  cases e : x.val with
  | nil => simp [e] at h
  | cons i v => exact ⟨i,v,rfl,by simpa [e] using h⟩

theorem balance_words :
    ∃ f : Perm (Edges A m), ∀ x, x.val.tail = (f x).val.take m := by
  have step (x : Edges A m) : ∃ y : Edges A m,
      ∃ i, x.val = i :: x.val.tail ∧ y.val = x.val.tail ++ [i] := by
    obtain ⟨i,v,hv,hl⟩ := edge_cons m x
    exact ⟨⟨v++[i],by simp [hl]⟩,i,by simp [hv], by simp [hv]⟩
  choose f i h1 h2 using step
  have hl (x : Edges A m) : x.val.tail.length = m := by simp [edge_len]
  have hi : Function.Injective f := by
    intro x y e
    have eq := congrArg Subtype.val e
    rw [h2,h2] at eq
    obtain ⟨he,he'⟩ := List.append_inj eq ((hl x).trans (hl y).symm)
    apply Subtype.ext
    rw [h1 x, h1 y, he, (List.cons.inj he').1]
  refine ⟨Equiv.ofBijective f ⟨hi,Finite.injective_iff_surjective.mp hi⟩, ?_⟩
  intro x
  change x.val.tail = (f x).val.take m
  rw [h2, List.take_left' (hl x)]

theorem reach_words (z : Edges A m) (M : Edges A m → Prop) (hz : M z)
    (step : ∀ x y, M x → x.val.tail = y.val.take m → M y) : ∀ y, M y := by
  have H (u v w : List A) (x : Edges A m) (hx : M x)
      (he : x.val = u++v) (hl : w.length = u.length) :
      ∃ y : Edges A m, M y ∧ y.val = v++w := by
    induction u generalizing x v w with
    | nil => exact ⟨x,hx,by simp_all only [List.length_nil, List.length_eq_zero_iff,
        List.nil_append, List.append_nil]⟩
    | cons a u ih =>
      cases w with
      | nil => simp at hl
      | cons b w =>
        have hu : (u++v).length = m := by
          have h := edge_len m x
          rw [he, List.cons_append, List.length_cons] at h
          omega
        let t : Edges A m := ⟨(u++v)++[b], (mem_words _ _).mpr (by rw [List.length_append,hu]; rfl)⟩
        have ht : M t := by
          apply step x t hx
          rw [he, List.cons_append, List.tail_cons]
          exact (List.take_left' hu).symm
        obtain ⟨y,hy,hy'⟩ := ih (v++[b]) w t ht (List.append_assoc _ _ _)
          (by simpa using hl)
        exact ⟨y,hy,by simpa using hy'⟩
  intro y
  obtain ⟨t,ht,he⟩ := H z.val [] y.val z hz (by simp) (by simp [edge_len])
  exact (show t = y from Subtype.ext (by simpa using he)) ▸ ht

theorem hit_edge (a : A) (f : Perm (Edges A m))
    (hf : ∀ x, x.val.tail = (f x).val.take m) (v : List A) (hv : v.length ≤ m+1)
    (x : Edges A m) :
    hit f (fun y => y.val.headD a) v x = if x.val.take v.length = v then 1 else 0 := by
  induction v generalizing x with
  | nil => simp [hit]
  | cons b v ih =>
    have hv' : v.length ≤ m := by simpa using hv
    have eq : (f x).val.take v.length = x.val.tail.take v.length := by
      rw [hf, List.take_take, min_eq_left hv']
    rw [hit, ih (by omega), eq]
    obtain ⟨i,w,he,_⟩ := edge_cons m x
    by_cases h : i = b <;> simp [he, h, List.headD]

theorem de_bruijn [Nonempty A] :
    ∃ C : Circle A, (C.size:ℝ) = (Fintype.card A:ℝ)^(m+1) ∧
      ∀ v : List A, v.length = m+1 → C.mass v = 1/(Fintype.card A:ℝ)^(m+1) := by
  let a := Classical.arbitrary A
  let z : Edges A m := ⟨List.replicate (m+1) a,by simp⟩
  obtain ⟨f,hf,hcy⟩ := one_tour (fun x : Edges A m => x.val.take m)
    (fun x => x.val.tail) z (balance_words m) (reach_words m z)
  let C : Circle A := ⟨Edges A m,inferInstance,⟨z⟩,f,hcy,fun x => x.val.headD a⟩
  have hc : (C.size:ℝ) = (Fintype.card A:ℝ)^(m+1) := by
    change (Fintype.card ↥(words A (m+1)):ℝ) = _
    rw [Fintype.card_coe, word_count]
  refine ⟨C,hc,?_⟩
  intro v hv
  let y : Edges A m := ⟨v,(mem_words _ _).mpr hv⟩
  have h (x : Edges A m) :
      hit f (fun t => t.val.headD a) v x = if x = y then 1 else 0 := by
    rw [hit_edge m a f hf v hv.le x, hv, List.take_of_length_le (edge_len m x).le]
    simp only [Subtype.ext_iff, y]
  change (∑ x, hit f (fun t => t.val.headD a) v x) / (C.size:ℝ) = _
  rw [hc]
  simp only [h, sum_ite_eq',mem_univ, if_true]

end Observer
end

-- RHUniform.lean

/-! Exact finite bounds for uniform sources. -/
noncomputable section
namespace Observer
open Finset Real
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]

theorem full_cycle (m : ℕ) :
    ∃ C : Circle A, (C.size:ℝ) = (Fintype.card A:ℝ)^m ∧
      ∀ v : List A, v.length = m → C.mass v = 1/(Fintype.card A:ℝ)^m := by
  cases m with
  | succ k => exact de_bruijn k
  | zero =>
    let C : Circle A := ⟨Unit,inferInstance,inferInstance,1,
      fun x y => Subsingleton.elim x y ▸ Equiv.Perm.SameCycle.refl _ x,
      fun _ => Classical.arbitrary A⟩
    refine ⟨C,by simp [Circle.size,C],?_⟩
    intro v hv
    rw [List.length_eq_zero_iff.mp hv, C.root, pow_zero,div_one]

variable (p : A → ℝ) (hu : ∀ i, p i = 1 / (Fintype.card A:ℝ))
include hu

omit [DecidableEq A] in
theorem uniform_law : ∑ i, p i = 1 := by
  simp only [hu, sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel₀ _ (by exact_mod_cast (Fintype.card_ne_zero (α := A)))

omit [DecidableEq A] [Nonempty A] in
theorem uniform_word (v : List A) :
    wordMass p v = 1/(Fintype.card A:ℝ)^v.length := by
  induction v with
  | nil => simp [wordMass]
  | cons i v ih => rw [wordMass, hu, ih, List.length_cons, pow_succ', div_mul_div_comm, one_mul]

theorem uniform_circle (r n : ℕ) :
    ∃ C : Circle A, (C.size:ℝ) = (Fintype.card A:ℝ)^(r+n) ∧
      fits p C.mass r n 0 ∧ ∀ u : List A, u.length = r → C.mass u = wordMass p u := by
  obtain ⟨C,hc,h⟩ := full_cycle (A:=A) (r+n)
  have eq (u v : List A) (hu' : u.length = r) (hv : v ∈ words A n) :
      C.mass (u++v) = wordMass p u * wordMass p v := by
    rw [← wordMass_append]
    have he : (u++v).length = r+n := by simp [hu',(mem_words _ _).mp hv]
    rw [h _ he, uniform_word p hu, he]
  have eq' (u : List A) (hl : u.length = r) : C.mass u = wordMass p u := by
    rw [← cylinder_total C.mass C.consis n u,
      sum_congr rfl (fun v hv => eq u v hl hv), ← mul_sum,
      word_total p (uniform_law p hu), mul_one]
  refine ⟨C,hc,?_,eq'⟩
  intro u hl
  have hp : 0 < wordMass p u := by rw [uniform_word p hu]; positivity
  rw [eq' u hl]
  refine ⟨hp,?_⟩
  suffices (∑ v ∈ words A n, |C.mass (u++v) / wordMass p u - wordMass p v|) = 0 by simp [this]
  apply sum_eq_zero
  intro v hv
  rw [eq u v hl hv, mul_div_cancel_left₀ _ hp.ne', sub_self,abs_zero]

theorem uniform_count (r n : ℕ) (e : ℝ) (C : Circle A) (pass : fits p C.mass r n e) :
    (1-e)*(Fintype.card A:ℝ)^(r+n) ≤ C.size := by
  let d := (Fintype.card A:ℝ)
  have hd : 0 < d := by unfold d; positivity
  have bound (u : List A) (hl : u ∈ words A r) :
      (1-e)*d^n ≤ C.size*C.mass u := by
    obtain ⟨hm,hh⟩ := (fits_iff p (uniform_law p hu) C.mass C.consis r n e).mp pass u
      ((mem_words _ _).mp hl)
    rw [view_sum] at hh
    have one (v : List A) (hv : v ∈ words A n) :
        C.mass (u++v) + C.mass u * wordMass p v ≤
        max (C.mass (u++v)) (C.mass u * wordMass p v) +
        (C.size*C.mass u/d^n) * C.mass (u++v) := by
      rcases (C.nonneg (u++v)).eq_or_lt with h | h
      · rw [← h,zero_add,mul_zero,add_zero]; exact le_max_right _ _
      apply add_le_add (le_max_left _ _)
      rw [uniform_word p hu v,(mem_words _ _).mp hv]
      have h' := mul_le_mul_of_nonneg_left (C.quantum _ h)
        (show 0 ≤ C.mass u * (1/d^n) by positivity)
      simp only [div_eq_mul_inv, one_mul, mul_one] at h' ⊢
      change C.mass u * (d^n)⁻¹ ≤ _
      linarith only [h']
    have h := sum_le_sum one
    simp only [sum_add_distrib, ← mul_sum, cylinder_total C.mass C.consis,
      word_total p (uniform_law p hu),mul_one] at h
    rw [← le_div_iff₀ (pow_pos hd n)]
    apply le_of_mul_le_mul_right _ hm
    linarith only [h,hh]
  have h := sum_le_sum bound
  have he : ∑ u ∈ words A r, C.mass u = 1 := by
    simpa only [List.nil_append, C.root] using cylinder_total C.mass C.consis r []
  rw [sum_const, nsmul_eq_mul, word_count, ← mul_sum, he, mul_one] at h
  unfold d at h
  rw [pow_add]
  linarith only [h]

omit [DecidableEq A] in
theorem uniform_floor {e : ℝ} (he : 0 ≤ e) :
    IsGreatest {c : ℝ | 0 ≤ c ∧ c ≤ 1/(Fintype.card A:ℝ) ∧
      ∀ z ∈ allGains p c, z ≤ e} (1/(Fintype.card A:ℝ)) := by
  refine ⟨⟨by positivity,le_rfl,?_⟩,fun _ h => h.2.1⟩
  have hs := uniform_law p hu
  have hl : IsLUB (allGains p (1/(Fintype.card A:ℝ))) 0 := by
    rw [stopping_lub p _ hs]
    have hf (n : ℕ) := free_floor p hs (1/(Fintype.card A:ℝ)) (by positivity)
      (fun i => (hu i).ge) n (z:=1) zero_le_one le_rfl
    simp only [hf, sub_self, Set.range_const, isLUB_singleton]
  exact fun _ hz => (hl.1 hz).trans he

theorem theorem1_uniform (r n : ℕ) {e : ℝ} (he : 0 ≤ e) (he' : e < 1) :
    Nfree p r n e ∈ lengths p r n e ∧
    (1-e)*(Fintype.card A:ℝ)^(r+n) ≤ Nfree p r n e ∧
    (Nfree p r n e:ℝ) ≤ (Fintype.card A:ℝ)^(r+n) ∧
    logb 2 (1-e) ≤ logb 2 (Nfree p r n e) - (r+n:ℝ)*logb 2 (Fintype.card A) ∧
    logb 2 (Nfree p r n e) - (r+n:ℝ)*logb 2 (Fintype.card A) ≤ 0 := by
  obtain ⟨C,hC,fit,_⟩ := uniform_circle p hu r n
  have ok : fits p C.mass r n e := fun u h => ⟨(fit u h).1, (fit u h).2.trans he⟩
  have hmin := minimum p (r:=r) (n:=n) (e:=e) ⟨_,C,rfl,ok⟩
  obtain ⟨D,hD,pass⟩ := hmin
  have h1 := uniform_count p hu r n e D pass
  rw [hD] at h1
  have h2 : (Nfree p r n e:ℝ) ≤ (Fintype.card A:ℝ)^(r+n) :=
    (Nat.cast_le.mpr (Nfree_le p (C:=C) ok)).trans hC.le
  have hd : 0 < (Fintype.card A:ℝ) := by positivity
  have hp : 0 < 1-e := by linarith
  have hn := lt_of_lt_of_le (mul_pos hp (pow_pos hd (r+n))) h1
  have lo := (logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) hn).mpr h1
  have hi := (logb_le_logb (by norm_num : (1:ℝ)<2) hn (by positivity)).mpr h2
  rw [logb_mul hp.ne' (pow_ne_zero _ hd.ne'), logb_pow, Nat.cast_add] at lo
  rw [logb_pow, Nat.cast_add] at hi
  exact ⟨⟨D,hD,pass⟩, h1,h2, by linarith,by linarith⟩

end Observer
end

-- RHFloat.lean

/-! Elementary elimination and the floating-variable step for rounding. -/
noncomputable section
namespace Observer.Rounding
open Finset
variable {X K : Type} [Fintype X] [Fintype K]

omit [Fintype K] in
theorem kernel (T : Finset K) (S : Finset X) (a : X → K → ℝ) (h : T.card < S.card) :
    ∃ d : X → ℝ, (∃ x ∈ S, d x ≠ 0) ∧ (∀ x, x ∉ S → d x = 0) ∧
      ∀ k ∈ T, ∑ x, d x * a x k = 0 := by
  classical
  induction T using Finset.induction_on generalizing a S with
  | empty =>
    obtain ⟨x,hx⟩ := card_pos.mp (by simpa using h)
    exact ⟨fun y => if y=x then 1 else 0,⟨x,hx,by simp⟩,
      fun y hy => if_neg (show y ≠ x from fun he => hy (he.symm ▸ hx)),by simp⟩
  | @insert i T hi ih =>
    rw [card_insert_of_not_mem hi] at h
    by_cases he : ∃ y ∈ S, a y i ≠ 0
    · obtain ⟨y,hy,hp⟩ := he
      let b (x : X) (k : K) := a x k - a x i * (a y k / a y i)
      obtain ⟨d,⟨z,hz,hz'⟩,hd,hd'⟩ := ih (S.erase y) b
        (by rw [card_erase_of_mem hy]; omega)
      let c := (∑ x, d x * a x i) / a y i
      let g (x : X) := d x - if y=x then c else 0
      obtain ⟨hne,hm⟩ := mem_erase.mp hz
      refine ⟨g, ⟨z,hm,by simp [g,Ne.symm hne,hz']⟩,?_,?_⟩
      · intro x hx
        have hxy : y ≠ x := fun e => hx (e ▸ hy)
        simp [g,hxy,hd x (by simp [hx])]
      intro k hk
      have eq : ∑ x, g x * a x k = ∑ x, d x * b x k := by
        simp only [g,b, sub_mul,ite_mul, zero_mul,sum_sub_distrib, sum_ite_eq,mem_univ,
          if_true, mul_sub, ← mul_assoc, ← sum_mul]
        unfold c
        ring
      rw [eq]
      rcases mem_insert.mp hk with rfl|hk'
      · simp [b,hp]
      · exact hd' k hk'
    · obtain ⟨d,hn,hd,hd'⟩ := ih S a (by omega)
      refine ⟨d,hn,hd,?_⟩
      intro k hk
      rcases mem_insert.mp hk with rfl|hk'
      · apply sum_eq_zero
        intro x _
        by_cases hx : x ∈ S
        · rw [show a x k = 0 by by_contra hne; exact he ⟨x,hx,hne⟩,mul_zero]
        · rw [hd _ hx,zero_mul]
      · exact hd' k hk'

def active (p : X → ℝ) := univ.filter (fun x => 0 < p x ∧ p x < 1)

theorem mem_active (p : X → ℝ) (x : X) :
    x ∈ active p ↔ 0 < p x ∧ p x < 1 := by simp [active]

omit [Fintype K] in
theorem slide (a : X → K → ℝ) (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (T : Finset K) (h : T.card < (active p).card) :
    ∃ q : X → ℝ, (∀ x, 0 ≤ q x ∧ q x ≤ 1) ∧ active q ⊂ active p ∧
      (∀ x, x ∉ active p → q x = p x) ∧
      ∀ k ∈ T, ∑ x, q x * a x k = ∑ x, p x * a x k := by
  classical
  obtain ⟨d,⟨z,_,hz⟩,hd,hzero⟩ := kernel T (active p) a h
  let s := univ.filter (fun x => d x ≠ 0)
  let t (x : X) := if d x > 0 then (1-p x)/d x else p x/(-d x)
  have ht (x : X) (hx : x ∈ s) : 0 < t x := by
    have hne := (mem_filter.mp hx).2
    obtain ⟨h0,h1⟩ := (mem_active p x).mp (by by_contra h; exact hne (hd x h))
    unfold t
    split
    · exact div_pos (by linarith) (by assumption)
    · exact div_pos h0 (by rcases lt_or_gt_of_ne hne with hh|hh <;> linarith)
  obtain ⟨i,hi,hm⟩ := exists_min_image s t ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  let q (x : X) := p x + t i * d x
  have hti := ht i hi
  have fix (x : X) (hx : x ∉ active p) : q x = p x := by simp [q,hd x hx]
  have he : i ∉ active q := by
    rw [mem_active]
    unfold q t
    intro ht₀
    split at ht₀
    · rename_i h'
      rw [div_mul_cancel₀ _ h'.ne'] at ht₀
      linarith
    · have h' := (mem_filter.mp hi).2
      rw [div_neg, neg_mul, div_mul_cancel₀ _ h'] at ht₀
      linarith
  have hs : active q ⊂ active p := by
    constructor
    · intro x hx
      apply Classical.byContradiction
      intro hn
      rw [mem_active,fix x hn,← mem_active] at hx
      exact hn hx
    · have hh : i ∈ active p := Classical.byContradiction fun hn => (mem_filter.mp hi).2 (hd i hn)
      exact fun h' => he (h' hh)
  refine ⟨q,?_,hs,fix,?_⟩
  · intro x
    obtain ⟨h0,h1⟩ := hp x
    unfold q
    rcases lt_trichotomy (d x) 0 with h'|h'|h'
    · have hle := hm x (mem_filter.mpr ⟨mem_univ _,h'.ne⟩)
      rw [show t x = p x / (-d x) from if_neg (not_lt.mpr h'.le),le_div_iff₀ (by linarith)] at hle
      exact ⟨by linarith,by nlinarith⟩
    · simp [h',h0,h1]
    · have hle := hm x (mem_filter.mpr ⟨mem_univ _,h'.ne'⟩)
      rw [show t x = (1-p x)/d x from if_pos h',le_div_iff₀ h'] at hle
      exact ⟨by nlinarith,by linarith⟩
  intro k hk
  simp only [q,add_mul,sum_add_distrib,mul_assoc, ← mul_sum,hzero k hk,mul_zero,add_zero]

end Observer.Rounding
end

-- RHSparse.lean

/-! Round an arbitrarily large family of comparisons. A column of mass < L
pays less than L in each coordinate. A row of constant nonzero entries
of size L/2 pays strictly less than one such entry. -/
noncomputable section
namespace Observer.Rounding
open Finset
variable {X K : Type} [Fintype X] [Fintype K]

def error (p q b : X → ℝ) := ∑ x, q x * b x - ∑ x, p x * b x

def small (p q b : X → ℝ) (L : ℝ) :=
  ∃ S : Finset X, (∑ x ∈ S, b x) < L ∧ (error p q b = 0 ∨ |error p q b| < ∑ x ∈ S, b x)

theorem light {p q b : X → ℝ} {L : ℝ} (hb : ∀ x, 0 ≤ b x)
    (hq : ∀ x, 0 ≤ q x ∧ q x ≤ 1) (fix : ∀ x, x ∉ active p → q x = p x)
    (hl : (∑ x ∈ active p, b x) < L) : small p q b L := by
  classical
  let f (x : X) := (q x - p x) * b x
  have h : error p q b = ∑ x ∈ active p, f x := by
    rw [sum_subset (subset_univ _) (by intro x _ hx; simp [f,fix x hx])]
    simp only [f,sub_mul,sum_sub_distrib,error]
  refine ⟨active p,hl,?_⟩
  rw [h]
  by_cases he : ∃ x ∈ active p, 0 < b x
  · right
    have hp (x : X) (hx : x ∈ active p) : |q x-p x| < 1 := by
      rw [abs_lt]
      obtain ⟨hp,hp'⟩ := (mem_active p x).mp hx
      obtain ⟨hq,hq'⟩ := hq x
      constructor <;> linarith
    apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _)
    apply sum_lt_sum
    · intro x hx
      rw [show f x = (q x-p x)*b x from rfl,abs_mul, abs_of_nonneg (hb x)]
      exact mul_le_of_le_one_left (hb x) (hp x hx).le
    obtain ⟨x,hx,hb'⟩ := he
    refine ⟨x,hx,?_⟩
    unfold f
    rw [abs_mul,abs_of_nonneg hb'.le]
    simpa using mul_lt_mul_of_pos_right (hp x hx) hb'
  · left
    apply sum_eq_zero
    intro x hx
    have he' : b x = 0 := ((hb x).eq_or_lt.resolve_right fun e => he ⟨x,hx,e⟩).symm
    simp [f,he']

omit [Fintype X] in
theorem heavy {S : Finset X} (hs : S.Nonempty) {a : X → K → ℝ} {L : ℝ}
    (ha : ∀ x k, 0 ≤ a x k) (hc : ∀ x, (∑ k, a x k) < L) (hL : 0 < L) :
    (univ.filter (fun k => L ≤ ∑ x ∈ S, a x k)).card < S.card := by
  let T := univ.filter (fun k => L ≤ ∑ x ∈ S, a x k)
  have h : (T.card:ℝ)*L < S.card*L := calc
    _ = ∑ _k ∈ T, L := by simp
    _ ≤ ∑ k ∈ T, ∑ x ∈ S, a x k := sum_le_sum fun k hk => (mem_filter.mp hk).2
    _ = ∑ x ∈ S, ∑ k ∈ T, a x k := sum_comm
    _ < ∑ _x ∈ S, L := sum_lt_sum_of_nonempty hs fun x _ =>
      (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun k _ _ => ha x k)).trans_lt (hc x)
    _ = S.card*L := by simp
  exact_mod_cast (lt_of_mul_lt_mul_right h hL.le)

theorem sparse {a : X → K → ℝ} {L : ℝ}
    (ha : ∀ x k, 0 ≤ a x k) (hc : ∀ x, (∑ k, a x k) < L) (hL : 0 < L)
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    ∃ q : X → ℝ, (∀ x, q x = 0 ∨ q x = 1) ∧ (∀ x, x ∉ active p → q x = p x) ∧
      ∀ k, small p q (fun x => a x k) L := by
  classical
  by_cases hn : (active p).Nonempty
  · obtain ⟨u,hu,hsub,hfix,hzero⟩ := slide a p hp _ (heavy hn ha hc hL)
    obtain ⟨q,hq,hq',herr⟩ := sparse ha hc hL u hu
    have hf (x : X) (hx : x ∉ active p) : q x = p x :=
      (hq' x (fun h => hx (hsub.1 h))).trans (hfix x hx)
    refine ⟨q,hq,hf,?_⟩
    intro k
    by_cases hk : L ≤ ∑ x ∈ active p, a x k
    · have h := herr k
      unfold small error at h
      rw [hzero k (mem_filter.mpr ⟨mem_univ _,hk⟩)] at h
      exact h
    · exact light (fun x => ha x k) (fun x => by rcases hq x with eq|eq <;> simp [eq])
        hf (lt_of_not_ge hk)
  · refine ⟨p,?_,fun _ _ => rfl,fun _ => ⟨∅,by simpa using hL,Or.inl (sub_self _)⟩⟩
    intro x
    by_contra he
    obtain ⟨h0,h1⟩ := hp x
    exact hn ⟨x,(mem_active p x).mpr ⟨lt_of_le_of_ne h0 (fun h => he (Or.inl h.symm)),
      lt_of_le_of_ne h1 (fun h => he (Or.inr h))⟩⟩
termination_by (active p).card
decreasing_by exact card_lt_card hsub

end Observer.Rounding
end

-- RHSelect.lean

/-! Simultaneous rounding with one selected outcome per site. -/
noncomputable section
namespace Observer.Rounding
open Finset
variable {X I J K : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K]

theorem small.bound {p q b : X → ℝ} {L : ℝ} (hL : 0 < L) (h : small p q b L) :
    |error p q b| < L := by
  obtain ⟨_,hs,h'|h'⟩ := h
  · simpa [h'] using hL
  · exact h'.trans hs

theorem small.indicator {p q : X → ℝ} {B : ℝ} (hB : 0 < B)
    (P : X → Prop) [DecidablePred P]
    (h : small p q (fun x => if P x then B else 0) (2*B)) :
    |error p q (fun x => if P x then B else 0)| < B := by
  obtain ⟨s,hs,h'|h'⟩ := h
  · simpa [h'] using hB
  · apply h'.trans_le
    rw [← sum_filter, sum_const,nsmul_eq_mul] at hs ⊢
    have lt : (s.filter P).card < 2 := by exact_mod_cast (lt_of_mul_lt_mul_right hs hB.le)
    exact mul_le_of_le_one_left hB.le (Nat.cast_le_one.mpr (Nat.le_of_lt_succ lt))

theorem count_choice [DecidableEq I] [DecidableEq J] {p q : I × J → ℝ} {B : ℝ} (hB : 0 < B)
    (hp : ∀ i, ∑ j, p (i,j) = 1) (hq : ∀ x, q x = 0 ∨ q x = 1)
    (h : ∀ i, small p q (fun x => if x.1 = i then B else 0) (2*B)) (i : I) :
    ∃ j, ∀ l, q (i,l) = if l=j then 1 else 0 := by
  classical
  have h' := small.indicator hB (fun x : I × J => x.1 = i) (h i)
  have eq (g : I × J → ℝ) :
      (∑ x, g x * (if x.1 = i then B else 0)) = (∑ j, g (i,j))*B := by
    rw [Fintype.sum_prod_type]
    simp only [mul_ite,mul_zero,sum_ite_irrel,sum_const_zero,sum_ite_eq', mem_univ,if_true,sum_mul]
  unfold error at h'
  rw [eq,eq,hp,one_mul,abs_lt] at h'
  let s := univ.filter (fun j => q (i,j) = 1)
  have he : ∑ j, q (i,j) = (s.card:ℝ) := by
    unfold s
    rw [← sum_boole]
    apply sum_congr rfl
    intro j _
    rcases hq (i,j) with e|e <;> simp [e]
  rw [he] at h'
  have h1 : 0 < (s.card:ℝ) := pos_of_mul_pos_left (by linarith : 0 < s.card*B) hB.le
  have h2 : (s.card:ℝ) < 2 := lt_of_mul_lt_mul_right (by linarith : s.card*B < 2*B) hB.le
  have h1' : 0 < s.card := by exact_mod_cast h1
  have h2' : s.card < 2 := by exact_mod_cast h2
  obtain ⟨j,hj⟩ := card_eq_one.mp (show s.card = 1 by omega)
  refine ⟨j,?_⟩
  intro l
  have hf : q (i,l) = 1 ↔ l = j := by
    have heq : l ∈ s ↔ l = j := by rw [hj,mem_singleton]
    simpa only [s,mem_filter,mem_univ,true_and] using heq
  split
  · exact hf.mpr (by assumption)
  · exact (hq _).resolve_right (mt hf.mp (by assumption))

theorem select (a : I → J → K → ℝ) (p : I → J → ℝ) {B : ℝ}
    (hB : 0 < B) (ha : ∀ i j k, 0 ≤ a i j k) (hc : ∀ i j, (∑ k, a i j k) < B)
    (hp : ∀ i j, 0 ≤ p i j) (hs : ∀ i, ∑ j, p i j = 1) :
    ∃ f : I → J, ∀ k, |(∑ i, a i (f i) k) - ∑ i, ∑ j, p i j * a i j k| < 2*B := by
  classical
  let b (x : I × J) (k : I ⊕ K) := Sum.elim
    (fun i => if x.1 = i then B else 0) (fun k => a x.1 x.2 k) k
  let w (x : I × J) := p x.1 x.2
  have hb (x : I × J) (k : I ⊕ K) : 0 ≤ b x k := by
    cases k with
    | inl i => dsimp [b]; split <;> linarith
    | inr k => exact ha _ _ _
  have hc' (x : I × J) : ∑ k, b x k < 2*B := by
    rw [Fintype.sum_sum_type]
    simp only [b,Sum.elim_inl,Sum.elim_inr,sum_ite_eq, mem_univ,if_true]
    linarith [hc x.1 x.2]
  have hw (x : I × J) : 0 ≤ w x ∧ w x ≤ 1 := by
    refine ⟨hp _ _,?_⟩
    rw [← hs x.1]
    exact single_le_sum (fun j _ => hp x.1 j) (mem_univ x.2)
  obtain ⟨q,hq,_,h⟩ := sparse hb hc' (by positivity) w hw
  choose f hf using count_choice (p:=w) hB hs hq (fun i => h (Sum.inl i))
  refine ⟨f,?_⟩
  intro k
  have hh := small.bound (by positivity) (h (Sum.inr k))
  unfold error at hh
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hh
  simpa only [b,w,Sum.elim_inr,hf,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true] using hh

end Observer.Rounding
end

-- RHPairs.lean

/-! Round a cycle of independent blocks in two passes. F may count windows
crossing a boundary. No independence among windows at different offsets
within the same block is required. -/
noncomputable section
namespace Observer.Rounding
open Finset
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def pairMean (p : J → ℝ) (F : J → J → K → ℝ) (k : K) :=
  ∑ j, p j * ∑ l, p l * F j l k

theorem cycle (σ : Equiv.Perm I) (F : J → J → K → ℝ) (p : J → ℝ)
    {B : ℝ} (hB : 0 < B) (ha : ∀ j l k, 0 ≤ F j l k)
    (hc : ∀ j l, (∑ k, F j l k) < B) (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1) :
    ∃ x y : I → J, ∀ k,
      |(∑ i, (F (x i) (y i) k + F (y i) (x (σ i)) k)) -
        (2*Fintype.card I)*pairMean p F k| < 8*B := by
  let g (j : J) (k : K) := ∑ l, p l * (F j l k + F l j k)
  have g0 (_i : I) (j : J) (k : K) : 0 ≤ g j k :=
    sum_nonneg fun l _ => mul_nonneg (hp l) (add_nonneg (ha _ _ _) (ha _ _ _))
  have gc (_i : I) (j : J) : ∑ k, g j k < 2*B := by
    unfold g
    rw [sum_comm]
    have he : ∃ l, 0 < p l := by
      by_contra! h
      linarith [sum_nonpos (s:=univ) (fun l _ => h l)]
    have hh (l : J) : (∑ k, (F j l k + F l j k)) < 2*B := by
      rw [sum_add_distrib]
      linarith [hc j l,hc l j]
    simp only [← mul_sum]
    calc
      _ < ∑ l, p l * (2*B) := by
        apply sum_lt_sum (fun l _ => mul_le_mul_of_nonneg_left (hh l).le (hp l))
        obtain ⟨l,hl⟩ := he
        exact ⟨l,mem_univ _,mul_lt_mul_of_pos_left (hh l) hl⟩
      _ = _ := by rw [← sum_mul,hs,one_mul]
  obtain ⟨x,hx⟩ := select (fun _ : I => g) (fun _ => p) (by positivity) g0 gc
    (fun _ => hp) (fun _ => hs)
  let w (i : I) (j : J) (k : K) := F (x i) j k + F j (x (σ i)) k
  have w0 (i : I) (j : J) (k : K) : 0 ≤ w i j k := add_nonneg (ha _ _ _) (ha _ _ _)
  have wc (i : I) (j : J) : ∑ k, w i j k < 2*B := by
    unfold w
    rw [sum_add_distrib]
    linarith [hc (x i) j, hc j (x (σ i))]
  obtain ⟨y,hy⟩ := select w (fun _ => p) (by positivity) w0 wc (fun _ => hp) (fun _ => hs)
  refine ⟨x,y,?_⟩
  intro k
  have eq : ∑ i, ∑ j, p j * w i j k = ∑ i, g (x i) k := by
    simp only [w,g,mul_add,sum_add_distrib]
    rw [Equiv.sum_comp σ (fun i => ∑ j, p j * F j (x i) k)]
  have eq' : ∑ j, p j * g j k = 2*pairMean p F k := by
    simp only [g,pairMean,mul_add,sum_add_distrib]
    rw [two_mul]
    congr 1
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  specialize hx k
  specialize hy k
  rw [eq] at hy
  simp only [eq',sum_const,card_univ,nsmul_eq_mul] at hx
  rw [abs_lt] at hx hy ⊢
  change -(8*B) < (∑ i, w i (y i) k) - _ ∧ (∑ i, w i (y i) k) - _ < _
  constructor <;> linarith

end Observer.Rounding
end

-- RHBlocks.lean

/-! Subdivide each site of a cycle into an equal number of phases. -/
noncomputable section
namespace Observer
open Equiv Perm Finset
variable {I A : Type} [Fintype I] (σ : Perm I) (b : ℕ)

def next (x : I × Fin (b+1)) : I × Fin (b+1) :=
  Fin.lastCases (σ x.1,0) (fun i => (x.1,i.succ)) x.2

omit [Fintype I] in
@[simp] theorem next_last (i : I) :
    next σ b (i,Fin.last b) = (σ i,0) := by simp [next]

omit [Fintype I] in
@[simp] theorem next_inside (i : I) (j : Fin b) :
    next σ b (i,j.castSucc) = (i,j.succ) := by simp [next]

def expand : Perm (I × Fin (b+1)) :=
  let h : Function.Surjective (next σ b) := by
    rintro ⟨i,j⟩
    induction j using Fin.cases with
    | zero => exact ⟨(σ.symm i,Fin.last b),by simp⟩
    | succ j => exact ⟨(i,j.castSucc),by simp⟩
  Equiv.ofBijective (next σ b) ⟨Finite.injective_iff_surjective.mpr h,h⟩

@[simp] theorem expand_last (i : I) :
    expand σ b (i,Fin.last b) = (σ i,0) := next_last _ _ _

@[simp] theorem expand_inside (i : I) (j : Fin b) :
    expand σ b (i,j.castSucc) = (i,j.succ) := next_inside _ _ _ _

theorem expand_cyclic (h : ∀ i j, σ.SameCycle i j) :
    ∀ x y, (expand σ b).SameCycle x y := by
  classical
  let f := expand σ b
  have inside (i : I) (j : Fin (b+1)) : f.SameCycle (i,0) (i,j) := by
    induction j using Fin.induction with
    | zero => exact SameCycle.refl _ _
    | succ j ih => simpa only [f,expand_inside] using ih.apply_right
  have edge (i : I) : f.SameCycle (i,0) (σ i,0) := by
    simpa only [f,expand_last] using (inside i (Fin.last b)).apply_right
  rintro ⟨i,j⟩ ⟨k,l⟩
  apply (inside i j).symm.trans
  refine SameCycle.trans ?_ (inside k l)
  obtain ⟨n,hn,hn',e⟩ := SameCycle.exists_pow_eq σ (h i k)
  rw [← e]
  clear e hn hn'
  induction n with
  | zero => simpa using SameCycle.refl f (i,0)
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply]
    exact ih.trans (edge _)

def loop (b : ℕ) : Perm (Unit × Fin (b+1)) := expand 1 b

theorem loop_cyclic (i j : Unit × Fin (b+1)) : (loop b).SameCycle i j :=
  expand_cyclic 1 b (fun a z => by cases a; cases z; exact SameCycle.refl _ _) i j

def alternate (x : I × Bool) := if x.2 then (σ x.1,false) else (x.1,true)

def alternatePerm : Perm (I × Bool) :=
  let h : Function.Surjective (alternate σ) := by
    rintro ⟨i,_|_⟩
    · exact ⟨(σ.symm i,true),by simp [alternate]⟩
    · exact ⟨(i,false),by simp [alternate]⟩
  Equiv.ofBijective (alternate σ) ⟨Finite.injective_iff_surjective.mpr h,h⟩

theorem alternate_cyclic (h : ∀ i j, σ.SameCycle i j) :
    ∀ x y, (alternatePerm σ).SameCycle x y := by
  classical
  let f := alternatePerm σ
  have inside (i : I) (j : Bool) : f.SameCycle (i,false) (i,j) := by
    cases j
    · exact SameCycle.refl _ _
    · exact (SameCycle.refl f (i,false)).apply_right
  have edge (i : I) : f.SameCycle (i,false) (σ i,false) := (inside i true).apply_right
  rintro ⟨i,j⟩ ⟨k,l⟩
  apply (inside i j).symm.trans
  refine SameCycle.trans ?_ (inside k l)
  obtain ⟨n,hn,hn',e⟩ := SameCycle.exists_pow_eq σ (h i k)
  rw [← e]
  clear e hn hn'
  induction n with
  | zero => simpa using SameCycle.refl f (i,false)
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply]
    exact ih.trans (edge _)

end Observer
end

-- RHRead.lean

/-! Windows are read through the last letter of a block and on to its successor. -/
noncomputable section
namespace Observer
open Equiv Finset
variable {I A : Type} [Fintype I] [DecidableEq A]

def occurs (w v : List A) : ℝ := if w.take v.length = v then 1 else 0

theorem occurs_cons (a i : A) (w v : List A) :
    occurs (a::w) (i::v) = if a=i then occurs w v else 0 := by
  by_cases h : a=i <;> simp [occurs,h]

theorem occurs_append (w u v : List A) (h : v.length ≤ w.length) :
    occurs (w++u) v = occurs w v := by
  rw [occurs,occurs,List.take_append_of_le_length h]

theorem occurs_total [Fintype A] (w : List A) (k : ℕ) (h : k ≤ w.length) :
    ∑ v ∈ words A k, occurs w v = 1 := by
  have eq (v : List A) (hv : v ∈ words A k) :
      occurs w v = if w.take k = v then 1 else 0 := by rw [occurs, (mem_words _ _).mp hv]
  rw [sum_congr rfl eq, sum_ite_eq,if_pos]
  simp [min_eq_left h]

variable {b : ℕ} (σ : Perm I) (u : I → List A) (hu : ∀ i, (u i).length = b+1)
def blockLetter (hu : ∀ i, (u i).length = b+1) (x : I × Fin (b+1)) : A :=
  (u x.1)[x.2.val]'(by rw [hu]; exact x.2.isLt)

include hu in
theorem block_hit (v : List A) (hv : v.length ≤ b+1) (i : I) (j : Fin (b+1)) :
    hit (expand σ b) (blockLetter u hu) v (i,j) =
      occurs ((u i).drop j.val ++ u (σ i)) v := by
  induction v generalizing i j with
  | nil => simp [hit,occurs]
  | cons a v ih =>
    have hv' : v.length ≤ b+1 := by simp at hv; omega
    rw [hit,List.drop_eq_getElem_cons (show j.val < (u i).length by rw [hu]; exact j.isLt),
      List.cons_append, occurs_cons]
    change (if (u i)[j.val]'_ = a then _ else _) = _
    split
    · induction j using Fin.lastCases with
      | last =>
        rw [expand_last, ih hv', Fin.val_last, List.drop_eq_nil_of_le (hu i).le,
          List.nil_append, Fin.val_zero, List.drop_zero, occurs_append _ _ _ (by rw [hu]; exact hv')]
      | cast j =>
        rw [expand_inside, ih hv']; rfl
    · rfl

def blockCount (B : ℕ) (x y v : List A) :=
  ∑ j : Fin B, occurs (x.drop j.val ++ y) v

include hu in
theorem block_sum (v : List A) (hv : v.length ≤ b+1) :
    ∑ x, hit (expand σ b) (blockLetter u hu) v x =
      ∑ i, blockCount (b+1) (u i) (u (σ i)) v := by
  rw [Fintype.sum_prod_type]
  simp only [block_hit σ u hu v hv,blockCount]

theorem counts_total [Fintype A] (B k : ℕ) (x y : List A) (hy : y.length = B) (hk : k ≤ B) :
    ∑ v ∈ words A k, blockCount B x y v = B := by
  unfold blockCount
  rw [sum_comm]
  have hh (j : Fin B) : ∑ v ∈ words A k, occurs (x.drop j.val ++ y) v = 1 :=
    occurs_total _ _ (by rw [List.length_append,hy]; omega)
  simp only [hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

end Observer
end

-- RHRealise.lean

/-! A single ring for both past and joint word counts. The error below
is absolute, uniform in the number of tests and independent of the law. -/
noncomputable section
namespace Observer
open Finset Rounding
variable {A I J : Type} [DecidableEq A] [Fintype J] [Fintype I]

def windows (B : ℕ) (w : J → ℝ) (u : J → List A) (v : List A) :=
  (∑ j, w j * ∑ l, w l * blockCount B (u j) (u l) v) / B

def zig (x y : I → J) (z : I × Bool) := if z.2 then y z.1 else x z.1

omit [Fintype J] in
theorem zig_mass [Nonempty I] (σ : Equiv.Perm I) (hs : ∀ i j, σ.SameCycle i j)
    (b : ℕ) (u : J → List A) (hu : ∀ j, (u j).length = b+1) (x y : I → J) :
    ∃ C : Circle A, C.size = (Fintype.card I * 2)*(b+1) ∧
    ∀ v : List A, v.length ≤ b+1 →
    (C.size:ℝ) * C.mass v = ∑ i, (blockCount (b+1) (u (x i)) (u (y i)) v +
      blockCount (b+1) (u (y i)) (u (x (σ i))) v) := by
  let τ := alternatePerm σ
  let t (i : I × Bool) := u (zig x y i)
  have ht (i : I × Bool) : (t i).length = b+1 := hu _
  let C : Circle A := ⟨(I × Bool) × Fin (b+1),inferInstance,inferInstance,
    expand τ b,expand_cyclic τ b (alternate_cyclic σ hs),blockLetter t ht⟩
  refine ⟨C,by simp [Circle.size,C],?_⟩
  intro v hv
  have hc : (C.size:ℝ) ≠ 0 := by exact_mod_cast C.positive.ne'
  change (C.size:ℝ) * ((∑ i, hit (expand τ b) (blockLetter t ht) v i)/C.size) = _
  rw [mul_div_cancel₀ _ hc,block_sum τ t ht v hv,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool,add_comm]
  rfl

variable [Fintype A]
theorem realise {B : ℕ} (hb : 0 < B) (r n : ℕ) (hr : r+n ≤ B)
    (u : J → List A) (hu : ∀ j, (u j).length = B)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) (m : ℕ) (hm : 0 < m) :
    ∃ C : Circle A, C.size = 2*m*B ∧
      ∀ v : List A, v.length = r ∨ v.length = r+n →
        |C.mass v - windows B w u v| < 12/(m:ℝ) := by
  cases B with
  | zero => omega
  | succ b =>
    cases m with
    | zero => omega
    | succ l =>
      let K := ↥(words A r) ⊕ ↥(words A (r+n))
      let key (k : K) : List A := Sum.elim (fun v => v.val) (fun v => v.val) k
      let F (i j : J) (k : K) := blockCount (b+1) (u i) (u j) (key k)
      have pos (i j : J) (k : K) : 0 ≤ F i j k := by
        apply sum_nonneg
        intro z _
        unfold occurs
        split <;> norm_num
      have col (i j : J) : ∑ k, F i j k < 3*((b:ℝ)+1) := by
        rw [Fintype.sum_sum_type]
        change (∑ v : ↥(words A r), blockCount (b+1) (u i) (u j) v.val) +
          (∑ v : ↥(words A (r+n)), blockCount (b+1) (u i) (u j) v.val) < _
        simp only [Finset.univ_eq_attach, sum_attach]
        rw [counts_total _ _ _ _ (hu j) (by omega),counts_total _ _ _ _ (hu j) hr]
        push_cast
        linarith [Nat.cast_nonneg (α:=ℝ) b]
      obtain ⟨x,y,err⟩ := Rounding.cycle (loop l) F w (by positivity) pos col hw hs
      obtain ⟨C,hc,hfreq⟩ := zig_mass (loop l) (loop_cyclic l) b u hu x y
      have hc' : C.size = 2*(l+1)*(b+1) := by simpa [mul_comm 2] using hc
      refine ⟨C,hc',?_⟩
      intro v hv
      have hkey : ∃ k : K, key k = v := by
        rcases hv with h|h
        · exact ⟨Sum.inl ⟨v,(mem_words _ _).mpr h⟩,rfl⟩
        · exact ⟨Sum.inr ⟨v,(mem_words _ _).mpr h⟩,rfl⟩
      obtain ⟨k,rfl⟩ := hkey
      specialize err k
      unfold F at err
      rw [← hfreq _ (by omega)] at err
      have hsize : (C.size:ℝ) = 2*((l:ℝ)+1)*(b+1) := by rw [hc']; push_cast; rfl
      let Z := pairMean w F k
      change |C.mass (key k) - Z / (↑(b+1:ℕ):ℝ)| < _
      have he : (Fintype.card (Unit × Fin (l+1)):ℝ) = l+1 := by simp
      rw [hsize,he] at err
      change |2*((l:ℝ)+1)*(b+1)*C.mass (key k) - 2*(l+1)*Z| < _ at err
      push_cast
      have hpos : 0 < 2*((l:ℝ)+1)*(b+1) := by positivity
      apply lt_of_mul_lt_mul_left _ hpos.le
      rw [← abs_of_pos hpos,← abs_mul,abs_of_pos hpos]
      have ha : 2*((l:ℝ)+1)*(b+1)*(C.mass (key k)-Z/(b+1)) =
          2*((l:ℝ)+1)*(b+1)*C.mass (key k) - 2*(l+1)*Z := by
        rw [mul_sub, mul_assoc (2*((l:ℝ)+1)) ((b:ℝ)+1) (Z/_),mul_div_cancel₀ _ (by positivity)]
      rw [ha]
      apply err.trans_le
      have he' : (2*((l:ℝ)+1)*(b+1)) * (12/(l+1)) = 8*(3*((b:ℝ)+1)) := by
        field_simp
        ring
      exact he'.ge

end Observer
end

-- RHPrune.lean

/-! A finite selection argument for the buffer. Charge a fixed amount
per distinct substring at each position and length. Every remaining
fibre pays its charge, by optimality under deletion of that fibre. -/
noncomputable section
namespace Observer
open Finset
variable {X K V : Type} [Fintype K] [DecidableEq V]

theorem prune (S : Finset X) (P : X → ℝ) (f : K → X → V) (w : K → ℝ)
    (hp : ∑ x ∈ S, P x = 1) (hw : ∀ k, 0 ≤ w k)
    (budget : (∑ k, ((S.image (f k)).card:ℝ)*w k) ≤ 1/2) :
    ∃ E ⊆ S, 1/2 ≤ ∑ x ∈ E, P x ∧
      ∀ k, ∀ x ∈ E, w k ≤ ∑ y ∈ E, if f k y = f k x then P y else 0 := by
  classical
  let fee (s : Finset X) (k : K) := ((s.image (f k)).card:ℝ)*w k
  let score (s : Finset X) := (∑ x ∈ s, P x) - ∑ k, fee s k
  obtain ⟨E,hE,hmax⟩ := exists_max_image S.powerset score
    ⟨S,mem_powerset.mpr (Subset.refl _)⟩
  refine ⟨E,mem_powerset.mp hE,?_,?_⟩
  · have h := hmax S (mem_powerset.mpr (Subset.refl _))
    have h0 : 0 ≤ ∑ k, fee E k := sum_nonneg fun k _ =>
      mul_nonneg (Nat.cast_nonneg _) (hw k)
    unfold score at h
    change ∑ k, fee S k ≤ 1/2 at budget
    linarith
  intro k x hx
  let T := E.filter (fun y => f k y ≠ f k x)
  have ht : T ⊆ E := filter_subset _ _
  have h := hmax T (mem_powerset.mpr (ht.trans (mem_powerset.mp hE)))
  have he : (T.image (f k)) ⊂ E.image (f k) := by
    refine ⟨image_subset_image ht,?_⟩
    intro h'
    obtain ⟨y,hy,hy'⟩ := mem_image.mp (h' (mem_image_of_mem (f k) hx))
    exact (mem_filter.mp hy).2 hy'
  have hk : fee T k + w k ≤ fee E k := by
    unfold fee
    rw [← add_one_mul]
    apply mul_le_mul_of_nonneg_right _ (hw k)
    exact_mod_cast (Nat.succ_le_of_lt (card_lt_card he))
  have hs : (∑ i, fee T i) + w k ≤ ∑ i, fee E i := by
    rw [← sum_erase_add univ (fee T) (mem_univ k),
        ← sum_erase_add univ (fee E) (mem_univ k),add_assoc]
    apply add_le_add _ hk
    exact sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (image_subset_image ht))) (hw i)
  have eq : (∑ y ∈ T, P y) + (∑ y ∈ E, if f k y = f k x then P y else 0) = ∑ y ∈ E, P y := by
    rw [show T = E.filter (fun y => f k y ≠ f k x) from rfl,
      sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    by_cases e : f k y = f k x <;> simp [e]
  unfold score at h
  linarith only [hs,eq,h]

variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]

def feeBase (G : ℕ) : ℝ := 1 / (2*((G:ℝ)+1)^2)

theorem retain (p : A → ℝ) (hs : ∑ i, p i = 1) (G : ℕ) :
    ∃ E ⊆ words A G, 1/2 ≤ ∑ x ∈ E, wordMass p x ∧
      ∀ (i h : ℕ), i+h ≤ G → ∀ x ∈ E,
        feeBase G / (Fintype.card A:ℝ)^h ≤ ∑ y ∈ E,
          if (y.drop i).take h = (x.drop i).take h then wordMass p y else 0 := by
  let K := Fin (G+1) × Fin (G+1)
  let len (k : K) := min k.2.val (G-k.1.val)
  let f (k : K) (v : List A) := (v.drop k.1.val).take (len k)
  let w (k : K) := feeBase G / (Fintype.card A:ℝ)^(len k)
  have hf : 0 < feeBase G := by unfold feeBase; positivity
  have hd : 0 < (Fintype.card A:ℝ) := by positivity
  have hw (k : K) : 0 ≤ w k := by unfold w; positivity
  have h (k : K) : (((words A G).image (f k)).card:ℝ)*w k ≤ feeBase G := by
    have sub : (words A G).image (f k) ⊆ words A (len k) := by
      intro x hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      rw [mem_words]
      unfold f
      rw [List.length_take,List.length_drop,(mem_words _ _).mp hv,min_eq_left (min_le_right _ _)]
    have h' := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card sub)) (hw k)
    unfold w at *
    rwa [word_count,mul_div_cancel₀ _ (pow_ne_zero _ hd.ne')] at h'
  have budget : (∑ k, (((words A G).image (f k)).card:ℝ)*w k) ≤ 1/2 := by
    apply (sum_le_sum (fun k _ => h k)).trans
    simp only [sum_const,card_univ,nsmul_eq_mul,K,Fintype.card_prod,Fintype.card_fin,feeBase]
    push_cast
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨E,hE,hm,hf'⟩ := prune (words A G) (wordMass p) f w (word_total p hs G) hw budget
  refine ⟨E,hE,hm,?_⟩
  intro i h hih x hx
  let k : K := (⟨i,by omega⟩,⟨h,by omega⟩)
  have eq : len k = h := min_eq_left (by dsimp [k]; omega)
  simpa only [f,w,eq,k] using hf' k x hx

end Observer
end

-- RHDebt.lean

/-! One-sided TV on unnormalised cylinders. Agreement with the test in
RHCircle uses consistency. Beyond a finite special region use iid letters. -/
noncomputable section
namespace Observer
open Finset Real
variable {A : Type} [Fintype A] [DecidableEq A] (p : A → ℝ)

def debt (n : ℕ) (z : ℝ) (m : List A → ℝ) :=
  ∑ v ∈ words A n, max (z * wordMass p v - m v) 0

def risk (m : List A → ℝ) (u : List A) (n : ℕ) :=
  debt p n (m u) (fun v => m (u++v))

theorem debt_step (n : ℕ) (z : ℝ) (m : List A → ℝ) :
    debt p (n+1) z m = ∑ i, debt p n (z*p i) (fun v => m (i::v)) := by
  rw [debt, word_split]
  simp only [debt,wordMass,mul_assoc]

theorem risk_tv (m : List A → ℝ) (hm : consistent m) (u : List A) (n : ℕ) :
    risk p m u n = assess p (view m n u) (m u) - m u := by
  have he (x y : ℝ) : max (x-y) 0 = max y x - y := by
    rw [max_comm y x,← max_sub_sub_right,sub_self]
  rw [view_sum]
  simp only [risk,debt,he,sum_sub_distrib,cylinder_total m hm n]

theorem risk_iid (m : List A → ℝ) (u : List A) (n : ℕ)
    (h : ∀ v, m (u++v) = m u * wordMass p v) : risk p m u n = 0 := by
  simp only [risk,debt,h,sub_self,max_self,sum_const_zero]

theorem risk_mix (m : List A → ℝ) (u : List A) (n : ℕ) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    risk p (fun w => a * wordMass p w + b*m w) u n = b * risk p m u n := by
  unfold risk debt
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  dsimp only
  rw [wordMass_append, mul_max_of_nonneg _ _ hb,mul_zero]
  congr 1
  ring

structure Regular (m : List A → ℝ) (h : ℕ) : Prop where
  nn : ∀ u, 0 ≤ m u
  consis : consistent m
  fresh : ∀ u, h ≤ u.length → ∀ v, m (u++v) = m u * wordMass p v

omit [DecidableEq A] in
theorem iid_regular (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (t : ℕ)
    {a : ℝ} (ha : 0 ≤ a) : Regular p (fun w => a * wordMass p w) t := by
  refine ⟨fun w => mul_nonneg ha (wordMass_pos p hp _).le, ?_,?_⟩
  · intro u
    simp only [wordMass_append,wordMass,mul_one,← mul_sum,hs]
  · intro u _ v
    rw [wordMass_append,mul_assoc]

omit [DecidableEq A] in
theorem regular_mix {m : List A → ℝ} {h : ℕ} (hm : Regular p m h)
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Regular p (fun w => a * wordMass p w + b*m w) h := by
  have hi := iid_regular p hp hs h ha
  refine ⟨fun w => add_nonneg (hi.nn w) (mul_nonneg hb (hm.nn w)), ?_,?_⟩
  · intro u
    simp only [sum_add_distrib,← mul_sum,hm.consis u,wordMass_append,wordMass,mul_one,hs]
  · intro u hl v
    rw [wordMass_append,hm.fresh u hl v]
    ring

theorem debt_convex (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (m : List A → ℝ) (n : ℕ) (z q : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {U : ℝ} (hu : max (z-q) 0 ≤ U) (h : debt p n z m ≤ U) :
    debt p n z (fun w => t*q * wordMass p w + (1-t)*m w) ≤ U := by
  have hh (v : List A) : max (z*wordMass p v - (t*q*wordMass p v + (1-t)*m v)) 0 ≤
      (t*U)*wordMass p v + (1-t)*max (z*wordMass p v - m v) 0 := by
    have h0 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hu) ht) (wordMass_pos p hp v).le
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (z*wordMass p v - m v) 0)
      (sub_nonneg.mpr ht')
    have hu' := (le_max_right _ _).trans hu
    have h2 := mul_nonneg (sub_nonneg.mpr ht') (le_max_right (z*wordMass p v - m v) 0)
    exact max_le (by linarith only [h0,h1]) (add_nonneg
      (mul_nonneg (mul_nonneg ht hu') (wordMass_pos p hp v).le) h2)
  apply le_trans (sum_le_sum (s:=words A n) fun v _ => hh v)
  rw [sum_add_distrib, ← mul_sum, word_total p hs, ← mul_sum]
  unfold debt at h
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht')]

def survive (s : ℝ) (h : ℕ) := ∏ i ∈ range h, (1 - hazard s (i+1))

theorem survive_bounds {s : ℝ} (hs : 0 < s) (h : ℕ) :
    exp (-(s/2)) ≤ survive s h ∧ survive s h ≤ 1 := by
  have ht (i : ℕ) : 0 < 1 - hazard s (i+1) := by
    linarith [(hazard_range s hs (i+1)).2]
  unfold survive
  constructor
  · rw [← log_le_log_iff (exp_pos _) (prod_pos (fun i _ => ht i)),log_exp,
      Real.log_prod _ _ (fun i _ => (ht i).ne')]
    have hh := cost_stop s hs h
    rw [sum_neg_distrib] at hh
    linarith
  · exact prod_le_one (fun i _ => (ht i).le) (fun i _ => sub_le_self _ (hazard_range s hs _).1.le)

end Observer
end

-- RHCopy.lean

/-! Stop at the current node with probability λ, otherwise use the
recursively stopped children. All horizons, including beyond the tree,
are controlled at once. -/
noncomputable section
namespace Observer
open Finset Real
variable {A : Type} [Fintype A] [DecidableEq A] (p : A → ℝ)

structure Copy (c s e : ℝ) (h : ℕ) (q y : ℝ) (m : List A → ℝ) : Prop where
  reg : Regular p m h
  root : m [] = q
  floor : ∀ u, u.length ≤ h → survive s h * y * c^u.length ≤ m u
  err : ∀ u n, risk p m u n ≤ m u * ((1-hazard s (h-u.length))*e)

def copyNode (q : ℝ) (f : A → List A → ℝ) : List A → ℝ
  | [] => q
  | i::v => f i v

omit [DecidableEq A] in
theorem branch_reg {q : ℝ} {h : ℕ} {f : A → List A → ℝ}
    (hq : 0 ≤ q) (h0 : ∑ i, f i [] = q) (hf : ∀ i, Regular p (f i) h) :
    Regular p (copyNode q f) (h+1) := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|⟨a,u⟩)
    · exact hq
    · exact (hf a).nn u
  · rintro (_|⟨a,u⟩)
    · exact h0
    · exact (hf a).consis u
  · rintro (_|⟨a,u⟩) hu
    · simp at hu
    · exact (hf a).fresh u (by simpa using hu)

theorem zero_debt (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (q z : ℝ) (n : ℕ) : debt p n z (fun w => q*wordMass p w) = max (z-q) 0 := by
  have eq (w : List A) : max (z * wordMass p w - q * wordMass p w) 0 =
      max (z-q) 0 * wordMass p w := by
    rw [mul_comm (max _ _), mul_max_of_nonneg _ _ (wordMass_pos p hp w).le, mul_zero]
    congr 1
    ring
  simp only [debt,eq, ← mul_sum, word_total p hs,mul_one]

omit [DecidableEq A] in
theorem tree_debt {c q y : ℝ} {h : ℕ} {T : Tree A}
    (hs : ∑ i, p i = 1) (ho : optimal p c h q y T) (z : ℝ) :
    max (z-q) 0 ≤ assess p T z - q := by
  rw [(optimal_valid p c ho).2]
  exact max_le (sub_le_sub_right (le_trans (F_z p c hs _ _ _) (le_max_right _ _)) _)
    (sub_nonneg.mpr (le_max_left _ _))

theorem copy_tree (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) {c s e : ℝ}
    (hc : 0 < c) (hs' : 0 < s) (he : 0 ≤ e) (pass : ∀ h, F p c h 1 1 ≤ 1+e)
    {h : ℕ} {q y : ℝ} {T : Tree A} (hy : 0 ≤ y) (hq : y ≤ q) (ho : optimal p c h q y T) :
    ∃ m, Copy p c s e h q y m ∧ ∀ n z, debt p n z m ≤ assess p T z - q := by
  induction h generalizing T q y with
  | zero =>
    have reg := iid_regular p hp hs 0 (hy.trans hq)
    refine ⟨fun w => q*wordMass p w, ⟨reg,by simp [wordMass],?_,?_⟩,?_⟩
    · intro u hu
      have h : u = [] := by simpa using hu
      simpa [h,survive,wordMass] using hq
    · intro u n
      rw [risk_iid p _ u n (reg.fresh u (Nat.zero_le _))]
      exact mul_nonneg (reg.nn _) (mul_nonneg (by linarith [(hazard_range s hs' (0-u.length)).2]) he)
    · intro n z
      rw [zero_debt p hp hs]
      exact tree_debt p hs ho z
  | succ h ih =>
    cases T with
    | tip v => simp [optimal] at ho
    | node g =>
      obtain ⟨_,⟨a,ha,hg⟩,_⟩ := (show optimal p c (h+1) q y (.node g) from ho)
      have hchild (i : A) : y*c ≤ a i := by
        have ht := (optimal_valid p c (hg i)).1
        cases h <;> cases eq : g i <;> simp [eq,valid] at ht <;> tauto
      choose f hf hd using fun i => ih (mul_nonneg hy hc.le) (hchild i) (hg i)
      let M := copyNode q f
      have ht := hazard_range s hs' (h+1)
      let t := hazard s (h+1)
      have ht0 : 0 ≤ t := ht.1.le
      have ht1 : 0 ≤ 1-t := by dsimp [t]; linarith
      have hq0 := hy.trans hq
      have hm : Regular p M (h+1) := branch_reg p hq0
        (by rw [sum_congr rfl (fun i _ => (hf i).root)]; exact ha) (fun i => (hf i).reg)
      have pre (n : ℕ) (z : ℝ) : debt p n z M ≤ assess p (.node g) z - q := by
        cases n with
        | zero => simpa [debt,words,M,copyNode,wordMass] using tree_debt p hs ho z
        | succ n =>
          rw [debt_step,assess,← ha,← sum_sub_distrib]
          apply sum_le_sum
          intro i _
          exact hd i n (z*p i)
      let m (w : List A) := t*q*wordMass p w + (1-t)*M w
      have hm' : m [] = q := by simp only [m,M,copyNode,wordMass]; ring
      refine ⟨m,⟨regular_mix p hm hp hs (mul_nonneg ht0 hq0) ht1,hm',?_,?_⟩,?_⟩
      · intro u hu
        cases u with
        | nil =>
          rw [hm',List.length_nil,pow_zero,mul_one]
          exact (mul_le_of_le_one_left hy (survive_bounds hs' _).2).trans hq
        | cons i u =>
          have h1 := mul_le_mul_of_nonneg_left ((hf i).floor u (by simpa using hu)) ht1
          have h2 := mul_nonneg (mul_nonneg ht0 hq0) (wordMass_pos p hp (i::u)).le
          change _ ≤ t*q*wordMass p (i::u) + (1-t)*f i u
          rw [List.length_cons,pow_succ, survive,prod_range_succ]
          change survive s h * (1-t) * y * _ ≤ _
          linarith only [h1,h2]
      · intro u n
        change risk p (fun w => t*q*wordMass p w + (1-t)*M w) u n ≤ _
        rw [risk_mix p M u n _ ht1]
        cases u with
        | nil =>
          rw [hm',List.length_nil,Nat.sub_zero]
          have h1 := continuation p c (fun i => (hp i).le) hs hc.le le_rfl hy hq ho
          have h2 := mul_le_mul_of_nonneg_left (pass (h+1)) hq0
          have h3 : risk p M [] n ≤ q*e := by
            have hh : debt p n q M ≤ q*e := by linarith only [pre n q,h1,h2]
            simpa only [risk,List.nil_append,show M [] = q from rfl] using hh
          exact (mul_le_mul_of_nonneg_left h3 ht1).trans_eq (by dsimp [t]; ring)
        | cons i u =>
          rw [List.length_cons,Nat.succ_sub_succ_eq_sub]
          have h1 := mul_le_mul_of_nonneg_left ((hf i).err u n) ht1
          have h2 := mul_nonneg (mul_nonneg ht0 hq0) (wordMass_pos p hp (i::u)).le
          have h3 : 0 ≤ (1-hazard s (h-u.length))*e :=
            mul_nonneg (by linarith [(hazard_range s hs' (h-u.length)).2]) he
          change (1-t)*risk p (f i) u n ≤ (t*q*wordMass p (i::u) + (1-t)*f i u)*_
          linarith only [h1,mul_nonneg h2 h3]
      · intro n z
        exact debt_convex p hp hs M n z q ht0 (by linarith) (tree_debt p hs ho z) (pre n z)

end Observer
end

-- RHBuffer.lean

/-! An iid buffer followed, on the retained event only, by the stopped law.
All cylinder values up to the buffer boundary are unchanged. -/
noncomputable section
namespace Observer
open Finset Real
variable {A : Type} [Fintype A] [DecidableEq A] (p : A → ℝ)
  {G r : ℕ} {c s e : ℝ} {T : List A → ℝ} {E : Finset (List A)}

def buffer (G : ℕ) (E : Finset (List A)) (T : List A → ℝ) (z : List A) :=
  if G ≤ z.length ∧ z.take G ∈ E then wordMass p (z.take G) * T (z.drop G) else wordMass p z

omit [Fintype A] in
theorem buffer_early (ht : T [] = 1) {z : List A} (hz : z.length ≤ G) :
    buffer p G E T z = wordMass p z := by
  unfold buffer
  split
  · rw [List.take_of_length_le hz, List.drop_eq_nil_of_le hz,ht,mul_one]
  · rfl

omit [Fintype A] in
theorem buffer_late {z : List A} (hz : G ≤ z.length) (v : List A) :
    buffer p G E T (z++v) =
      if z.take G ∈ E then wordMass p (z.take G) * T (z.drop G ++ v)
      else wordMass p z * wordMass p v := by
  rw [buffer,List.take_append_of_le_length hz,List.drop_append_of_le_length hz,wordMass_append]
  simp only [and_iff_right (show G ≤ (z++v).length by simp; omega)]

omit [Fintype A] in
theorem buffer_at {x : List A} (hl : x.length = G) (v : List A) :
    buffer p G E T (x++v) = wordMass p x * (if x ∈ E then T v else wordMass p v) := by
  rw [buffer_late p hl.ge,← hl,List.take_length,List.drop_length,List.nil_append,mul_ite]

theorem buffer_regular (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (ht : Copy p c s e r 1 1 T) : Regular p (buffer p G E T) (G+r) := by
  refine ⟨?_,?_,?_⟩
  · intro z
    unfold buffer
    split
    · exact mul_nonneg (wordMass_pos p hp _).le (ht.reg.nn _)
    · exact (wordMass_pos p hp _).le
  · intro z
    rcases lt_or_ge z.length G with hz|hz
    · have h (i : A) : (z++[i]).length ≤ G := by simp; omega
      simp only [buffer_early p ht.root (h _),buffer_early p ht.root hz.le, wordMass_append,
        wordMass,mul_one,← mul_sum,hs]
    · by_cases he : z.take G ∈ E
      · simp only [buffer_late p hz,he,if_true,← mul_sum,ht.reg.consis (z.drop G)]
        rw [buffer,if_pos ⟨hz,he⟩]
      · simp only [buffer_late p hz,he,if_false,wordMass,mul_one,← mul_sum,hs]
        rw [buffer,if_neg (fun h => he h.2)]
  · intro z hz v
    have hz' : G ≤ z.length := by omega
    rw [buffer_late p hz', buffer]
    have hl : r ≤ (z.drop G).length := by rw [List.length_drop]; omega
    simp only [and_iff_right hz',ht.reg.fresh _ hl,mul_assoc,ite_mul]

theorem buffer_risk_late (hp : ∀ i, 0 < p i)
    {z : List A} (hz : G ≤ z.length) (n : ℕ) :
    risk p (buffer p G E T) z n =
      if z.take G ∈ E then wordMass p (z.take G) * risk p T (z.drop G) n else 0 := by
  by_cases he : z.take G ∈ E
  · rw [if_pos he]
    have h : buffer p G E T z = wordMass p (z.take G)*T (z.drop G) :=
      if_pos ⟨hz,he⟩
    simp only [risk,debt,h, buffer_late p hz,he,if_true]
    rw [mul_sum]
    apply sum_congr rfl
    intro v _
    rw [mul_max_of_nonneg _ _ (wordMass_pos p hp _).le, mul_zero, mul_sub, mul_assoc]
  · rw [if_neg he,risk_iid]
    intro v
    rw [buffer_late p hz,if_neg he, buffer,if_neg (fun h => he h.2)]

theorem risk_step {m : List A → ℝ} (z : List A) (n : ℕ)
    (h : ∀ i, m (z++[i]) = m z * p i) :
    risk p m z (n+1) = ∑ i, risk p m (z++[i]) n := by
  rw [risk,debt_step]
  simp only [risk,h,List.append_assoc,List.cons_append,List.nil_append]

theorem buffer_risk_early (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hs' : 0 < s) (he : 0 ≤ e) (ht : Copy p c s e r 1 1 T)
    (z : List A) (hz : z.length ≤ G) (n : ℕ) :
    risk p (buffer p G E T) z n ≤ buffer p G E T z * ((1-hazard s r)*e) := by
  have h0 := mul_nonneg (show 0 ≤ 1-hazard s r by linarith [(hazard_range s hs' r).2]) he
  have reg := buffer_regular p (G:=G) (E:=E) hp hs ht
  induction n generalizing z with
  | zero =>
    simpa only [risk,debt,words,sum_singleton,wordMass,mul_one,List.append_nil,sub_self,max_self]
      using mul_nonneg (reg.nn z) h0
  | succ n ih =>
    rcases hz.eq_or_lt with h|h
    · rw [buffer_risk_late p hp h.ge,buffer_early p ht.root hz,← h,List.take_length,List.drop_length]
      split
      · have err := ht.err [] (n+1)
        rw [ht.root,List.length_nil,Nat.sub_zero,one_mul] at err
        exact mul_le_mul_of_nonneg_left err (wordMass_pos p hp z).le
      · exact mul_nonneg (wordMass_pos p hp z).le h0
    · have hh (i : A) : (z++[i]).length ≤ G := by simp; omega
      have hf (i : A) : buffer p G E T (z++[i]) = buffer p G E T z * p i := by
        rw [buffer_early p ht.root (hh i),buffer_early p ht.root hz,wordMass_append]
        simp [wordMass]
      rw [risk_step p z n hf]
      apply le_trans (sum_le_sum (s:=univ) (fun i _ => ih _ (hh i)))
      rw [← sum_mul,reg.consis z]

omit [Fintype A] in
theorem misses_buffer {z : List A}
    (h : ¬ ∃ x ∈ E, z.take G = x.take (min z.length G)) (v : List A) :
    buffer p G E T (z++v) = wordMass p (z++v) := by
  unfold buffer
  apply if_neg
  intro hh
  apply h
  refine ⟨_,hh.2,?_⟩
  rw [List.take_take,min_eq_left (min_le_right _ _),List.take_append_of_le_length (min_le_left _ _)]
  rw [min_comm,← List.take_take, List.take_length]

end Observer
end

-- RHSlice.lean

/-! Marginals at a fixed offset and the law of a pair of blocks. -/
noncomputable section
namespace Observer
open Finset
variable {A : Type} [Fintype A] [DecidableEq A] (m : List A → ℝ)

def slice (i : ℕ) (u : List A) := ∑ a ∈ words A i, m (a++u)
def avg (B : ℕ) (u : List A) := (∑ i : Fin B, slice m i.val u) / B

theorem prefix_sum (hm : consistent m) (B : ℕ) (u : List A) (hu : u.length ≤ B) :
    ∑ x ∈ words A B, m x * occurs x u = m u := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hu
  rw [word_append]
  have h (a : List A) (ha : a ∈ words A u.length) :
      (∑ b ∈ words A d, m (a++b) * occurs (a++b) u) = if a=u then m a else 0 := by
    simp only [occurs,List.take_left' ((mem_words _ _).mp ha),mul_ite,mul_one,mul_zero,
      sum_ite_irrel, cylinder_total m hm,sum_const_zero]
  rw [sum_congr rfl h,sum_ite_eq',if_pos ((mem_words _ _).mpr rfl)]

theorem slice_sum (hm : consistent m) (i B : ℕ) (u : List A) (hu : i+u.length ≤ B) :
    ∑ x ∈ words A B, m x * occurs (x.drop i) u = slice m i u := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ B by omega)
  rw [word_append,slice]
  apply sum_congr rfl
  intro a ha
  have hc : consistent (fun w => m (a++w)) := by
    intro w
    simpa only [List.append_assoc] using hm (a++w)
  simp only [List.drop_left' ((mem_words _ _).mp ha)]
  exact prefix_sum _ hc d u (by omega)

theorem project_sum (hm : consistent m) {B G : ℕ} (h : G ≤ B) (F : List A → ℝ) :
    ∑ x ∈ words A B, m x * F (x.take G) = ∑ x ∈ words A G, m x * F x := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [word_append]
  apply sum_congr rfl
  intro x hx
  simp only [List.take_left' ((mem_words _ _).mp hx),← sum_mul,cylinder_total m hm]

omit [Fintype A] in
theorem occurs_short (x y v : List A) (G : ℕ) (hv : v.length ≤ G) :
    occurs (x++y.take G) v = occurs (x++y) v := by
  rw [occurs, occurs,List.take_append_eq_append_take,List.take_append_eq_append_take,List.take_take,
    min_eq_left (by omega)]

theorem at_offset (p : A → ℝ) {B G : ℕ} (hg : G ≤ B) (hm : Regular p m B)
    (head : ∀ x : List A, x.length ≤ G → m x = wordMass p x)
    (i : Fin B) (v : List A) (hv : v.length ≤ G) :
    ∑ x ∈ words A B, m x * ∑ y ∈ words A B, m y * occurs (x.drop i.val ++ y) v =
    slice m i.val v := by
  rw [← slice_sum m hm.consis i.val (B+G) v (by omega),word_append]
  apply sum_congr rfl
  intro x hx
  have hl := (mem_words _ _).mp hx
  let F (y : List A) := occurs (x.drop i.val ++ y) v
  have proj := project_sum m hm.consis hg F
  simp only [F,occurs_short _ _ _ G hv] at proj
  rw [proj,mul_sum]
  apply sum_congr rfl
  intro y hy
  rw [head y ((mem_words _ _).mp hy).le,hm.fresh x hl.ge y,
    List.drop_append_of_le_length (by omega),mul_assoc]

theorem windows_avg (p : A → ℝ) {B G : ℕ} (hg : G ≤ B) (hm : Regular p m B)
    (head : ∀ x : List A, x.length ≤ G → m x = wordMass p x)
    (v : List A) (hv : v.length ≤ G) :
    windows B (fun x : ↥(words A B) => m x.val) Subtype.val v = avg m B v := by
  unfold windows avg
  congr 1
  let q (x y : List A) := m x * (m y * blockCount B x y v)
  simp only [mul_sum,univ_eq_attach]
  have hh (x : List A) := sum_attach (words A B) (q x)
  change ∑ x ∈ (words A B).attach, ∑ y ∈ (words A B).attach, q x.val y.val = _
  simp only [hh]
  rw [sum_attach (words A B) (fun x => ∑ y ∈ words A B, q x y)]
  unfold q blockCount
  simp only [mul_sum]
  rw [sum_comm]
  have he (x : List A) :
      (∑ y ∈ words A B, ∑ j : Fin B, m y * (m x * occurs (y.drop j.val ++ x) v)) =
      ∑ j : Fin B, ∑ y ∈ words A B, m y * (m x * occurs (y.drop j.val ++ x) v) := sum_comm
  simp only [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm,← at_offset m p hg hm head i v hv]
  simp only [mul_sum]

theorem build_approx (p : A → ℝ) {B G r n : ℕ} (hb : 0 < B) (hg : G ≤ B) (hr : r+n ≤ G)
    (hm : Regular p m B) (head : ∀ x : List A, x.length ≤ G → m x = wordMass p x)
    (k : ℕ) (hk : 0 < k) :
    ∃ C : Circle A, C.size = 2*k*B ∧ ∀ v : List A, v.length = r ∨ v.length = r+n →
      |C.mass v - avg m B v| < 12/(k:ℝ) := by
  have he : ∑ x : ↥(words A B), m x.val = 1 := by
    rw [univ_eq_attach,sum_attach]
    have hh := cylinder_total m hm.consis B []
    simpa only [List.nil_append,head [] (Nat.zero_le _),wordMass] using hh
  obtain ⟨C,hc,h⟩ := realise hb r n (hr.trans hg) Subtype.val
    (fun j : ↥(words A B) => (mem_words _ _).mp j.property)
    (fun j => m j.val) (fun j => hm.nn _) he k hk
  refine ⟨C,hc,?_⟩
  intro v hv
  rw [← windows_avg m p hg hm head v (by omega)]
  exact h v hv

end Observer
end

-- RHMass.lean

/-! A lower bound at any retained offset. The same proof covers
an entirely buffered past, a crossing and the unconditional fallback. -/
noncomputable section
namespace Observer
open Finset Real
variable {A : Type} [Fintype A] [DecidableEq A] (m : List A → ℝ)

theorem slice_split (hm : consistent m) {G i h : ℕ} (u : List A)
    (hh : h ≤ u.length) (hi : i+h ≤ G) (endpt : i+h = G ∨ h = u.length) :
    ∑ y ∈ words A G, (if (y.drop i).take h = u.take h then m (y++u.drop h) else 0) =
      slice m i u := by
  rcases endpt with he|he
  · subst G
    rw [word_append,slice]
    apply sum_congr rfl
    intro a ha
    have h' (v : List A) (hv : v ∈ words A h) :
        (if ((a++v).drop i).take h = u.take h then m (a++v++u.drop h) else 0) =
          if v=u.take h then m (a++v++u.drop h) else 0 := by
      rw [List.drop_left' ((mem_words _ _).mp ha),
        List.take_of_length_le ((mem_words _ _).mp hv).le]
    rw [sum_congr rfl h',sum_ite_eq',if_pos (by simp [min_eq_left hh]),
      List.append_assoc,List.take_append_drop]
  · subst h
    simpa only [List.drop_length,List.append_nil,List.take_length,occurs,
      mul_ite,mul_one,mul_zero] using slice_sum m hm i G u hi

theorem avg_one {B : ℕ} (hn : ∀ w, 0 ≤ m w) (i : ℕ) (hi : i < B) (u : List A) :
    slice m i u / (B:ℝ) ≤ avg m B u := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact single_le_sum (f:=fun j : Fin B => slice m j.val u)
    (fun _ _ => sum_nonneg (fun _ _ => hn _)) (mem_univ ⟨i,hi⟩)

variable (p : A → ℝ)
structure Retained (G : ℕ) (E : Finset (List A)) : Prop where
  sub : E ⊆ words A G
  mass : 1/2 ≤ ∑ x ∈ E, wordMass p x
  fibre : ∀ (i h : ℕ), i+h ≤ G → ∀ x ∈ E,
    feeBase G / (Fintype.card A:ℝ)^h ≤ ∑ y ∈ E,
      if (y.drop i).take h = (x.drop i).take h then wordMass p y else 0

def supply (G B r h : ℕ) (d c s : ℝ) :=
  (feeBase G / d^h) * (exp (-(s/2)) * c^(r-h)) / B

variable {G B r i h : ℕ} {c s e : ℝ} {E : Finset (List A)} {T : List A → ℝ}

theorem retained_mass (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1)
    (hc : 0 < c) (hs' : 0 < s) (ht : Copy p c s e r 1 1 T) (hE : Retained p G E)
    (hb : G < B) {u : List A} (hu : u.length = r)
    (hh : h ≤ r) (hi : i+h ≤ G) (he : i+h = G ∨ h = r)
    (touch : ∃ x ∈ E, (x.drop i).take h = u.take h) :
    supply G B r h (Fintype.card A) c s ≤ avg (buffer p G E T) B u := by
  obtain ⟨x,hx,heq⟩ := touch
  let M := buffer p G E T
  have hr : Regular p M (G+r) := buffer_regular p hp hs ht
  apply le_trans _ (avg_one M hr.nn i (by omega) u)
  unfold supply
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hmass := hE.fibre i h hi x hx
  rw [heq] at hmass
  have hl : (u.drop h).length = r-h := by simp [hu]
  have ht' : exp (-(s/2))*c^(r-h) ≤ T (u.drop h) := by
    have hf := ht.floor (u.drop h) (by omega)
    rw [hl,mul_one] at hf
    exact (mul_le_mul_of_nonneg_right (survive_bounds hs' r).1 (by positivity)).trans hf
  have hn : 0 ≤ feeBase G/(Fintype.card A:ℝ)^h := by unfold feeBase; positivity
  apply le_trans (mul_le_mul hmass ht' (by positivity) (hn.trans hmass))
  rw [sum_mul,← slice_split M hr.consis u (show h ≤ u.length by omega) hi (by omega)]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hE.sub (by
    intro y _ _
    split
    · exact hr.nn _
    · exact le_rfl))
  apply sum_le_sum
  intro y hy
  have hly := (mem_words _ _).mp (hE.sub hy)
  unfold M
  rw [buffer_at p hly,if_pos hy,ite_mul,zero_mul]

end Observer
end

-- RHAvg.lean

/-! The same effective depth controls the cost and the error. -/
noncomputable section
namespace Observer
open Finset Real
variable {A : Type} [Fintype A] [DecidableEq A] (p : A → ℝ)

theorem risk_sum {I : Type} (S : Finset I) (f : I → List A → ℝ)
    (u : List A) (n : ℕ) {D : ℝ} (h : ∀ i ∈ S, risk p (f i) u n ≤ f i u * D) :
    risk p (fun v => ∑ i ∈ S, f i v) u n ≤ (∑ i ∈ S, f i u)*D := by
  have ht := sum_le_sum h
  rw [← sum_mul] at ht
  apply le_trans _ ht
  unfold risk debt
  rw [sum_comm (s:=S)]
  apply sum_le_sum
  intro v _
  dsimp only
  rw [sum_mul, ← sum_sub_distrib]
  exact max_le (sum_le_sum fun i _ => le_max_left _ _) (sum_nonneg fun i _ => le_max_right _ _)

theorem risk_avg (m : List A → ℝ) (B : ℕ) (u : List A) (n : ℕ) {D : ℝ}
    (h : ∀ i : Fin B, ∀ a ∈ words A i.val, risk p m (a++u) n ≤ m (a++u)*D) :
    risk p (avg m B) u n ≤ avg m B u * D := by
  have hi (i : Fin B) (_hi : i ∈ univ) : risk p (slice m i.val) u n ≤ slice m i.val u * D := by
    apply risk_sum p _ (fun a v => m (a++v))
    intro a ha
    simpa only [risk,List.append_assoc] using h i a ha
  have he := risk_sum p univ (fun i : Fin B => slice m i.val) u n hi
  let M (z : List A) := ∑ i : Fin B, slice m i.val z
  have hB : 0 ≤ (B:ℝ)⁻¹ := by positivity
  have eq : avg m B = fun w => 0*wordMass p w + (B:ℝ)⁻¹ * M w := by
    funext w
    simp only [zero_mul,mul_zero,zero_add,avg,M,div_eq_mul_inv,mul_comm]
  rw [eq,risk_mix p M u n 0 hB]
  simp only [zero_mul,zero_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left he hB

theorem avg_consis {m : List A → ℝ} (hm : consistent m) (B : ℕ) : consistent (avg m B) := by
  intro w
  unfold avg
  rw [← sum_div,sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold slice
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simpa only [List.append_assoc] using hm (a++w)

theorem hazard_anti {s : ℝ} (hs : 0 < s) {a b : ℕ} (h : a ≤ b) : hazard s b ≤ hazard s a := by
  have he : (a:ℝ) ≤ b := by exact_mod_cast h
  unfold hazard
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left hs.le (by positivity) (by linarith)) 2) (by norm_num)

variable {G B r : ℕ} {c s e : ℝ} {E : Finset (List A)} {T : List A → ℝ}

theorem offset_witness (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1)
    (hc : 0 < c) (hs' : 0 < s) (he : 0 ≤ e)
    (ht : Copy p c s e r 1 1 T) (hE : Retained p G E)
    (hb : G < B) {u : List A} (hu : u.length = r) (a : List A) (n : ℕ)
    (hr : 0 < risk p (buffer p G E T) (a++u) n) :
    ∃ h ≤ r, supply G B r h (Fintype.card A) c s ≤ avg (buffer p G E T) B u ∧
      risk p (buffer p G E T) (a++u) n ≤
        buffer p G E T (a++u) * ((1-hazard s h)*e) := by
  let z := a++u
  have hl : z.length = a.length+r := by simp [z,hu]
  have hreg := buffer_regular p (G:=G) (E:=E) hp hs ht
  have hlt : z.length < G+r := by
    by_contra! h
    exact hr.ne' (risk_iid p _ z n (hreg.fresh z h))
  have hex : ∃ x ∈ E, z.take G = x.take (min z.length G) := by
    by_contra hn
    apply hr.ne'
    apply risk_iid
    intro v
    have heq : buffer p G E T z = wordMass p z := by
      simpa using misses_buffer p (T:=T) hn []
    rw [misses_buffer p hn v,wordMass_append,heq]
  let h := min r (G-a.length)
  have hh : h ≤ r := min_le_left _ _
  refine ⟨h,hh,?_,?_⟩
  · apply retained_mass p hp hs hc hs' ht hE hb hu hh
      (show a.length+h ≤ G by unfold h; omega) (by unfold h; omega)
    obtain ⟨x,hx,eq⟩ := hex
    refine ⟨x,hx,?_⟩
    have h1 := congrArg (List.drop a.length) eq
    rw [List.drop_take,List.drop_take,show z = a++u from rfl,List.drop_left,
      show min (a++u).length G - a.length = h by unfold h; rw [List.length_append]; omega] at h1
    rw [← h1,show h = min (G-a.length) u.length by unfold h; rw [hu,min_comm],
      ← List.take_take,List.take_length]
  · change risk p (buffer p G E T) z n ≤ buffer p G E T z * _
    rcases le_total z.length G with h'|h'
    · rw [show h = r from min_eq_left (by omega)]
      exact buffer_risk_early p hp hs hs' he ht z h' n
    · have heq : r-(z.drop G).length = h := by unfold h; rw [List.length_drop]; omega
      rw [buffer_risk_late p hp h' n]
      split
      · rename_i hmem
        rw [buffer,if_pos ⟨h',hmem⟩,mul_assoc]
        have ht' := ht.err (z.drop G) n
        rw [heq] at ht'
        exact mul_le_mul_of_nonneg_left ht' (wordMass_pos p hp _).le
      · exact mul_nonneg (hreg.nn _) (mul_nonneg (by linarith [(hazard_range s hs' h).2]) he)

theorem sees (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1)
    (hc : 0 < c) (hs' : 0 < s) (he : 0 ≤ e)
    (ht : Copy p c s e r 1 1 T) (hE : Retained p G E)
    (hb : G < B) {u : List A} (hu : u.length = r) (n : ℕ) :
    ∃ h ≤ r, supply G B r h (Fintype.card A) c s ≤ avg (buffer p G E T) B u ∧
      risk p (avg (buffer p G E T) B) u n ≤
        avg (buffer p G E T) B u * ((1-hazard s h)*e) := by
  let m := buffer p G E T
  let S := (range (r+1)).filter (fun h =>
    supply G B r h (Fintype.card A) c s ≤ avg m B u)
  have hne : E.Nonempty := by
    by_contra! hem
    have hm := hE.mass
    rw [Finset.not_nonempty_iff_eq_empty.mp hem,sum_empty] at hm
    norm_num at hm
  obtain ⟨x,hx⟩ := hne
  have hz : 0 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),
    retained_mass p hp hs hc hs' ht hE hb hu (Nat.zero_le _)
      (show G+0 ≤ G by omega) (Or.inl rfl) ⟨x,hx,by simp⟩⟩
  obtain ⟨h,hh,hmax⟩ := exists_max_image S id ⟨0,hz⟩
  obtain ⟨h1,h2⟩ := mem_filter.mp hh
  refine ⟨h,Nat.le_of_lt_succ (mem_range.mp h1),h2,?_⟩
  apply risk_avg
  intro i a _
  have h0 := (buffer_regular p (G:=G) (E:=E) hp hs ht).nn (a++u)
  rcases le_or_gt (risk p m (a++u) n) 0 with hlo|hhi
  · exact hlo.trans (mul_nonneg h0 (mul_nonneg (by linarith [(hazard_range s hs' h).2]) he))
  obtain ⟨j,hj,hj',hr⟩ := offset_witness p hp hs hc hs' he ht hE hb hu a n hhi
  have hle : j ≤ h := hmax j (mem_filter.mpr ⟨mem_range.mpr (by omega),hj'⟩)
  exact hr.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (hazard_anti hs' hle) _) he) h0)

end Observer
end

-- RHTransport.lean

/-! Compare the rounded ring directly to the target at each past.
This also accepts a general information tail bound for calibration. -/
noncomputable section
namespace Observer
open Finset Real
variable {A : Type} [Fintype A] [DecidableEq A] (p : A → ℝ)

def infoTail (n : ℕ) (L : ℝ) :=
  ∑ v ∈ words A n, if L < info p v then wordMass p v else 0

theorem cheb_tail (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    infoTail p n (n*entropy p + t) ≤ (n*variance p)/t^2 := by
  rw [infoTail, le_div_iff₀ (by positivity),sum_mul,← (moments p hp hs n).2]
  apply sum_le_sum
  intro v _
  split
  · rename_i h
    apply mul_le_mul_of_nonneg_left _ (wordMass_pos p hp v).le
    exact pow_le_pow_left₀ ht.le (by unfold deviation; linarith) _
  · rw [zero_mul]
    exact mul_nonneg (wordMass_pos p hp _).le (sq_nonneg _)

theorem transport_point {a b x y P δ L : ℝ} (ha : 0 < a) (hp : 0 < P)
    (hy : 0 ≤ y) (hd : 0 ≤ δ) (h1 : |b-a| ≤ δ*a)
    (h2 : |y-x| ≤ δ*a*exp (-L)) :
    max (b*P-y) 0 ≤ max (a*P-x) 0 + (2*δ*a)*P +
      a*(if L < -log P then P else 0) := by
  have hb := mul_le_mul_of_nonneg_right (abs_le.mp h1).2 hp.le
  have hd' : 0 ≤ δ*a*P := by positivity
  split
  · exact max_le (by linarith [le_max_right (a*P-x) 0])
      (by linarith [le_max_right (a*P-x) 0,mul_pos ha hp])
  · rename_i h
    have he : exp (-L) ≤ P := by
      rw [← log_le_log_iff (exp_pos _) hp,log_exp]
      linarith
    have hx := (abs_le.mp h2).1
    exact max_le (by linarith [le_max_left (a*P-x) 0,
      mul_le_mul_of_nonneg_left he (show 0 ≤ δ*a by positivity)])
      (by linarith [le_max_right (a*P-x) 0])

theorem transport (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    {m w : List A → ℝ} (hw : ∀ z, 0 ≤ w z) {n : ℕ} {u : List A} {δ e L D : ℝ}
    (ha : 0 < m u) (hd : 0 ≤ δ) (hd' : δ < 1) (he : 0 ≤ e) (he' : e ≤ 1)
    (h1 : |w u-m u| ≤ δ*m u) (h2 : ∀ v : List A, v.length = n →
      |w (u++v)-m (u++v)| ≤ δ*m u*exp (-L))
    (h3 : risk p m u n ≤ m u*D) (h4 : D + 3*δ + infoTail p n L ≤ e) :
    0 < w u ∧ risk p w u n ≤ w u*e := by
  have h := (abs_le.mp h1).1
  refine ⟨by nlinarith,?_⟩
  have ht := sum_le_sum (s:=words A n) (fun v hv => transport_point ha (wordMass_pos p hp v)
    (hw (u++v)) hd h1 (h2 v ((mem_words _ _).mp hv)))
  rw [sum_add_distrib,sum_add_distrib, ← mul_sum,word_total p hs,mul_one,← mul_sum] at ht
  apply ht.trans
  unfold risk debt at h3
  unfold infoTail info at h4
  have h5 := mul_le_mul_of_nonneg_left h4 ha.le
  have h6 := mul_le_mul_of_nonneg_right h he
  have h7 := mul_le_mul_of_nonneg_left he' (mul_nonneg hd ha.le)
  linarith only [h3,h5,h6,h7]

theorem fit_risk (hs : ∑ i, p i = 1) {m : List A → ℝ} (hm : consistent m)
    {r n : ℕ} {e : ℝ} :
    fits p m r n e ↔ ∀ u : List A, u.length = r → 0 < m u ∧ risk p m u n ≤ m u*e := by
  rw [fits_iff p hs m hm]
  simp only [risk_tv p m hm]
  constructor <;> intro h u hu <;> obtain ⟨ha,hb⟩ := h u hu <;> exact ⟨ha,by linarith⟩

omit [DecidableEq A] in
theorem entropy_nonneg (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) : 0 ≤ entropy p := by
  apply sum_nonneg
  intro i hi
  have h : p i ≤ 1 := (single_le_sum (fun j _ => (hp j).le) hi).trans hs.le
  exact mul_nonneg (hp i).le (neg_nonneg.mpr (log_nonpos (hp i).le h))

end Observer
end

-- RHBudget.lean

/-! The variable depth cancels *exactly* in the precision needed by
the rounding lemma. All logarithms in this module are natural. -/
noncomputable section
namespace Observer
open Real

def overhead (e : ℝ) := log 12 + log 10 + log 4 + log 2 - log e
def target (H c b e s : ℝ) (r n B : ℕ) :=
  n*H - r*log c + (b+1/2)*s + overhead e + 5*log (B+1)

theorem overhead_pos {e : ℝ} (he : 0 < e) (he' : e ≤ 1) : 0 < overhead e := by
  unfold overhead
  linarith [log_nonpos he.le he',log_pos (by norm_num : (1:ℝ)<12),
    log_pos (by norm_num : (1:ℝ)<10),log_pos (by norm_num : (1:ℝ)<4),
    log_pos (by norm_num : (1:ℝ)<2)]

theorem log_supplied {d c s : ℝ} {G B r h : ℕ} (hd : 0 < d) (hc : 0 < c)
    (hB : 0 < (B:ℝ)) (hh : h ≤ r) :
    log (supply G B r h d c s) =
      -log 2 - 2*log (G+1) - s/2 + r*log c - h*log (d*c) - log B := by
  unfold supply feeBase
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_div (by positivity) (by positivity),log_div (by positivity) (by positivity),
      log_one,log_mul (by positivity) (by positivity),log_pow,log_pow,
      log_mul (by positivity) (by positivity),log_exp,log_pow,Nat.cast_sub hh,
      log_mul hd.ne' hc.ne']
  push_cast
  ring

theorem log_delta {e s : ℝ} {h B : ℕ} (he : 0 < e) (hs : 1 ≤ s) (hh : h ≤ B) :
    log e - log 10 - log 4 - 2*log (B+1) ≤ log (e*hazard s h/10) := by
  have hs' : 0 < s := by linarith
  have h1 : s+h ≤ s*((B:ℝ)+1) := by
    have h' : (h:ℝ) ≤ B := by exact_mod_cast hh
    nlinarith [Nat.cast_nonneg (α:=ℝ) B]
  have h2 := log_le_log (by positivity) h1
  rw [log_mul hs'.ne' (by positivity)] at h2
  unfold hazard
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_div (by positivity) (by positivity), log_pow,log_div hs'.ne' (by positivity)]
  push_cast
  linarith

theorem precision {H d c b e s : ℝ} {G B r n k h : ℕ} (hd : 0 < d) (hc : 0 < c)
    (hb : b = -log (d*c)) (he : 0 < e) (hs : 1 ≤ s)
    (hg : G ≤ B) (hr : r ≤ B) (hB : 0 < B) (hh : h ≤ r) (hk : 0 < k)
    (hk' : target H c b e s r n B ≤ log k) :
    12/(k:ℝ) ≤ (e*hazard s h/10)*supply G B r h d c s *
      exp (-(n*H + b*(s+h))) := by
  have hB' : 0 < (B:ℝ) := by exact_mod_cast hB
  have hs' : 0 < s := by linarith
  have ha : 0 < supply G B r h d c s := by unfold supply feeBase; positivity
  have ht := (hazard_range s hs' h).1
  rw [← log_le_log_iff (by positivity) (by positivity),log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) ha.ne', log_exp,
    log_supplied hd hc hB' hh]
  have h1 : log ((G:ℝ)+1) ≤ log ((B:ℝ)+1) :=
    log_le_log (by positivity) (add_le_add (Nat.cast_le.mpr hg) le_rfl)
  have h2 : log (B:ℝ) ≤ log ((B:ℝ)+1) := log_le_log hB' (by linarith)
  unfold target overhead at hk'
  subst b
  linarith only [hk',h1,h2,log_delta he hs (hh.trans hr)]

theorem round_length {L : ℝ} (hl : 0 ≤ L) :
    ∃ k : ℕ, 0 < k ∧ L ≤ log k ∧ log k ≤ L + log 2 := by
  let k := ⌈exp L⌉₊
  have hk : exp L ≤ (k:ℝ) := Nat.le_ceil _
  have hp : 0 < (k:ℝ) := (exp_pos L).trans_le hk
  have h1 : (k:ℝ) ≤ exp L * 2 := by
    have hh : (k:ℝ) < exp L + 1 := Nat.ceil_lt_add_one (exp_pos L).le
    linarith [one_le_exp_iff.mpr hl]
  have lo := log_le_log (exp_pos L) hk
  have hi := log_le_log hp h1
  rw [log_exp] at lo
  rw [log_mul (exp_pos L).ne' (by norm_num),log_exp] at hi
  exact ⟨k,by exact_mod_cast hp,lo,hi⟩

end Observer
end

-- RHUpper.lean

/-! Finite nonuniform upper bound, including existence of the least length.
The buffer has length r+n. We allow one extra iid letter at the end to
make the starting position of the special region available even at r=0. -/
noncomputable section
namespace Observer
open Finset Real
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (p : A → ℝ)

omit [Nonempty A] in
theorem avg_nn {m : List A → ℝ} (hm : ∀ z, 0 ≤ m z) (B : ℕ) (u : List A) :
    0 ≤ avg m B u := by
  exact div_nonneg (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => hm _))) (Nat.cast_nonneg _)

variable {r n k G B : ℕ} {e c b s : ℝ}
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (he : 0 < e) (he' : e < 1) (hc : 0 < c)
    (hb : 0 < b) (hbc : b = -log ((Fintype.card A:ℝ)*c))

include hp hs he he' hc hb hbc

theorem pass_rounding (hs' : 1 ≤ s) (hv : 40*(n * variance p) ≤ e*s^2*b^2)
    (hB : 0 < B) (hg : G ≤ B) (hr : r ≤ B) (hk : 0 < k)
    (hk' : target (entropy p) c b e s r n B ≤ log k)
    (C : Circle A) (m : List A → ℝ)
    (hM : ∀ u : List A, u.length = r → ∃ h ≤ r,
      supply G B r h (Fintype.card A) c s ≤ m u ∧
      risk p m u n ≤ m u * ((1-hazard s h)*e))
    (err : ∀ v : List A, v.length = r ∨ v.length = r+n →
      |C.mass v - m v| < 12/(k:ℝ)) : fits p C.mass r n e := by
  rw [fit_risk p hs C.consis]
  intro u hu
  obtain ⟨h,hh,hm,hR⟩ := hM u hu
  have hd : 0 < (Fintype.card A:ℝ) := by positivity
  have hm0 : 0 < m u := lt_of_lt_of_le (by unfold supply feeBase; positivity) hm
  have hs0 : 0 < s := by linarith
  obtain ⟨ha,ha'⟩ := hazard_range s hs0 h
  let δ := e*hazard s h/10
  let t := b*(s+h)
  let L := n * entropy p + t
  have ht : 0 < t := by unfold t; positivity
  have hL : 0 ≤ L := add_nonneg (mul_nonneg (Nat.cast_nonneg _) (entropy_nonneg p hp hs)) ht.le
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ < 1 := by unfold δ; nlinarith
  have heq : 12/(k:ℝ) ≤ δ*m u*exp (-L) := by
    have hprec := precision hd hc hbc he hs' hg hr hB hh hk hk'
    exact hprec.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm hδ.le) (exp_pos _).le)
  have h1 : |C.mass u-m u| ≤ δ*m u :=
    (err _ (Or.inl hu)).le.trans (heq.trans (mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (neg_nonpos.mpr hL))))
  apply transport p hp hs C.nonneg hm0 hδ.le hδ' he.le he'.le h1
    (fun v hvl => (err (u++v) (Or.inr (by simp [hu,hvl]))).le.trans heq) hR
  have htail : infoTail p n L ≤ δ :=
    (cheb_tail p hp hs n ht).trans (tail_budget hv hs0 hb h)
  unfold δ at *
  linarith [mul_pos he ha]

theorem upper_finite (hc' : c ≤ 1) (hcap : (Fintype.card A:ℝ)*c ≤ 1)
    (pass : ∀ j, F p c j 1 1 ≤ 1+e) (r n : ℕ)
    (hs' : 1 ≤ s) (hv : 40*(n * variance p) ≤ e*s^2*b^2) :
    Nfree p r n e ∈ lengths p r n e ∧
    log (Nfree p r n e) ≤ n*entropy p - r*log c + (b+1/2)*s + overhead e +
      2*log 2 + 6*log ((r:ℝ)+n+r+2) := by
  let G := r+n
  let B := G+r+1
  have hb' : G < B := by unfold B; omega
  have hB : 0 < B := by omega
  have hs0 : 0 < s := by linarith
  obtain ⟨T,hT⟩ := attain p c (fun i => (hp i).le) hs hc.le hcap r
    (y:=1) (q:=1) zero_le_one le_rfl
  obtain ⟨Q,hQ,_⟩ := copy_tree p hp hs hc hs0 he.le pass zero_le_one le_rfl hT
  obtain ⟨E,hE,hm,hf⟩ := retain p hs G
  have hgate : Retained p G E := ⟨hE,hm,hf⟩
  let m := buffer p G E Q
  have hreg : Regular p m (G+r) := buffer_regular p hp hs hQ
  have hreg' : Regular p m B := ⟨hreg.nn,hreg.consis,fun z hz =>
    hreg.fresh z (by unfold B at hz; omega)⟩
  have htar : 0 ≤ target (entropy p) c b e s r n B := by
    have h1 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (entropy_nonneg p hp hs)
    have h2 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) r) (log_nonpos hc.le hc')
    unfold target
    linarith [mul_pos hb hs0, overhead_pos he he'.le,log_nonneg (show 1 ≤ (B:ℝ)+1 by simp)]
  obtain ⟨k,hk,lo,hi⟩ := round_length htar
  obtain ⟨C,hsize,herr⟩ := build_approx m p hB hb'.le (r:=r) (n:=n) le_rfl
    hreg' (fun _ hx => buffer_early p hQ.root hx) k hk
  have hC := pass_rounding p hp hs he he' hc hb hbc hs' hv hB hb'.le
    (show r ≤ B by unfold B; omega) hk lo C (avg m B)
    (fun _ h => sees p hp hs hc hs0 he.le hQ hgate hb' h n) herr
  have hmin := minimum p (r:=r) (n:=n) (e:=e) ⟨_,C,rfl,hC⟩
  refine ⟨hmin,?_⟩
  obtain ⟨D,hD,_⟩ := hmin
  have hp' : 0 < (Nfree p r n e:ℝ) := by rw [← hD]; exact_mod_cast D.positive
  apply le_trans (log_le_log hp' (Nat.cast_le.mpr (Nfree_le p (C:=C) hC)))
  rw [hsize,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  have h1 : log (B:ℝ) ≤ log ((B:ℝ)+1) := log_le_log (by positivity) (by linarith)
  have eq : (r:ℝ)+n+r+2 = (B:ℝ)+1 := by unfold B G; push_cast; ring
  rw [eq]
  unfold target at hi
  linarith

end Observer
end

-- RHRate.lean

/-! Quantifiers for the square-root remainder. No external limit law
is needed for either inequality of Theorem 1. -/
noncomputable section
namespace Observer
open Finset Real

theorem log_growth {R : ℝ} {r n : ℕ} (hR : 0 ≤ R) (hn : 1 ≤ (n:ℝ)) (hr : (r:ℝ) ≤ R*n) :
    log ((r:ℝ)+n+r+2) ≤ 2*√(2*R+3)*√(n:ℝ) := by
  have ha : 0 < (r:ℝ)+n+r+2 := by positivity
  have hx := log_le_sub_one_of_pos (sqrt_pos_of_pos ha)
  rw [log_sqrt ha.le] at hx
  have hi := sqrt_le_sqrt (show (r:ℝ)+n+r+2 ≤ (2*R+3)*n by linarith)
  rw [sqrt_mul (by positivity)] at hi
  linarith

theorem scale_choice {e b V : ℝ} (he : 0 < e) (hb : 0 < b) (hv : 0 ≤ V) :
    ∃ K : ℝ, 1 ≤ K ∧ 40*V ≤ e*K^2*b^2 := by
  obtain ⟨k,hk,h⟩ := variance_scale (show 0 < e*b^2 by positivity) (show 0 ≤ 40*V by positivity)
  refine ⟨k+1,by linarith,?_⟩
  have h1 : k^2 ≤ (k+1)^2 := by nlinarith
  linarith only [h,mul_le_mul_of_nonneg_left h1 (show 0 ≤ e*b^2 by positivity)]

variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (p : A → ℝ)

theorem rate_nats (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) {e c : ℝ}
    (he : 0 < e) (he' : e < 1) (hc : 0 < c) (hc' : c ≤ 1/2)
    (hcap : (Fintype.card A:ℝ)*c < 1) (hlub : IsLUB (allGains p c) e)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ D : ℝ, 0 < D ∧ ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ (r : ℕ), (r:ℝ) ≤ R*n →
      Nfree p r n e ∈ lengths p r n e ∧
      |log (Nfree p r n e) - (n*entropy p - r*log c)| ≤ D*√(n:ℝ) := by
  let b := -log ((Fintype.card A:ℝ)*c)
  have hb : 0 < b := neg_pos.mpr (log_neg (by positivity) hcap)
  have pass (j : ℕ) : F p c j 1 1 ≤ 1+e := by
    have h : F p c j 1 1 - 1 ≤ e := ((stopping_lub p c hs e).mp hlub).1 ⟨j,rfl⟩
    linarith
  obtain ⟨K,hk,hv⟩ := scale_choice he hb (variance_nonneg p hp)
  obtain ⟨D,hD,n₀,lo⟩ := lower_all p hp hs he he' hc hc' hcap hlub R hR
  let U := (b+1/2)*K + overhead e + 2*log 2 + 12*√(2*R+3)
  refine ⟨max D U,hD.trans_le (le_max_left _ _),n₀+1,?_⟩
  intro n hn r hr
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hx := (sqrt_depth n hn').2.2
  have h1 : 1 ≤ K*√(n:ℝ) := one_le_mul_of_one_le_of_one_le hk hx
  have h2 : 40*(n * variance p) ≤ e*(K*√(n:ℝ))^2*b^2 := by
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg n)]
    linarith only [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α:=ℝ) n)]
  obtain ⟨hmin,hi⟩ := upper_finite p hp hs he he' hc hb rfl (by linarith)
    hcap.le pass r n h1 h2
  refine ⟨hmin,abs_le.mpr ⟨?_,?_⟩⟩
  · obtain ⟨C,eq,ok⟩ := hmin
    have hl := lo n (by omega) r hr C ok
    rw [eq] at hl
    linarith only [hl,mul_le_mul_of_nonneg_right (le_max_left D U) (sqrt_nonneg (n:ℝ))]
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right D U) (sqrt_nonneg (n:ℝ)))
    have h0 : 0 ≤ overhead e + 2*log 2 := by
      linarith [overhead_pos he he'.le, log_pos (by norm_num : (1:ℝ)<2)]
    unfold U
    linarith only [hi,log_growth hR hn' hr,mul_le_mul_of_nonneg_left hx h0]

def bits := ∑ i, p i * (-logb 2 (p i))

omit [DecidableEq A] [Nonempty A] in
theorem bits_eq : bits p = entropy p / log 2 := by
  simp only [bits, entropy, Real.logb, sum_div, neg_div, mul_div_assoc]

omit [DecidableEq A] [Nonempty A] in
theorem convert_bits (r n N : ℕ) (c D : ℝ)
    (h : |log N - (n*entropy p - r*log c)| ≤ D*√(n:ℝ)) :
    |logb 2 N - (n*bits p + r*logb 2 (1/c))| ≤ D/log 2 * √(n:ℝ) := by
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  rw [bits_eq,one_div,logb_inv]
  have he : logb 2 N - (n*(entropy p/log 2) + r*(-logb 2 c)) =
      (log N - (n*entropy p - r*log c))/log 2 := by unfold logb; ring
  rw [he, abs_div,abs_of_pos hl,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h hl.le

end Observer
end

-- RHTheorem1.lean

/-! Theorem 1 for nonuniform input, with the literal constrained minimum
and the supremum over finite prefix-free word sets. The uniform case is
theorem1_uniform and uniform_floor in RHUniform. -/
noncomputable section
namespace Observer
open Finset Real
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (p : A → ℝ)

omit [DecidableEq A] [Nonempty A] in
theorem root_maximum (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    {e c b : ℝ} (he : 0 < e) (hc : 0 < c) (hcb : c ≤ b)
    (hlub : IsLUB (allGains p c) e) :
    IsGreatest {x : ℝ | 0 ≤ x ∧ x ≤ b ∧ ∀ z ∈ allGains p x, z ≤ e} c := by
  refine ⟨⟨hc.le,hcb,fun _ hz => hlub.1 hz⟩,?_⟩
  intro x hx
  obtain ⟨hx0,_,h⟩ := hx
  by_contra! hlt
  have hx' := hc.trans hlt
  have ht : c/x < 1 := (div_lt_one hx').mpr hlt
  have he' : e ≤ c/x * e := by
    apply ((stopping_lub p c hs e).mp hlub).2
    rintro _ ⟨n,rfl⟩
    have hm := margin p x (fun i => (hp i).le) hs hx0 (c/x) (by positivity) ht.le n
    rw [div_mul_cancel₀ _ hx'.ne'] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left
      (h _ (Set.mem_iUnion.mpr ⟨n,(stopping_formula p x hs n 1 1).1⟩)) (by positivity))
  exact (not_lt_of_ge he') (mul_lt_of_lt_one_left he ht)

omit [DecidableEq A] in
theorem rarest (hs : ∑ i, p i = 1) :
    ∃ i, (∀ j, p i ≤ p j) ∧ p i ≤ 1/(Fintype.card A:ℝ) := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ p univ_nonempty
  refine ⟨i,fun j => hi _ (mem_univ j),?_⟩
  rw [le_div_iff₀ (by positivity),mul_comm,← hs]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum hi

theorem theorem1_nonuniform (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hd : 2 ≤ Fintype.card A) (hne : ∃ i, p i ≠ 1/(Fintype.card A:ℝ))
    {e : ℝ} (he : 0 < e) (he' : e < 1) :
    ∃ c : ℝ, (∃ i, (∀ j, p i ≤ p j) ∧ p i < c) ∧ c < 1/(Fintype.card A:ℝ) ∧
      IsGreatest {x : ℝ | 0 ≤ x ∧ x ≤ 1/(Fintype.card A:ℝ) ∧
        ∀ z ∈ allGains p x, z ≤ e} c ∧ IsLUB (allGains p c) e ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1/(Fintype.card A:ℝ) → IsLUB (allGains p x) e → x = c) ∧
      ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ,
        ∀ n : ℕ, n₀ ≤ n → ∀ r : ℕ, (r:ℝ) ≤ R*n →
          Nfree p r n e ∈ lengths p r n e ∧
          |logb 2 (Nfree p r n e) - (n*bits p + r*logb 2 (1/c))| ≤ K*√(n:ℝ) := by
  have hd' : 0 < (Fintype.card A:ℝ) := by positivity
  obtain ⟨i,hi,hb⟩ := rarest p hs
  obtain ⟨c,hc,hc',hl,hu⟩ := unique_stopping_floor p (fun i => (hp i).le) hs (p i)
    (1/(Fintype.card A:ℝ)) e (by positivity) (mul_div_cancel₀ _ hd'.ne') hne
    (hp i) hb hi he he'
  have hc0 := (hp i).trans hc
  have hc1 : c ≤ 1/2 := hc'.le.trans
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd))
  have cap : (Fintype.card A:ℝ)*c < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hd').mp hc'
  refine ⟨c,⟨i,hi,hc⟩,hc',root_maximum p hp hs he hc0 hc'.le hl,hl,hu,?_⟩
  intro R hR
  obtain ⟨D,hD,n₀,h⟩ := rate_nats p hp hs he he' hc0 hc1 cap hl R hR
  refine ⟨D/log 2,div_pos hD (log_pos (by norm_num)),n₀,?_⟩
  intro n hn r hr
  exact ⟨(h n hn r hr).1,convert_bits p r n _ c D (h n hn r hr).2⟩

end Observer
end

-- RHStein.lean

/-! The finite Stein identity for a centred alphabet. A uniform
first-order Taylor estimate suffices. -/
noncomputable section
namespace Observer.Normal
open Real Finset
variable {A : Type} [Fintype A] [DecidableEq A] (p X : A → ℝ)

def total : List A → ℝ
  | [] => 0
  | a::v => X a + total v

def mean (n : ℕ) (f : ℝ → ℝ) := ∑ v ∈ words A n, wordMass p v * f (total X v)

theorem recur (n : ℕ) (f : ℝ → ℝ) :
    mean p X (n+1) f = ∑ i, p i * mean p X n (fun x => f (X i+x)) := by
  unfold mean
  rw [word_split]
  simp only [wordMass,total,mul_sum,mul_assoc]

theorem recur' (n : ℕ) (f : ℝ → ℝ) :
    mean p X (n+1) f = mean p X n (fun x => ∑ i, p i * f (X i+x)) := by
  rw [recur]
  simp only [mean,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro i _
  ring

theorem leave_one (n : ℕ) (f : ℝ → ℝ) :
    mean p X (n+1) (fun x => x*f x) =
      ((n:ℝ)+1) * ∑ i, p i*X i * mean p X n (fun x => f (X i+x)) := by
  induction n generalizing f with
  | zero =>
    rw [recur]
    simp [mean,words,total,wordMass,mul_assoc]
  | succ n ih =>
    have row (i : A) : mean p X (n+1) (fun x => (X i+x)*f (X i+x)) =
        X i * mean p X (n+1) (fun x => f (X i+x)) +
        mean p X (n+1) (fun x => x * f (X i+x)) := by
      simp only [mean,add_mul,mul_add,sum_add_distrib,mul_sum]
      congr 1
      apply sum_congr rfl
      intro v _
      ring
    have eq : (∑ i, p i * mean p X (n+1) (fun x => x * f (X i+x))) =
        ((n:ℝ)+1) * ∑ j, p j * X j * mean p X (n+1) (fun x => f (X j+x)) := by
      have hh (i : A) := ih (fun x => f (X i+x))
      simp only [hh, show ∀ j, mean p X (n+1) (fun x => f (X j+x)) =
        ∑ i, p i * mean p X n (fun x => f (X j+(X i+x))) from fun j => recur p X _ _,
        mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      simp only [add_left_comm (X j) (X i)]
      ring
    rw [recur]
    simp only [row,mul_add,sum_add_distrib,eq,← mul_assoc]
    push_cast
    ring

theorem stein_identity (n : ℕ) (f g : ℝ → ℝ) {t : ℝ} (ht : ((n:ℝ)+1)*t^2=1)
    (hp : ∑ i, p i = 1) (hc : ∑ i, p i*X i = 0) (hv : ∑ i, p i*X i^2 = 1) :
    mean p X (n+1) (fun x => g (t*x) - t*x*f (t*x)) =
      mean p X n (fun x => ∑ i, p i * (g (t*(X i+x))-g (t*x)
      - (X i/t)*(f (t*(X i+x)) - f (t*x) - t*X i*g (t*x)))) := by
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht
  have hs : ((n:ℝ)+1)*t = 1/t := by rw [eq_div_iff ht0]; linarith
  have eq (x : ℝ) :
      (∑ i, p i * (g (t*(X i+x))-g (t*x)
      - (X i/t)*(f (t*(X i+x)) - f (t*x) - t*X i*g (t*x)))) =
      (∑ i, p i * g (t*(X i+x))) -
      (1/t)*(∑ i, p i*X i * f (t*(X i+x))) := by
    have one (i : A) : p i * (g (t*(X i+x))-g (t*x)
        - (X i/t)*(f (t*(X i+x)) - f (t*x) - t*X i*g (t*x))) =
        p i*g (t*(X i+x)) - (1/t)*(p i*X i * f (t*(X i+x))) +
        (p i*X i)*(f (t*x)/t) + (p i*X i^2)*g (t*x) - p i*g (t*x) := by
      field_simp
      ring
    simp only [one,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,hc,hv,hp]
    ring
  have e (j : ℕ) (f₁ f₂ : ℝ → ℝ) (a : ℝ) :
      mean p X j (fun x => f₁ x - a*f₂ x) = mean p X j f₁ - a*mean p X j f₂ := by
    simp only [mean,mul_sub,sum_sub_distrib,mul_sum]
    congr 1
    apply sum_congr rfl
    intro v _
    ring
  have l := leave_one p X n (fun x => f (t*x))
  have er : mean p X n (fun x => ∑ i, p i*X i*f (t*(X i+x))) =
      ∑ i, p i*X i*mean p X n (fun x => f (t*(X i+x))) := by
    simp only [mean,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro v _
    ring
  simp only [eq]
  simp only [mul_assoc t]
  rw [e,e,l,er,← recur' p X n (fun x => g (t*x))]
  rw [← mul_assoc,mul_comm t ((n:ℝ)+1),hs]

end Observer.Normal
end

-- RHSteinError.lean

noncomputable section
namespace Observer.Normal
open Real Finset Filter
variable {A : Type} [Fintype A] [DecidableEq A] (p X : A → ℝ)

def firstOrder (f g : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x d : ℝ, |d| < δ →
    |g (x+d) - g x| ≤ ε ∧ |f (x+d) - f x - d*g x| ≤ |d| * ε

theorem mean_bound (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (n : ℕ)
    (f : ℝ → ℝ) {C : ℝ} (hf : ∀ x, |f x| ≤ C) : |mean p X n f| ≤ C := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ v ∈ words A n, wordMass p v * C := by
      apply sum_le_sum
      intro v _
      rw [abs_mul, abs_of_pos (wordMass_pos p hp _)]
      exact mul_le_mul_of_nonneg_left (hf _) (wordMass_pos p hp _).le
    _ = C := by rw [← sum_mul,word_total p hs,one_mul]

theorem stein_error (f g : ℝ → ℝ) (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hc : ∑ i, p i*X i = 0) (hv : ∑ i, p i*X i^2 = 1) (n : ℕ)
    {t ε δ : ℝ} (ht : ((n:ℝ)+1)*t^2 = 1) (hd : ∀ i, |t*X i| < δ)
    (hf : ∀ x d : ℝ, |d| < δ →
      |g (x+d) - g x| ≤ ε ∧ |f (x+d) - f x - d*g x| ≤ |d| * ε) :
    |mean p X (n+1) (fun x => g (t*x)-t*x*f (t*x))| ≤ 2*ε := by
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht
  rw [stein_identity p X n f g ht hs hc hv]
  apply mean_bound p X hp hs n
  intro x
  apply le_trans (abs_sum_le_sum_abs _ _)
  have h (i : A) :
      |p i * (g (t*(X i+x))-g (t*x) -
        X i/t*(f (t*(X i+x))-f (t*x)-t*X i*g (t*x)))| ≤
        p i*ε + (p i*X i^2)*ε := by
    obtain ⟨h1,h2⟩ := hf (t*x) (t*X i) (hd i)
    rw [mul_add,add_comm (t*X i),abs_mul,abs_of_pos (hp i)]
    apply le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (hp i).le)
    rw [abs_mul]
    have hh := mul_le_mul_of_nonneg_left
      (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg (X i/t)))) (hp i).le
    apply hh.trans_eq
    have eq : |X i/t| * |t*X i| = X i^2 := by
      rw [← abs_mul,← mul_assoc,div_mul_cancel₀ _ ht0, ← sq,abs_of_nonneg (sq_nonneg _)]
    rw [← mul_assoc (|X i/t|) (|t*X i|) ε,eq]
    ring
  apply le_trans (sum_le_sum (s:=univ) (fun i _ => h i))
  rw [sum_add_distrib,← sum_mul,← sum_mul,hs,hv]
  linarith

def normMean (n : ℕ) (f : ℝ → ℝ) := mean p X n (fun x => f ((√(n:ℝ))⁻¹*x))

theorem stein_limit (f g : ℝ → ℝ) (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hc : ∑ i, p i*X i = 0) (hv : ∑ i, p i*X i^2 = 1) (hf : firstOrder f g) :
    Tendsto (fun n => normMean p X n (fun x => g x-x*f x)) atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,ht⟩ := hf (ε/3) (by positivity)
  have hsmall (i : A) : ∀ᶠ n : ℕ in atTop, |(√(n:ℝ))⁻¹ * X i| < δ := by
    obtain ⟨m,hm⟩ := exists_nat_ge ((|X i|/δ+1)^2)
    filter_upwards [eventually_ge_atTop m] with n hn
    have he : |X i|/δ+1 ≤ √(n:ℝ) :=
      le_sqrt_of_sq_le (hm.trans (Nat.cast_le.mpr hn))
    have hx : 0 < √(n:ℝ) := by linarith [div_nonneg (abs_nonneg (X i)) hδ.le]
    rw [abs_mul,abs_of_pos (inv_pos.mpr hx),inv_mul_eq_div,div_lt_iff₀ hx,mul_comm δ]
    exact (div_lt_iff₀ hδ).mp (by linarith)
  filter_upwards [eventually_all.mpr hsmall, eventually_ge_atTop 1] with n hn h1
  cases n with
  | zero => omega
  | succ n =>
    have he : ((n:ℝ)+1)*((√((n+1:ℕ):ℝ))⁻¹)^2 = 1 := by
      rw [inv_pow,sq_sqrt (Nat.cast_nonneg _),Nat.cast_succ,mul_inv_cancel₀ (by positivity)]
    have hb := stein_error p X f g hp hs hc hv n he hn ht
    rw [Real.dist_eq,sub_zero]
    exact hb.trans_lt (by linarith)

end Observer.Normal
end

-- RHNormalTest.lean

/-! Stein's equation for continuous compactly supported functions with
zero Gaussian integral. All Taylor estimates use only the first derivative. -/
noncomputable section
namespace Observer.Normal
open Real Set Filter intervalIntegral
open MeasureTheory (volume)

theorem compact_uc {g : ℝ → ℝ} {l r : ℝ} (hg : Continuous g)
    (h0 : ∀ t, t ≤ l ∨ r ≤ t → g t = 0) :
    UniformContinuous g := by
  have hc := isCompact_Icc (a:=l-1) (b:=r+1) |>.uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hc ε hε
  refine ⟨min 1 δ,by positivity,?_⟩
  intro x y hxy
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hxy
  by_cases h : x ∈ Icc (l-1) (r+1) ∧ y ∈ Icc (l-1) (r+1)
  · exact hd x h.1 y h.2 h2
  rw [Real.dist_eq,abs_lt] at h1
  simp only [mem_Icc] at h
  have hx : x ≤ l ∨ r ≤ x := by
    apply Classical.byContradiction
    intro H
    push_neg at H
    apply h
    constructor <;> constructor <;> linarith
  have hy : y ≤ l ∨ r ≤ y := by
    apply Classical.byContradiction
    intro H
    push_neg at H
    apply h
    constructor <;> constructor <;> linarith
  rw [h0 x hx,h0 y hy,dist_self]
  exact hε

theorem order_one {f g : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) (hu : UniformContinuous g) : firstOrder f g := by
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  refine ⟨δ,hδ,?_⟩
  intro x d h
  have close (y : ℝ) (hy : |y-x| ≤ |d|) : |g y - g x| ≤ ε := by
    rw [← Real.dist_eq] at hy ⊢
    exact (hd (hy.trans_lt h)).le
  refine ⟨close _ (by simp),?_⟩
  have eq : (∫ y in x..x+d, g y - g x) = f (x+d)-f x-d*g x := by
    rw [integral_sub (hg.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      integral_eq_sub_of_hasDerivAt (fun y _ => hf y) (hg.intervalIntegrable _ _),
      integral_const,smul_eq_mul,add_sub_cancel_left]
  rw [← eq,← Real.norm_eq_abs,mul_comm]
  have he : |x+d-x| = |d| := by simp
  apply le_trans _ (congrArg (ε*·) he).le
  apply norm_integral_le_of_norm_le_const
  intro y hy
  rw [Real.norm_eq_abs]
  apply close
  change min x (x+d) < y ∧ y ≤ max x (x+d) at hy
  rcases le_total x (x+d) with h'|h'
  · rw [min_eq_left h',max_eq_right h'] at hy
    rw [abs_le]
    constructor <;> linarith [le_abs_self d,abs_nonneg d]
  · rw [min_eq_right h',max_eq_left h'] at hy
    rw [abs_le]
    constructor <;> linarith [neg_le_abs d,abs_nonneg d]

def density (x : ℝ) := exp (-(x^2)/2)

theorem density_pos (x : ℝ) : 0 < density x := exp_pos _

theorem density_cont : Continuous density := by
  unfold density
  fun_prop

def primitive (a : ℝ) (h : ℝ → ℝ) (x : ℝ) := ∫ t in a..x, h t

theorem primitive_deriv {h : ℝ → ℝ} (hh : Continuous h) (a x : ℝ) :
    HasDerivAt (primitive a h) (h x) x :=
  integral_hasDerivAt_right (hh.intervalIntegrable _ _)
    hh.aestronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt

theorem primitive_zero {h : ℝ → ℝ} {l r : ℝ} (hh : Continuous h)
    (h0 : ∀ t, t ≤ l ∨ r ≤ t → h t = 0) (hz : primitive l h r = 0)
    (x : ℝ) (hx : x ≤ l ∨ r ≤ x) : primitive l h x = 0 := by
  unfold primitive at *
  rcases hx with hx|hx
  · have eq : EqOn h (fun _ => 0) (uIcc l x) := by
      rw [uIcc_of_ge hx]
      exact fun y hy => h0 y (Or.inl hy.2)
    rw [integral_congr eq,integral_zero]
  · have eq : EqOn h (fun _ => 0) (uIcc r x) := by
      rw [uIcc_of_le hx]
      exact fun y hy => h0 y (Or.inr hy.1)
    rw [← integral_add_adjacent_intervals (hh.intervalIntegrable l r) (hh.intervalIntegrable r x),
      hz,integral_congr eq,integral_zero,add_zero]

theorem stein_solution {h : ℝ → ℝ} {l r : ℝ} (hh : Continuous h)
    (h0 : ∀ t, t ≤ l ∨ r ≤ t → h t = 0)
    (hz : (∫ t in l..r, h t * density t) = 0) :
    ∃ f g, firstOrder f g ∧ ∀ t : ℝ, g t - t*f t = h t := by
  let q (x : ℝ) := h x * density x
  let F (x : ℝ) := primitive l q x * exp (x^2/2)
  let g (x : ℝ) := h x + x*F x
  have hq : Continuous q := hh.mul density_cont
  have hd (x : ℝ) : HasDerivAt F (g x) x := by
    have hc : HasDerivAt (fun t : ℝ => exp (t^2/2)) (x*exp (x^2/2)) x := by
      have H := (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const (2:ℝ)).exp
      simp only [← sq] at H
      convert H using 1
      ring
    have he : density x * exp (x^2/2) = 1 := by
      rw [density,← exp_add,show -(x^2)/2+x^2/2 = 0 by ring, exp_zero]
    convert (primitive_deriv hq l x).mul hc using 1
    change h x + x * (primitive l q x * exp (x^2/2)) =
      h x * density x * exp (x^2/2) + primitive l q x * (x*exp (x^2/2))
    rw [mul_assoc (h x),he]
    ring
  have hg : Continuous g :=
    hh.add (continuous_id.mul (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt))
  have he : ∀ t, t ≤ l ∨ r ≤ t → g t = 0 := by
    intro t ht
    have eq := primitive_zero hq (fun y hy => by simp [q,h0 y hy]) hz t ht
    simp [g,F,h0 t ht,eq]
  exact ⟨F,g,order_one hd hg (compact_uc hg he), fun t => by unfold g; ring⟩

end Observer.Normal
end

-- RHPhi.lean

/-! The standard normal distribution function. Normalising the primitive
of exp(-x²/2) by its total increase avoids a separate Gaussian integral
evaluation. No normal approximation or quantile is supplied as input. -/
noncomputable section
namespace Observer.Normal
open Real Set Filter intervalIntegral
open MeasureTheory (volume)

def area := primitive 0 density
def botArea := sInf (Set.range area)
def topArea := sSup (Set.range area)
def normArea := topArea - botArea
def Phi (x : ℝ) := (area x - botArea) / normArea

theorem area_diff (x y : ℝ) : (∫ t in x..y, density t) = area y - area x := by
  unfold area primitive
  have h := integral_add_adjacent_intervals (density_cont.intervalIntegrable 0 x (μ:=volume))
    (density_cont.intervalIntegrable x y)
  linarith

theorem area_cont : Continuous area :=
  continuous_iff_continuousAt.mpr fun x => (primitive_deriv density_cont 0 x).continuousAt

theorem area_mono : StrictMono area := by
  intro x y h
  rw [← sub_pos, ← area_diff]
  exact intervalIntegral.integral_pos h density_cont.continuousOn
    (fun t _ => (density_pos t).le) ⟨x,⟨le_rfl,h.le⟩,density_pos _⟩

theorem area_zero : area 0 = 0 := by simp [area,primitive]

theorem upper_bdd : BddAbove (Set.range area) := by
  refine ⟨exp (1/2),?_⟩
  rintro _ ⟨y,rfl⟩
  rcases le_total y 0 with h|h
  · exact (area_mono.monotone h).trans (area_zero.le.trans (exp_pos _).le)
  have hc : Continuous (fun x : ℝ => exp (1/2-x)) := by fun_prop
  have h1 (x : ℝ) (_ : x ∈ Icc 0 y) : density x ≤ exp (1/2-x) := by
    unfold density
    rw [Real.exp_le_exp]
    nlinarith [sq_nonneg (x-1)]
  have h2 (x : ℝ) : HasDerivAt (fun t : ℝ => -exp (1/2-t)) (exp (1/2-x)) x := by
    convert ((((hasDerivAt_id' x).const_sub (1/2:ℝ)).exp).neg) using 1
    ring
  have hh := integral_mono_on h (density_cont.intervalIntegrable 0 y (μ:=volume))
    (hc.intervalIntegrable 0 y) h1
  rw [area_diff,area_zero,integral_eq_sub_of_hasDerivAt (fun t _ => h2 t)
    (hc.intervalIntegrable 0 y),sub_zero] at hh
  linarith [exp_pos (1/2-y)]

theorem lower_bdd : BddBelow (Set.range area) := by
  refine ⟨-exp (1/2),?_⟩
  rintro _ ⟨y,rfl⟩
  rcases le_total 0 y with h|h
  · exact (neg_nonpos.mpr (exp_pos _).le).trans (area_zero.ge.trans (area_mono.monotone h))
  have hc : Continuous (fun x : ℝ => exp (1/2+x)) := by fun_prop
  have h1 (x : ℝ) (_ : x ∈ Icc y 0) : density x ≤ exp (1/2+x) := by
    unfold density
    rw [Real.exp_le_exp]
    nlinarith [sq_nonneg (x+1)]
  have h2 (x : ℝ) : HasDerivAt (fun t : ℝ => exp (1/2+t)) (exp (1/2+x)) x := by
    convert ((hasDerivAt_id' x).const_add (1/2:ℝ)).exp using 1
    ring
  have hh := integral_mono_on h (density_cont.intervalIntegrable y 0 (μ:=volume))
    (hc.intervalIntegrable y 0) h1
  rw [area_diff,area_zero,integral_eq_sub_of_hasDerivAt (fun t _ => h2 t)
    (hc.intervalIntegrable y 0),add_zero] at hh
  linarith [exp_pos (1/2+y)]

theorem bot_lt (x : ℝ) : botArea < area x :=
  lt_of_le_of_lt (csInf_le lower_bdd (Set.mem_range_self (x-1))) (area_mono (by linarith))

theorem lt_top (x : ℝ) : area x < topArea :=
  lt_of_lt_of_le (area_mono (show x < x+1 by linarith))
    (le_csSup upper_bdd (Set.mem_range_self _))

theorem norm_pos : 0 < normArea := sub_pos.mpr ((bot_lt 0).trans (lt_top 0))

theorem phi_strict : StrictMono Phi :=
  fun _ _ h => div_lt_div_of_pos_right (sub_lt_sub_right (area_mono h) _) norm_pos

theorem phi_bounds (x : ℝ) : 0 < Phi x ∧ Phi x < 1 :=
  ⟨div_pos (sub_pos.mpr (bot_lt x)) norm_pos,
    (div_lt_one norm_pos).mpr (sub_lt_sub_right (lt_top x) _)⟩

theorem phi_cont : Continuous Phi :=
  (area_cont.sub continuous_const).div_const normArea

theorem phi_left {a : ℝ} (ha : 0 < a) : ∃ x, Phi x < a := by
  by_contra! h
  have hh : a*normArea+botArea ≤ botArea := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    exact le_sub_iff_add_le.mp ((le_div_iff₀ norm_pos).mp (h x))
  linarith [mul_pos ha norm_pos]

theorem phi_right {a : ℝ} (ha : a < 1) : ∃ x, a < Phi x := by
  by_contra! h
  have hh : topArea ≤ a*normArea+botArea := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    exact sub_le_iff_le_add.mp ((div_le_iff₀ norm_pos).mp (h x))
  have hn := mul_lt_mul_of_pos_right ha norm_pos
  unfold normArea at *
  linarith

theorem quantile {e : ℝ} (he : 0 < e) (he' : e < 1) : ∃! z : ℝ, Phi z = 1-e := by
  obtain ⟨l,hl⟩ := phi_left (show 0 < 1-e by linarith)
  obtain ⟨r,hr⟩ := phi_right (show 1-e < 1 by linarith)
  have h := phi_strict.lt_iff_lt.mp (hl.trans hr)
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc h.le phi_cont.continuousOn
    (show 1-e ∈ Icc (Phi l) (Phi r) from ⟨hl.le,hr.le⟩)
  exact ⟨z,hz,fun y hy => phi_strict.injective (hy.trans hz.symm)⟩

theorem area_probability (l r : ℝ) :
    (Phi r-Phi l)*normArea = ∫ t in l..r, density t := by
  rw [area_diff,Phi,Phi,← sub_div,div_mul_cancel₀ _ norm_pos.ne']
  ring

end Observer.Normal
end

-- RHProbe.lean

/-! Gaussian comparison using two cutoffs. The inner one bounds an
interval from below. The outer one accounts for at least 1 - 1/M² of
the discrete mass by the variance identity. -/
noncomputable section
namespace Observer.Normal
open Real Set Filter intervalIntegral
open MeasureTheory (volume)

def tent (l a b r : ℝ) (t : ℝ) :=
  max 0 (min 1 (min ((t-l)/(a-l)) ((r-t)/(r-b))))

theorem tent_cont (l a b r : ℝ) : Continuous (tent l a b r) := by
  unfold tent
  fun_prop

theorem tent_range (l a b r t : ℝ) : 0 ≤ tent l a b r t ∧ tent l a b r t ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem tent_out {l a b r : ℝ} (ha : l < a) (hb : b < r) (t : ℝ)
    (ht : t ≤ l ∨ r ≤ t) : tent l a b r t = 0 := by
  unfold tent
  apply max_eq_left
  apply le_trans (min_le_right _ _)
  rcases ht with h|h
  · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem tent_in {l a b r : ℝ} (ha : l < a) (hb : b < r) {t : ℝ}
    (ht : t ∈ Icc a b) : tent l a b r t = 1 := by
  obtain ⟨h1,h2⟩ := ht
  have h3 : 1 ≤ (t-l)/(a-l) := (one_le_div (by linarith)).mpr (by linarith)
  have h4 : 1 ≤ (r-t)/(r-b) := (one_le_div (by linarith)).mpr (by linarith)
  rw [tent,min_eq_left (le_min h3 h4),max_eq_right zero_le_one]

def integralWeight (l r : ℝ) (h : ℝ → ℝ) := ∫ x in l..r, h x * density x

theorem weight_lo {l a b r : ℝ} (hla : l ≤ a) (hab : a ≤ b) (hbr : b ≤ r)
    {h : ℝ → ℝ} (hc : Continuous h) (hn : ∀ x, 0 ≤ h x) (hi : ∀ x ∈ Icc a b, h x = 1) :
    (Phi b-Phi a)*normArea ≤ integralWeight l r h := by
  have he : EqOn (fun t => h t * density t) density (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro x hx
    simp [hi x hx]
  have H := hc.mul density_cont
  have pos (x : ℝ) : 0 ≤ h x*density x := mul_nonneg (hn x) (density_pos x).le
  unfold integralWeight
  rw [area_probability,← integral_congr he,
    ← integral_add_adjacent_intervals (H.intervalIntegrable l b) (H.intervalIntegrable b r),
    ← integral_add_adjacent_intervals (H.intervalIntegrable l a) (H.intervalIntegrable a b)]
  linarith [integral_nonneg_of_forall (μ:=volume) hla pos,
    integral_nonneg_of_forall (μ:=volume) hbr pos]

theorem weight_hi {l r : ℝ} (hlr : l ≤ r)
    {h : ℝ → ℝ} (hc : Continuous h) (hu : ∀ x, h x ≤ 1) :
    integralWeight l r h ≤ normArea := by
  apply le_trans (integral_mono_on hlr ((hc.mul density_cont).intervalIntegrable _ _)
    (density_cont.intervalIntegrable _ _) (fun x _ => mul_le_of_le_one_left
      (density_pos x).le (hu x)))
  rw [area_diff]
  exact sub_le_sub (lt_top _).le (bot_lt _).le

theorem probe {l r : ℝ} {h w : ℝ → ℝ} (hc : Continuous h) (wc : Continuous w)
    (h0 : ∀ t, t ≤ l ∨ r ≤ t → h t = 0) (w0 : ∀ t, t ≤ l ∨ r ≤ t → w t = 0)
    (hw : 0 < integralWeight l r w) :
    ∃ f g, firstOrder f g ∧ ∀ t : ℝ,
      g t - t*f t = h t - (integralWeight l r h / integralWeight l r w) * w t := by
  let k := integralWeight l r h / integralWeight l r w
  apply stein_solution (l:=l) (r:=r) (hc.sub (continuous_const.mul wc))
  · intro t ht
    rw [h0 t ht,w0 t ht,mul_zero,sub_zero]
  simp only [sub_mul,mul_assoc]
  rw [integral_sub ((hc.mul density_cont).intervalIntegrable _ _)
    ((continuous_const.mul (wc.mul density_cont)).intervalIntegrable _ _),integral_const_mul]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ hw.ne').symm

end Observer.Normal
end

-- RHIntervals.lean

/-! Lower bound on the mass of any open interval for standardised sums. -/
noncomputable section
namespace Observer.Normal
open Real Filter Finset
variable {A : Type} [Fintype A] [DecidableEq A] (p X : A → ℝ)

theorem norm_mono (hp : ∀ i, 0 < p i) {n : ℕ} {f g : ℝ → ℝ} (h : ∀ x, f x ≤ g x) :
    normMean p X n f ≤ normMean p X n g :=
  sum_le_sum (fun _ _ => mul_le_mul_of_nonneg_left (h _) (wordMass_pos p hp _).le)

theorem norm_sub (n : ℕ) (f g : ℝ → ℝ) (a : ℝ) :
    normMean p X n (fun x => f x - a*g x) =
      normMean p X n f - a*normMean p X n g := by
  simp only [normMean,mean,mul_sub,sum_sub_distrib,mul_sum]
  congr 1
  apply sum_congr rfl
  intro v _
  ring

theorem cutoff_bound (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    {n : ℕ} (hv : normMean p X n (fun x => x^2) = 1) {M : ℝ} (hM : 0 < M) :
    1 - 1/M^2 ≤ normMean p X n (tent (-M-1) (-M) M (M+1)) := by
  have h (x : ℝ) : 1 - 1/M^2*x^2 ≤ tent (-M-1) (-M) M (M+1) x := by
    by_cases hx : x ∈ Set.Icc (-M) M
    · rw [tent_in (by linarith) (by linarith) hx]
      exact sub_le_self _ (by positivity)
    apply le_trans _ (tent_range _ _ _ _ _).1
    rw [sub_nonpos,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    simp only [Set.mem_Icc] at hx
    rcases le_total x 0 with h|h
    · have h1 : x < -M := by by_contra! h'; exact hx ⟨h',by linarith⟩
      nlinarith
    · have h1 : M < x := by by_contra! h'; exact hx ⟨by linarith,h'⟩
      nlinarith
  have hh := norm_mono p X hp (n:=n) (f:=fun x => 1-1/M^2*x^2) h
  have h1 : normMean p X n (fun _ => 1) = 1 := by simp [normMean,mean,word_total p hs]
  rw [norm_sub p X n (fun _ => 1) (fun x => x^2),h1,hv,mul_one] at hh
  exact hh

theorem interval_lower (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hc : ∑ i, p i*X i = 0) (hv : ∑ i, p i*X i^2 = 1)
    (hsq : ∀ n : ℕ, 0 < n → normMean p X n (fun x => x^2) = 1)
    {l a b r q : ℝ} (hla : l < a) (hab : a < b) (hbr : b < r)
    (hq : q < Phi b - Phi a) :
    ∀ᶠ n : ℕ in atTop, q < normMean p X n (tent l a b r) := by
  let u := Phi b-Phi a
  have hu : 0 < u := sub_pos.mpr (phi_strict hab)
  have hq' : 0 < u-q := by exact sub_pos.mpr hq
  let M := 2+|l|+|r|+√(u/(u-q))
  have hM : 1 < M := by unfold M; linarith [abs_nonneg l,abs_nonneg r,sqrt_nonneg (u/(u-q))]
  have hM0 : 0 < M := by linarith
  have hM' : q < u*(1-1/M^2) := by
    have hh : √(u/(u-q)) < M := by unfold M; linarith [abs_nonneg l,abs_nonneg r]
    have ht : u/(u-q) < M^2 := (sqrt_lt' hM0).mp hh
    rw [div_lt_iff₀ hq'] at ht
    have hh' : u / M^2 < u-q := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    rw [mul_sub, mul_one,← mul_div_assoc,mul_one]
    linarith
  have hl : -M-1 < l := by unfold M; linarith [neg_le_abs l,abs_nonneg r,sqrt_nonneg (u/(u-q))]
  have hr : r < M+1 := by unfold M; linarith [le_abs_self r,abs_nonneg l,sqrt_nonneg (u/(u-q))]
  let w := tent (-M-1) (-M) M (M+1)
  let H := tent l a b r
  let mass := integralWeight (-M-1) (M+1)
  have hw : 0 < mass w := by
    apply lt_of_lt_of_le _ (weight_lo (a:=-M) (b:=M) (by linarith) (by linarith)
      (by linarith) (tent_cont _ _ _ _) (fun x => (tent_range _ _ _ _ x).1)
      (fun _ hx => tent_in (by linarith) (by linarith) hx))
    exact mul_pos (sub_pos.mpr (phi_strict (by linarith))) norm_pos
  have hk : u ≤ mass H / mass w := by
    rw [le_div_iff₀ hw]
    apply le_trans (mul_le_mul_of_nonneg_left
      (weight_hi (show -M-1 ≤ M+1 by linarith) (tent_cont (-M-1) (-M) M (M+1))
        (fun x => (tent_range _ _ _ _ x).2)) hu.le)
    exact weight_lo (hl.le.trans hla.le) hab.le (hbr.le.trans hr.le)
      (tent_cont _ _ _ _) (fun x => (tent_range _ _ _ _ x).1) (fun _ hx => tent_in hla hbr hx)
  obtain ⟨f,g,hfg,eq⟩ := probe (h:=H) (w:=w) (tent_cont _ _ _ _) (tent_cont _ _ _ _)
    (fun t ht => tent_out hla hbr t (by rcases ht with h|h <;> first | exact Or.inl (by linarith) | exact Or.inr (by linarith)))
    (tent_out (by linarith) (by linarith)) hw
  have ht := stein_limit p X f g hp hs hc hv hfg
  have hz : q-u*(1-1/M^2) < 0 := sub_neg.mpr hM'
  filter_upwards [ht.eventually (lt_mem_nhds hz),eventually_gt_atTop 0] with n hn hn'
  have he : (fun x => g x-x*f x) = (fun x => H x-(mass H/mass w)*w x) := funext eq
  change q-u*(1-1/M^2) < normMean p X n (fun x => g x-x*f x) at hn
  rw [he,norm_sub] at hn
  have h0 : 0 ≤ 1-1/M^2 := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by nlinarith))
  have hb := cutoff_bound p X hp hs (hsq n hn') hM0
  have hh : u*(1-1/M^2) ≤ (mass H/mass w)*normMean p X n w :=
    mul_le_mul hk hb h0 (hu.le.trans hk)
  change q < normMean p X n H
  linarith

end Observer.Normal
end

-- RHStandard.lean

/-! Apply the interval estimate to standardised information. -/
noncomputable section
namespace Observer
open Real Finset Filter
variable {A : Type} [Fintype A] [DecidableEq A] (p : A → ℝ)

def sigma := √(variance p)
def increment (i : A) := (-log (p i)-entropy p)/sigma p

omit [DecidableEq A] in
theorem variance_pos (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hne : ∃ i, p i ≠ 1/(Fintype.card A:ℝ)) : 0 < variance p := by
  by_contra! h
  have hh (i : A) : p i * (-log (p i) - entropy p)^2 ≤ 0 :=
    (single_le_sum (f:=fun j => p j * (-log (p j) - entropy p)^2)
      (fun j _ => mul_nonneg (hp j).le (sq_nonneg _)) (mem_univ i)).trans h
  have he (i : A) : -log (p i) - entropy p = 0 := by
    by_contra h'
    exact (not_lt_of_ge (hh i)) (mul_pos (hp i) (sq_pos_of_ne_zero h'))
  obtain ⟨i,hi⟩ := hne
  have eq (j : A) : p j = p i := by
    rw [← exp_log (hp j),← exp_log (hp i), show log (p j) = log (p i) by linarith [he j,he i]]
  have hd : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨i⟩
  apply hi
  rw [eq_div_iff (by positivity),mul_comm, ← hs]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    (sum_congr (s₁:=univ) rfl (fun j _ => (eq j).symm))

omit [DecidableEq A] in
theorem increment_centre (hs : ∑ i, p i = 1) : ∑ i, p i * increment p i = 0 := by
  simp only [increment,← mul_div_assoc,← sum_div, mul_sub,sum_sub_distrib,← sum_mul,hs,
    one_mul,entropy,sub_self,zero_div]

omit [DecidableEq A] in
theorem increment_sq (hv : 0 < variance p) : ∑ i, p i * increment p i ^ 2 = 1 := by
  simp only [increment,div_pow, ← mul_div_assoc,← sum_div]
  change variance p / sigma p^2 = 1
  rw [sigma,sq_sqrt hv.le,div_self hv.ne']

omit [DecidableEq A] in
theorem total_inc (hp : ∀ i, 0 < p i) (v : List A) :
    Normal.total (increment p) v = deviation p v.length v / sigma p := by
  induction v with
  | nil => simp [Normal.total,deviation,info,wordMass]
  | cons i v ih =>
    rw [Normal.total,List.length_cons,dev_cons p hp,add_div,ih,increment]

theorem norm_sq (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hv : 0 < variance p)
    (n : ℕ) (hn : 0 < n) :
    Normal.normMean p (increment p) n (fun x => x^2) = 1 := by
  have eq (v : List A) (hl : v ∈ words A n) :
      wordMass p v * ((√(n:ℝ))⁻¹*Normal.total (increment p) v)^2 =
      (wordMass p v * deviation p n v^2) / (n*variance p) := by
    rw [total_inc p hp, (mem_words _ _).mp hl,mul_pow,inv_pow,sq_sqrt (Nat.cast_nonneg n),
        div_pow,sigma,sq_sqrt hv.le]
    ring
  unfold Normal.normMean Normal.mean
  rw [sum_congr rfl eq,← sum_div,(moments p hp hs n).2,div_self (by positivity)]

theorem info_interval (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hv : 0 < variance p)
    {l a b r q : ℝ} (hla : l < a) (hab : a < b) (hbr : b < r)
    (hq : q < Normal.Phi b - Normal.Phi a) :
    ∀ᶠ n : ℕ in atTop, q < Normal.normMean p (increment p) n (Normal.tent l a b r) :=
  Normal.interval_lower p (increment p) hp hs (increment_centre p hs) (increment_sq p hv)
    (norm_sq p hp hs hv) hla hab hbr hq

theorem standard_at (hp : ∀ i, 0 < p i) (hv : 0 < variance p)
    {n : ℕ} (hn : 0 < n) {v : List A} (h : v ∈ words A n) (z : ℝ) :
    n*entropy p + sigma p*z*√(n:ℝ) < info p v ↔
      z < (√(n:ℝ))⁻¹*Normal.total (increment p) v := by
  have hσ : 0 < sigma p := sqrt_pos_of_pos hv
  rw [total_inc p hp,(mem_words _ _).mp h,inv_mul_eq_div,lt_div_iff₀ (by positivity),
    lt_div_iff₀ hσ]
  unfold deviation
  constructor <;> intro hh <;> linarith

end Observer
end

-- RHCLT.lean

/-! The central limit theorem for finite information sums, in the
one-sided convention used throughout the paper. -/
noncomputable section
namespace Observer
open Real Finset Filter Normal
variable {A : Type} [Fintype A] [DecidableEq A] (p : A → ℝ)
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hv : 0 < variance p)
include hp hs hv

theorem normal_upper (z q : ℝ) (hq : 1-Phi z < q) :
    ∀ᶠ n : ℕ in atTop, infoTail p n (n*entropy p + sigma p*z*√(n:ℝ)) < q := by
  obtain ⟨b,hb⟩ := quantile (e:=1-((max 0 (1-q)+Phi z)/2))
    (by have h := (phi_bounds z).2; rw [max_def]; split <;> linarith)
    (by have h := (phi_bounds z).1; linarith [le_max_left (0:ℝ) (1-q)])
  have hb' : Phi b < Phi z := by
    rw [max_def] at hb
    have h := (phi_bounds z).1
    split at hb <;> linarith
  have hzb := phi_strict.lt_iff_lt.mp hb'
  have hh : max 0 (1-q) < Phi b := by
    rw [max_def] at hb ⊢
    have h := (phi_bounds z).1
    split <;> split at hb <;> linarith
  obtain ⟨a,ha⟩ := phi_left (show 0 < Phi b - max 0 (1-q) by linarith)
  have hab : a < b :=
    phi_strict.lt_iff_lt.mp (by linarith [le_max_left (0:ℝ) (1-q)])
  have hh' : 1-q < Phi b-Phi a := by linarith [le_max_right (0:ℝ) (1-q)]
  filter_upwards [info_interval p hp hs hv (show a-1<a by linarith) hab hzb hh',
    eventually_gt_atTop 0] with n h hn
  have H : normMean p (increment p) n (tent (a-1) a b z) +
      infoTail p n (n*entropy p + sigma p*z*√(n:ℝ)) ≤ 1 := by
    unfold normMean mean infoTail
    rw [← sum_add_distrib]
    apply le_trans _ (word_total p hs n).le
    apply sum_le_sum
    intro v hl
    have hpos := wordMass_pos p hp v
    split
    · rename_i he
      have ht := (standard_at p hp hv hn hl z).mp he
      dsimp only
      rw [tent_out (show a-1<a by linarith) hzb _ (Or.inr ht.le),mul_zero,zero_add]
    · rw [add_zero]
      exact mul_le_of_le_one_right hpos.le (tent_range _ _ _ _ _).2
  linarith

theorem normal_lower (z q : ℝ) (hq : q < 1-Phi z) :
    ∀ᶠ n : ℕ in atTop, q < infoTail p n (n*entropy p + sigma p*z*√(n:ℝ)) := by
  have hq' : max 0 q < 1-Phi z := max_lt (by linarith [(phi_bounds z).2]) hq
  obtain ⟨b,hb⟩ := phi_right (show Phi z + max 0 q < 1 by linarith)
  obtain ⟨a,ha⟩ := quantile (e:=1-((Phi z + (Phi b-max 0 q))/2))
    (by linarith [(phi_bounds z).2,(phi_bounds b).2,le_max_left (0:ℝ) q])
    (by linarith [(phi_bounds z).1])
  have hza : z < a := phi_strict.lt_iff_lt.mp (by linarith)
  have hab : a < b := phi_strict.lt_iff_lt.mp (by linarith [le_max_left (0:ℝ) q])
  have hh : q < Phi b-Phi a := by linarith [le_max_right (0:ℝ) q]
  filter_upwards [info_interval p hp hs hv hza hab (show b<b+1 by linarith) hh,
    eventually_gt_atTop 0] with n h hn
  apply h.trans_le
  unfold normMean mean infoTail
  apply sum_le_sum
  intro v hl
  split
  · exact mul_le_of_le_one_right (wordMass_pos p hp v).le (tent_range _ _ _ _ _).2
  · rename_i he
    have ht := le_of_not_gt (mt (standard_at p hp hv hn hl z).mpr he)
    dsimp only
    rw [tent_out hza (show b<b+1 by linarith) _ (Or.inl ht),mul_zero]

theorem information_clt (z : ℝ) :
    Tendsto (fun n : ℕ => infoTail p n (n*entropy p + sigma p*z*√(n:ℝ))) atTop
      (nhds (1-Phi z)) :=
  tendsto_order.mpr ⟨fun q h => normal_lower p hp hs hv z q h,
    fun q h => normal_upper p hp hs hv z q h⟩

end Observer
end

-- RHRestriction.lean

/-! Project the comparison to a fixed prefix length, charging the
information tail in each cylinder only on represented futures. -/
noncomputable section
namespace Observer
open Real Finset Filter
variable {A : Type} [Fintype A] [DecidableEq A] (p : A → ℝ)

theorem charged_point {P q z N L : ℝ} (hp : 0 < P) (hq : 0 ≤ q)
    (hz : 0 ≤ z) (hN : 0 ≤ N) (hcount : 0 < q → 1 ≤ N*q) :
    q + z*(if L < -log P then P else 0) ≤ max q (z*P) + (z*exp (-L)*N)*q := by
  have h0 : 0 ≤ z*exp (-L)*N*q := by positivity
  split
  · rename_i h
    rcases hq.eq_or_lt with e|e
    · linarith [le_max_right q (z*P)]
    have h1 : P ≤ exp (-L) := by
      rw [← log_le_log_iff hp (exp_pos _),log_exp]
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hz
    have h3 := mul_le_mul_of_nonneg_left (hcount e) (show 0 ≤ z * exp (-L) by positivity)
    linarith only [h2,h3,le_max_left q (z*P)]
  · linarith [le_max_left q (z*P)]

theorem limited_view (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (C : Circle A) {n k : ℕ} (hk : k ≤ n) (s : List A) {a e L : ℝ}
    (pass : assess p (view C.mass n s) (C.mass s) ≤ C.mass s*(1+e))
    (limit : 1-infoTail p (n-k) L + C.size*C.mass s*exp (-L) ≤ a) :
    assess p (view C.mass k s) (C.mass s*a) ≤ C.mass s*(a+e) := by
  let m := C.mass
  let t := n-k
  let Q (v w : List A) := max (m (s++(v++w))) (m s*wordMass p (v++w))
  have pass' : ∑ v ∈ words A k, ∑ w ∈ words A t, Q v w ≤ m s*(1+e) := by
    rw [view_sum,show n = k+t by unfold t; omega,word_append] at pass
    exact pass
  have one (v : List A) :
      max (m (s++v)) (m s*a*wordMass p v) ≤
        ∑ w ∈ words A t, Q v w + (m s*(a-1))*wordMass p v := by
    let z := m s*wordMass p v
    have hz := mul_nonneg (C.nonneg s) (wordMass_pos p hp v).le
    have qeq (w : List A) : Q v w = max (m (s++v++w)) (z*wordMass p w) := by
      simp only [Q,z,wordMass_append,List.append_assoc,mul_assoc]
    have h0 : m (s++v) ≤ m s := by
      have hh := single_le_sum (f:=fun w => m (s++w)) (fun w _ => C.nonneg _)
        (show v ∈ words A v.length by simp)
      exact hh.trans (cylinder_total m C.consis _ _).le
    apply max_le
    · have hh := sum_le_sum (s:=words A t) fun w _ =>
        charged_point (L:=L) (wordMass_pos p hp w) (C.nonneg (s++v++w)) hz
          (Nat.cast_nonneg _) (C.quantum _)
      have h1 : m (s++v) + z*infoTail p t L ≤
          (∑ w ∈ words A t, Q v w) + (z*exp (-L)*C.size)*m (s++v) := by
        simp only [sum_add_distrib, ← mul_sum, cylinder_total C.mass C.consis] at hh
        simpa only [qeq,infoTail,m,z,info] using hh
      have h2 := mul_le_mul_of_nonneg_left limit hz
      have h3 := mul_le_mul_of_nonneg_left h0 (show 0 ≤ z*exp (-L)*C.size from
        mul_nonneg (mul_nonneg hz (exp_pos _).le) (Nat.cast_nonneg _))
      change 1-infoTail p t L + C.size*m s*exp (-L) ≤ a at limit
      change z*(1-infoTail p t L + C.size*m s*exp (-L)) ≤ z*a at h2
      unfold z at h1 h2 h3
      linarith only [h1,h2,h3]
    · have h1 : z ≤ ∑ w ∈ words A t, Q v w := by
        have hh := sum_le_sum (s:=words A t) fun w _ =>
          (le_max_right (m (s++v++w)) (z*wordMass p w)).trans_eq (qeq w).symm
        rwa [← mul_sum,word_total p hs,mul_one] at hh
      unfold z at h1
      linarith only [h1]
  rw [view_sum]
  apply le_trans (sum_le_sum (s:=words A k) fun v _ => one v)
  rw [sum_add_distrib,← mul_sum,word_total p hs,mul_one]
  change _ ≤ m s*(a+e)
  linarith only [pass']

end Observer
end

-- RHTail.lean

/-! Uniformity of the restriction over every past and every ring,
including a fixed number of letters removed from the horizon. -/
noncomputable section
namespace Observer
open Real Finset Filter Normal

theorem absorb {a : ℝ} (ha : 0 < a) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, D ≤ a*√(n:ℝ) := by
  obtain ⟨m,hm⟩ := exists_nat_ge ((D/a)^2)
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [mul_comm,← div_le_iff₀ ha]
  exact le_sqrt_of_sq_le (hm.trans (Nat.cast_le.mpr hn))

theorem shift_root {n k : ℕ} (hk : k ≤ n) :
    |√(n:ℝ) - √((n-k:ℕ):ℝ)| ≤ √(k:ℝ) := by
  have h : ((n-k:ℕ):ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le _ _)
  rw [abs_of_nonneg (sub_nonneg.mpr (sqrt_le_sqrt h)),sub_le_iff_le_add]
  have hx := sqrt_nonneg (k:ℝ)
  have hy := sqrt_nonneg ((n-k:ℕ):ℝ)
  apply (sqrt_le_iff).mpr
  refine ⟨add_nonneg hx hy,?_⟩
  nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) k),sq_sqrt (Nat.cast_nonneg (α:=ℝ) (n-k)),
    Nat.cast_sub (R:=ℝ) hk]

variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (p : A → ℝ)
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hv : 0 < variance p)
include hp hs hv

omit [Nonempty A] in
theorem restrict_eventually (k : ℕ) {z a x : ℝ} (hz : x < sigma p*z) (ha : Phi z < a) :
    ∀ᶠ n : ℕ in atTop, ∀ (C : Circle A) (s : List A) (e : ℝ),
      assess p (view C.mass n s) (C.mass s) ≤ C.mass s*(1+e) →
      log C.size + log (C.mass s) ≤ n*entropy p + x*√(n:ℝ) → 0 < C.mass s →
      assess p (view C.mass k s) (C.mass s*a) ≤ C.mass s*(a+e) := by
  let δ := (a-Phi z)/2
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨N,hN⟩ := eventually_atTop.1 (normal_lower p hp hs hv z (1-a+δ)
    (by unfold δ; linarith))
  filter_upwards [eventually_ge_atTop (N+k),absorb (sub_pos.mpr hz)
    (k*entropy p + |sigma p*z| * √(k:ℝ) - log δ)] with n hn hb
  intro C s e hfit hsize hm
  have hk : k ≤ n := by omega
  let L := ((n-k:ℕ):ℝ)*entropy p + sigma p*z*√((n-k:ℕ):ℝ)
  have htail : 1-a+δ < infoTail p (n-k) L := hN _ (by omega)
  have hpos : 0 < (C.size:ℝ) := by exact_mod_cast C.positive
  have ht : (C.size:ℝ)*C.mass s*exp (-L) ≤ δ := by
    rw [← log_le_log_iff (by positivity) hd,log_mul (by positivity) (exp_pos _).ne',
      log_exp,log_mul hpos.ne' hm.ne']
    have hh := mul_le_mul_of_nonneg_left (shift_root hk) (abs_nonneg (sigma p*z))
    rw [← abs_mul] at hh
    unfold L
    rw [Nat.cast_sub hk] at hh ⊢
    linarith only [hb,hsize,(abs_le.mp hh).2]
  exact limited_view p hp hs C hk s (L:=L) hfit (by linarith)

theorem support_eventually {z e x : ℝ} (hz : x < sigma p*z) (he : Phi z = 1-e) :
    ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) (C : Circle A), fits p C.mass r n e →
      ∀ s : List A, s.length ≤ r →
        n*entropy p + x*√(n:ℝ) < log C.size + log (C.mass s) := by
  have hσ : 0 < sigma p := sqrt_pos_of_pos hv
  let y := (x/sigma p+z)/2
  have hy : x < sigma p*y := by
    rw [mul_comm,← div_lt_iff₀ hσ]
    unfold y
    linarith [(div_lt_iff₀ hσ).mpr (show x < z*sigma p by linarith)]
  have hy' : y < z := by unfold y; linarith [(div_lt_iff₀ hσ).mpr (show x < z*sigma p by linarith)]
  let a := (Phi y+Phi z)/2
  have ha : Phi y < a := by unfold a; linarith [phi_strict hy']
  have h1 : a+e < 1 := by unfold a; linarith [phi_strict hy']
  filter_upwards [restrict_eventually p hp hs hv 0 hy ha] with n h
  intro r C hf s hl
  obtain ⟨hm,ht⟩ := shorten p C.mass C.shifts n r e
    ((fits_iff p hs C.mass C.consis r n e).mp hf) s hl
  by_contra! hh
  have h2 := h C s e ht hh hm
  rw [view,assess] at h2
  linarith only [(le_max_left _ _).trans h2, mul_lt_mul_of_pos_left h1 hm]

end Observer
end

-- RHSmall.lean

/-! Make the loss in the converse arbitrarily small in units of √n. -/
noncomputable section
namespace Observer
open Real Filter Finset

theorem log_rare_small {n r k : ℕ} {c m B R : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hm : 0 < m) (hB : 0 < B)
    (hn : 1 ≤ √(n:ℝ)) (hr : (r:ℝ) ≤ R*n) (hk : (k:ℝ) ≤ 2*B*√(n:ℝ))
    (ht : B/√(n:ℝ) ≤ 1/2) (h : m ≤ (c/(1-B/√(n:ℝ)))^(r-k)) :
    log m ≤ r*log c + (2*B*R - 2*B*log c)*√(n:ℝ) := by
  have hx : 0 < √(n:ℝ) := by linarith
  have hu : 0 < 1-B/√(n:ℝ) := by linarith
  have hh := log_le_log hm h
  rw [log_pow] at hh
  have ht' : 0 ≤ B/√(n:ℝ) := by positivity
  have hu' := mul_le_mul_of_nonneg_left (scale_log hc ht' ht)
    (Nat.cast_nonneg (α := ℝ) (r-k))
  have hrc : (r:ℝ) - 2*B*√(n:ℝ) ≤ ((r-k:ℕ):ℝ) := by
    have h' : (r:ℝ) ≤ ((r-k:ℕ):ℝ) + k := by exact_mod_cast (show r ≤ r-k+k by omega)
    linarith
  have h1 := mul_le_mul_of_nonpos_right hrc (log_nonpos hc.le hc1)
  have h2 : ((r-k:ℕ):ℝ) * (B/√(n:ℝ)) ≤ B*R*√(n:ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ hx, mul_assoc (B*R), ← sq, sq_sqrt (Nat.cast_nonneg n)]
    have hr' : ((r-k:ℕ):ℝ) ≤ R*n := (Nat.cast_le.mpr (Nat.sub_le r k)).trans hr
    linarith only [mul_le_mul_of_nonneg_right hr' hB.le]
  linarith only [hh, hu', h1, h2]

theorem tiny_cut {q e B : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (he : 0 < e)
    (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, k ≤ n ∧ (k:ℝ) ≤ 2*B*√(n:ℝ) ∧
      q^(k+1) < (B/√(n:ℝ))*e := by
  have hpos : 0 < B^2*e*(1-q) := by
    have hh := sub_pos.mpr hq'
    positivity
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one hpos hq'
  filter_upwards [absorb hB ((j:ℝ)+1),absorb zero_lt_one (2*B),
    eventually_gt_atTop 0] with n h1 h2 hn
  have hx : 0 < √(n:ℝ) := by positivity
  let k := j + ⌈B*√(n:ℝ)⌉₊
  have hk : (k:ℝ) ≤ 2*B*√(n:ℝ) := by
    unfold k
    rw [Nat.cast_add]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ B*√(n:ℝ) by positivity)]
  refine ⟨k,?_,hk,?_⟩
  · have h : (k:ℝ) ≤ n := by
      have hh : 2*B ≤ √(n:ℝ) := by linarith
      linarith [mul_le_mul_of_nonneg_right hh hx.le,sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]
    exact_mod_cast h
  let m := ⌈B*√(n:ℝ)⌉₊+1
  have hle : B*√(n:ℝ) ≤ (m:ℝ) := by
    unfold m
    rw [Nat.cast_succ]
    linarith [Nat.le_ceil (B*√(n:ℝ))]
  have h3 : q^m * (B*√(n:ℝ)*(1-q)) ≤ 1 := by
    apply le_trans _ (geom_recip hq m)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hq'.le)]
  rw [div_mul_eq_mul_div,lt_div_iff₀ hx,show k+1 = j+m by unfold k m; omega,pow_add]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ B*(1-q) from mul_nonneg hB.le (by linarith))
  linarith only [mul_le_mul_of_nonneg_left h3 (pow_nonneg hq j),hj]

variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (p : A → ℝ)
theorem cheap_prefix (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    {c e : ℝ} (hc : 0 < c) (hc' : c ≤ 1/2) (hcap : (Fintype.card A:ℝ)*c < 1)
    (he : 0 < e) (hlub : IsLUB (allGains p c) e) {R δ : ℝ} (hR : 0 ≤ R) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ), (r:ℝ) ≤ R*n → ∀ C : Circle A, fits p C.mass r n e →
      ∀ j : ℕ, j ≤ r → ∃ s : List A, s.length = j ∧ 0 < C.mass s ∧
        log (C.mass s) ≤ j*log c + δ*√(n:ℝ) := by
  have hl : log c < 0 := log_neg hc (by linarith)
  let B := δ / (2*R-2*log c)
  have H : 0 < 2*R-2*log c := by linarith
  have hB : 0 < B := div_pos hd H
  have hB' : 2*B*R - 2*B*log c = δ := by
    rw [show 2*B*R-2*B*log c = B*(2*R-2*log c) by ring,div_mul_cancel₀ _ H.ne']
  filter_upwards [tiny_cut (by positivity) hcap he hB,absorb zero_lt_one (2*B),
    eventually_ge_atTop 1] with n hcut hn hn'
  intro r hr C hf j hj
  obtain ⟨k,hk,hk',h⟩ := hcut
  have hx := (sqrt_depth n (by exact_mod_cast hn')).2.2
  have hx' : 0 < √(n:ℝ) := by linarith
  have ht : B/√(n:ℝ) ≤ 1/2 := by rw [div_le_iff₀ hx']; linarith
  have hu : 0 < 1-B/√(n:ℝ) := by linarith
  have cut := moving_cut p (fun i => (hp i).le) hs hc hcap hlub k (by positivity) ht h
  have pass := shorten p C.mass C.shifts n r e ((fits_iff p hs C.mass C.consis r n e).mp hf)
  obtain ⟨s,hj',hm⟩ := orbit_converse C.step C.letter p hs _ e (by positivity)
    (by rw [div_le_iff₀ hu]; linarith) j n k hk cut (fun u h => pass u (h.le.trans hj))
  have hpos := (pass s (hj'.le.trans hj)).1
  have heq := log_rare_small hc (by linarith) hpos hB hx
    ((Nat.cast_le.mpr hj).trans hr) hk' ht hm
  rw [hB'] at heq
  exact ⟨s,hj',hpos,heq⟩

end Observer
end

-- RHConvex.lean

/-! Strict separation by convexity in the reference mass. A large
reference mass has small gain uniformly in the depth. -/
noncomputable section
namespace Observer
open Finset Real Filter Topology
variable {A : Type} [Fintype A] (p : A → ℝ)

theorem reference_convex (c : ℝ) (n : ℕ) (a z y : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    F p c n ((1-t)*a+t*z) y ≤ (1-t)*F p c n a y + t*F p c n z y := by
  have h0 := sub_nonneg.mpr ht'
  have H (x b d : ℝ) (hb : x ≤ b) (hd : x ≤ d) : x ≤ (1-t)*b+t*d := by
    linarith only [mul_le_mul_of_nonneg_left hb h0,mul_le_mul_of_nonneg_left hd ht]
  induction n generalizing a z y with
  | zero =>
    rw [F]
    exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h0)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) ht)) (H _ _ _ (le_max_right _ _) (le_max_right _ _))
  | succ n ih =>
    rw [F]
    apply max_le (H _ _ _ (F_y p c _ _ _) (F_y p c _ _ _))
    have h (i : A) : F p c n (((1-t)*a+t*z)*p i) (y*c) ≤
        (1-t)*F p c n (a*p i) (y*c) + t*F p c n (z*p i) (y*c) := by
      rw [add_mul,mul_assoc,mul_assoc]
      exact ih _ _ _
    apply le_trans (sum_le_sum (s:=univ) (fun i _ => h i))
    rw [sum_add_distrib,← mul_sum,← mul_sum,F,F]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) h0)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)

theorem expensive (hs : ∑ i, p i = 1) {c a : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (ha : 0 < a) (ha' : a ≤ 1) (hmin : ∀ i, a ≤ p i)
    (k : ℕ) {z y : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y) (h : y ≤ z*a^k) :
    F p c k z y = z := by
  have h1 : y ≤ z := h.trans (mul_le_of_le_one_right hz (pow_le_one₀ ha.le ha'))
  induction k generalizing z y with
  | zero => exact max_eq_left h1
  | succ k ih =>
    have he (i : A) : F p c k (z*p i) (y*c) = z*p i := by
      have h0 := mul_nonneg hz (ha.le.trans (hmin i))
      have h2 : y*c ≤ z*p i*a^k := by
        rw [pow_succ'] at h
        linarith only [h, mul_le_of_le_one_right hy hc',
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmin i) hz) (pow_nonneg ha.le k)]
      exact ih h0 (mul_nonneg hy hc) h2
        (h2.trans (mul_le_of_le_one_right h0 (pow_le_one₀ ha.le ha')))
    rw [F]
    simp only [he,← mul_sum,hs,mul_one,max_eq_right h1]

variable [Nonempty A]

theorem high_scale (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    {c e : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (hcap : (Fintype.card A:ℝ)*c < 1)
    (he : 0 < e) : ∃ z : ℝ, 1 < z ∧ ∀ n : ℕ, F p c n z 1 ≤ z+e/2 := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (half_pos he) hcap
  obtain ⟨i,hmin,_⟩ := rarest p hs
  have hi : p i ≤ 1 := (single_le_sum (fun j _ => (hp j).le) (mem_univ i)).trans hs.le
  let z := 2+1/(p i)^k
  have hz : 1 < z := by unfold z; linarith [div_pos zero_lt_one (pow_pos (hp i) k)]
  have hz0 : 0 < z := by linarith
  have h : 1 ≤ z*(p i)^k := (div_le_iff₀ (pow_pos (hp i) k)).mp (by unfold z; linarith)
  have h1 := expensive p hs hc.le hc' (hp i) hi hmin k hz0.le zero_le_one h
  refine ⟨z,hz,?_⟩
  intro n
  have h2 := truncation p c (fun i => (hp i).le) hs hc.le hcap.le k n hz0.le zero_le_one
  have h3 : F p c n z 1 ≤ F p c (n+k) z 1 :=
    monotone_nat_of_le_succ (fun m => F_time p c hs m z 1) (Nat.le_add_right n k)
  have h4 : ((Fintype.card A:ℝ)*c)^(k+1) ≤ ((Fintype.card A:ℝ)*c)^k :=
    pow_le_pow_of_le_one (by positivity) hcap.le (by omega)
  rw [h1,mul_one] at h2
  exact h3.trans (h2.trans (add_le_add le_rfl (h4.trans hk.le)))

theorem strict_reference (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    {c e a : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (hcap : (Fintype.card A:ℝ)*c < 1)
    (he : 0 < e) (hl : IsLUB (allGains p c) e) (ha : a < 1) :
    ∃ k : ℕ, a+e < F p c k a 1 := by
  obtain ⟨z,hz,h⟩ := high_scale p hp hs hc hc' hcap he
  let t := (1-a)/(z-a)
  have hza : 0 < z-a := by linarith
  have ht : 0 < t := div_pos (by linarith) hza
  have ht' : t < 1 := (div_lt_one hza).mpr (by linarith)
  have heq : (1-t)*a+t*z = 1 := by
    have heq' : t*(z-a) = 1-a := div_mul_cancel₀ _ hza.ne'
    linarith
  by_contra! hh
  have hb : e ≤ e-t*e/2 := by
    apply ((stopping_lub p c hs e).mp hl).2
    rintro _ ⟨n,rfl⟩
    have h1 := reference_convex p c n a z 1 ht.le ht'.le
    rw [heq] at h1
    change F p c n 1 1 - 1 ≤ _
    linarith only [h1,heq,mul_le_mul_of_nonneg_left (hh n) (sub_nonneg.mpr ht'.le),
      mul_le_mul_of_nonneg_left (h n) ht.le]
  linarith [mul_pos ht he]

theorem fixed_cut (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    {c e a : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (hcap : (Fintype.card A:ℝ)*c < 1)
    (he : 0 < e) (hl : IsLUB (allGains p c) e) (ha : a < 1) :
    ∃ b : ℝ, 0 < b ∧ b < c ∧ ∃ k : ℕ, a+e < F p b k a 1 := by
  obtain ⟨k,hk⟩ := strict_reference p hp hs hc hc' hcap he hl ha
  have h : ∀ᶠ b : ℝ in 𝓝 c, a+e < F p b k a 1 :=
    (cont_c p k a (fun _ => 1) continuous_const).continuousAt.eventually (lt_mem_nhds hk)
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp h
  let b := max (c/2) (c-δ/2)
  have hb : 0 < b := lt_of_lt_of_le (by linarith : 0 < c/2) (le_max_left _ _)
  have hbc : b < c := max_lt (by linarith) (by linarith)
  have he' : c-δ/2 ≤ b := le_max_right _ _
  exact ⟨b,hb,hbc,k,hd (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)⟩

end Observer
end

-- RHGap.lean

/-! Strict Gaussian separation, uniform for κ √n ≤ r ≤ R n.
A single fixed restricted test suffices throughout the last segment. -/
noncomputable section
namespace Observer
open Real Finset Filter Normal
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (p : A → ℝ)
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hv : 0 < variance p)
    {c e z R : ℝ} (hc : 0 < c) (hc' : c ≤ 1/2) (hcap : (Fintype.card A:ℝ)*c < 1)
    (he : 0 < e) (hl : IsLUB (allGains p c) e) (hz : Phi z = 1-e) (hR : 0 ≤ R)

include hp hs hv hc hc' hcap he hl hz hR

theorem gaussian_lower {x : ℝ} (hx : x < sigma p*z) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, (r:ℝ) ≤ R*n → ∀ C : Circle A, fits p C.mass r n e →
      n*entropy p - r*log c + x*√(n:ℝ) < log C.size := by
  let δ := (sigma p*z-x)/2
  have hd : 0 < δ := by unfold δ; linarith
  filter_upwards [cheap_prefix p hp hs hc hc' hcap he hl hR hd,
    support_eventually p hp hs hv (show x+δ < sigma p*z by unfold δ; linarith) hz] with n h1 h2
  intro r hr C hf
  obtain ⟨u,hu,_,hm⟩ := h1 r hr C hf r le_rfl
  linarith only [h2 r C hf u hu.le, hm]

theorem gaussian_gap {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ r : ℕ, (r:ℝ) ≤ R*n → κ*√(n:ℝ) ≤ r → ∀ C : Circle A, fits p C.mass r n e →
        n*entropy p - r*log c + (sigma p*z+δ)*√(n:ℝ) < log C.size := by
  let Z := sigma p*z
  let x := Z+2-κ*log c
  have hσ : 0 < sigma p := sqrt_pos_of_pos hv
  let y := (x+1)/sigma p
  have hxy : x < sigma p*y := by unfold y; rw [mul_div_cancel₀ _ hσ.ne']; linarith
  let a := (Phi y+1)/2
  have hya : Phi y < a := by unfold a; linarith [(phi_bounds y).2]
  have ha : a < 1 := by unfold a; linarith [(phi_bounds y).2]
  obtain ⟨b,hb,hbc,k,hk⟩ := fixed_cut p hp hs hc (by linarith) hcap he hl ha
  have hlog := log_lt_log hb hbc
  have hlc := log_neg hc (by linarith)
  have hlb : log b < 0 := by linarith
  let δ := min 1 (κ*(log c-log b)/5)
  have hδ : 0 < δ := lt_min zero_lt_one (by have := sub_pos.mpr hlog; positivity)
  have hd : δ ≤ 1 := min_le_left _ _
  have hd' : 5*δ ≤ κ*(log c-log b) := by
    linarith only [show δ ≤ κ*(log c-log b)/5 from min_le_right _ _]
  refine ⟨δ,hδ,?_⟩
  filter_upwards [cheap_prefix p hp hs hc hc' hcap he hl hR hδ,
    support_eventually p hp hs hv (show Z-δ < sigma p*z by unfold Z; linarith) hz,
    restrict_eventually p hp hs hv k hxy hya,absorb hδ (-((k:ℝ)+1)*log b)] with n h1 h2 h3 h4
  intro r hr hκr C hf
  by_contra! hbad
  let l := ⌊κ*√(n:ℝ)⌋₊
  have hl₁ : (l:ℝ) ≤ κ*√(n:ℝ) := Nat.floor_le (by positivity)
  have hl₂ : κ*√(n:ℝ) < (l:ℝ)+1 := Nat.lt_floor_add_one _
  have hlr : l ≤ r := Nat.cast_le.mp (hl₁.trans hκr)
  obtain ⟨u,hu,hmu,hm⟩ := h1 r hr C hf (r-l) (Nat.sub_le _ _)
  rw [Nat.cast_sub hlr] at hm
  have hstart : log C.size + log (C.mass u) ≤ n*entropy p + (Z+2*δ-κ*log c)*√(n:ℝ) := by
    unfold Z
    linarith only [hbad,hm,mul_le_mul_of_nonpos_right hl₁ hlc.le]
  have sx : log C.size + log (C.mass u) ≤ n*entropy p + x*√(n:ℝ) := by
    apply hstart.trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by unfold x; linarith) (sqrt_nonneg _))
  have pass := shorten p C.mass C.shifts n r e ((fits_iff p hs C.mass C.consis r n e).mp hf)
  have rest (s : List A) (hs' : s.length ≤ r) (hsub : C.mass s ≤ C.mass u) :
      assess p (view C.mass k s) (C.mass s*a) ≤ C.mass s*(a+e) := by
    obtain ⟨h0,hp'⟩ := pass s hs'
    exact h3 C s e hp' (le_trans (add_le_add le_rfl (log_le_log h0 hsub)) sx) h0
  obtain ⟨v,hv',hle⟩ := last_steps p b C.mass C.consis C.nonneg hb.le (by linarith)
    r k hk (fun s h => (pass s h).1) rest l u (by omega) le_rfl
  have hfinal := h2 r C hf v hv'.le
  have hlog' := log_le_log (pass v hv'.le).1 hle
  rw [log_mul hmu.ne' (pow_ne_zero _ hb.ne'),log_pow] at hlog'
  have hlen : κ*√(n:ℝ) - ((k:ℝ)+1) ≤ ((l-k:ℕ):ℝ) := by
    have hh : (l:ℝ) ≤ ((l-k:ℕ):ℝ)+k := by exact_mod_cast (show l ≤ l-k+k by omega)
    linarith
  linarith only [hstart,hfinal,hlog',h4,mul_le_mul_of_nonpos_right hlen hlb.le,
    mul_le_mul_of_nonneg_right hd' (sqrt_nonneg (n:ℝ)),mul_nonneg hδ.le (sqrt_nonneg (n:ℝ))]

end Observer
end

-- RHCal.lean

/-! The calibrated variant. A two-block rounding with the iid cylinder
law supplies a direct construction for an arbitrary information threshold. -/
noncomputable section
namespace Observer
open Real Filter Finset Normal
variable {A : Type} [Fintype A] [DecidableEq A] (p : A → ℝ)

def calibrated (m : List A → ℝ) (r n : ℕ) (e η : ℝ) :=
  fits p m r n e ∧ ∀ u : List A, u.length = r → |m u / wordMass p u - 1| ≤ η

def calLengths (r n : ℕ) (e η : ℝ) : Set ℕ :=
  {N | ∃ C : Circle A, C.size = N ∧ calibrated p C.mass r n e η}

def Ncal (r n : ℕ) (e η : ℝ) := sInf (calLengths p r n e η)

omit [Fintype A] [DecidableEq A] in
theorem floor_word {a : ℝ} (ha : 0 < a) (hmin : ∀ i, a ≤ p i)
    (u : List A) : a^u.length ≤ wordMass p u := by
  induction u with
  | nil => simp [wordMass]
  | cons i u ih =>
    rw [List.length_cons,pow_succ',wordMass]
    exact mul_le_mul (hmin _) ih (by positivity) (ha.le.trans (hmin _))

omit [Fintype A] [DecidableEq A] in
theorem equal_word (a : A) (r : ℕ) : wordMass p (List.replicate r a) = p a^r := by
  induction r with
  | zero => simp [wordMass]
  | succ r ih => rw [List.replicate_succ,wordMass,ih,pow_succ']

theorem iid_average (hs : ∑ i, p i = 1) {B : ℕ} (hB : 0 < B) (u : List A) :
    avg (wordMass p) B u = wordMass p u := by
  have h (i : ℕ) : slice (wordMass p) i u = wordMass p u := by
    simp only [slice,wordMass_append,← sum_mul,word_total p hs,one_mul]
  simp only [avg,h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem threshold_nonneg (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) {n : ℕ} {L : ℝ}
    (h : infoTail p n L < 1) : 0 ≤ L := by
  by_contra! hl
  have hh (v : List A) (hv : v ∈ words A n) : L < info p v := by
    have h1 := single_le_sum (f:=wordMass p) (fun w _ => (wordMass_pos p hp w).le) hv
    exact hl.trans_le (neg_nonneg.mpr (log_nonpos (wordMass_pos p hp v).le
      (h1.trans (word_total p hs n).le)))
  have heq : infoTail p n L = 1 := by
    unfold infoTail
    exact (sum_congr rfl (fun v hv => if_pos (hh v hv))).trans (word_total p hs n)
  exact h.ne heq

theorem iid_approx (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (r n k : ℕ) (hk : 0 < k) :
    ∃ C : Circle A, C.size = 2*k*(r+n+1) ∧ ∀ v : List A, v.length = r ∨ v.length = r+n →
      |C.mass v - wordMass p v| < 12/(k:ℝ) := by
  have hm : Regular p (wordMass p) (r+n+1) := by
    simpa only [one_mul] using iid_regular p hp hs (r+n+1) zero_le_one
  obtain ⟨C,hc,h⟩ := build_approx (wordMass p) p (Nat.succ_pos _) (G:=r+n)
    (Nat.le_succ _) (r:=r) (n:=n) le_rfl hm (fun _ _ => rfl) k hk
  exact ⟨C,hc,fun v hv => by simpa only [iid_average p hs (Nat.succ_pos _)] using h v hv⟩

theorem cal_finite (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    {a e η L δ : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hmin : ∀ i, a ≤ p i)
    (he : 0 < e) (he' : e < 1) (hd : 0 < δ) (hd' : δ < 1) (hη : δ ≤ η)
    (r n : ℕ) (htail : 3*δ + infoTail p n L ≤ e) :
    ∃ C : Circle A, calibrated p C.mass r n e η ∧
      log C.size ≤ L - r*log a + (log 12 - log δ + 2*log 2) + log (r+n+1) := by
  have hL := threshold_nonneg p hp hs (n:=n) (L:=L) (by linarith)
  have ht : 0 ≤ L-r*log a+(log 12-log δ) := by
    linarith [log_pos (by norm_num : (1:ℝ)<12),log_neg hd hd',
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) r) (log_nonpos ha.le ha')]
  obtain ⟨k,hk,lo,hi⟩ := round_length ht
  obtain ⟨C,hc,h⟩ := iid_approx p hp hs r n k hk
  have hq : 12/(k:ℝ) ≤ δ*a^r*exp (-L) := by
    rw [← log_le_log_iff (by positivity) (by positivity),
      log_div (by positivity) (by positivity),log_mul (by positivity) (exp_pos _).ne',
      log_mul hd.ne' (pow_ne_zero _ ha.ne'), log_pow,log_exp]
    linarith
  have h1 (u : List A) (hl : u.length = r) :
      |C.mass u-wordMass p u| ≤ δ*wordMass p u ∧
      ∀ v : List A, v.length = n →
        |C.mass (u++v)-wordMass p (u++v)| ≤ δ*wordMass p u*exp (-L) := by
    have h2 := floor_word p ha hmin u
    rw [hl] at h2
    have hh := hq.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2 hd.le) (exp_pos _).le)
    exact ⟨(h u (Or.inl hl)).le.trans (hh.trans (mul_le_of_le_one_right
      (mul_nonneg hd.le (wordMass_pos p hp _).le) (exp_le_one_iff.mpr (neg_nonpos.mpr hL)))),
      fun v hv => (h _ (Or.inr (by simp [hl,hv]))).le.trans hh⟩
  refine ⟨C,⟨?_,?_⟩,?_⟩
  · rw [fit_risk p hs C.consis]
    intro u hu
    exact transport p hp hs C.nonneg (wordMass_pos p hp u) hd.le hd' he.le he'.le
      (h1 u hu).1 (h1 u hu).2 (D:=0) (by rw [risk_iid p _ u n (wordMass_append p u),mul_zero])
      (by simpa only [zero_add] using htail)
  · intro u hu
    have hpos := wordMass_pos p hp u
    rw [div_sub_one hpos.ne',abs_div,abs_of_pos hpos]
    exact ((div_le_iff₀ hpos).mpr (h1 u hu).1).trans hη
  · rw [hc,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    push_cast
    linarith

end Observer
end

-- RHCalRate.lean

/-! Uniform one-sided estimates at every Gaussian threshold. -/
noncomputable section
namespace Observer
open Real Finset Filter Normal

theorem log_negligible {R a : ℝ} (hR : 0 ≤ R) (ha : 0 < a) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, (r:ℝ) ≤ R*n → D + log (r+n+1) ≤ a*√(n:ℝ) := by
  filter_upwards [eventually_ge_atTop 1, absorb (half_pos ha)
    (D+log (R+2)-2*log (a/4))] with n hn h
  intro r hr
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n:ℝ) := by linarith
  have hh := log_le_log (by positivity) (show (r:ℝ)+n+1 ≤ (R+2)*n by linarith)
  rw [log_mul (by positivity) hpos.ne'] at hh
  have hi := log_le_sub_one_of_pos (show 0 < (a/4)*√(n:ℝ) by positivity)
  rw [log_mul (by positivity) (by positivity),log_sqrt hpos.le] at hi
  linarith

variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (p : A → ℝ)
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hv : 0 < variance p)
    {e z η : ℝ} (he : 0 < e) (he' : e < 1) (hz : Phi z = 1-e)
    (hη : 0 < η) {i : A} (hi : ∀ j, p i ≤ p j)
include hp hs hv hz hη

omit [Nonempty A] in
include he he' hi in
theorem cal_upper {R x : ℝ} (hR : 0 ≤ R) (hx : sigma p*z < x) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, (r:ℝ) ≤ R*n →
      ∃ C : Circle A, calibrated p C.mass r n e η ∧
        log C.size ≤ n*entropy p - r*log (p i) + x*√(n:ℝ) := by
  have hσ : 0 < sigma p := sqrt_pos_of_pos hv
  let y := (z+x/sigma p)/2
  have h0 : z < x/sigma p := (lt_div_iff₀ hσ).mpr (by linarith)
  have hy : z < y := by unfold y; linarith
  have hxy : sigma p*y < x := by
    rw [mul_comm,← lt_div_iff₀ hσ]
    unfold y
    linarith
  let δ := min (η/2) ((Phi y-Phi z)/4)
  have hd : 0 < δ := lt_min (half_pos hη) (div_pos (sub_pos.mpr (phi_strict hy)) (by norm_num))
  have h1 : δ ≤ η/2 := min_le_left _ _
  have h2 : δ ≤ (Phi y-Phi z)/4 := min_le_right _ _
  have h3 : δ < 1 := by linarith [(phi_bounds y).2,(phi_bounds z).1]
  have h4 : 1-Phi y < e-3*δ := by linarith [phi_strict hy]
  have hm : p i ≤ 1 := (single_le_sum (fun j _ => (hp j).le) (mem_univ i)).trans hs.le
  filter_upwards [normal_upper p hp hs hv y _ h4,log_negligible hR (sub_pos.mpr hxy)
    (log 12-log δ+2*log 2)] with n ht hg
  intro r hr
  obtain ⟨C,hc,hh⟩ := cal_finite p hp hs (hp i) hm hi he he' hd h3 (by linarith : δ ≤ η)
    r n (L:=n*entropy p+sigma p*y*√(n:ℝ)) (by linarith)
  exact ⟨C,hc,by linarith only [hh,hg r hr]⟩

theorem cal_lower (i : A) {x : ℝ} (hx : x < sigma p*z) :
    ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) (C : Circle A), calibrated p C.mass r n e η →
      n*entropy p - r*log (p i) + x*√(n:ℝ) < log C.size := by
  let d := (sigma p*z-x)/2
  have hd : 0 < d := by unfold d; linarith
  filter_upwards [support_eventually p hp hs hv
    (show x+d < sigma p*z by unfold d; linarith) hz,absorb hd (log (1+η))] with n h1 h2
  intro r C hc
  let u := List.replicate r i
  have hu : u.length = r := by simp [u]
  have ht := h1 r C hc.1 u hu.le
  have hm := (hc.1 u hu).1
  have hh := (abs_le.mp (hc.2 u hu)).2
  have hl : C.mass u ≤ (1+η)*wordMass p u :=
    (div_le_iff₀ (wordMass_pos p hp u)).mp (by linarith)
  have h3 := log_le_log hm hl
  rw [show wordMass p u = p i^r from equal_word p i r,
    log_mul (by positivity) (pow_ne_zero _ (hp i).ne'),log_pow] at h3
  linarith only [ht,h2,h3]

omit [Nonempty A] in
include he he' hi in
theorem min_cal_upper {R x : ℝ} (hR : 0 ≤ R) (hx : sigma p*z < x) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, (r:ℝ) ≤ R*n →
      Ncal p r n e η ∈ calLengths p r n e η ∧
      log (Ncal p r n e η) ≤ n*entropy p - r*log (p i) + x*√(n:ℝ) ∧
      Nfree p r n e ∈ lengths p r n e ∧ Nfree p r n e ≤ Ncal p r n e η := by
  filter_upwards [cal_upper p hp hs hv he he' hz hη hi hR hx] with n h
  intro r hr
  obtain ⟨C,hC,hlog⟩ := h r hr
  have mem : C.size ∈ calLengths p r n e η := ⟨C,rfl,hC⟩
  have hmin : Ncal p r n e η ∈ calLengths p r n e η := Nat.sInf_mem ⟨_,mem⟩
  refine ⟨hmin,?_,minimum p ⟨_,C,rfl,hC.1⟩,?_⟩
  · obtain ⟨D,hD,_⟩ := hmin
    have hpos : 0 < (Ncal p r n e η:ℝ) := by rw [← hD]; exact_mod_cast D.positive
    exact (log_le_log hpos (Nat.cast_le.mpr (Nat.sInf_le mem))).trans hlog
  · obtain ⟨D,hD,ok⟩ := hmin
    exact (Nfree_le p (C:=D) ok.1).trans hD.le

end Observer
end

-- RHCorrection.lean

/-! From uniform estimates to the limits, in the units of the paper. -/
noncomputable section
namespace Observer
open Real Filter Finset Normal
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (p : A → ℝ)

def residual (a : ℝ) (n r N : ℕ) := (log N - (n*entropy p - r*log a))/√(n:ℝ)
def correction (a : ℝ) (n r N : ℕ) :=
  (logb 2 N - (n*bits p + r*logb 2 (1/a)))/√(n:ℝ)
def sdBits := √(∑ i, p i * (-logb 2 (p i) - bits p)^2)

omit [DecidableEq A] [Nonempty A] in
theorem correction_eq (a : ℝ) (n r N : ℕ) :
    correction p a n r N = residual p a n r N / log 2 := by
  unfold correction residual
  rw [bits_eq,one_div, logb_inv]
  unfold Real.logb
  ring

omit [DecidableEq A] [Nonempty A] in
theorem sdBits_eq (hp : ∀ i, 0 < p i) : sdBits p = sigma p / log 2 := by
  unfold sdBits
  have h (i : A) : p i * (-logb 2 (p i) - bits p)^2 =
      p i * (-log (p i) - entropy p)^2 / (log 2)^2 := by
    rw [bits_eq,Real.logb,← neg_div,← sub_div,div_pow, mul_div_assoc]
  rw [sum_congr rfl (fun i _ => h i),← sum_div]
  change √(variance p/(log 2)^2) = _
  rw [sqrt_div (variance_nonneg p hp),
    sqrt_sq (log_pos (by norm_num : (1:ℝ)<2)).le]
  rfl

omit [DecidableEq A] [Nonempty A] in
theorem residual_gt {a x : ℝ} {r n N : ℕ} (hn : 0 < n)
    (h : n*entropy p - r*log a + x*√(n:ℝ) < log N) : x < residual p a n r N := by
  unfold residual
  rw [lt_div_iff₀ (by positivity)]
  linarith

omit [DecidableEq A] [Nonempty A] in
theorem residual_le {a x : ℝ} {r n N : ℕ} (hn : 0 < n)
    (h : log N ≤ n*entropy p - r*log a + x*√(n:ℝ)) : residual p a n r N ≤ x := by
  unfold residual
  rw [div_le_iff₀ (by positivity)]
  linarith

def linearGrowth (r : ℕ → ℕ) := ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ n in atTop, (r n:ℝ) ≤ R*n

variable (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hv : 0 < variance p)
    {c e z : ℝ} (he : 0 < e) (he' : e < 1) (hz : Phi z = 1-e) (r : ℕ → ℕ)
    (gr : linearGrowth r)
include hp hs hv he he' hz gr

theorem calibrated_limit {i : A} (hi : ∀ j, p i ≤ p j)
    {η : ℝ} (hη : 0 < η) :
    (∀ᶠ n in atTop, Ncal p (r n) n e η ∈ calLengths p (r n) n e η) ∧
    Tendsto (fun n => correction p (p i) n (r n) (Ncal p (r n) n e η))
      atTop (nhds (sdBits p*z)) := by
  obtain ⟨R,hR,hr⟩ := gr
  have upper (x : ℝ) (hx : sigma p*z < x) := min_cal_upper p hp hs hv he he' hz hη hi hR hx
  have hmin : ∀ᶠ n in atTop, Ncal p (r n) n e η ∈ calLengths p (r n) n e η := by
    filter_upwards [hr,upper (sigma p*z+1) (by linarith)] with n h H
    exact (H _ h).1
  refine ⟨hmin,?_⟩
  have ht : Tendsto (fun n => residual p (p i) n (r n) (Ncal p (r n) n e η))
      atTop (nhds (sigma p*z)) := by
    apply tendsto_order.mpr
    constructor
    · intro x hx
      filter_upwards [eventually_gt_atTop 0,hmin,cal_lower p hp hs hv hz hη i hx]
        with n hn hm hl
      obtain ⟨C,hc,hf⟩ := hm
      rw [← hc]
      exact residual_gt p hn (hl _ C hf)
    · intro x hx
      obtain ⟨y,hy,hy'⟩ := exists_between hx
      filter_upwards [eventually_gt_atTop 0,hr,upper _ hy] with n hn h H
      exact (residual_le p hn (H _ h).2.1).trans_lt hy'
  simp only [correction_eq,sdBits_eq p hp,div_mul_eq_mul_div]
  exact ht.div_const _

variable (hc : 0 < c) (hc' : c ≤ 1/2) (hcap : (Fintype.card A:ℝ)*c < 1)
    (hl : IsLUB (allGains p c) e)
include hc hc' hcap hl

theorem short_limit (small : Tendsto (fun n : ℕ => (r n:ℝ)/√(n:ℝ)) atTop (nhds 0)) :
    Tendsto (fun n => correction p c n (r n) (Nfree p (r n) n e))
      atTop (nhds (sdBits p*z)) := by
  obtain ⟨R,hR,hr⟩ := gr
  obtain ⟨i,hi,_⟩ := rarest p hs
  have upper (x : ℝ) (hx : sigma p*z < x) := min_cal_upper p hp hs hv he he' hz
    (show (0:ℝ)<1/2 by norm_num) hi hR hx
  have ht : Tendsto (fun n => residual p c n (r n) (Nfree p (r n) n e))
      atTop (nhds (sigma p*z)) := by
    apply tendsto_order.mpr
    constructor
    · intro x hx
      filter_upwards [eventually_gt_atTop 0,hr,upper (sigma p*z+1) (by linarith),
        gaussian_lower p hp hs hv hc hc' hcap he hl hz hR hx] with n hn h H lower
      obtain ⟨C,hc₁,hf⟩ := (H _ h).2.2.1
      rw [← hc₁]
      exact residual_gt p hn (lower _ h C hf)
    · intro x hx
      obtain ⟨y,hy,hy'⟩ := exists_between hx
      have hg := small.mul_const (log c-log (p i))
      rw [zero_mul] at hg
      filter_upwards [eventually_gt_atTop 0,hr,upper _ hy,hg.eventually
        (gt_mem_nhds (sub_pos.mpr hy'))] with n hn h H hsmall
      obtain ⟨_,hlog,⟨C,hc₁,_⟩,hle⟩ := H _ h
      have hp' : 0 < (Nfree p (r n) n e:ℝ) := by rw [← hc₁]; exact_mod_cast C.positive
      have hh := (log_le_log hp' (Nat.cast_le.mpr hle)).trans hlog
      change (r n:ℝ)/√(n:ℝ)*(log c-log (p i)) < x-y at hsmall
      rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at hsmall
      change residual p _ _ _ _ < _
      rw [residual,div_lt_iff₀ (by positivity)]
      linarith only [hh,hsmall]
  simp only [correction_eq,sdBits_eq p hp,div_mul_eq_mul_div]
  exact ht.div_const _

end Observer
end

-- RHTheorem4.lean

/-! Theorem 4, including the case of unbounded r/√n. The eventual lower
bound formulation for r avoids taking the real liminf of a divergent
sequence. We also give the implication for a positive real liminf. -/
noncomputable section
namespace Observer
open Real Filter Finset Normal

def longMemory (r : ℕ → ℕ) :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℕ in atTop, κ*√(n:ℝ) ≤ r n

theorem long_of_liminf (r : ℕ → ℕ)
    (h : 0 < liminf (fun n : ℕ => (r n:ℝ)/√(n:ℝ)) atTop) : longMemory r := by
  obtain ⟨κ,hκ,hh⟩ := exists_between h
  have hb : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => (r n:ℝ)/√(n:ℝ)) :=
    isBoundedUnder_of_eventually_ge (a:=0) (Eventually.of_forall (fun _ => by positivity))
  refine ⟨κ,hκ,?_⟩
  filter_upwards [eventually_lt_of_lt_liminf hh hb,eventually_gt_atTop 0] with n hn hp
  exact ((lt_div_iff₀ (by positivity : 0 < √(n:ℝ))).mp hn).le

variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (p : A → ℝ)
def Xfree (c e : ℝ) (r : ℕ → ℕ) (n : ℕ) := correction p c n (r n) (Nfree p (r n) n e)

theorem long_limit (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hv : 0 < variance p)
    {c e z : ℝ} (he : 0 < e) (he' : e < 1) (hz : Phi z = 1-e) (r : ℕ → ℕ)
    (gr : linearGrowth r) (hc : 0 < c) (hc' : c ≤ 1/2) (hcap : (Fintype.card A:ℝ)*c < 1)
    (hl : IsLUB (allGains p c) e) (hmem : longMemory r) :
    sdBits p*z < liminf (Xfree p c e r) atTop := by
  obtain ⟨R,hR,hr⟩ := gr
  obtain ⟨κ,hκ,hm⟩ := hmem
  obtain ⟨δ,hd,hg⟩ := gaussian_gap p hp hs hv hc hc' hcap he hl hz hR hκ
  obtain ⟨D,_,n₀,hD⟩ := rate_nats p hp hs he he' hc hc' hcap hl R hR
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have hb : IsBoundedUnder (· ≤ ·) atTop (Xfree p c e r) := by
    apply isBoundedUnder_of_eventually_le (a:=D/log 2)
    filter_upwards [hr,eventually_ge_atTop n₀,eventually_gt_atTop 0] with n h hn hn'
    rw [Xfree,correction_eq]
    apply div_le_div_of_nonneg_right _ h2.le
    rw [residual,div_le_iff₀ (by positivity)]
    exact (abs_le.mp (hD n hn _ h).2).2
  have h1 : sdBits p*z < (sigma p*z+δ)/log 2 := by
    rw [sdBits_eq p hp,div_mul_eq_mul_div]
    exact div_lt_div_of_pos_right (by linarith) h2
  apply h1.trans_le
  apply le_liminf_of_le hb.isCoboundedUnder_ge
  filter_upwards [hr,hm,hg,eventually_ge_atTop n₀,eventually_gt_atTop 0]
    with n hr' hm' hg' hn hn'
  obtain ⟨C,hC,hf⟩ := (hD n hn _ hr').1
  rw [Xfree,correction_eq,← hC]
  exact div_le_div_of_nonneg_right (residual_gt p hn' (hg' _ hr' hm' C hf)).le h2.le

theorem theorem4 (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hd : 2 ≤ Fintype.card A) (hne : ∃ i, p i ≠ 1/(Fintype.card A:ℝ))
    {e : ℝ} (he : 0 < e) (he' : e < 1) :
    ∃ (c z : ℝ) (i : A), (∀ j, p i ≤ p j) ∧ p i < c ∧ c < 1/(Fintype.card A:ℝ) ∧
      IsGreatest {x : ℝ | 0 ≤ x ∧ x ≤ 1/(Fintype.card A:ℝ) ∧
        ∀ t ∈ allGains p x, t ≤ e} c ∧ IsLUB (allGains p c) e ∧
      Phi z = 1-e ∧ (∀ y, Phi y = 1-e → y=z) ∧
      ∀ r : ℕ → ℕ, linearGrowth r →
        (∀ η : ℝ, 0 < η → η < 1 →
          (∀ᶠ n in atTop, Ncal p (r n) n e η ∈ calLengths p (r n) n e η) ∧
          Tendsto (fun n => correction p (p i) n (r n) (Ncal p (r n) n e η))
            atTop (nhds (sdBits p*z))) ∧
        (Tendsto (fun n : ℕ => (r n:ℝ)/√(n:ℝ)) atTop (nhds 0) →
          Tendsto (Xfree p c e r) atTop (nhds (sdBits p*z))) ∧
        (longMemory r → sdBits p*z < liminf (Xfree p c e r) atTop) ∧
        (0 < liminf (fun n : ℕ => (r n:ℝ)/√(n:ℝ)) atTop →
          sdBits p*z < liminf (Xfree p c e r) atTop) := by
  obtain ⟨c,⟨i,hi,hic⟩,hc',hm,hl,_,_⟩ := theorem1_nonuniform p hp hs hd hne he he'
  obtain ⟨z,hz,hu⟩ := quantile he he'
  have hv := variance_pos p hp hs hne
  have hc := (hp i).trans hic
  have hc1 : c ≤ 1/2 := hc'.le.trans
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd))
  have cap : (Fintype.card A:ℝ)*c < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp hc'
  refine ⟨c,z,i,hi,hic,hc',hm,hl,hz,hu,?_⟩
  intro r gr
  have hlong := long_limit p hp hs hv he he' hz r gr hc hc1 cap hl
  exact ⟨fun _ hη _ => calibrated_limit p hp hs hv he he' hz r gr hi hη,
    short_limit p hp hs hv he he' hz r gr hc hc1 cap hl,
    hlong,fun h => hlong (long_of_liminf r h)⟩

end Observer
end

-- RHProfile.lean

/-! The floor at a restricted reference mass, and the reciprocal price. -/
noncomputable section
namespace Observer
open Real Filter Finset Normal Topology
variable {A : Type} [Fintype A] (p : A → ℝ)

def profileSet (c e a : ℝ) := {b : ℝ | (0 ≤ b ∧ b ≤ c) ∧ ∀ n, F p b n a 1 ≤ a+e}
def profile (c e a : ℝ) := sSup (profileSet p c e a)
def discount (e x : ℝ) := max (1-e) (Phi (x/sdBits p))
def floorAt (c e x : ℝ) := profile p c e (discount p e x)
def price (b : ℝ) := -log b/log 2
def speed (c e x : ℝ) := 1/price (floorAt p c e x)

theorem profile_mono (hs : ∑ i, p i = 1) (hp : ∀ i, 0 ≤ p i) (b : ℝ)
    (n : ℕ) {a z : ℝ} (h : a ≤ z) (y : ℝ) :
    F p b n z y - z ≤ F p b n a y - a := by
  induction n generalizing a z y with
  | zero =>
    rw [F,F]
    rcases le_total z y with hz | hz
    · rw [max_eq_right hz,max_eq_right (h.trans hz)]; linarith
    · rw [max_eq_left hz,sub_self]; exact sub_nonneg.mpr (le_max_left _ _)
  | succ n ih =>
    let q (x : ℝ) (i : A) := F p b n (x*p i) (y*b)
    have h1 := sum_le_sum (s:=univ) (fun i _ => ih (mul_le_mul_of_nonneg_right h (hp i)) (y*b))
    rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,hs,mul_one,← mul_sum,hs,mul_one] at h1
    rw [F,F,← max_sub_sub_right,← max_sub_sub_right]
    exact max_le_max (by linarith) h1

variable {c e : ℝ} {i : A}

theorem profile_max (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hi : ∀ j, p i ≤ p j)
    (hic : p i ≤ c) (a : ℝ) (ha : 1-e ≤ a) (ha' : a ≤ 1) :
    IsGreatest (profileSet p c e a) (profile p c e a) ∧ p i ≤ profile p c e a := by
  have h0 : p i ∈ profileSet p c e a := by
    refine ⟨⟨(hp i).le,hic⟩,?_⟩
    intro n
    have h := F_mono p (p i) (fun i => (hp i).le) (hp i).le n ha' (le_refl (1:ℝ))
    rw [free_floor p hs (p i) (hp i).le hi n zero_le_one le_rfl] at h
    linarith
  have hcompact : IsCompact (profileSet p c e a) := by
    have heq : profileSet p c e a = Set.Icc 0 c ∩ ⋂ n : ℕ, {b | F p b n a 1 ≤ a+e} := by
      ext b
      simp only [profileSet,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter,Set.mem_Icc]
    rw [heq]
    exact isCompact_Icc.inter_right (isClosed_iInter fun n =>
      isClosed_le (cont_c p n a (fun _ => 1) continuous_const) continuous_const)
  obtain ⟨x,hx⟩ := hcompact.exists_isGreatest ⟨_,h0⟩
  rw [profile,hx.csSup_eq]
  exact ⟨hx,hx.2 h0⟩

structure Source (c e : ℝ) (i : A) : Prop where
  hp : ∀ j, 0 < p j
  hs : ∑ j, p j = 1
  hv : 0 < variance p
  hi : ∀ j, p i ≤ p j
  hic : p i < c
  hc : c ≤ 1/2
  cap : (Fintype.card A:ℝ)*c < 1
  he : 0 < e
  he' : e < 1
  root : IsLUB (allGains p c) e

namespace Source
variable {p} (S : Source p c e i)
include S

theorem cpos : 0 < c := (S.hp i).trans S.hic
theorem clt : c < 1 := by linarith [S.hc]
theorem dbounds (x : ℝ) : 1-e ≤ discount p e x ∧ discount p e x < 1 :=
  ⟨le_max_left _ _, max_lt (by linarith [S.he]) (phi_bounds _).2⟩
theorem posSD : 0 < sdBits p := by
  rw [sdBits_eq p S.hp]
  exact div_pos (sqrt_pos_of_pos S.hv) (log_pos (by norm_num))

theorem maximal (x : ℝ) :
    IsGreatest (profileSet p c e (discount p e x)) (floorAt p c e x) ∧
      p i ≤ floorAt p c e x :=
  profile_max p S.hp S.hs S.hi S.hic.le _ (S.dbounds x).1 (S.dbounds x).2.le

theorem floor_limits (x : ℝ) : 0 < floorAt p c e x ∧ floorAt p c e x < c := by
  obtain ⟨hmax,hmin⟩ := S.maximal x
  refine ⟨(S.hp i).trans_le hmin,lt_of_le_of_ne hmax.1.1.2 ?_⟩
  intro heq
  letI : Nonempty A := ⟨i⟩
  obtain ⟨k,hk⟩ := strict_reference p S.hp S.hs S.cpos S.clt.le S.cap S.he S.root (S.dbounds x).2
  exact (not_lt_of_ge (hmax.1.2 k)) (by rw [heq]; exact hk)

theorem floor_mono : Monotone (floorAt p c e) := by
  intro x y h
  have hl : discount p e x ≤ discount p e y :=
    max_le_max le_rfl (phi_strict.monotone (div_le_div_of_nonneg_right h S.posSD.le))
  have hh := (S.maximal x).1.1
  apply (S.maximal y).1.2
  refine ⟨hh.1,?_⟩
  intro n
  have H := profile_mono p S.hs (fun i => (S.hp i).le) (floorAt p c e x) n hl 1
  linarith only [H,hh.2 n]

omit S in
theorem price_pos {b : ℝ} (hb : 0 < b) (hb' : b < 1) : 0 < price b :=
  div_pos (neg_pos.mpr (log_neg hb hb')) (log_pos (by norm_num))

omit S in
theorem price_decr {a b : ℝ} (ha : 0 < a) (h : a ≤ b) : price b ≤ price a :=
  div_le_div_of_nonneg_right (neg_le_neg (log_le_log ha h)) (log_pos (by norm_num)).le

theorem pc : 0 < price c := price_pos S.cpos S.clt
theorem speed_mono : Monotone (speed p c e) := by
  intro x y h
  have hy := S.floor_limits y
  exact one_div_le_one_div_of_le (price_pos hy.1 (hy.2.trans S.clt))
    (price_decr (S.floor_limits x).1 (S.floor_mono h))

theorem speed_bounds (x : ℝ) : 0 < speed p c e x ∧ speed p c e x < 1/price c := by
  obtain ⟨ha,hb⟩ := S.floor_limits x
  exact ⟨one_div_pos.mpr (price_pos ha (hb.trans S.clt)),
    one_div_lt_one_div_of_lt S.pc (div_lt_div_of_pos_right
      (neg_lt_neg (log_lt_log ha hb)) (log_pos (by norm_num)))⟩

theorem near_floor (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧ b < c ∧ p i ≤ b ∧ 1/price b ≤ speed p c e x + δ ∧
      ∃ k, discount p e x + e < F p b k (discount p e x) 1 := by
  obtain ⟨ha,hb⟩ := S.floor_limits x
  have hc : ContinuousAt (fun b => 1/price b) (floorAt p c e x) :=
    continuousAt_const.div ((Real.continuousAt_log ha.ne').neg.div_const _) (price_pos ha (hb.trans S.clt)).ne'
  have H : ∀ᶠ b in 𝓝 (floorAt p c e x), 1/price b < speed p c e x+δ ∧ b < c :=
    (hc.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))).and (gt_mem_nhds hb)
  obtain ⟨b,h,hb'⟩ := ((eventually_nhdsWithin_of_eventually_nhds H).and
    (self_mem_nhdsWithin (s:=Set.Ioi (floorAt p c e x)))).exists
  have hb0 : floorAt p c e x < b := hb'
  refine ⟨b,ha.trans hb0,h.2,(S.maximal x).2.trans hb0.le,h.1.le,?_⟩
  by_contra! h'
  exact (not_le_of_gt hb0) ((S.maximal x).1.2 ⟨⟨(ha.trans hb0).le,h.2.le⟩,h'⟩)

end Source
end Observer
end

-- RHCharge.lean

/-! An integral bound on the number of letters remaining. Shifting the
integration endpoint by 3δ takes care of steps crossing an interval boundary. -/
noncomputable section
namespace Observer
open Real Filter Finset intervalIntegral
open MeasureTheory (volume)
variable {A : Type} [Fintype A] {p : A → ℝ} {c e z : ℝ} {i : A}

def credit (p : A → ℝ) (c e z δ x : ℝ) :=
  (∫ t in z..x+3*δ, speed p c e t) + δ*(x+3*δ-z)

namespace Source
variable (S : Source p c e i)
include S

theorem area_step (z : ℝ) {x y : ℝ} (h : x ≤ y) :
    (y-x)*speed p c e x ≤ (∫ t in z..y, speed p c e t) - ∫ t in z..x, speed p c e t ∧
    (∫ t in z..y, speed p c e t) - (∫ t in z..x, speed p c e t) ≤ (y-x)*(1/price c) := by
  have hi (u v : ℝ) : IntervalIntegrable (speed p c e) volume u v := S.speed_mono.intervalIntegrable
  have h1 := integral_mono_on h (continuous_const.intervalIntegrable x y) (hi x y)
    (fun t ht => S.speed_mono ht.1)
  have h2 := integral_mono_on h (hi x y) (continuous_const.intervalIntegrable x y)
    (fun t _ => (S.speed_bounds t).2.le)
  rw [integral_const,smul_eq_mul] at h1 h2
  have hh := integral_add_adjacent_intervals (hi z x) (hi x y)
  constructor <;> linarith only [hh,h1,h2]

theorem credit_mono (z : ℝ) {δ : ℝ} (hd : 0 < δ) : Monotone (credit p c e z δ) := by
  intro x y h
  have h1 := (S.area_step z (show x+3*δ ≤ y+3*δ by linarith)).1
  have h2 := mul_nonneg (sub_nonneg.mpr h) (S.speed_bounds (x+3*δ)).1.le
  unfold credit
  linarith only [h1,h2,mul_le_mul_of_nonneg_left h hd.le]

theorem credit_nonneg {x δ : ℝ} (hd : 0 < δ) (h : z-δ ≤ x) :
    0 ≤ credit p c e z δ x := by
  have hh : z-3*δ ≤ x := by linarith
  apply le_trans _ (S.credit_mono z hd hh)
  simp [credit]

theorem pay {x y u b δ a : ℝ} (hd : 0 < δ) (hb : 0 < price b)
    (hs : 1/price b ≤ speed p c e (u+δ) + δ)
    (hx : u-δ ≤ x) (ha : 0 ≤ a) (hsmall : a*price b ≤ δ)
    (hy : y ≤ x-a*price b) :
    a + credit p c e z δ y ≤ credit p c e z δ x := by
  have hm := S.credit_mono z hd hy
  have h1 : u+δ ≤ x-a*price b+3*δ := by linarith
  have h2 : x-a*price b+3*δ ≤ x+3*δ := by linarith [mul_nonneg ha hb.le]
  have h3 := (S.area_step z h2).1
  rw [show x+3*δ-(x-a*price b+3*δ) = a*price b by ring] at h3
  have h4 := mul_le_mul_of_nonneg_left (hs.trans
    (add_le_add (S.speed_mono h1) le_rfl)) (mul_nonneg ha hb.le)
  rw [mul_assoc a (price b) (1/price b),mul_div_cancel₀ _ hb.ne',mul_one] at h4
  unfold credit at *
  linarith only [hm,h3,h4]

theorem credit_end {U δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    credit p c e z δ (U+2*δ) ≤ (∫ t in z..U, speed p c e t) +
      δ*(5*(1/price c)+(U-z)+5) := by
  have h := (S.area_step z (show U ≤ U+2*δ+3*δ by linarith)).2
  unfold credit
  linarith only [h,mul_le_mul_of_nonneg_left hd' hd.le]

end Source

variable [DecidableEq A]

def level (p : A → ℝ) (C : Circle A) (n : ℕ) (s : List A) :=
  (log C.size + log (C.mass s) - n*entropy p) / (log 2*√(n:ℝ))

omit [Fintype A] in
theorem mass_log (C : Circle A) (s v : List A) {b : ℝ} (hb : 0 < b) (hm : 0 < C.mass s)
    (hv : 0 < C.mass (s++v)) (h : C.mass (s++v) < C.mass s*b^v.length) :
    log (C.mass (s++v)) < log (C.mass s) + v.length*log b := by
  have hh := log_lt_log hv h
  rwa [log_mul hm.ne' (pow_ne_zero _ hb.ne'),log_pow] at hh

theorem level_fall (p : A → ℝ) (C : Circle A) (s v : List A) {n : ℕ} (hn : 0 < n)
    {b : ℝ} (hb : 0 < b) (hm : 0 < C.mass s)
    (hv : 0 < C.mass (s++v)) (h : C.mass (s++v) < C.mass s*b^v.length) :
    level p C n (s++v) ≤ level p C n s - (v.length/√(n:ℝ))*price b := by
  have ht := mass_log C s v hb hm hv h
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have he : (v.length/√(n:ℝ))*price b =
      -(v.length*log b)/(log 2*√(n:ℝ)) := by unfold price; ring
  rw [he,level,level,← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end Observer
end

-- RHCells.lean

/-! One finite cover of the level range works simultaneously for
every ring and for all pasts up to the prescribed length. -/
noncomputable section
namespace Observer
open Real Filter Finset Normal
variable {A : Type} [Fintype A] [DecidableEq A] {p : A → ℝ} {c e Z δ : ℝ} {i : A}

def stepAt (p : A → ℝ) (c e Z δ : ℝ) (n r : ℕ) (C : Circle A) (s : List A) :=
  ∃ v : List A, 0 < v.length ∧ (s++v).length ≤ r ∧ level p C n (s++v) ≤ level p C n s ∧
    v.length/√(n:ℝ) + credit p c e Z δ (level p C n (s++v)) ≤
      credit p c e Z δ (level p C n s)

def covered (p : A → ℝ) (c e Z δ L U : ℝ) :=
  ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) (C : Circle A), fits p C.mass r n e →
    ∀ s : List A, s.length + k ≤ r → L ≤ level p C n s → level p C n s ≤ U →
      stepAt p c e Z δ n r C s

namespace Source
variable (S : Source p c e i)
include S

omit [DecidableEq A] in
theorem discounted {x : ℝ} (hd : 0 < δ) :
    ∃ y : ℝ, x*log 2 < sigma p*y ∧ Phi y < discount p e (x+δ) := by
  let y := (x+δ/2)/sdBits p
  refine ⟨y,?_,?_⟩
  · have h : y*sdBits p = x+δ/2 := div_mul_cancel₀ _ S.posSD.ne'
    rw [sdBits_eq p S.hp,← mul_div_assoc,div_eq_iff (log_pos (by norm_num : (1:ℝ)<2)).ne'] at h
    linarith [mul_pos hd (log_pos (by norm_num : (1:ℝ)<2))]
  · exact lt_of_lt_of_le (phi_strict (div_lt_div_of_pos_right (by linarith) S.posSD)) (le_max_right _ _)

theorem cover_cell (Z x : ℝ) (hd : 0 < δ) : covered p c e Z δ (x-δ) x := by
  letI : Nonempty A := ⟨i⟩
  obtain ⟨b,hb,hbc,_,hb',k,hk⟩ := S.near_floor (x+δ) hd
  obtain ⟨y,hy,hy'⟩ := S.discounted (x:=x) hd
  have pr := price_pos hb (hbc.trans S.clt)
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨k,?_⟩
  filter_upwards [restrict_eventually p S.hp S.hs S.hv k hy hy',
    absorb hd (k*price b),eventually_gt_atTop 0] with n H hsize hn
  intro r C hf s hlen hlo hhi
  have hx : 0 < √(n:ℝ) := by positivity
  have hh : log C.size + log (C.mass s) ≤ n*entropy p + x*log 2*√(n:ℝ) := by
    rw [level,div_le_iff₀ (by positivity)] at hhi
    linarith
  have pass := shorten p C.mass C.shifts n r e ((fits_iff p S.hs C.mass C.consis r n e).mp hf)
  obtain ⟨hm,ht⟩ := pass s (by omega)
  obtain ⟨v,hv,hk',hdrop⟩ := restricted_drop p b C.mass C.consis k s hm hk (H C s e ht hh hm)
  have hlen' : (s++v).length ≤ r := by rw [List.length_append]; omega
  have hfall := level_fall p C s v hn hb hm (pass _ hlen').1 hdrop
  have ha : 0 ≤ (v.length:ℝ)/√(n:ℝ) := by positivity
  have hsmall : (v.length/√(n:ℝ))*price b ≤ δ := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hx]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk') pr.le).trans hsize
  exact ⟨v,hv,hlen',hfall.trans (sub_le_self _ (mul_nonneg ha pr.le)),
    S.pay hd pr hb' hlo ha hsmall hfall⟩

theorem cover_grid (Z : ℝ) (hd : 0 < δ) (j : ℕ) :
    covered p c e Z δ (Z-δ) (Z+j*δ) := by
  induction j with
  | zero => simpa using S.cover_cell Z Z hd
  | succ j ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨u,hu⟩ := S.cover_cell Z (Z+((j+1:ℕ):ℝ)*δ) hd
    refine ⟨max k u,?_⟩
    filter_upwards [hk,hu] with n h1 h2
    intro r C h s hs hlo hhi
    rcases le_total (level p C n s) (Z+j*δ) with h'|h'
    · exact h1 r C h s (by omega) hlo h'
    · exact h2 r C h s (by omega) (by push_cast; linarith) hhi

theorem cover_all (Z U : ℝ) (hd : 0 < δ) : covered p c e Z δ (Z-δ) U := by
  obtain ⟨j,hj⟩ := exists_nat_ge ((U-Z)/δ)
  rw [div_le_iff₀ hd] at hj
  obtain ⟨k,hk⟩ := S.cover_grid Z hd j
  refine ⟨k,?_⟩
  filter_upwards [hk] with n h
  exact fun r C hf s hs hlo hhi => h r C hf s hs hlo (by linarith)

theorem level_lower {z : ℝ} (hz : Phi z = 1-e) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) (C : Circle A), fits p C.mass r n e →
      ∀ s : List A, s.length ≤ r → sdBits p*z-δ ≤ level p C n s := by
  letI : Nonempty A := ⟨i⟩
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have hh : (sdBits p*z-δ)*log 2 < sigma p*z := by
    rw [sdBits_eq p S.hp,div_mul_eq_mul_div, sub_mul, div_mul_cancel₀ _ hl.ne']
    linarith [mul_pos hd hl]
  filter_upwards [support_eventually p S.hp S.hs S.hv hh hz,eventually_gt_atTop 0] with n H hn
  intro r C hf s hs
  rw [level,le_div_iff₀ (by positivity)]
  linarith only [H r C hf s hs]

end Source
end Observer
end

-- RHCount.lean

/-! Count the remaining positions by induction on the length still to fill. -/
noncomputable section
namespace Observer.Source
open Real Filter Finset Normal
variable {A : Type} [Fintype A] [DecidableEq A] {p : A → ℝ} {c e z δ : ℝ} {i : A}
variable (S : Source p c e i)
include S

theorem count (hz : Phi z = 1-e) (hd : 0 < δ) (U : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) (C : Circle A), fits p C.mass r n e →
      ∀ s : List A, s.length ≤ r → level p C n s ≤ U →
        (r:ℝ) ≤ s.length + (credit p c e (sdBits p*z) δ (level p C n s)+δ)*√(n:ℝ) := by
  obtain ⟨k,hk⟩ := S.cover_all (sdBits p*z) U hd
  filter_upwards [hk,S.level_lower hz hd,absorb hd k,eventually_gt_atTop 0]
    with n hstep hlo hsize hn
  intro r C hf s
  have hx : 0 < √(n:ℝ) := by positivity
  suffices aux : ∀ l : ℕ, ∀ t : List A, t.length+l=r → level p C n t ≤ U →
      (r:ℝ) ≤ t.length + (credit p c e (sdBits p*z) δ (level p C n t)+δ)*√(n:ℝ) by
    intro h h'
    exact aux (r-s.length) s (by omega) h'
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro t hl h
    have ht := hlo r C hf t (by omega)
    by_cases hkl : l ≤ k
    · have hh : (r:ℝ) ≤ (t.length:ℝ) + k := by exact_mod_cast (show r ≤ t.length+k by omega)
      linarith only [hh,hsize,mul_nonneg (S.credit_nonneg hd ht) hx.le]
    obtain ⟨v,hv,hlen,hfall,hpay⟩ := hstep r C hf t (by omega) ht h
    rw [List.length_append] at hlen
    have hh := ih (l-v.length) (by omega) (t++v)
      (by rw [List.length_append]; omega) (hfall.trans h)
    rw [List.length_append,Nat.cast_add] at hh
    have hh' := mul_le_mul_of_nonneg_right hpay hx.le
    rw [add_mul,div_mul_cancel₀ _ hx.ne'] at hh'
    linarith only [hh,hh']

end Observer.Source
end

-- RHReserve.lean

/-! Apply the count to the last floor (κ √n) positions of a minimum ring. -/
noncomputable section
namespace Observer.Source
open Real Filter Finset Normal
variable {A : Type} [Fintype A] [DecidableEq A] {p : A → ℝ} {c e z κ δ R X : ℝ} {i : A}
variable (S : Source p c e i)
include S

theorem reserve (hz : Phi z = 1-e) (hR : 0 ≤ R) (hk : 0 < κ) (hd : 0 < δ)
    (hd' : δ ≤ 1) (X : ℝ) :
    let Z := sdBits p*z
    let U := X+κ*price c
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, (r:ℝ) ≤ R*n → κ*√(n:ℝ) ≤ r →
      ∀ C : Circle A, fits p C.mass r n e → correction p c n r C.size < X+δ →
        κ ≤ (∫ t in Z..U, speed p c e t) + δ*(5*(1/price c)+(U-Z)+7) := by
  letI : Nonempty A := ⟨i⟩
  intro Z U
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have hlog := log_neg S.cpos S.clt
  filter_upwards [cheap_prefix p S.hp S.hs S.cpos S.hc S.cap S.he S.root hR (mul_pos hd h2),
    S.count hz hd (U+2*δ),absorb hd 1,eventually_gt_atTop 0] with n h1 h2' h3 hn
  intro r hr hkr C hf hx
  let l := ⌊κ*√(n:ℝ)⌋₊
  have hl₁ : (l:ℝ) ≤ κ*√(n:ℝ) := Nat.floor_le (by positivity)
  have hl₂ : κ*√(n:ℝ) < (l:ℝ)+1 := Nat.lt_floor_add_one _
  have hlr : l ≤ r := Nat.cast_le.mp (hl₁.trans hkr)
  obtain ⟨u,hu,_,hm⟩ := h1 r hr C hf (r-l) (Nat.sub_le _ _)
  rw [Nat.cast_sub hlr] at hm
  rw [correction_eq,div_lt_iff₀ h2,residual,div_lt_iff₀ (by positivity)] at hx
  have hstart : level p C n u ≤ U+2*δ := by
    rw [level,div_le_iff₀ (by positivity)]
    have heq : price c * log 2 = -log c := div_mul_cancel₀ _ h2.ne'
    unfold U
    linarith only [hx,hm,mul_le_mul_of_nonpos_right hl₁ hlog.le,
      congrArg (fun x : ℝ => κ*x*√(n:ℝ)) heq]
  have hh := h2' r C hf u (by omega) hstart
  rw [hu,Nat.cast_sub hlr] at hh
  have h4 := (S.credit_mono Z hd hstart).trans (S.credit_end hd hd')
  apply le_of_mul_le_mul_right _ (by positivity : 0 < √(n:ℝ))
  linarith only [hh,hl₂,h3,mul_le_mul_of_nonneg_right h4 (sqrt_nonneg (n:ℝ))]

theorem integral_first (hz : Phi z = 1-e) (r : ℕ → ℕ) (gr : linearGrowth r)
    (hk : 0 < κ) (hm : ∀ᶠ n : ℕ in atTop, κ*√(n:ℝ) ≤ r n) :
    κ ≤ ∫ t in sdBits p*z..liminf (Xfree p c e r) atTop + κ*price c, speed p c e t := by
  letI : Nonempty A := ⟨i⟩
  let X := liminf (Xfree p c e r) atTop
  let Z := sdBits p*z
  let U := X+κ*price c
  let B := 5*(1/price c)+(U-Z)+7
  let I := ∫ t in Z..U, speed p c e t
  have hZ : Z < X := long_limit p S.hp S.hs S.hv S.he S.he' hz r gr S.cpos S.hc S.cap
    S.root ⟨κ,hk,hm⟩
  have hB : 0 < B := by
    have hU : 0 < U-Z := by unfold U; linarith only [hZ,mul_pos hk S.pc]
    have := S.pc
    unfold B
    positivity
  change κ ≤ I
  by_contra! hb
  let δ := min 1 ((κ-I)/(2*B))
  have hd : 0 < δ := lt_min zero_lt_one (div_pos (sub_pos.mpr hb) (by positivity))
  have hd' : δ ≤ 1 := min_le_left _ _
  have hsmall : δ*(2*B) ≤ κ-I :=
    (le_div_iff₀ (by positivity : 0 < 2*B)).mp (min_le_right _ _)
  obtain ⟨R,hR,hr⟩ := gr
  obtain ⟨D,_,n₀,hD⟩ := rate_nats p S.hp S.hs S.he S.he' S.cpos S.hc S.cap S.root R hR
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have hbnd : IsBoundedUnder (· ≤ ·) atTop (Xfree p c e r) := by
    apply isBoundedUnder_of_eventually_le (a:=D/log 2)
    filter_upwards [hr,eventually_ge_atTop n₀,eventually_gt_atTop 0] with n h hn hn'
    rw [Xfree,correction_eq]
    apply div_le_div_of_nonneg_right _ h2.le
    rw [residual,div_le_iff₀ (by positivity)]
    exact (abs_le.mp (hD n hn _ h).2).2
  have freq := frequently_lt_of_liminf_lt hbnd.isCoboundedUnder_ge (lt_add_of_pos_right X hd)
  obtain ⟨n,hx,hr',hm',hn,hres⟩ := (freq.and_eventually (hr.and (hm.and
    ((eventually_ge_atTop n₀).and (S.reserve hz hR hk hd hd' X))))).exists
  obtain ⟨C,hC,hf⟩ := (hD n hn _ hr').1
  rw [Xfree,← hC] at hx
  have h : κ ≤ I + δ*B := hres _ hr' hm' C hf hx
  linarith only [hsmall,h,hb]

end Observer.Source
end

-- RHIntegral.lean

/-! Both integral inequalities and the explicit lower bound independent of X. -/
noncomputable section
namespace Observer.Source
open Real Filter Finset Normal intervalIntegral
open MeasureTheory (volume)
variable {A : Type} [Fintype A] [DecidableEq A] {p : A → ℝ} {c e z κ : ℝ} {i : A}
variable (S : Source p c e i)
include S

omit [DecidableEq A] in
theorem actual_discount (hz : Phi z = 1-e) {x : ℝ} (hx : sdBits p*z ≤ x) :
    discount p e x = Phi (x/sdBits p) := by
  rw [discount,← hz]
  exact max_eq_right (phi_strict.monotone ((le_div_iff₀ S.posSD).mpr (by rwa [mul_comm])))

omit [DecidableEq A] in
theorem surplus (Z U : ℝ) :
    (∫ t in Z..U, 1-price c*speed p c e t) =
    (U-Z)-price c*(∫ t in Z..U, speed p c e t) := by
  have hi : IntervalIntegrable (speed p c e) volume Z U := S.speed_mono.intervalIntegrable
  rw [integral_sub (continuous_const.intervalIntegrable Z U) (hi.const_mul _),
    integral_const,smul_eq_mul,mul_one,integral_const_mul]

omit [DecidableEq A] in
theorem surplus_mono (Z : ℝ) {x y : ℝ} (h : x ≤ y) :
    (∫ t in Z..x, 1-price c*speed p c e t) ≤ ∫ t in Z..y, 1-price c*speed p c e t := by
  rw [S.surplus,S.surplus]
  have hh := mul_le_mul_of_nonneg_right (S.area_step Z h).2 S.pc.le
  rw [mul_assoc (y-x),one_div,inv_mul_cancel₀ S.pc.ne',mul_one] at hh
  linarith only [hh]

omit [DecidableEq A] in
theorem integral_iff (Z X κ : ℝ) :
    κ ≤ (∫ t in Z..X+κ*price c, speed p c e t) ↔
      Z + (∫ t in Z..X+κ*price c, 1-price c*speed p c e t) ≤ X := by
  rw [S.surplus]
  constructor
  · intro h
    linarith only [mul_le_mul_of_nonneg_left h S.pc.le]
  · intro h
    apply le_of_mul_le_mul_left _ S.pc
    linarith only [h]

theorem integral_bound (hz : Phi z = 1-e) (r : ℕ → ℕ) (gr : linearGrowth r)
    (hk : 0 < κ) (hm : ∀ᶠ n : ℕ in atTop, κ*√(n:ℝ) ≤ r n) :
    let X := liminf (Xfree p c e r) atTop
    let Z := sdBits p*z
    κ ≤ (∫ t in Z..X+κ*price c, speed p c e t) ∧
    Z + (∫ t in Z..X+κ*price c, 1-price c*speed p c e t) ≤ X ∧
    Z + (∫ t in Z..Z+κ*price c, 1-price c*speed p c e t) ≤ X := by
  letI : Nonempty A := ⟨i⟩
  intro X Z
  have hZ : Z < X := long_limit p S.hp S.hs S.hv S.he S.he' hz r gr S.cpos S.hc S.cap
    S.root ⟨κ,hk,hm⟩
  have h := S.integral_first hz r gr hk hm
  have h' := (S.integral_iff Z X κ).mp h
  exact ⟨h,h',(add_le_add le_rfl (S.surplus_mono Z (add_le_add hZ.le le_rfl))).trans h'⟩

omit S [DecidableEq A] in
theorem memory_below (r : ℕ → ℕ)
    (h : κ < liminf (fun n : ℕ => (r n:ℝ)/√(n:ℝ)) atTop) :
    ∀ᶠ n : ℕ in atTop, κ*√(n:ℝ) ≤ r n := by
  have hb : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => (r n:ℝ)/√(n:ℝ)) :=
    isBoundedUnder_of_eventually_ge (a:=0) (Eventually.of_forall (fun _ => by positivity))
  filter_upwards [eventually_lt_of_lt_liminf h hb,eventually_gt_atTop 0] with n hn hp
  exact ((lt_div_iff₀ (by positivity : 0 < √(n:ℝ))).mp hn).le

theorem integral_liminf (hz : Phi z = 1-e) (r : ℕ → ℕ) (gr : linearGrowth r)
    (hk : 0 < κ) (hm : κ < liminf (fun n : ℕ => (r n:ℝ)/√(n:ℝ)) atTop) :
    let X := liminf (Xfree p c e r) atTop
    let Z := sdBits p*z
    κ ≤ (∫ t in Z..X+κ*price c, speed p c e t) ∧
    Z + (∫ t in Z..X+κ*price c, 1-price c*speed p c e t) ≤ X ∧
    Z + (∫ t in Z..Z+κ*price c, 1-price c*speed p c e t) ≤ X :=
  S.integral_bound hz r gr hk (memory_below r hm)

end Observer.Source
end

-- RHExample.lean

/-! Exact separation for the 1/5 coin. -/
noncomputable section
namespace Observer
open Real Finset Filter intervalIntegral Normal
open MeasureTheory (volume)

theorem F_parameter {A : Type} [Fintype A] (p : A → ℝ) {b c : ℝ} (hb : 0 ≤ b) (h : b ≤ c)
    (n : ℕ) (z : ℝ) {y w : ℝ} (hy : 0 ≤ y) (hw : y ≤ w) :
    F p b n z y ≤ F p c n z w := by
  induction n generalizing y w z with
  | zero => exact max_le_max le_rfl hw
  | succ n ih =>
    rw [F,F]
    exact max_le_max hw (sum_le_sum fun i _ =>
      ih _ (mul_nonneg hy hb) (mul_le_mul hw h hb (hy.trans hw)))

theorem price_log (x : ℝ) : price x = logb 2 (1/x) := by
  rw [one_div,logb_inv,logb,price,neg_div]

theorem log_two : logb 2 2 = 1 := div_self (log_pos (by norm_num : (1:ℝ)<2)).ne'

theorem one_bit : price (1/5) - price (2/5) = 1 := by
  rw [price_log,price_log,← logb_div (by norm_num) (by norm_num)]
  convert log_two using 2
  norm_num

theorem biased_source : Source biased (2/5) (1/4) true := by
  have hp : ∀ i, 0 < biased i := by intro i; cases i <;> norm_num [biased]
  have hs : ∑ i, biased i = 1 := by rw [Fintype.sum_bool]; norm_num [biased]
  refine ⟨hp,hs,variance_pos biased hp hs ⟨true,by norm_num [biased]⟩,
    by intro i; cases i <;> norm_num [biased],by norm_num [biased],by norm_num,
    by norm_num,by norm_num,by norm_num,?_⟩
  exact (stopping_lub _ _ hs _).mpr (tight biased (1/2) (fun i => (hp i).le) hs
    (by norm_num) (by norm_num) (by norm_num) biased_cut.1 (fun x h _ => biased_cut.2 x h))

theorem biased_sd : sdBits biased = 4/5 := by
  have h : logb 2 (4/5) = 2+logb 2 (1/5) := by
    rw [show (4:ℝ)/5 = 2^2*(1/5) by norm_num,logb_mul (by norm_num) (by norm_num),
      logb_pow,log_two]
    norm_num
  unfold sdBits bits
  simp only [Fintype.sum_bool,biased,if_true,Bool.false_eq_true,if_false,h]
  rw [sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
  ring

theorem biased_speed {z₁ x : ℝ} (hz₁ : Phi z₁ = 17/20) (hx : x ≤ sdBits biased*z₁) :
    speed biased (2/5) (1/4) x ≤ 1/price (39/100) := by
  have ha : discount biased (1/4) x ≤ 17/20 := by
    apply max_le (by norm_num)
    rw [← hz₁]
    exact phi_strict.monotone ((div_le_iff₀ biased_source.posSD).mpr (by rwa [mul_comm]))
  have hf : floorAt biased (2/5) (1/4) x < 39/100 := by
    by_contra! h
    have H := F_parameter biased (by norm_num : (0:ℝ) ≤ 39/100) h 3
      (discount biased (1/4) x) zero_le_one le_rfl
    exact (not_lt_of_ge ((H.trans ((biased_source.maximal x).1.1.2 3)))) (two_words ha)
  exact one_div_le_one_div_of_le (Source.price_pos (by norm_num) (by norm_num))
    (Source.price_decr (biased_source.floor_limits x).1 hf.le)

theorem explicit_gap {z z₁ : ℝ} (hz : Phi z = 3/4) (hz₁ : Phi z₁ = 17/20)
    (r : ℕ → ℕ) (gr : linearGrowth r)
    (hm : ∀ᶠ n : ℕ in atTop, ((4/5*z₁-4/5*z)/price (2/5))*√(n:ℝ) ≤ r n) :
    4/5*z + (4/5*z₁-4/5*z)*(1-price (2/5)/price (39/100)) ≤
      liminf (Xfree biased (2/5) (1/4) r) atTop := by
  have hz' : Phi z = 1-1/4 := by rw [hz]; norm_num
  have hl : (4:ℝ)/5*z < 4/5*z₁ :=
    mul_lt_mul_of_pos_left (phi_strict.lt_iff_lt.mp (by rw [hz,hz₁]; norm_num)) (by norm_num)
  have h := (biased_source.integral_bound hz' r gr (div_pos (sub_pos.mpr hl) biased_source.pc) hm).2.2
  rw [biased_sd,div_mul_cancel₀ _ biased_source.pc.ne',show (4:ℝ)/5*z+(4/5*z₁-4/5*z) = 4/5*z₁ by ring] at h
  apply le_trans _ h
  apply add_le_add le_rfl
  rw [biased_source.surplus]
  have hi : IntervalIntegrable (speed biased (2/5) (1/4)) volume (4/5*z) (4/5*z₁) :=
    biased_source.speed_mono.intervalIntegrable
  have h1 := integral_mono_on hl.le hi (continuous_const.intervalIntegrable _ _)
    (fun t ht => biased_speed hz₁ (by rw [biased_sd]; exact ht.2))
  rw [integral_const,smul_eq_mul] at h1
  rw [div_eq_mul_one_div (price (2/5))]
  linarith only [mul_le_mul_of_nonneg_left h1 biased_source.pc.le]

end Observer
end

-- RHJanusBound.lean

/-! A power bound for the binary stopping problem near the Janus parameters.
With x = y/z, the excess is at most y x^34. Ratios at least 1.03 stop. -/
noncomputable section
namespace Observer.Janus
open Real Finset

def coin (p : ℝ) (i : Bool) := if i then p else 1-p

theorem total (p : ℝ) : ∑ i, coin p i = 1 := by
  rw [Fintype.sum_bool]
  simp [coin]

theorem split (p c z y : ℝ) (n : ℕ) :
    F (coin p) c (n+1) z y =
      max y (F (coin p) c n (z*p) (y*c) + F (coin p) c n (z*(1-p)) (y*c)) := by
  rw [F,Fintype.sum_bool]
  simp [coin]

structure Box (p c : ℝ) : Prop where
  pl : 27639/100000 ≤ p
  ph : p ≤ 27640/100000
  cl : 28639/100000 ≤ c
  ch : c ≤ 28640/100000

namespace Box
variable {p c : ℝ} (B : Box p c)
include B
theorem pp : 0 < p := by linarith [B.pl]
theorem qq : 0 < 1-p := by linarith [B.ph]
theorem cc : 0 < c := by linarith [B.cl]
theorem pc : p ≤ c := by linarith [B.ph,B.cl]
theorem up : c ≤ 1037/1000*p := by linarith [B.ch,B.pl]
theorem down : c ≤ 396/1000*(1-p) := by linarith [B.ch,B.ph]
theorem contraction : c*((1037/1000)^34+(396/1000)^34) ≤ 1 := by
  apply le_trans (mul_le_mul_of_nonneg_right B.ch (by positivity))
  norm_num

theorem super (n : ℕ) {z y u : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y) (hu : 0 ≤ u) (hx : y ≤ u*z) :
    F (coin p) c n z y ≤ z+y*u^34 := by
  have hp := B.pp
  have hq := B.qq
  have hc := B.cc
  have h : y ≤ z+y*u^34 := by
    rcases le_total u 1 with h|h
    · exact (hx.trans (mul_le_of_le_one_left hz h)).trans (le_add_of_nonneg_right (by positivity))
    · exact (le_mul_of_one_le_right hy (one_le_pow₀ h)).trans (le_add_of_nonneg_left hz)
  induction n generalizing z y u with
  | zero => exact max_le (le_add_of_nonneg_right (by positivity)) h
  | succ n ih =>
    rw [split]
    apply max_le h
    have ha : y*c ≤ (u*(1037/1000))*(z*p) := by
      linarith only [mul_le_mul hx B.up hc.le (by positivity)]
    have hb : y*c ≤ (u*(396/1000))*(z*(1-p)) := by
      linarith only [mul_le_mul hx B.down hc.le (by positivity)]
    have child {a v : ℝ} (ha' : 0 ≤ a) (hv : 0 ≤ v) (ht : y*c ≤ v*(z*a)) :
        F (coin p) c n (z*a) (y*c) ≤ z*a+y*c*v^34 := by
      apply ih (by positivity) (by positivity) hv ht
      rcases le_total v 1 with hh|hh
      · exact (ht.trans (mul_le_of_le_one_left (by positivity) hh)).trans
          (le_add_of_nonneg_right (by positivity))
      · exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hh)).trans
          (le_add_of_nonneg_left (by positivity))
    have h1 := child hp.le (by positivity) ha
    have h2 := child hq.le (by positivity) hb
    rw [mul_pow] at h1 h2
    linarith only [h1,h2,mul_le_mul_of_nonneg_left B.contraction (by positivity : 0 ≤ y*u^34)]

theorem crude (n : ℕ) {z y : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y) :
    F (coin p) c n z y ≤ z+y := by
  have hp := B.pp
  have hq := B.qq
  have hc := B.cc
  induction n generalizing z y with
  | zero => exact max_le (le_add_of_nonneg_right hy) (le_add_of_nonneg_left hz)
  | succ n ih =>
    rw [split]
    apply max_le (le_add_of_nonneg_left hz)
    linarith only [ih (z:=z*p) (y:=y*c) (by positivity) (by positivity),
      ih (z:=z*(1-p)) (y:=y*c) (by positivity) (by positivity),
      mul_le_mul_of_nonneg_left B.ch hy,hy]

theorem stop (n : ℕ) {z y : ℝ} (hz : 0 ≤ z) (h : 103/100*z ≤ y) :
    F (coin p) c n z y = y := by
  have hp := B.pp
  have hq := B.qq
  have hc := B.cc
  have hy : 0 ≤ y := le_trans (by positivity) h
  induction n generalizing z y with
  | zero => exact max_eq_right (by linarith)
  | succ n ih =>
    rw [split,ih (z:=z*p) (y:=y*c) (by positivity)
      (by linarith only [mul_le_mul h B.pc hp.le hy]) (by positivity)]
    apply max_eq_left
    rcases le_total (17/10*z) y with hl|hl
    · linarith only [B.crude n (z:=z*(1-p)) (y:=y*c) (by positivity) (by positivity),
        mul_le_mul_of_nonneg_left B.ch hy,mul_le_mul_of_nonneg_left B.pl hz,hl,hz]
    · have hh : y*c ≤ 7/10*(z*(1-p)) := by
        linarith only [mul_le_mul hl B.ch hc.le (by positivity),mul_le_mul_of_nonneg_left B.ph hz,hz]
      have h' := B.super n (by positivity) (by positivity) (by norm_num) hh
      have hx : (7/10:ℝ)^34 ≤ 1/1000 := by norm_num
      linarith only [h',mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ y*c),
        mul_le_mul_of_nonneg_left B.ch hy,mul_le_mul_of_nonneg_left B.pl hz,h,hz]

end Box
end Observer.Janus
end

-- RHJanusPath.lean

/-! Separate the path with one common letter followed by 27 rare letters.
Every second common letter starts a subtree whose total excess is tiny. -/
noncomputable section
namespace Observer.Janus
open Real Finset
def Y (c : ℝ) (j : ℕ) := c*c^j
def Z (p : ℝ) (j : ℕ) := (1-p)*p^j
def err : ℝ := 4/10^29

theorem Y_next (c : ℝ) (j : ℕ) : Y c (j+1) = Y c j*c := by simp [Y,pow_succ,mul_assoc]
theorem Z_next (p : ℝ) (j : ℕ) : Z p (j+1) = Z p j*p := by simp [Z,pow_succ,mul_assoc]

namespace Box
variable {p c : ℝ} (B : Box p c)
include B

theorem side (j n : ℕ) :
    F (coin p) c n (Z p j*(1-p)) (Y c j*c) ≤ Z p j*(1-p)+err := by
  have hp := B.pp
  have hq := B.qq
  have hc := B.cc
  let a : ℝ := 1037/1000
  let d : ℝ := 396/1000
  have ha : 0 < a := by unfold a; norm_num
  have hd : 0 < d := by unfold d; norm_num
  have h1 : Y c j*c ≤ (d^2*a^j)*(Z p j*(1-p)) := by
    have hh : c^2*c^j ≤ (d*(1-p))^2*(a*p)^j := mul_le_mul
      (pow_le_pow_left₀ hc.le B.down _) (pow_le_pow_left₀ hc.le B.up _) (by positivity)
      (by positivity)
    rw [mul_pow,mul_pow] at hh
    unfold Z Y
    linarith only [hh]
  apply (B.super n (by unfold Z; positivity) (by unfold Y; positivity) (by positivity) h1).trans
  apply add_le_add le_rfl
  rw [show Y c j*c*(d^2*a^j)^34 = c^2*d^68*(c*a^34)^j by
    unfold Y
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm j]
    ring]
  have hca : c*a^34 ≤ 1 := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ (396/1000)^34)) hc.le).trans B.contraction
  apply le_trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hca))
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le B.ch 2) (by positivity))
  norm_num [err,d]

theorem below (h26 : Y c 26 ≤ Z p 26) {j : ℕ} (hj : j ≤ 26) : Y c j ≤ Z p j := by
  have hp := B.pp
  have hc := B.cc
  induction hj using Nat.decreasingInduction with
  | self => exact h26
  | of_succ j _ ih =>
    rw [Y_next,Z_next] at ih
    apply le_of_mul_le_mul_right _ hp
    exact (mul_le_mul_of_nonneg_left B.pc (by unfold Y; positivity)).trans ih

theorem path (h26 : Y c 26 ≤ Z p 26) (h27 : 103/100*Z p 27 ≤ Y c 27)
    (n j : ℕ) (hj : j ≤ 27) :
    let E := Y c 27-Z p 27
    F (coin p) c n (Z p j) (Y c j) ≤ Z p j+E+(27-(j:ℝ))*err ∧
    (27 ≤ j+n → Z p j+E ≤ F (coin p) c n (Z p j) (Y c j)) := by
  intro E
  have hp := B.pp
  have hq := B.qq
  have hpos : 0 ≤ Z p 27 := by unfold Z; positivity
  have hE : 0 ≤ E := by unfold E; linarith
  have he : 0 ≤ err := by unfold err; positivity
  induction n generalizing j with
  | zero =>
    rcases hj.eq_or_lt with h|h
    · subst j
      rw [B.stop _ hpos h27]
      unfold E
      norm_num
    · have h' : (j:ℝ) < 27 := by exact_mod_cast h
      rw [F,max_eq_left (B.below h26 (by omega))]
      exact ⟨by linarith only [hE,mul_nonneg (sub_nonneg.mpr h'.le) he],by omega⟩
  | succ n ih =>
    rcases hj.eq_or_lt with h|h
    · subst j
      rw [B.stop _ hpos h27]
      unfold E
      norm_num
    · obtain ⟨h1,h2⟩ := ih (j+1) h
      rw [Z_next,Y_next,Nat.cast_add,Nat.cast_one] at h1
      rw [Z_next,Y_next] at h2
      rw [split]
      constructor
      · apply max_le
        · have h' : (j:ℝ) < 27 := by exact_mod_cast h
          linarith only [B.below h26 (show j ≤ 26 by omega),hE,mul_nonneg (sub_nonneg.mpr h'.le) he]
        · linarith only [h1,B.side j n]
      · intro hl
        apply le_trans _ (le_max_right _ _)
        linarith only [h2 (by omega),F_z (coin p) c (total p) n (Z p j*(1-p)) (Y c j*c)]

theorem root_box (h26 : Y c 26 ≤ Z p 26) (h27 : 103/100*Z p 27 ≤ Y c 27) (n : ℕ) :
    let T := c-p+(Y c 27-Z p 27)
    F (coin p) c n 1 1 ≤ 1+T+27*err ∧
    (28 ≤ n → 1+T ≤ F (coin p) c n 1 1) := by
  intro T
  have hp := B.pp
  have hq := B.qq
  have hpos : 0 ≤ Z p 27 := by unfold Z; positivity
  have he : 0 ≤ err := by unfold err; positivity
  have ht : 0 ≤ T := by unfold T; linarith only [h27,hpos,B.pc]
  cases n with
  | zero => rw [F,max_self]; exact ⟨by linarith,by omega⟩
  | succ n =>
    have hh : 103/100*p ≤ c := by linarith only [B.ph,B.cl]
    rw [split,one_mul,one_mul,one_mul,B.stop _ hp.le hh]
    obtain ⟨h1,h2⟩ := B.path h26 h27 n 0 (by norm_num)
    simp only [Y,Z,pow_zero,mul_one,Nat.cast_zero,sub_zero,zero_add] at h1 h2
    unfold T Y Z at *
    exact ⟨max_le (by linarith only [ht,he]) (by linarith only [h1]),
      fun h => le_trans (by linarith only [h2 (by omega)]) (le_max_right _ _)⟩

end Box
end Observer.Janus
end

-- RHJanusGrid.lean

/-! Rational endpoint certificate. The estimates hold at every depth.
All the numerical comparisons below are between exact rationals. -/
noncomputable section
namespace Observer.Janus
open Real
def bias := (1-1/√5)/2
def loP : ℝ := 276393202250021030359082633126/10^30
def hiP : ℝ := 276393202250021030359082633127/10^30
def lo : ℝ := 2863932022500210102767586890/10^28
def hi : ℝ := 2863932022500210102767586903/10^28

theorem bias_bounds : loP < bias ∧ bias < hiP := by
  have h : (1/√5 : ℝ)^2 = 1/5 := by rw [div_pow,sq_sqrt (by norm_num),one_pow]
  have hp : 0 < (1/√5 : ℝ) := by positivity
  have h1 : 0 < 1-2*hiP := by norm_num [hiP]
  have h2 : 0 < 1-2*loP := by norm_num [loP]
  have h3 : (1-2*hiP)^2 < 1/5 := by norm_num [hiP]
  have h4 : 1/5 < (1-2*loP)^2 := by norm_num [loP]
  unfold bias
  constructor <;> nlinarith

theorem parameters {c : ℝ} (hc : lo ≤ c) (hc' : c ≤ hi) :
    Box bias c ∧ Y c 26 ≤ Z bias 26 ∧ 103/100*Z bias 27 ≤ Y c 27 := by
  obtain ⟨hp,hq⟩ := bias_bounds
  have B : Box bias c := by
    constructor <;> unfold loP hiP lo hi at * <;> linarith only [hp,hq,hc,hc']
  have hL : 0 < lo := by norm_num [lo]
  have hP : 0 < loP := by norm_num [loP]
  have hQ : 0 < 1-hiP := by norm_num [hiP]
  refine ⟨B,?_,?_⟩
  · apply le_trans (mul_le_mul hc' (pow_le_pow_left₀ B.cc.le hc' 26) (by have := B.cc; positivity)
      (B.cc.le.trans hc'))
    apply le_trans _ (mul_le_mul (sub_le_sub_left hq.le 1) (pow_le_pow_left₀ hP.le hp.le 26)
      (by positivity) B.qq.le)
    norm_num [hi,loP,hiP]
  · apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (sub_le_sub_left hp.le 1) (pow_le_pow_left₀ B.pp.le hq.le 27)
        (by have := B.pp; positivity) (by norm_num [loP])) (by norm_num : (0:ℝ) ≤ 103/100))
    apply le_trans _ (mul_le_mul hc (pow_le_pow_left₀ hL.le hc 27) (by positivity) B.cc.le)
    norm_num [lo,loP,hiP]

theorem test_lo : ∀ n, F (coin bias) lo n 1 1 ≤ 1+1/100-1/10^29 := by
  obtain ⟨B,h,h'⟩ := parameters (c:=lo) le_rfl (by norm_num [lo,hi])
  obtain ⟨hp,hq⟩ := bias_bounds
  have hl : (1-hiP)*loP^27 ≤ Z bias 27 :=
    mul_le_mul (sub_le_sub_left hq.le 1) (pow_le_pow_left₀ (by norm_num [loP]) hp.le _)
      (by norm_num [loP]) B.qq.le
  have h1 : 1+(lo-loP+(Y lo 27-(1-hiP)*loP^27))+27*err ≤ 1+1/100-1/10^29 := by
    norm_num [Y,lo,loP,hiP,err]
  intro n
  apply le_trans (B.root_box h h' n).1
  linarith only [h1,hp,hl]

theorem test_hi : 1+1/100 < F (coin bias) hi 28 1 1 := by
  obtain ⟨B,h,h'⟩ := parameters (c:=hi) (by norm_num [lo,hi]) le_rfl
  obtain ⟨hp,hq⟩ := bias_bounds
  have hu : Z bias 27 ≤ (1-loP)*hiP^27 :=
    mul_le_mul (sub_le_sub_left hp.le 1) (pow_le_pow_left₀ B.pp.le hq.le _)
      (by have := B.pp; positivity) (by norm_num [loP])
  have h1 : 1+1/100 < 1+(hi-hiP+(Y hi 27-(1-loP)*hiP^27)) := by
    norm_num [Y,hi,loP,hiP]
  apply lt_of_lt_of_le _ ((B.root_box h h' 28).2 le_rfl)
  linarith only [h1,hq,hu]

end Observer.Janus
end

-- RHJanus.lean

/-! The unique infinite-depth critical floor and the savings over one letter. -/
noncomputable section
namespace Observer.Janus
open Real

theorem bounds {c : ℝ} (hc : 0 ≤ c) (h : IsLUB (allGains (coin bias) c) (1/100)) :
    lo < c ∧ c < hi := by
  have H := (stopping_lub _ _ (total bias) _).mp h
  constructor
  · by_contra! hl
    have he : 1/100 ≤ (1:ℝ)/100-1/10^29 := by
      apply H.2
      rintro _ ⟨n,rfl⟩
      have hh := (F_parameter (coin bias) hc hl n 1 zero_le_one le_rfl).trans (test_lo n)
      change F (coin bias) c n 1 1 - 1 ≤ _
      linarith only [hh]
    norm_num at he
  · by_contra! hl
    have he : F (coin bias) c 28 1 1 - 1 ≤ 1/100 := H.1 ⟨28,rfl⟩
    have hh := test_hi.trans_le (F_parameter (coin bias) (by norm_num [hi]) hl 28 1 zero_le_one le_rfl)
    linarith only [he,hh]

theorem floor :
    ∃ c : ℝ, IsGreatest {x : ℝ | 0 ≤ x ∧ x ≤ 1/2 ∧
        ∀ t ∈ allGains (coin bias) x, t ≤ 1/100} c ∧
      IsLUB (allGains (coin bias) c) (1/100) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1/2 → IsLUB (allGains (coin bias) x) (1/100) → x=c) ∧
      lo < c ∧ c < hi ∧
      286393202250021010276518/10^24 < c ∧ c < 286393202250021010276999/10^24 ∧
      200820/10^22 < bias+1/100-c ∧ bias+1/100-c < 200826/10^22 := by
  obtain ⟨h₀,h₁⟩ := bias_bounds
  have hp : 0 < bias := lt_trans (by norm_num [loP]) h₀
  have hq : bias < 1/2 := h₁.trans (by norm_num [hiP])
  have hpos : ∀ i, 0 < coin bias i := by
    intro i
    cases i <;> simp [coin] <;> linarith
  obtain ⟨c,hc,hc',hl,hu⟩ := unique_stopping_floor (coin bias) (fun i => (hpos i).le)
    (total bias) bias (1/2) (1/100) (by norm_num) (by norm_num) ⟨true,hq.ne⟩ hp hq.le
      (by intro i; cases i <;> simp [coin]; linarith) (by norm_num) (by norm_num)
  have hh := hp.trans hc
  obtain ⟨h1,h2⟩ := bounds hh.le hl
  refine ⟨c,root_maximum _ hpos (total bias) (by norm_num) hh hc'.le hl,hl,hu,h1,h2,
    lt_trans (by norm_num [lo]) h1,h2.trans (by norm_num [hi]),?_,?_⟩
  · unfold loP hi at *
    linarith only [h₀,h2]
  · unfold hiP lo at *
    linarith only [h₁,h1]

end Observer.Janus
end

-- RHLattice.lean

/-! The binary lattice family. Work with a reciprocal likelihood x.
Homogeneity interchanges the child probabilities. -/
noncomputable section
namespace Observer.Lattice
open Real Filter Finset

def p (t : ℝ) := 1/(1+t^2)
def q (t : ℝ) := t^2/(1+t^2)
def c (t : ℝ) := t/(1+t^2)
def law (t : ℝ) (i : Bool) := if i then p t else q t
def reward (x : ℝ) := x-x^2
def payoff (t : ℝ) (j : ℕ) := reward (1/t^j)
def V (t : ℝ) (h : ℕ) (x : ℝ) := F (law t) (c t) h (x^2) x - x^2

variable {t : ℝ}
theorem prob (t : ℝ) : p t + q t = 1 := by
  unfold p q
  rw [← add_div,div_self (by positivity)]
theorem total (t : ℝ) : ∑ i, law t i = 1 := by
  rw [Fintype.sum_bool]
  simpa [law] using prob t

theorem immediate (t : ℝ) (h : ℕ) (x : ℝ) : reward x ≤ V t h x :=
  sub_le_sub (F_y _ _ _ _ _) le_rfl

theorem defer (t : ℝ) (h : ℕ) (x : ℝ) : 0 ≤ V t h x :=
  sub_nonneg.mpr (F_z _ _ (total t) _ _ _)

variable (ht : 1 < t)
include ht

theorem cap : 0 < 2*c t ∧ 2*c t < 1 := by
  have h : 0 < t := by linarith
  unfold c
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  nlinarith [sq_pos_of_pos (sub_pos.mpr ht)]

theorem step (h : ℕ) (x : ℝ) :
    V t (h+1) x = max (reward x) (q t*V t h (x/t) + p t*V t h (x*t)) := by
  have ht0 : 0 < t := by linarith
  have ha : 0 ≤ p t := by unfold p; positivity
  have hb : 0 ≤ q t := by unfold q; positivity
  have hu := F_scale (law t) (c t) h hb ((x/t)^2) (x/t)
  have hd := F_scale (law t) (c t) h ha ((x*t)^2) (x*t)
  have h1 : q t * (x/t)^2 = x^2 * p t := by unfold q p; field_simp; ring
  have h2 : q t * (x/t) = x*c t := by unfold q c; field_simp; ring
  have h3 : p t * (x*t)^2 = x^2 * q t := by unfold p q; ring
  have h4 : p t * (x*t) = x*c t := by unfold p c; ring
  rw [h1,h2] at hu
  rw [h3,h4] at hd
  unfold V reward
  rw [F,Fintype.sum_bool,← max_sub_sub_right]
  simp only [law,if_true,Bool.false_eq_true,if_false] at *
  congr 1
  linarith only [hu,hd,h1,h3,congrArg (fun a : ℝ => x^2*a) (prob t)]

theorem upper {M : ℝ} (hm : 0 ≤ M) (hb : ∀ j : ℕ, 0 < j → payoff t j ≤ M)
    (h : ℕ) (j : ℤ) : V t h (1/t^j) ≤ M := by
  have ht0 : 0 < t := by linarith
  have hstop (k : ℤ) : reward (1/t^k) ≤ M := by
    rcases le_or_gt k 0 with hk|hk
    · have he := zpow_le_zpow_right₀ ht.le hk
      rw [zpow_zero] at he
      have hh : (1:ℝ) ≤ 1/t^k := (one_le_div (by positivity)).mpr he
      unfold reward
      nlinarith
    · lift k to ℕ using hk.le
      rw [zpow_natCast]
      exact hb _ (by omega)
  induction h generalizing j with
  | zero =>
    unfold V
    rw [F,← max_sub_sub_right,sub_self]
    exact max_le hm (hstop j)
  | succ h ih =>
    rw [step ht]
    apply max_le (hstop j)
    have h1 := ih (j+1)
    have h2 := ih (j-1)
    rw [zpow_add₀ ht0.ne',zpow_one,← div_div] at h1
    rw [zpow_sub₀ ht0.ne',zpow_one,div_div_eq_mul_div,← div_mul_eq_mul_div] at h2
    have H := add_le_add (mul_le_mul_of_nonneg_left h1 (by unfold q; positivity : 0 ≤ q t))
      (mul_le_mul_of_nonneg_left h2 (by unfold p; positivity : 0 ≤ p t))
    rwa [← add_mul,add_comm (q t),prob,one_mul] at H

end Observer.Lattice
end

-- RHHit.lean

/-! Force a fixed target. The error decays geometrically, uniformly in depth. -/
noncomputable section
namespace Observer.Lattice
open Real Filter Finset
variable {t : ℝ} (ht : 1 < t)
include ht

theorem first_hit {a : ℝ} (ha : 0 ≤ reward a) (h l : ℕ) :
    reward a*(1-t^l*(2*c t)^h) ≤ V t h (t^l*a) := by
  have ht0 : 0 < t := by linarith
  have hc := (cap ht).1
  have hp : 0 ≤ p t := by unfold p; positivity
  have hq : 0 ≤ q t := by unfold q; positivity
  induction h generalizing l with
  | zero =>
    apply le_trans _ (defer _ _ _)
    rw [pow_zero,mul_one]
    exact mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr (one_le_pow₀ ht.le))
  | succ h ih =>
    cases l with
    | zero =>
      rw [pow_zero,one_mul,one_mul]
      exact (mul_le_of_le_one_right ha (sub_le_self _ (by positivity))).trans (immediate _ _ _)
    | succ l =>
      rw [step ht,show t^(l+1)*a/t = t^l*a by rw [pow_succ]; field_simp; ring,
        show t^(l+1)*a*t = t^(l+2)*a by rw [pow_succ _ (l+1)]; ring]
      apply le_trans _ (le_max_right _ _)
      apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (ih l) hq)
        (mul_le_mul_of_nonneg_left (ih (l+2)) hp))
      have he : q t*t^l+p t*t^(l+2) = t^(l+1)*(2*c t) := by
        unfold p q c
        rw [pow_succ _ (l+1),pow_succ]
        ring
      rw [pow_succ (2*c t)]
      linarith only [congrArg (fun x : ℝ => reward a*x) (prob t),
        congrArg (fun x : ℝ => reward a*x*(2*c t)^h) he]

theorem pay_nonneg (j : ℕ) : 0 ≤ payoff t j := by
  have ht0 : 0 < t := by linarith
  have hl : 1/t^j ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ ht.le)
  unfold payoff reward
  nlinarith [show 0 < (1:ℝ)/t^j by positivity]

theorem lower (j : ℕ) {M : ℝ} (hm : ∀ h, F (law t) (c t) h 1 1 - 1 ≤ M) :
    payoff t j ≤ M := by
  have ht0 : 0 < t := by linarith
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one (cap ht).1.le (cap ht).2
  have hlim := (tendsto_const_nhds (x:=(1:ℝ)) |>.sub (hl.const_mul (t^j))).const_mul (payoff t j)
  rw [mul_zero,sub_zero,mul_one] at hlim
  apply le_of_tendsto hlim (Eventually.of_forall _)
  intro h
  have hh := first_hit ht (a:=1/t^j) (pay_nonneg ht j) h j
  rw [mul_div_cancel₀ _ (by positivity : t^j ≠ 0),V,one_pow] at hh
  exact hh.trans (hm h)

end Observer.Lattice
end

-- RHClosed.lean

/-! The exact maximum and the two adjacent candidates in §7. -/
noncomputable section
namespace Observer.Lattice
open Real Filter Finset
variable {t : ℝ} (ht : 1 < t)

theorem toward {x y : ℝ} (h : x ≤ y) (hy : y ≤ 1/2) : reward x ≤ reward y := by
  unfold reward
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 1-x-y)]

theorem away {x y : ℝ} (hx : 1/2 ≤ x) (h : x ≤ y) : reward y ≤ reward x := by
  unfold reward
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ x+y-1)]

def peak (t : ℝ) :=
  let k := ⌊logb t 2⌋₊
  max (payoff t k) (payoff t (k+1))

include ht
theorem bracket :
    IsGreatest {v : ℝ | ∃ j : ℕ, 0 < j ∧ v = payoff t j} (peak t) := by
  let k := ⌊logb t 2⌋₊
  have ht0 : 0 < t := by linarith
  have hb : logb t t = 1 := div_self (log_pos ht).ne'
  have h1 : t^k ≤ 2 := by
    rw [← logb_le_logb ht (by positivity) (by norm_num),logb_pow,hb,mul_one]
    exact Nat.floor_le (logb_nonneg ht (by norm_num))
  have h2 : 2 ≤ t^(k+1) := by
    rw [← logb_le_logb ht (by norm_num) (by positivity),logb_pow,hb,mul_one,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  change IsGreatest _ (max (payoff t k) (payoff t (k+1)))
  constructor
  · rcases le_total (payoff t k) (payoff t (k+1)) with h|h
    · exact ⟨_,Nat.succ_pos k,max_eq_right h⟩
    · by_cases hk : 0 < k
      · exact ⟨_,hk,max_eq_left h⟩
      · have he : k = 0 := by omega
        rw [he]
        exact ⟨1,by omega,max_eq_right (by simpa [payoff,reward] using pay_nonneg ht 1)⟩
  · rintro _ ⟨j,_,rfl⟩
    rcases le_or_gt j k with h|h
    · apply le_max_of_le_left
      exact away (one_div_le_one_div_of_le (by positivity) h1)
        (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ ht.le h))
    · apply le_max_of_le_right
      exact toward (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ ht.le h))
        (one_div_le_one_div_of_le (by norm_num) h2)

theorem large (h : 2 ≤ t) : peak t = payoff t 1 := by
  obtain ⟨⟨j,hj,he⟩,hu⟩ := bracket ht
  apply le_antisymm _ (hu ⟨1,by omega,rfl⟩)
  rw [he]
  exact toward (one_div_le_one_div_of_le (by linarith) (pow_le_pow_right₀ ht.le hj))
    (one_div_le_one_div_of_le (by norm_num) (by simpa using h))

theorem closed :
    IsGreatest {v : ℝ | ∃ j : ℕ, 0 < j ∧ v = 1/t^j-1/t^(2*j)} (peak t) ∧
    IsLUB (allGains (law t) (c t)) (peak t) := by
  have hh := bracket ht
  constructor
  · have he (j : ℕ) : payoff t j = 1/t^j-1/t^(2*j) := by
      rw [payoff,reward,div_pow,one_pow,← pow_mul,Nat.mul_comm]
    simpa only [he] using hh
  rw [stopping_lub _ _ (total t)]
  obtain ⟨⟨j,hj,he⟩,hu⟩ := hh
  constructor
  · rintro _ ⟨h,rfl⟩
    have hm : 0 ≤ peak t := he.symm ▸ pay_nonneg ht j
    have H := upper ht hm (fun l hl => hu ⟨l,hl,rfl⟩) h 0
    simpa only [V,zpow_zero,div_one,one_pow] using H
  · intro y hy
    rw [he]
    exact lower ht j (fun h => hy ⟨h,rfl⟩)

end Observer.Lattice
end

-- RHExtra.lean

/-! Even the best one-letter test can be strictly improved. -/
noncomputable section
namespace Observer
open Real Finset Filter Topology
variable {A : Type} [Fintype A] (p : A → ℝ) (c : ℝ) (hs : ∑ i, p i = 1)
include hs

theorem path_gain (i : A) (h : ℕ) (z y : ℝ) :
    y*c^h-z*p i^h ≤ F p c h z y-z := by
  induction h generalizing z y with
  | zero => simpa using sub_le_sub (F_y p c 0 z y) (le_refl z)
  | succ h ih =>
    have h0 (j : A) (_ : j ∈ univ) :
        0 ≤ F p c h (z*p j) (y*c) - z*p j := sub_nonneg.mpr (F_z p c hs _ _ _)
    have h1 := single_le_sum h0 (mem_univ i)
    rw [sum_sub_distrib,← mul_sum,hs,mul_one] at h1
    rw [F,pow_succ,pow_succ]
    apply le_trans _ (sub_le_sub (le_max_right _ _) le_rfl)
    linarith only [ih (z*p i) (y*c),h1]

theorem improve_one (hp : ∀ i, 0 < p i) (i : A) (hi : p i < c)
    (hcap : (Fintype.card A:ℝ)*c < 1) :
    ∃ n : ℕ, F p c 1 1 1 < F p c n 1 1 := by
  have hc := (hp i).trans hi
  have hex : ∃ j, c < p j := by
    by_contra! h
    have hh := sum_le_sum (s:=univ) (fun j _ => h j)
    rw [hs,sum_const,card_univ,nsmul_eq_mul] at hh
    exact (not_le_of_gt hcap) hh
  obtain ⟨j,hj⟩ := hex
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (hp i).le hc.le)
    ((div_lt_one hc).mpr hi)
  obtain ⟨h,hh⟩ := ((hl.const_mul (p j)).eventually (gt_mem_nhds
    (show p j*0 < c by simpa))).exists
  change p j*(p i/c)^h < c at hh
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (by positivity)] at hh
  have h1 : max (p j) c < F p c h (p j) c := by
    rw [max_eq_left hj.le]
    linarith only [hh,path_gain p c hs i h (p j) c]
  have h2 : (∑ k, max (p k) c) < ∑ k, F p c h (p k) c :=
    sum_lt_sum (fun k _ => max_le (F_z p c hs _ _ _) (F_y p c _ _ _))
      ⟨j,mem_univ j,h1⟩
  have h3 : 1 ≤ ∑ k, max (p k) c :=
    hs.ge.trans (sum_le_sum fun k _ => le_max_left _ _)
  refine ⟨h+1,?_⟩
  rw [F,F]
  simp only [one_mul, F]
  exact lt_of_lt_of_le (max_lt (h3.trans_lt h2) h2) (le_max_right _ _)

theorem gain_beats_one (hp : ∀ i, 0 < p i) (i : A) (hi : p i < c)
    (hcap : (Fintype.card A:ℝ)*c < 1) {D : ℝ} (hD : IsLUB (allGains p c) D) :
    F p c 1 1 1-1 < D := by
  obtain ⟨n,h⟩ := improve_one p c hs hp i hi hcap
  exact (sub_lt_sub_right h 1).trans_le (((stopping_lub p c hs D).mp hD).1 ⟨n,rfl⟩)

end Observer
end

-- RHCopies.lean

/-! Splitting the source alphabet into equally likely copies. -/
noncomputable section
namespace Observer
open Real Finset
variable {A : Type} [Fintype A] (B : Type) [Fintype B] [Nonempty B] (p : A → ℝ)

def copies (x : A × B) := p x.1/Fintype.card B
theorem copies_sum (hs : ∑ i, p i = 1) : ∑ x, copies B p x = 1 := by
  have h : (Fintype.card B:ℝ) ≠ 0 := by positivity
  rw [Fintype.sum_prod_type]
  simp only [copies,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ h,hs]

theorem copies_bits (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) :
    bits (copies B p) = bits p + logb 2 (Fintype.card B) := by
  let k : ℝ := Fintype.card B
  have hk : 0 < k := by unfold k; positivity
  have hh (i : A) :
      k*(p i/k * -logb 2 (p i/k)) = p i*(-logb 2 (p i))+p i*logb 2 k := by
    rw [← mul_assoc,mul_div_cancel₀ _ hk.ne',logb_div (hp i).ne' hk.ne']
    ring
  rw [bits,Fintype.sum_prod_type]
  simp only [copies,sum_const,card_univ,nsmul_eq_mul]
  change (∑ i, k*(p i/k * -logb 2 (p i/k))) = _
  simp only [hh,sum_add_distrib,← sum_mul,hs,one_mul,bits,k]

theorem copies_price {a : ℝ} (ha : 0 < a) :
    price (a/Fintype.card B) = price a + logb 2 (Fintype.card B) := by
  rw [price,price,log_div ha.ne' (by positivity),logb]
  ring

theorem copies_lub (hs : ∑ i, p i = 1) {e c : ℝ} :
    IsLUB (allGains (copies B p) (c/Fintype.card B)) e ↔ IsLUB (allGains p c) e := by
  rw [stopping_lub _ _ (copies_sum B p hs),stopping_lub _ _ hs]
  have hh (n : ℕ) : F (copies B p) (c/Fintype.card B) n 1 1 = F p c n 1 1 :=
    split_symbols p c (B:=B) n 1 1
  simp only [hh]

theorem copies_floor (hs : ∑ i, p i = 1) {e c : ℝ}
    (hc : IsGreatest {x : ℝ | 0 ≤ x ∧ x ≤ 1/(Fintype.card A:ℝ) ∧
      ∀ z ∈ allGains p x, z ≤ e} c) :
    IsGreatest {x : ℝ | 0 ≤ x ∧ x ≤ 1/(Fintype.card (A × B):ℝ) ∧
      ∀ z ∈ allGains (copies B p) x, z ≤ e} (c/Fintype.card B) := by
  let k : ℝ := Fintype.card B
  have hk : 0 < k := by unfold k; positivity
  have ht (b : ℝ) :
      (∀ z ∈ allGains (copies B p) (b/k), z ≤ e) ↔ ∀ z ∈ allGains p b, z ≤ e := by
    have aux {D : Type} [Fintype D] (q : D → ℝ) (hq : ∑ j, q j = 1) (a : ℝ) :
        (∀ z ∈ allGains q a, z ≤ e) ↔ ∀ n, F q a n 1 1 - 1 ≤ e := by
      constructor
      · exact fun h n => h _ (Set.mem_iUnion.mpr ⟨n,(stopping_formula q a hq n 1 1).1⟩)
      · intro h z hz
        obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hz
        exact ((stopping_formula q a hq n 1 1).2 hn).trans (h n)
    rw [aux _ (copies_sum B p hs),aux _ hs]
    have hh (n : ℕ) : F (copies B p) (b/k) n 1 1 = F p b n 1 1 :=
      split_symbols p b (B:=B) n 1 1
    simp only [hh]
  rw [Fintype.card_prod,Nat.cast_mul,← div_div]
  refine ⟨⟨div_nonneg hc.1.1 hk.le,div_le_div_of_nonneg_right hc.1.2.1 hk.le,
    (ht c).mpr hc.1.2.2⟩,?_⟩
  rintro x ⟨hx,hx',hpass⟩
  apply (le_div_iff₀ hk).mpr
  apply hc.2
  exact ⟨mul_nonneg hx hk.le,(le_div_iff₀ hk).mp hx',(ht _).mp (by rwa [mul_div_cancel_right₀ _ hk.ne'])⟩

end Observer
end

-- RHSigns.lean

/-! Janus signs. True encodes a minus sign or a flip. A schedule supplies
the sign of each new oblique comparison before the retained sign is applied. -/
noncomputable section
namespace Observer.Janus
open Real Finset

def sign (a : Bool) : ℝ := if a then -1 else 1
def joint (u : ℝ) (a b : Bool) := (1+sign a*sign b*u)/4
def decision (u : ℝ) (w : Bool) := (1+sign w*u)/2

theorem sign_xor (a b : Bool) : sign (xor a b) = sign a * sign b := by
  cases a <;> cases b <;> norm_num [sign]

theorem page (u : ℝ) (w b : Bool) : joint u (xor w b) b = decision u w / 2 := by
  cases w <;> cases b <;> simp [joint,decision,sign] <;> ring

theorem marginal (u : ℝ) (w : Bool) :
    (∑ y, joint u (xor w y) y) = decision u w := by
  rw [Fintype.sum_bool,page,page]
  ring

theorem oblique (a f : Bool) :
    decision (sign a/√5) (xor a f) = coin bias f := by
  cases a <;> cases f <;> norm_num [decision,sign,coin,bias] <;> ring

theorem parallel (a w : Bool) :
    decision (sign a) w = if a = w then 1 else 0 := by
  cases a <;> cases w <;> norm_num [decision,sign]

def encode (j : ℕ → Bool) (w : Bool) : List Bool → List Bool
  | [] => []
  | f::fs =>
    let u := xor (xor w (j 0)) f
    u :: encode (fun k => j (k+1)) u fs

def recover (j : ℕ → Bool) (w : Bool) : List Bool → List Bool
  | [] => []
  | u::us => xor (xor w (j 0)) u :: recover (fun k => j (k+1)) u us

def prob (j : ℕ → Bool) (w : Bool) : List Bool → ℝ
  | [] => 1
  | u::us => decision (sign w * sign (j 0)/√5) u * prob (fun k => j (k+1)) u us

theorem invol (x y : Bool) : xor x (xor x y) = y := by cases x <;> cases y <;> rfl

theorem recover_encode (j : ℕ → Bool) (w : Bool) (fs : List Bool) :
    recover j w (encode j w fs) = fs := by
  induction fs generalizing j w with
  | nil => rfl
  | cons f fs ih => simp only [encode,recover,invol,ih]

theorem encode_recover (j : ℕ → Bool) (w : Bool) (us : List Bool) :
    encode j w (recover j w us) = us := by
  induction us generalizing j w with
  | nil => rfl
  | cons u us ih => simp only [recover,encode,invol,ih]

theorem fresh (j : ℕ → Bool) (w : Bool) (fs : List Bool) :
    prob j w (encode j w fs) = wordMass (coin bias) fs := by
  induction fs generalizing j w with
  | nil => rfl
  | cons f fs ih => rw [encode,prob,← sign_xor,oblique,ih,wordMass]

def encodePage (j : ℕ → Bool) (w : Bool) : List (Bool × Bool) → List (Bool × Bool)
  | [] => []
  | (f,b)::fs =>
    let u := xor (xor w (j 0)) f
    (xor u b,b) :: encodePage (fun k => j (k+1)) u fs

def readPage (j : ℕ → Bool) (w : Bool) : List (Bool × Bool) → List (Bool × Bool)
  | [] => []
  | (a,b)::us =>
    let u := xor a b
    (xor (xor w (j 0)) u,b) :: readPage (fun k => j (k+1)) u us

def pageProb (j : ℕ → Bool) (w : Bool) : List (Bool × Bool) → ℝ
  | [] => 1
  | (a,b)::us => joint (sign w * sign (j 0)/√5) a b * pageProb (fun k => j (k+1)) (xor a b) us

theorem invol' (x y : Bool) : xor (xor x y) y = x := by cases x <;> cases y <;> rfl

theorem read_encode (j : ℕ → Bool) (w : Bool) (fs : List (Bool × Bool)) :
    readPage j w (encodePage j w fs) = fs := by
  induction fs generalizing j w with
  | nil => rfl
  | cons x fs ih => cases x; simp only [encodePage,readPage,invol',invol,ih]

theorem encode_read (j : ℕ → Bool) (w : Bool) (us : List (Bool × Bool)) :
    encodePage j w (readPage j w us) = us := by
  induction us generalizing j w with
  | nil => rfl
  | cons x us ih => cases x; simp only [readPage,encodePage,invol,invol',ih]

theorem fresh_pages (j : ℕ → Bool) (w : Bool) (fs : List (Bool × Bool)) :
    pageProb j w (encodePage j w fs) = wordMass (copies Bool (coin bias)) fs := by
  induction fs generalizing j w with
  | nil => rfl
  | cons x fs ih =>
    cases x
    rw [encodePage,pageProb,page,← sign_xor,oblique,invol',ih,wordMass]
    simp [copies]

end Observer.Janus
end

-- RHLog.lean

/-! Numerical logarithm certificates using rational bounds on exp(x/8).
All comparisons are exact. -/
noncomputable section
namespace Observer.Numbers
open Real Finset

def poly (x : ℝ) := ∑ m ∈ range 12, x^m/(m.factorial:ℝ)
def rem (x : ℝ) := x^12*(13/((Nat.factorial 12:ℝ)*12))

theorem approx_exp (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 8) :
    poly (x/8) - rem (x/8) ≤ exp (x/8) ∧ exp (x/8) ≤ poly (x/8) + rem (x/8) := by
  have h := exp_bound (x:=x/8) (n:=12) (by rw [abs_le]; constructor <;> linarith) (by norm_num)
  rw [abs_le,abs_of_nonneg (by positivity : 0 ≤ x/8)] at h
  have h1 : -(rem (x/8)) ≤ exp (x/8) - poly (x/8) ∧ exp (x/8) - poly (x/8) ≤ rem (x/8) := by
    simpa only [rem,poly,Nat.cast_ofNat] using h
  constructor <;> linarith only [h1.1,h1.2]

theorem pow8 (x : ℝ) : exp x = exp (x/8)^8 := by
  rw [← exp_nat_mul,show (↑(8:ℕ):ℝ)*(x/8) = x by push_cast; ring]

theorem log_low {y x : ℝ} (hy : 0 < y) (hx : 0 ≤ x) (hx' : x ≤ 8)
    (h : (poly (x/8)+rem (x/8))^8 ≤ y) : x ≤ log y := by
  rw [le_log_iff_exp_le hy,pow8]
  exact le_trans (pow_le_pow_left₀ (exp_pos _).le (approx_exp x hx hx').2 8) h

theorem log_high {y x : ℝ} (hy : 0 < y) (hx : 0 ≤ x) (hx' : x ≤ 8)
    (h0 : 0 ≤ poly (x/8)-rem (x/8)) (h : y ≤ (poly (x/8)-rem (x/8))^8) : log y ≤ x := by
  rw [log_le_iff_le_exp hy,pow8]
  exact h.trans (pow_le_pow_left₀ h0 (approx_exp x hx hx').1 8)

def d₀ : ℝ := 69314718055994/10^14
def d₁ : ℝ := 69314718055995/10^14

theorem ln2 : d₀ ≤ log 2 ∧ log 2 ≤ d₁ := by
  constructor
  · apply log_low (by norm_num) (by norm_num [d₀]) (by norm_num [d₀])
    norm_num [poly,rem,d₀,sum_range_succ,Nat.factorial]
  · apply log_high (by norm_num) (by norm_num [d₁]) (by norm_num [d₁]) <;>
      norm_num [poly,rem,d₁,sum_range_succ,Nat.factorial]

theorem low {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (hx' : x*d₁ ≤ 8)
    (h : (poly (x*d₁/8)+rem (x*d₁/8))^8 ≤ 1/p) : x ≤ price p := by
  rw [price_log,logb,le_div_iff₀ (log_pos (by norm_num))]
  exact (mul_le_mul_of_nonneg_left ln2.2 hx).trans
    (log_low (by positivity) (by unfold d₁; positivity) hx' h)

theorem high {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (hx' : x*d₀ ≤ 8)
    (h0 : 0 ≤ poly (x*d₀/8)-rem (x*d₀/8)) (h : 1/p ≤ (poly (x*d₀/8)-rem (x*d₀/8))^8) :
    price p ≤ x := by
  rw [price_log,logb,div_le_iff₀ (log_pos (by norm_num))]
  exact (log_high (by positivity) (by unfold d₀; positivity) hx' h0 h).trans
    (mul_le_mul_of_nonneg_left ln2.1 hx)

end Observer.Numbers
end

-- RHPrices.lean

/-! Outward rational enclosures for the logarithms in Sections 6–8 and 11. -/
noncomputable section
namespace Observer.Numbers
open Real Finset Janus

theorem flip : 1.855205961074 ≤ price hiP ∧ price loP ≤ 1.855205961075 := by
  constructor
  · apply low (by norm_num [loP,hiP]) (by norm_num) (by norm_num [d₁])
    norm_num [poly,rem,d₁,sum_range_succ,Nat.factorial,loP,hiP]
  · apply high (by norm_num [loP,hiP]) (by norm_num) (by norm_num [d₀]) <;>
      norm_num [poly,rem,d₀,sum_range_succ,Nat.factorial,loP,hiP]

theorem jfree : 1.803930845289 ≤ price hi ∧ price lo ≤ 1.803930845291 := by
  constructor
  · apply low (by norm_num [lo,hi]) (by norm_num) (by norm_num [d₁])
    norm_num [poly,rem,d₁,sum_range_succ,Nat.factorial,lo,hi]
  · apply high (by norm_num [lo,hi]) (by norm_num) (by norm_num [d₀]) <;>
      norm_num [poly,rem,d₀,sum_range_succ,Nat.factorial,lo,hi]

theorem common : 0.466722133812 ≤ price (1-loP) ∧ price (1-hiP) ≤ 0.466722133814 := by
  constructor
  · apply low (by norm_num [loP,hiP]) (by norm_num) (by norm_num [d₁])
    norm_num [poly,rem,d₁,sum_range_succ,Nat.factorial,loP,hiP]
  · apply high (by norm_num [loP,hiP]) (by norm_num) (by norm_num [d₀]) <;>
      norm_num [poly,rem,d₀,sum_range_succ,Nat.factorial,loP,hiP]

theorem coin_fifth : 2.321928094887 ≤ price (1/5) ∧ price (1/5) ≤ 2.321928094888 := by
  constructor
  · apply low (by norm_num) (by norm_num) (by norm_num [d₁])
    norm_num [poly,rem,d₁,sum_range_succ,Nat.factorial]
  · apply high (by norm_num) (by norm_num) (by norm_num [d₀]) <;>
      norm_num [poly,rem,d₀,sum_range_succ,Nat.factorial]

theorem coin_test : 1.358453970912 ≤ price (39/100) ∧ price (39/100) ≤ 1.358453970913 := by
  constructor
  · apply low (by norm_num) (by norm_num) (by norm_num [d₁])
    norm_num [poly,rem,d₁,sum_range_succ,Nat.factorial]
  · apply high (by norm_num) (by norm_num) (by norm_num [d₀]) <;>
      norm_num [poly,rem,d₀,sum_range_succ,Nat.factorial]

theorem coin_one : 1.152003093444 ≤ price (9/20) ∧ price (9/20) ≤ 1.152003093446 := by
  constructor
  · apply low (by norm_num) (by norm_num) (by norm_num [d₁])
    norm_num [poly,rem,d₁,sum_range_succ,Nat.factorial]
  · apply high (by norm_num) (by norm_num) (by norm_num [d₀]) <;>
      norm_num [poly,rem,d₀,sum_range_succ,Nat.factorial]

end Observer.Numbers
end

-- RHTable.lean

/-! Roundings in the table and the Janus comparison. -/
noncomputable section
namespace Observer.Numbers
open Real Finset Janus

theorem binary (p : ℝ) : bits (coin p) = p*price p+(1-p)*price (1-p) := by
  rw [bits,Fintype.sum_bool]
  simp only [coin,if_true,Bool.false_eq_true,if_false,logb,price,neg_div]

theorem fair :
    bits (coin (1/2)) = 1 ∧ price (1/2) = 1 := by
  have h : price (1/2) = 1 := by rw [price_log,one_div_one_div,log_two]
  rw [binary,show (1:ℝ)-1/2=1/2 by norm_num,h]
  norm_num

theorem fifth :
    0.72185 < bits biased ∧ bits biased < 0.72195 ∧
    1.321928094887 ≤ price (2/5) ∧ price (2/5) ≤ 1.321928094888 ∧
    0.165 < price (2/5)-price (9/20) ∧ price (2/5)-price (9/20) < 0.175 := by
  have h : biased = coin (1/5) := by funext i; cases i <;> norm_num [biased,coin]
  have h2 : price (4/5) = price (1/5)-2 := by
    rw [show (4:ℝ)/5=2^2*(1/5) by norm_num,price,price,
      log_mul (by norm_num) (by norm_num),log_pow]
    push_cast
    have hl := log_pos (by norm_num : (1:ℝ)<2)
    field_simp
    ring
  rw [h,binary,show (1:ℝ)-1/5=4/5 by norm_num,h2]
  constructor
  · linarith only [coin_fifth.1]
  constructor
  · linarith only [coin_fifth.2]
  exact ⟨by linarith only [one_bit,coin_fifth.1],by linarith only [one_bit,coin_fifth.2],
    by linarith only [one_bit,coin_fifth.1,coin_one.2],
    by linarith only [one_bit,coin_fifth.2,coin_one.1]⟩

theorem janus_bits : 0.85045 < bits (coin bias) ∧ bits (coin bias) < 0.85055 := by
  obtain ⟨hp,hq⟩ := bias_bounds
  have h₀ : 0 < loP := by norm_num [loP]
  have h₁ : 0 < 1-hiP := by norm_num [hiP]
  have ha := h₀.trans hp
  have hb : 0 < 1-bias := by linarith
  have hp₀ := flip.1.trans (Source.price_decr ha hq.le)
  have hp₁ := (Source.price_decr h₀ hp.le).trans flip.2
  have hq₀ := common.1.trans (Source.price_decr hb (sub_le_sub_left hp.le _))
  have hq₁ := (Source.price_decr h₁ (sub_le_sub_left hq.le _)).trans common.2
  rw [binary]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hp₀ ha.le,mul_le_mul_of_nonneg_left hq₀ hb.le,
      show 0.27639 < bias from lt_trans (by norm_num [loP]) hp]
  · linarith only [mul_le_mul_of_nonneg_left hp₁ ha.le,mul_le_mul_of_nonneg_left hq₁ hb.le,
      show bias < 0.27640 from hq.trans (by norm_num [hiP])]

theorem janus_prices {c : ℝ} (hc : 0 ≤ c) (h : IsLUB (allGains (coin bias) c) (1/100)) :
    1.855205961074 ≤ price bias ∧ price bias ≤ 1.855205961075 ∧
    1.803930845289 ≤ price c ∧ price c ≤ 1.803930845291 ∧
    51.2745 < 1000*(price bias-price c) ∧ 1000*(price bias-price c) < 51.2755 ∧
    bits (copies Bool (coin bias)) = bits (coin bias)+1 ∧
    price (bias/2) = price bias + 1 ∧ price (c/2) = price c+1 := by
  obtain ⟨h1,h2⟩ := bounds hc h
  obtain ⟨hp,hq⟩ := bias_bounds
  have ha : 0 < bias := lt_trans (by norm_num [loP]) hp
  have hb : 0 < c := lt_trans (by norm_num [lo]) h1
  have hp₀ := flip.1.trans (Source.price_decr ha hq.le)
  have hp₁ := (Source.price_decr (by norm_num [loP]) hp.le).trans flip.2
  have hc₀ := jfree.1.trans (Source.price_decr hb h2.le)
  have hc₁ := (Source.price_decr (by norm_num [lo]) h1.le).trans jfree.2
  have hpos : ∀ i, 0 < coin bias i := by
    have : bias < 1 := hq.trans (by norm_num [hiP])
    intro i
    cases i <;> simp [coin] <;> linarith
  refine ⟨hp₀,hp₁,hc₀,hc₁,by linarith only [hp₀,hc₁],by linarith only [hp₁,hc₀],?_,?_,?_⟩
  · simpa only [Fintype.card_bool,Nat.cast_ofNat,log_two] using copies_bits Bool _ hpos (total bias)
  · simpa only [Fintype.card_bool,Nat.cast_ofNat,log_two] using copies_price Bool ha
  · simpa only [Fintype.card_bool,Nat.cast_ofNat,log_two] using copies_price Bool hb

end Observer.Numbers
end

-- RHTaylor.lean

/-! Alternating bounds on exp(-x) for every x ≥ 0. -/
noncomputable section
namespace Observer.Normal
open Real Filter Finset intervalIntegral
open MeasureTheory (volume)

theorem dpow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => t^(n+1)) (((n:ℝ)+1)*x^n) x := by
  induction n with
  | zero => simpa using hasDerivAt_id' x
  | succ n ih =>
    convert ih.mul (hasDerivAt_id' x) using 1
    push_cast
    ring

def ser : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1,x => ser n x + x^(n+1)/((n+1).factorial:ℝ)

theorem dterm (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => y^(n+1)/((n+1).factorial:ℝ)) (x^n/(n.factorial:ℝ)) x := by
  convert (dpow n x).div_const ((n+1).factorial:ℝ) using 1
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have h : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

theorem dser (n : ℕ) (x : ℝ) : HasDerivAt (ser (n+1)) (ser n x) x := by
  induction n with
  | zero =>
    have hh := (hasDerivAt_const x (1:ℝ)).add (dterm 0 x)
    simpa [ser,Nat.factorial] using hh
  | succ n ih =>
    exact ih.add (dterm (n+1) x)

theorem ser_cont (n : ℕ) : Continuous (ser n) := by
  cases n with
  | zero => exact continuous_const
  | succ n => exact continuous_iff_continuousAt.mpr fun x => (dser n x).continuousAt

theorem ser_neg (n : ℕ) (x : ℝ) :
    (∫ t in (0:ℝ)..x, ser n (-t)) = 1-ser (n+1) (-x) := by
  have hd (y : ℝ) :
      HasDerivAt (fun t : ℝ => -ser (n+1) (-t)) (ser n (-y)) y := by
    simpa using ((dser n (-y)).comp y (hasDerivAt_id' y).neg).neg
  have hc : Continuous (fun t : ℝ => ser n (-t)) := (ser_cont n).comp continuous_neg
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]
  have hz (k : ℕ) : ser k 0 = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [ser,ih]
  rw [neg_zero,hz]
  ring

theorem exp_neg_area (x : ℝ) : (∫ t in (0:ℝ)..x, exp (-t)) = 1-exp (-x) := by
  have hd (y : ℝ) : HasDerivAt (fun t : ℝ => -exp (-t)) (exp (-y)) y := by
    simpa using ((hasDerivAt_id' y).neg.exp).neg
  have hc : Continuous (fun t : ℝ => exp (-t)) := by fun_prop
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _),
    neg_zero,exp_zero]
  ring

theorem series_bounds (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ser (2*k+1) (-x) ≤ exp (-x) ∧ exp (-x) ≤ ser (2*k) (-x) := by
  have hi (n : ℕ) (u : ℝ) : IntervalIntegrable (fun t => ser n (-t)) volume 0 u :=
    ((ser_cont n).comp continuous_neg).intervalIntegrable 0 u
  have he (u : ℝ) : IntervalIntegrable (fun t => exp (-t)) volume 0 u :=
    (continuous_exp.comp continuous_neg).intervalIntegrable 0 u
  have upper (n : ℕ) (h : ∀ t : ℝ, 0 ≤ t → ser n (-t) ≤ exp (-t)) {u : ℝ} (hu : 0 ≤ u) :
      exp (-u) ≤ ser (n+1) (-u) := by
    have hh := integral_mono_on hu (hi n u) (he u) (fun t ht => h t ht.1)
    rw [ser_neg,exp_neg_area] at hh
    linarith
  have lower (n : ℕ) (h : ∀ t : ℝ, 0 ≤ t → exp (-t) ≤ ser n (-t)) {u : ℝ} (hu : 0 ≤ u) :
      ser (n+1) (-u) ≤ exp (-u) := by
    have hh := integral_mono_on hu (he u) (hi n u) (fun t ht => h t ht.1)
    rw [ser_neg,exp_neg_area] at hh
    linarith
  induction k generalizing x with
  | zero =>
    have h (t : ℝ) (ht : 0 ≤ t) : exp (-t) ≤ ser 0 (-t) := exp_le_one_iff.mpr (by linarith)
    exact ⟨lower 0 h hx,h _ hx⟩
  | succ k ih =>
    have hu (u : ℝ) (hu : 0 ≤ u) := upper (2*k+1) (fun _ h => (ih h).1) hu
    rw [show 2*(k+1) = 2*k+1+1 by omega]
    exact ⟨lower _ hu hx,hu _ hx⟩

end Observer.Normal
end

-- RHAreaPoly.lean

/-! Integrate each term of the finite polynomial bounds. -/
noncomputable section
namespace Observer.Normal
open Real Finset intervalIntegral
open MeasureTheory (volume)

def term (n : ℕ) (x : ℝ) :=
  x*(-(x^2)/2)^n / ((n.factorial:ℝ)*(2*n+1))
def areaPoly : ℕ → ℝ → ℝ
  | 0,x => x
  | n+1,x => areaPoly n x + term (n+1) x

theorem term_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (term n) ((-(x^2)/2)^n/(n.factorial:ℝ)) x := by
  have h := ((dpow (2*n) x).const_mul ((-(1:ℝ)/2)^n)).div_const
    ((n.factorial:ℝ)*(2*n+1))
  convert h using 1
  · ext t
    unfold term
    rw [show -(t^2)/2=(-1/2)*t^2 by ring,mul_pow,← pow_mul,pow_succ]
    ring
  · push_cast
    rw [show -(x^2)/2=(-1/2)*x^2 by ring,mul_pow,← pow_mul]
    have hh : (2:ℝ)*n+1 ≠ 0 := by positivity
    field_simp
    ring

theorem area_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (areaPoly n) (ser n (-(x^2)/2)) x := by
  induction n with
  | zero => exact hasDerivAt_id' x
  | succ n ih => exact ih.add (term_deriv (n+1) x)

theorem integrated (n : ℕ) (x : ℝ) :
    (∫ t in (0:ℝ)..x, ser n (-(t^2)/2)) = areaPoly n x := by
  have hc : Continuous (fun t : ℝ => ser n (-(t^2)/2)) :=
    (ser_cont n).comp (by fun_prop : Continuous (fun t : ℝ => -(t^2)/2))
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => area_deriv n t) (hc.intervalIntegrable _ _)]
  clear hc
  have hz : areaPoly n 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [areaPoly,term,ih]
  rw [hz,sub_zero]

theorem area_bounds (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    areaPoly (2*k+1) x ≤ area x ∧ area x ≤ areaPoly (2*k) x := by
  have hi (n : ℕ) : IntervalIntegrable (fun t => ser n (-(t^2)/2)) volume 0 x :=
    ((ser_cont n).comp (by fun_prop : Continuous (fun t : ℝ => -(t^2)/2))).intervalIntegrable _ _
  have h (t : ℝ) := series_bounds k (by positivity : 0 ≤ t^2/2)
  have h' (t : ℝ) :
      ser (2*k+1) (-(t^2)/2) ≤ density t ∧ density t ≤ ser (2*k) (-(t^2)/2) := by
    simpa only [density,neg_div] using h t
  rw [← integrated,← integrated]
  exact ⟨integral_mono_on hx (hi _) (density_cont.intervalIntegrable _ _) (fun t _ => (h' t).1),
    integral_mono_on hx (density_cont.intervalIntegrable _ _) (hi _) (fun t _ => (h' t).2)⟩

end Observer.Normal
end

-- RHAreaInt.lean

/-! Clear the polynomial denominators once. The numerical certificates
reduce to multiplication, addition and comparison of integers. -/
noncomputable section
namespace Observer.Normal
open Real

def oddProd : ℕ → ℕ
  | 0 => 1
  | n+1 => oddProd n * (2*(n+1)+1)
def den (b n : ℕ) := b*(2*b^2)^n*n.factorial*oddProd n
def scale (b n : ℕ) := 2*b^2*(n+1)*(2*(n+1)+1)
def num (a b : ℕ) : ℕ → ℤ
  | 0 => a
  | n+1 => num a b n * (scale b n:ℤ) + (a:ℤ)*(-((a:ℤ)^2))^(n+1)*(oddProd n:ℤ)

theorem den_step (b n : ℕ) : den b (n+1) = den b n * scale b n := by
  unfold den scale
  rw [pow_succ,Nat.factorial_succ,oddProd]
  ring

theorem dpos {b : ℕ} (hb : 0 < b) (n : ℕ) : 0 < den b n := by
  induction n with
  | zero => simpa [den,oddProd] using hb
  | succ n ih => rw [den_step,scale]; positivity

theorem clear_term (a b n : ℕ) (hb : 0 < b) :
    term (n+1) (a/(b:ℝ)) * den b (n+1) =
      (a:ℝ)*(-((a:ℝ)^2))^(n+1)*oddProd n := by
  have h : -((a/(b:ℝ))^2)/2 = -((a:ℝ)^2)/(2*b^2) := by ring
  unfold term den
  rw [h,div_pow,oddProd]
  push_cast
  have h1 : (2:ℝ)*(n+1)+1 ≠ 0 := by positivity
  have h2 : (2:ℝ)*b^2 ≠ 0 := by positivity
  field_simp
  ring

theorem clear_poly (a b n : ℕ) (hb : 0 < b) :
    areaPoly n (a/(b:ℝ)) * den b n = (num a b n:ℝ) := by
  induction n with
  | zero =>
    simp only [areaPoly,den,oddProd,num,Nat.factorial_zero,pow_zero,mul_one]
    push_cast
    exact div_mul_cancel₀ _ (by positivity)
  | succ n ih =>
    rw [areaPoly,add_mul,clear_term a b n hb,den_step,Nat.cast_mul,← mul_assoc,ih,num]
    push_cast
    rfl

theorem area_low (a b m d k : ℕ) (hb : 0 < b) (hd : 0 < d)
    (h : (m:ℤ)*den b (2*k+1) ≤ num a b (2*k+1)*d) :
    (m:ℝ)/d ≤ area (a/(b:ℝ)) := by
  apply le_trans _ (area_bounds k (by positivity : 0 ≤ a/(b:ℝ))).1
  rw [div_le_iff₀ (by positivity)]
  have hh : (m:ℝ)*den b (2*k+1) ≤ (num a b (2*k+1):ℝ)*d := by exact_mod_cast h
  rw [← clear_poly _ _ _ hb] at hh
  apply le_of_mul_le_mul_right _ (by exact_mod_cast dpos hb (2*k+1) : 0 < (den b (2*k+1):ℝ))
  linarith only [hh]

theorem area_high (a b m d k : ℕ) (hb : 0 < b) (hd : 0 < d)
    (h : num a b (2*k)*d ≤ (m:ℤ)*den b (2*k)) :
    area (a/(b:ℝ)) ≤ (m:ℝ)/d := by
  apply le_trans (area_bounds k (by positivity : 0 ≤ a/(b:ℝ))).2
  rw [le_div_iff₀ (by positivity)]
  have hh : (num a b (2*k):ℝ)*d ≤ (m:ℝ)*den b (2*k) := by exact_mod_cast h
  rw [← clear_poly _ _ _ hb] at hh
  apply le_of_mul_le_mul_right _ (by exact_mod_cast dpos hb (2*k) : 0 < (den b (2*k):ℝ))
  linarith only [hh]

end Observer.Normal
end

-- RHAreaGrid.lean

/-! Six rational inequalities by integer evaluation in the kernel. -/
noncomputable section
namespace Observer.Normal

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem point0 : 1253314137/1000000000 ≤ area (13/2) := by
  exact area_low 13 2 1253314137 1000000000 37 (by decide) (by decide) (by decide +kernel)

theorem point1 : area (13/2) ≤ 1253314138/1000000000 := by
  exact area_high 13 2 1253314138 1000000000 37 (by decide) (by decide) (by decide +kernel)

theorem point2 : area (674489745/1000000000) ≤ 626657065/1000000000 := by
  exact area_high 674489745 1000000000 626657065 1000000000 6 (by decide) (by decide) (by decide +kernel)

theorem point3 : 626657072/1000000000 ≤ area (674489755/1000000000) := by
  exact area_low 674489755 1000000000 626657072 1000000000 6 (by decide) (by decide) (by decide +kernel)

theorem point4 : area (1036433380/1000000000) ≤ 877319891/1000000000 := by
  exact area_high 1036433380 1000000000 877319891 1000000000 6 (by decide) (by decide) (by decide +kernel)

theorem point5 : 877319902/1000000000 ≤ area (1036433400/1000000000) := by
  exact area_low 1036433400 1000000000 877319902 1000000000 6 (by decide) (by decide) (by decide +kernel)

end Observer.Normal
end

-- RHQuantiles.lean

/-! Symmetry and the missing upper tail of the Gaussian primitive. -/
noncomputable section
namespace Observer.Normal
open Real Set intervalIntegral
open MeasureTheory (volume)

theorem area_neg (x : ℝ) : area (-x) = -area x := by
  have h := integral_comp_neg (a:=0) (b:=x) density
  have he : (fun t => density (-t)) = density := by ext t; simp [density]
  rw [he,area_diff,neg_zero,area_diff,area_zero] at h
  linarith

theorem area_sym : botArea = -topArea := by
  apply le_antisymm
  · suffices h : topArea ≤ -botArea by linarith
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    have h : botArea ≤ area (-x) := csInf_le lower_bdd (Set.mem_range_self _)
    rw [area_neg] at h
    linarith
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    have h : area (-x) ≤ topArea := le_csSup upper_bdd (Set.mem_range_self _)
    rw [area_neg] at h
    linarith

theorem at_zero : Phi 0 = 1/2 := by
  have h : 0 < topArea := by simpa [area_zero] using lt_top 0
  rw [Phi,normArea,area_sym,area_zero,div_eq_iff (by linarith)]
  ring

theorem area_phi (x : ℝ) : area x = (2*Phi x-1)*topArea := by
  have h := div_mul_cancel₀ (area x-botArea) norm_pos.ne'
  change Phi x*normArea = _ at h
  rw [normArea,area_sym] at h
  linarith

theorem exp_tail : exp (-21) ≤ 1/1000000000 := by
  have hh : 30*log 2 ≤ 21 := by
    have hl := Numbers.ln2.2
    unfold Numbers.d₁ at hl
    linarith
  have h1 : (2:ℝ)^30 ≤ exp 21 := by
    rw [← log_le_iff_le_exp (by positivity),log_pow]
    push_cast
    exact hh
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) h1)

theorem normalizer :
    1253314137/1000000000 ≤ topArea ∧ topArea ≤ 1253314139/1000000000 := by
  refine ⟨point0.trans (lt_top _).le,csSup_le (Set.range_nonempty _) ?_⟩
  rintro _ ⟨y,rfl⟩
  rcases le_total y (13/2) with h|h
  · linarith only [area_mono.monotone h,point1]
  have hc : Continuous (fun x : ℝ => exp (-21+13/2-x)) := by fun_prop
  have h1 (x : ℝ) (hx : x ∈ Icc (13/2) y) : density x ≤ exp (-21+13/2-x) := by
    unfold density
    rw [Real.exp_le_exp]
    nlinarith [hx.1,sq_nonneg (x-13/2)]
  have h2 (x : ℝ) : HasDerivAt (fun t : ℝ => -exp (-21+13/2-t)) (exp (-21+13/2-x)) x := by
    convert ((((hasDerivAt_id' x).const_sub (-21+13/2:ℝ)).exp).neg) using 1
    ring
  have hh := integral_mono_on h (density_cont.intervalIntegrable _ _ (μ:=volume))
    (hc.intervalIntegrable _ _) h1
  rw [area_diff,integral_eq_sub_of_hasDerivAt (fun t _ => h2 t)
    (hc.intervalIntegrable _ _),add_sub_cancel_right] at hh
  linarith only [hh,point1,exp_tail,exp_pos (-21+13/2-y)]

theorem q75 {z : ℝ} (hz : Phi z = 3/4) :
    674489745/1000000000 < z ∧ z < 674489755/1000000000 := by
  constructor
  · apply area_mono.lt_iff_lt.mp
    linarith only [point2,normalizer.1,show area z = (2*(3/4)-1)*topArea by rw [area_phi,hz]]
  · apply area_mono.lt_iff_lt.mp
    linarith only [point3,normalizer.2,show area z = (2*(3/4)-1)*topArea by rw [area_phi,hz]]

theorem q85 {z : ℝ} (hz : Phi z = 17/20) :
    1036433380/1000000000 < z ∧ z < 1036433400/1000000000 := by
  constructor
  · apply area_mono.lt_iff_lt.mp
    linarith only [point4,normalizer.1,show area z = (2*(17/20)-1)*topArea by rw [area_phi,hz]]
  · apply area_mono.lt_iff_lt.mp
    linarith only [point5,normalizer.2,show area z = (2*(17/20)-1)*topArea by rw [area_phi,hz]]

end Observer.Normal
end

-- RHDigits.lean

/-! Certified decimal roundings of the quantities in the explicit gap. -/
noncomputable section
namespace Observer.Numbers
open Normal

theorem gap_digits {z x : ℝ} (hz : Phi z = 3/4) (hx : Phi x = 17/20) :
    let Z := 4/5*z
    let Y := 4/5*x
    let threshold := (Y-Z)/price (2/5)
    let gap := Z+(Y-Z)*(1-price (2/5)/price (39/100))
    0.53959175 < Z ∧ Z < 0.53959185 ∧
    0.219035 < threshold ∧ threshold < 0.219045 ∧
    0.54737725 < gap ∧ gap < 0.54737735 := by
  intro Z Y threshold gap
  obtain ⟨hzl,hzu⟩ := q75 hz
  obtain ⟨hxl,hxu⟩ := q85 hx
  have hZ : 0.539591796 < Z ∧ Z < 0.539591804 := by
    unfold Z
    constructor <;> linarith only [hzl,hzu]
  have hd : 0.289554900 < Y-Z ∧ Y-Z < 0.289554924 := by
    unfold Y Z
    constructor <;> linarith only [hzl,hzu,hxl,hxu]
  have hp := fifth.2.2.1
  have hp' := fifth.2.2.2.1
  have hq := coin_test.1
  have hq' := coin_test.2
  have hc : 0 < price (39/100) := by linarith only [hq]
  have h₁ : 0.02688782 ≤ 1-price (2/5)/price (39/100) := by
    rw [le_sub_comm,div_le_iff₀ hc]
    linarith only [hp',hq]
  have h₂ : 1-price (2/5)/price (39/100) ≤ 0.02688783 := by
    rw [sub_le_comm,le_div_iff₀ hc]
    linarith only [hp,hq']
  refine ⟨by linarith only [hZ.1],by linarith only [hZ.2],?_,?_,?_,?_⟩
  · unfold threshold
    rw [lt_div_iff₀ biased_source.pc]
    linarith only [hd.1,hp']
  · unfold threshold
    rw [div_lt_iff₀ biased_source.pc]
    linarith only [hd.2,hp]
  · unfold gap
    linarith only [hZ.1,mul_le_mul hd.1.le h₁ (by norm_num) (by linarith only [hd.1])]
  · unfold gap
    linarith only [hZ.2,mul_le_mul hd.2.le h₂ (by linarith only [h₁]) (by norm_num)]

end Observer.Numbers
end

-- RHOrder.lean

/-! Freeing the past saves a strictly positive price. For error below
one half the free remainder has exact order √n, for every linear memory. -/
noncomputable section
namespace Observer.Source
open Real Filter Finset Normal
variable {A : Type} [Fintype A] [DecidableEq A] {p : A → ℝ} {c e : ℝ} {i : A}
variable (S : Source p c e i)
include S

omit [DecidableEq A] in
theorem saving : price c < price (p i) :=
  div_lt_div_of_pos_right (neg_lt_neg (log_lt_log (S.hp i) S.hic)) (log_pos (by norm_num))

theorem exact_order (h : e < 1/2) (r : ℕ → ℕ) (gr : linearGrowth r) :
    ∃ a D : ℝ, 0 < a ∧ 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      let E := logb 2 (Nfree p (r n) n e) - (n*bits p + r n*price c)
      a*√(n:ℝ) ≤ E ∧ E ≤ D*√(n:ℝ) := by
  letI : Nonempty A := ⟨i⟩
  obtain ⟨z,hz,_⟩ := quantile S.he S.he'
  have hz0 : 0 < z := phi_strict.lt_iff_lt.mp (by rw [at_zero,hz]; linarith)
  have hpos : 0 < sigma p*z := mul_pos (sqrt_pos_of_pos S.hv) hz0
  obtain ⟨R,hR,hr⟩ := gr
  obtain ⟨D,hD,n₀,hmin⟩ := rate_nats p S.hp S.hs S.he S.he' S.cpos S.hc S.cap S.root R hR
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨a,ha,ha'⟩ := exists_between hpos
  refine ⟨a/log 2,D/log 2,div_pos ha h2,div_pos hD h2,?_⟩
  filter_upwards [hr,eventually_ge_atTop n₀,eventually_gt_atTop 0,
      gaussian_lower p S.hp S.hs S.hv S.cpos S.hc S.cap S.he S.root hz hR ha']
    with n hr' hn hn' lower
  intro E
  obtain ⟨⟨C,hC,hf⟩,hbound⟩ := hmin n hn _ hr'
  unfold E
  rw [price_log]
  refine ⟨?_,(abs_le.mp (convert_bits p _ _ _ c D hbound)).2⟩
  have hlow := residual_gt p hn' (lower _ hr' C hf)
  have hh := div_le_div_of_nonneg_right hlow.le h2.le
  rw [← correction_eq,correction,hC,le_div_iff₀ (by positivity)] at hh
  exact hh

end Observer.Source
end

-- RHAllMemory.lean

/-! The Gaussian lower bound holds without any limit assumption on r/√n. -/
noncomputable section
namespace Observer.Source
open Real Filter Normal
variable {A : Type} [Fintype A] [DecidableEq A] {p : A → ℝ} {c e z : ℝ} {i : A}
variable (S : Source p c e i)
include S

theorem gaussian_liminf (hz : Phi z = 1-e) (r : ℕ → ℕ) (gr : linearGrowth r) :
    sdBits p*z ≤ liminf (Xfree p c e r) atTop := by
  letI : Nonempty A := ⟨i⟩
  obtain ⟨R,hR,hr⟩ := gr
  obtain ⟨D,_,n₀,hD⟩ := rate_nats p S.hp S.hs S.he S.he' S.cpos S.hc S.cap S.root R hR
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have hb : IsBoundedUnder (· ≤ ·) atTop (Xfree p c e r) := by
    apply isBoundedUnder_of_eventually_le (a:=D/log 2)
    filter_upwards [hr,eventually_ge_atTop n₀,eventually_gt_atTop 0] with n h hn hn'
    rw [Xfree,correction_eq]
    apply div_le_div_of_nonneg_right _ h2.le
    rw [residual,div_le_iff₀ (by positivity)]
    exact (abs_le.mp (hD n hn _ h).2).2
  apply le_of_forall_lt_imp_le_of_dense
  intro y hy
  rw [sdBits_eq p S.hp,div_mul_eq_mul_div,lt_div_iff₀ h2] at hy
  apply le_liminf_of_le hb.isCoboundedUnder_ge
  filter_upwards [hr,eventually_ge_atTop n₀,eventually_gt_atTop 0,
    gaussian_lower p S.hp S.hs S.hv S.cpos S.hc S.cap S.he S.root hz hR hy]
    with n hr' hn hn' h
  obtain ⟨C,hC,hf⟩ := (hD n hn _ hr').1
  rw [Xfree,← hC,correction_eq,le_div_iff₀ h2]
  exact (residual_gt p hn' (h _ hr' C hf)).le

end Observer.Source
end

-- RHPower.lean

/-! A reusable subtree certificate for a general alphabet.
The moment assumption is local to this optional bound. -/
noncomputable section
namespace Observer
open Finset

theorem power_cap {A : Type} [Fintype A] (p : A → ℝ) (c : ℝ)
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hc : 0 ≤ c)
    (k : ℕ) (hk : (∑ i, c*(c/p i)^k) ≤ 1) (n : ℕ)
    {z y u : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y) (hu : 0 ≤ u) (hx : y ≤ u*z) :
    F p c n z y ≤ z+y*u^k := by
  have base {a b v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 ≤ v) (h : b ≤ v*a) :
      b ≤ a+b*v^k := by
    rcases le_total v 1 with h'|h'
    · exact (h.trans (mul_le_of_le_one_left ha h')).trans (le_add_of_nonneg_right (by positivity))
    · exact (le_mul_of_one_le_right hb (one_le_pow₀ h')).trans (le_add_of_nonneg_left ha)
  induction n generalizing z y u with
  | zero => exact max_le (le_add_of_nonneg_right (by positivity)) (base hz hy hu hx)
  | succ n ih =>
    rw [F]
    apply max_le (base hz hy hu hx)
    have h (i : A) :
        F p c n (z*p i) (y*c) ≤ z*p i + y*u^k*(c*(c/p i)^k) := by
      have hpi := hp i
      have h1 : y*c ≤ (u*(c/p i))*(z*p i) := by
        rw [show u*(c/p i)*(z*p i) = u*z*c by field_simp; ring]
        exact mul_le_mul_of_nonneg_right hx hc
      apply le_trans (ih (by positivity) (by positivity) (by positivity) h1)
      rw [mul_pow]
      exact le_of_eq (by ring)
    apply le_trans (sum_le_sum (s:=univ) (fun i _ => h i))
    rw [sum_add_distrib,← mul_sum,← mul_sum,hs,mul_one]
    exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hk)

end Observer
end

-- RHAxes.lean

/-! Inner products for the usual twelve icosahedral directions.
The three slots give the three cyclic placements of the zero coordinate. -/
noncomputable section
namespace Observer.Janus
open Real

inductive Slot where | first | second | third
def golden := (1+√5)/2
def vector (a b : Bool) : Slot → ℝ × ℝ × ℝ
  | .first => (0,sign a,golden*sign b)
  | .second => (golden*sign b,0,sign a)
  | .third => (sign a,golden*sign b,0)

def dot (v w : ℝ × ℝ × ℝ) := v.1*w.1 + v.2.1*w.2.1 + v.2.2*w.2.2
def cosAt (v w : ℝ × ℝ × ℝ) := dot v w/(1+golden^2)

theorem gold : golden^2 = golden+1 ∧ golden*√5 = 1+golden^2 := by
  unfold golden
  constructor <;> nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

theorem oblique_dot (s t : Slot) (h : s ≠ t) (a b i j : Bool) :
    ∃ u, cosAt (vector a b s) (vector i j t) = sign u/√5 := by
  have H (x y : Bool) :
      golden*sign x*sign y/(1+golden^2) = sign (xor x y)/√5 := by
    rw [sign_xor,div_eq_div_iff (by positivity) (by positivity)]
    linarith only [congrArg (fun z : ℝ => sign x*sign y*z) gold.2]
  cases s <;> cases t <;> first
    | exact False.elim (h rfl)
    | (refine ⟨xor a j,?_⟩; rw [← H]; simp only [cosAt,dot,vector]; ring1)
    | (refine ⟨xor b i,?_⟩; rw [← H]; simp only [cosAt,dot,vector]; ring1)

theorem same_slot (s : Slot) (a b i j : Bool) :
    cosAt (vector a b s) (vector i j s) =
      (sign (xor a i)+golden^2*sign (xor b j))/(1+golden^2) := by
  cases s <;> simp only [cosAt,dot,vector,sign_xor] <;> ring

theorem norm_vector (s : Slot) (a b : Bool) : cosAt (vector a b s) (vector a b s) = 1 := by
  rw [same_slot]
  have h (x : Bool) : sign (xor x x) = 1 := by cases x <;> rfl
  rw [h,h,mul_one,div_self (by positivity)]

theorem axes (s t : Slot) (a b i j : Bool) :
    let x := cosAt (vector a b s) (vector i j t)
    (∃ u, x = sign u) ∨ ∃ u, x = sign u/√5 := by
  by_cases h : s = t
  · subst t
    dsimp only
    rw [same_slot]
    have hh : golden/(1+golden^2) = 1/√5 := by
      rw [div_eq_div_iff (by positivity) (by positivity),gold.2,one_mul]
    cases xor a i <;> cases xor b j
    · left
      refine ⟨false,?_⟩
      change (1+golden^2*1)/(1+golden^2) = 1
      rw [mul_one,div_self (by positivity)]
    · right
      refine ⟨true,?_⟩
      change (1+golden^2*(-1))/(1+golden^2) = -1/√5
      rw [show 1+golden^2*(-1) = -golden by linarith [gold.1],neg_div,hh,neg_div]
    · right
      refine ⟨false,?_⟩
      change (-1+golden^2*1)/(1+golden^2) = 1/√5
      rwa [show -1+golden^2*1 = golden by linarith [gold.1]]
    · left
      refine ⟨true,?_⟩
      change (-1+golden^2*(-1))/(1+golden^2) = -1
      rw [div_eq_iff (by positivity)]
      ring
  · exact Or.inr (oblique_dot s t h a b i j)

end Observer.Janus
end

-- RHObstruction.lean

/-! Literal supremum, Kraft bound, uniform truncation and scaling. -/
noncomputable section
namespace Observer
open Real Finset Filter
variable {A : Type} [Fintype A] (p : A → ℝ)

def D (c : ℝ) := sSup (allGains p c)

theorem joint_cont {X : Type} [TopologicalSpace X] (n : ℕ) {c z y : X → ℝ}
    (hc : Continuous c) (hz : Continuous z) (hy : Continuous y) :
    Continuous (fun t => F p (c t) n (z t) (y t)) := by
  induction n generalizing z y with
  | zero => exact hz.max hy
  | succ n ih =>
    simp only [F]
    exact hy.max (continuous_finset_sum _ fun _ _ => ih (hz.mul continuous_const) (hy.mul hc))

variable (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) {c b : ℝ}
    (hc : 0 ≤ c) (hcap : (Fintype.card A:ℝ)*c ≤ 1)
include hs hc hcap

theorem kraft {S : Finset (List A)} {n : ℕ} (h : test n (S : Set (List A))) :
    (∑ w ∈ S, c^w.length) ≤ 1 := by
  have hu := (stopping_formula p c hs n 0 1).2
    (show (∑ w ∈ S, (1*c^w.length-0*wordMass p w)) ∈ gains p c n 0 1 from ⟨S,h,rfl⟩)
  simpa only [F_zero p c hc hcap n zero_le_one,zero_mul,sub_zero,one_mul] using hu

include hp
theorem D_lub : IsLUB (allGains p c) (D p c) := by
  refine isLUB_csSup ?_ ?_
  · exact ⟨_,Set.mem_iUnion.mpr ⟨0,(stopping_formula p c hs 0 1 1).1⟩⟩
  · refine ⟨1,?_⟩
    intro v hv
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hv
    apply ((stopping_formula p c hs n 1 1).2 hn).trans
    linarith only [estimate p c hp hs hc hcap n (z:=1) (y:=1) zero_le_one zero_le_one]

theorem D_error (n : ℕ) :
    0 ≤ D p c - (F p c n 1 1 - 1) ∧
    D p c - (F p c n 1 1 - 1) ≤ ((Fintype.card A:ℝ)*c)^(n+1) := by
  have h := (stopping_lub p c hs _).mp (D_lub p hp hs hc hcap)
  refine ⟨sub_nonneg.mpr (h.1 ⟨n,rfl⟩),?_⟩
  apply sub_le_iff_le_add.mpr
  apply h.2
  rintro _ ⟨k,rfl⟩
  have ht : F p c k 1 1 ≤ F p c (k+n) 1 1 :=
    monotone_nat_of_le_succ (fun j => F_time p c hs j 1 1) (Nat.le_add_right k n)
  have h1 := truncation p c hp hs hc hcap n k (z:=1) (y:=1) zero_le_one zero_le_one
  change F p c k 1 1 - 1 ≤ _
  linarith only [h1,ht]

omit hc hcap in
theorem D_uniform (hb : 0 ≤ b) (hb' : (Fintype.card A:ℝ)*b < 1)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, 0 ≤ x → x ≤ b → |D p x - (F p x n 1 1 - 1)| < δ := by
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hb'
  filter_upwards [hl.eventually (gt_mem_nhds hd)] with n hn
  intro x hx hxb
  have hh := mul_le_mul_of_nonneg_left hxb (by positivity : 0 ≤ (Fintype.card A:ℝ))
  have he := D_error p hp hs hx (hh.trans hb'.le) n
  rw [abs_of_nonneg he.1]
  apply lt_of_le_of_lt (he.2.trans (pow_le_pow_left₀ (by positivity) hh _))
  rw [pow_succ]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hb'.le) hn

theorem D_scale (h : 0 < c) (hcb : c < b) (hb : (Fintype.card A:ℝ)*b ≤ 1) :
    b/c * D p c ≤ D p b := by
  have h0 := h.trans hcb
  have h1 := (stopping_lub p c hs _).mp (D_lub p hp hs hc hcap)
  have h2 := (stopping_lub p b hs _).mp (D_lub p hp hs h0.le hb)
  have h3 : D p c ≤ c/b * D p b := by
    apply h1.2
    rintro _ ⟨n,rfl⟩
    have hh := margin p b hp hs h0.le (c/b) (by positivity) ((div_le_one h0).mpr hcb.le) n
    rw [div_mul_cancel₀ _ h0.ne'] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (h2.1 ⟨n,rfl⟩) (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  exact le_of_eq (by field_simp; ring)

end Observer
end

-- RHBase.lean

/-! The supermodular constraints in the related-work reduction. -/
noncomputable section
namespace Observer.Base
open Finset
variable {E V : Type} [DecidableEq E] [Fintype V] (S : V → Finset E) (s : V → ℝ)

def g (U : Finset E) := ∑ i, if S i ⊆ U then s i else 0

theorem supermodular (hs : ∀ i, 0 ≤ s i) (U W : Finset E) :
    g S s U+g S s W ≤ g S s (U ∪ W)+g S s (U ∩ W) := by
  unfold g
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hu : S i ⊆ U
  · have h : S i ⊆ U ∪ W := Subset.trans hu subset_union_left
    simp only [if_pos hu,if_pos h,subset_inter_iff,hu,true_and]
    exact le_rfl
  by_cases hw : S i ⊆ W
  · have h : S i ⊆ U ∪ W := Subset.trans hw subset_union_right
    simp [hw,h,subset_inter_iff,hu]
  simp only [if_neg hw,if_neg hu,subset_inter_iff,hu,false_and,if_false,zero_add,add_zero]
  split <;> simp [hs]

theorem laminar_constraints (hn : ∀ i, (S i).Nonempty)
    (hl : ∀ i j, S i ⊆ S j ∨ S j ⊆ S i ∨ Disjoint (S i) (S j))
    (Q : E → ℝ) (hq : ∀ a, 0 ≤ Q a) :
    (∀ i, g S s (S i) ≤ ∑ a ∈ S i, Q a) ↔
    (∀ U, g S s U ≤ ∑ a ∈ U, Q a) := by
  refine ⟨?_,fun h i => h (S i)⟩
  intro h U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases h0 : ∃ i, S i ⊆ U
    · let T := univ.filter (fun i => S i ⊆ U)
      obtain ⟨i,hi⟩ := h0
      obtain ⟨j,hj,hm⟩ := exists_max_image T (fun i => (S i).card)
        ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
      have hsub := (mem_filter.mp hj).2
      have split : g S s U ≤ g S s (U \ S j)+g S s (S j) := by
        unfold g
        rw [← sum_add_distrib]
        apply sum_le_sum
        intro k _
        by_cases hk : S k ⊆ U
        · have hh : S k ⊆ S j ∨ S k ⊆ U \ S j := by
            rcases hl k j with h'|h'|h'
            · exact Or.inl h'
            · have he := eq_of_subset_of_card_le h' (hm k (mem_filter.mpr ⟨mem_univ _,hk⟩))
              exact Or.inl he.ge
            · exact Or.inr fun x hx => mem_sdiff.mpr ⟨hk hx,disjoint_left.mp h' hx⟩
          rcases hh with h'|h'
          · have hn' : ¬ S k ⊆ U \ S j := by
              obtain ⟨a,ha⟩ := hn k
              exact fun hh => (mem_sdiff.mp (hh ha)).2 (h' ha)
            simp [hk,h',hn']
          · have hn' : ¬ S k ⊆ S j := by
              obtain ⟨a,ha⟩ := hn k
              exact fun hh => (mem_sdiff.mp (h' ha)).2 (hh ha)
            simp [hk,h',hn']
        · have hj' : ¬ S k ⊆ S j := fun h' => hk (Subset.trans h' hsub)
          have hu' : ¬ S k ⊆ U \ S j := fun h' => hk (Subset.trans h' sdiff_subset)
          simp [hk,hj',hu']
      exact split.trans ((add_le_add (ih _ (sdiff_ssubset hsub (hn j))) (h j)).trans_eq
        (sum_sdiff hsub))
    · push_neg at h0
      have h1 : g S s U = 0 := sum_eq_zero fun i _ => if_neg (h0 i)
      rw [h1]
      exact sum_nonneg fun a _ => hq a

theorem cylinders {A : Type} [DecidableEq A] (L : Finset (List A)) (i j : List A) :
    let C := fun u : List A => L.filter (fun w => u <+: w)
    C i ⊆ C j ∨ C j ⊆ C i ∨ Disjoint (C i) (C j) := by
  intro C
  by_cases h : Disjoint (C i) (C j)
  · exact Or.inr (Or.inr h)
  obtain ⟨w,hi,hj⟩ := not_disjoint_iff.mp h
  have sub {v u : List A} (hvu : v <+: u) : C u ⊆ C v := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨ha,hvu.trans hb⟩
  rcases List.prefix_or_prefix_of_prefix (mem_filter.mp hi).2 (mem_filter.mp hj).2 with h'|h'
  · exact Or.inr (Or.inl (sub h'))
  · exact Or.inl (sub h')

end Observer.Base
end

-- RHTelescope.lean

/-! Telescoping node surpluses and the weighted objective. -/
noncomputable section
namespace Observer.Base
open Finset
variable {E V : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
def slack (parent : V → Option V) (b : V → ℝ) (i : V) :=
  b i - ∑ k, if parent k = some i then b k else 0

theorem telescope (S : V → Finset E) (b : V → ℝ) (parent : V → Option V)
    (h : ∀ j k, (∃ i, parent k = some i ∧ S i ⊆ S j) ↔ S k ⊆ S j ∧ k ≠ j)
    (j : V) : g S (slack parent b) (S j) = b j := by
  have h1 (i : V) :
      (if S i ⊆ S j then slack parent b i else 0) =
      (if S i ⊆ S j then b i else 0) -
        ∑ k, if parent k = some i ∧ S i ⊆ S j then b k else 0 := by
    by_cases hi : S i ⊆ S j <;> simp [hi,slack]
  unfold g
  simp_rw [h1]
  rw [sum_sub_distrib,sum_comm,← sum_sub_distrib]
  rw [sum_eq_single_of_mem j (mem_univ j)]
  · have he (a : V) : ¬ (parent j = some a ∧ S a ⊆ S j) := fun h' =>
      ((h j j).mp ⟨a,h'⟩).2 rfl
    simp [he]

  · intro k _ hkj
    by_cases hk : S k ⊆ S j
    · obtain ⟨i,hp,hi⟩ := (h j k).mpr ⟨hk,hkj⟩
      rw [if_pos hk]
      have he (a : V) : parent k = some a ∧ S a ⊆ S j ↔ i = a := by
        rw [hp,Option.some.injEq]
        exact ⟨fun h => h.1,fun h => ⟨h,h ▸ hi⟩⟩
      simp [he]
    · have he (a : V) : ¬ (parent k = some a ∧ S a ⊆ S j) := fun h' =>
        hk ((h j k).mp ⟨a,h'⟩).1
      simp [he,hk]

theorem weighted {A : Type} [Fintype A] (P Q : A → ℝ) (hp : ∀ i, 0 < P i) (z : ℝ) :
    (∑ i, P i * max (Q i/P i) z) = ∑ i, max (Q i) (z*P i) := by
  apply sum_congr rfl
  intro i _
  rw [mul_max_of_nonneg _ _ (hp i).le,mul_div_cancel₀ _ (hp i).ne',mul_comm]

end Observer.Base
end

-- RHPeriodic.lean

/-! The log-likelihood walk and deterministic recurrence on a finite set. -/
noncomputable section
namespace Observer
open Real Function

def walk {A : Type} (p : A → ℝ) (c : ℝ) (w : List A) :=
  (w.map (fun i => log (c/p i))).sum

theorem walk_gain {A : Type} (p : A → ℝ) (hp : ∀ i, 0 < p i) {c : ℝ} (hc : 0 < c)
    (w : List A) : c^w.length-wordMass p w = wordMass p w*(exp (walk p c w)-1) := by
  suffices h : wordMass p w * exp (walk p c w) = c^w.length by linarith
  induction w with
  | nil => simp [wordMass,walk]
  | cons i w ih =>
    have hi := hp i
    rw [List.length_cons,pow_succ,wordMass,show walk p c (i::w) = log (c/p i)+walk p c w from rfl,
      exp_add,exp_log (by positivity),← ih]
    field_simp
    ring

variable {A : Type} [Fintype A]

theorem repeat_states (x : ℕ → A) :
    ∃ i j, i < j ∧ j ≤ Fintype.card A ∧ x i = x j := by
  obtain ⟨i,j,h,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card A+1) => x k) (by simp)
  have hh : i.val ≠ j.val := fun he => h (Fin.ext he)
  rcases lt_or_gt_of_ne hh with hl|hl
  · exact ⟨i,j,hl,by omega,e⟩
  · exact ⟨j,i,hl,by omega,e.symm⟩

theorem eventual_cycle (f : A → A) (a : A) :
    ∃ i l : ℕ, 0 < l ∧ i+l ≤ Fintype.card A ∧
      ∀ n, f^[i+n+l] a = f^[i+n] a := by
  obtain ⟨i,j,h,hj,e⟩ := repeat_states (fun n => f^[n] a)
  refine ⟨i,j-i,by omega,by omega,?_⟩
  intro n
  rw [show i+n+(j-i) = n+j by omega,add_comm i n,iterate_add_apply,iterate_add_apply]
  exact congrArg (f^[n]) e.symm

theorem cycle_from_past (f : A → A) (x : ℕ → A) (h : ∀ n, f (x (n+1)) = x n) :
    ∃ l : ℕ, 0 < l ∧ l ≤ Fintype.card A ∧ f^[l] (x 0) = x 0 := by
  have back (m k : ℕ) : f^[k] (x (m+k)) = x m := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply,← add_assoc,h,ih]
  obtain ⟨i,j,hl,hj,e⟩ := repeat_states x
  have hi : f^[i] (x i) = x 0 := by simpa using back 0 i
  have hj' : f^[j] (x j) = x 0 := by simpa using back 0 j
  refine ⟨j-i,by omega,by omega,?_⟩
  calc
    _ = f^[j-i] (f^[i] (x i)) := congrArg (f^[j-i]) hi.symm
    _ = f^[j] (x j) := by rw [← iterate_add_apply,e,Nat.sub_add_cancel hl.le]
    _ = x 0 := hj'

end Observer
end

-- RHStationary.lean

/-! Stationary cylinder probabilities on a single circle. No bound on
the number of letters or any independence between consecutive letters. -/
noncomputable section
namespace Observer
open Finset
variable {A : Type} [Fintype A] [DecidableEq A] (μ : List A → ℝ)

theorem stationary_slice (ht : stationary μ) (i : ℕ) (v : List A) :
    slice μ i v = μ v := by
  unfold slice
  induction i with
  | zero => simp [words]
  | succ i ih =>
    rw [word_split,sum_comm]
    simp only [List.cons_append,ht _,ih]

/-- Average over two independent blocks at a specified starting offset. -/
def joined (B i : ℕ) (v : List A) :=
  ∑ x ∈ words A B, μ x * ∑ y ∈ words A B, μ y * occurs (x.drop i ++ y) v

theorem joined_avg (B : ℕ) (v : List A) :
    windows B (fun x : ↥(words A B) => μ x.val) Subtype.val v =
      (∑ i : Fin B, joined μ B i.val v) / B := by
  unfold windows joined
  congr 1
  let f (x y : List A) := μ x * (μ y * blockCount B x y v)
  simp only [mul_sum,univ_eq_attach]
  change ∑ x ∈ (words A B).attach, ∑ y ∈ (words A B).attach, f x.val y.val = _
  simp only [fun x => sum_attach (words A B) (f x)]
  rw [sum_attach (words A B) (fun x => ∑ y ∈ words A B, f x y)]
  unfold f blockCount
  simp only [mul_sum]
  rw [sum_comm (s:=univ) (t:=words A B)]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]

theorem joined_interior (hc : consistent μ) (ht : stationary μ) (h0 : μ [] = 1)
    {B i : ℕ} (v : List A) (hi : i + v.length ≤ B) :
    joined μ B i v = μ v := by
  have norm : ∑ y ∈ words A B, μ y = 1 := by
    simpa only [List.nil_append,h0] using cylinder_total μ hc B []
  rw [joined,← stationary_slice μ ht i v,← slice_sum μ hc i B v hi]
  apply sum_congr rfl
  intro x hx
  have hl := (mem_words _ _).mp hx
  have he : v.length ≤ (x.drop i).length := by rw [List.length_drop,hl]; omega
  simp only [occurs_append _ _ _ he,← sum_mul,norm,one_mul]

theorem join_error (hn : ∀ x, 0 ≤ μ x) (hc : consistent μ) (ht : stationary μ)
    (h0 : μ [] = 1) {B : ℕ} (hb : 0 < B) (v : List A) :
    |windows B (fun x : ↥(words A B) => μ x.val) Subtype.val v - μ v| ≤
      ((v.length - 1 : ℕ) : ℝ) / B := by
  have norm (k : ℕ) : ∑ x ∈ words A k, μ x = 1 := by
    simpa only [List.nil_append,h0] using cylinder_total μ hc k []
  have hv : μ v ≤ 1 := (single_le_sum (f:=μ) (fun x _ => hn x)
    ((mem_words v.length v).mpr rfl)).trans_eq (norm _)
  let S := univ.filter (fun i : Fin B => B < i.val + v.length)
  have card : S.card ≤ v.length - 1 := by
    let f (i : Fin B) := B-1-i.val
    rw [← card_range (v.length-1)]
    apply card_le_card_of_injOn f
    · intro i hi
      have he := (mem_filter.mp hi).2
      exact mem_range.mpr (by unfold f; omega)
    · intro i _ j _ hij
      apply Fin.ext
      unfold f at hij
      omega
  have h (i : Fin B) (_ : i ∈ univ) :
      |joined μ B i.val v - μ v| ≤ if i ∈ S then (1:ℝ) else 0 := by
    split
    · have h1 : 0 ≤ joined μ B i.val v := by
        apply sum_nonneg
        intro x _
        apply mul_nonneg (hn x)
        apply sum_nonneg
        intro y _
        apply mul_nonneg (hn y)
        unfold occurs
        split <;> norm_num
      have h2 : joined μ B i.val v ≤ 1 := by
        apply le_trans _ (norm B).le
        apply sum_le_sum
        intro x _
        apply mul_le_of_le_one_right (hn x)
        apply le_trans _ (norm B).le
        apply sum_le_sum
        intro y _
        apply mul_le_of_le_one_right (hn y)
        unfold occurs
        split <;> norm_num
      rw [abs_le]
      constructor <;> linarith [hn v]
    · rename_i h'
      have hi : i.val + v.length ≤ B := by simpa [S] using h'
      rw [joined_interior μ hc ht h0 v hi,sub_self,abs_zero]
  have hb' : 0 < (B:ℝ) := by exact_mod_cast hb
  rw [joined_avg,div_sub' hb'.ne',abs_div,abs_of_pos hb']
  apply div_le_div_of_nonneg_right _ hb'.le
  have sumv : ∑ _i : Fin B, μ v = (B:ℝ) * μ v := by simp
  rw [← sumv,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _) ((sum_le_sum h).trans _)
  rw [← sum_filter]
  simpa [S] using (Nat.cast_le (α:=ℝ)).mpr card

end Observer
end

-- RHLengths.lean

/-! Single-circle rounding for an arbitrary finite set of lengths.
Every selected length contributes exactly B to the column sum. -/
noncomputable section
namespace Observer
open Finset Rounding
variable {A J : Type} [Fintype A] [DecidableEq A] [Fintype J]

theorem realise_lengths {B : ℕ} (hb : 0 < B) (D : Finset ℕ) {k : ℕ}
    (hd : D.card ≤ k) (hr : ∀ d ∈ D, d ≤ B)
    (u : J → List A) (hu : ∀ j, (u j).length = B)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) (m : ℕ) (hm : 0 < m) :
    ∃ C : Circle A, C.size = 2*m*B ∧
      ∀ v : List A, v.length ∈ D →
        |C.mass v - windows B w u v| < 4*((k:ℝ)+1)/(m:ℝ) := by
  cases B with
  | zero => omega
  | succ b =>
    cases m with
    | zero => omega
    | succ l =>
      let S := D.biUnion (words A)
      let F (i j : J) (v : ↥S) := blockCount (b+1) (u i) (u j) v.val
      have pos (i j : J) (v : ↥S) : 0 ≤ F i j v := by
        apply sum_nonneg
        intro z _
        unfold occurs
        split <;> norm_num
      have col (i j : J) : ∑ v, F i j v < ((k:ℝ)+1)*((b:ℝ)+1) := by
        have disj : (D : Set ℕ).PairwiseDisjoint (words A) := by
          intro s _ t _ hst
          exact disjoint_left.mpr fun v hs ht =>
            hst (((mem_words _ v).mp hs).symm.trans ((mem_words _ v).mp ht))
        change (∑ v : ↥S, blockCount (b+1) (u i) (u j) v.val) < _
        rw [univ_eq_attach,sum_attach S (blockCount (b+1) (u i) (u j))]
        unfold S
        rw [sum_biUnion disj,sum_congr rfl (fun d h => counts_total _ d _ _ (hu j) (hr d h)),
          sum_const,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
        apply mul_lt_mul_of_pos_right _ (by positivity)
        linarith only [(Nat.cast_le (α:=ℝ)).mpr hd]
      obtain ⟨x,y,err⟩ := Rounding.cycle (loop l) F w (by positivity) pos col hw hs
      obtain ⟨C,hc,hfreq⟩ := zig_mass (loop l) (loop_cyclic l) b u hu x y
      have hc' : C.size = 2*(l+1)*(b+1) := by simpa [mul_comm 2] using hc
      refine ⟨C,hc',?_⟩
      intro v hv
      let t : ↥S := ⟨v,mem_biUnion.mpr ⟨v.length,hv,(mem_words _ _).mpr rfl⟩⟩
      specialize err t
      unfold F at err
      rw [← hfreq _ (hr v.length hv)] at err
      have hsize : (C.size:ℝ) = 2*((l:ℝ)+1)*(b+1) := by rw [hc']; push_cast; rfl
      let Z := pairMean w F t
      change |C.mass v - Z / (↑(b+1:ℕ):ℝ)| < _
      have he : (Fintype.card (Unit × Fin (l+1)):ℝ) = l+1 := by simp
      rw [hsize,he] at err
      change |2*((l:ℝ)+1)*(b+1)*C.mass v - 2*(l+1)*Z| < _ at err
      push_cast
      have hpos : 0 < 2*((l:ℝ)+1)*(b+1) := by positivity
      apply lt_of_mul_lt_mul_left _ hpos.le
      rw [← abs_of_pos hpos,← abs_mul,abs_of_pos hpos]
      have ha : 2*((l:ℝ)+1)*(b+1)*(C.mass v-Z/(b+1)) =
          2*((l:ℝ)+1)*(b+1)*C.mass v - 2*(l+1)*Z := by
        rw [mul_sub, mul_assoc (2*((l:ℝ)+1)) ((b:ℝ)+1) (Z/_),mul_div_cancel₀ _ (by positivity)]
      rw [ha]
      apply err.trans_le
      have he' : (2*((l:ℝ)+1)*(b+1)) * (4*((k:ℝ)+1)/(l+1)) = 8*(((k:ℝ)+1)*((b:ℝ)+1)) := by
        field_simp
        ring
      exact he'.ge

end Observer
end

-- RHCorollary.lean

/-! Explicit periods for stationary sources. Cylinder probabilities satisfy
the usual two marginal equations, with zeros permitted. -/
noncomputable section
namespace Observer
open Finset
variable {A : Type} [Fintype A] [DecidableEq A]
variable {G r k : ℕ} {δ : ℝ}

theorem stationary_lengths (μ : List A → ℝ) (hn : ∀ x, 0 ≤ μ x) (h0 : μ [] = 1)
    (hc : consistent μ) (ht : stationary μ) (hg : 0 < G) (hδ : 0 < δ) (h1 : δ < 1)
    (D : Finset ℕ) (hd : D.card ≤ k) (hr : ∀ d ∈ D, d ≤ G) :
    ∃ C : Circle A, C.size = 2 * ⌈8*((k:ℝ)+1)/δ⌉₊ * ⌈2*(G:ℝ)/δ⌉₊ ∧
      ∀ v : List A, v.length ∈ D → |C.mass v - μ v| < δ := by
  let B := ⌈2*(G:ℝ)/δ⌉₊
  let m := ⌈8*((k:ℝ)+1)/δ⌉₊
  have hg' : 0 < (G:ℝ) := by positivity
  have hB : 2*(G:ℝ) ≤ (B:ℝ)*δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hGB : G ≤ B := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    nlinarith [Nat.cast_nonneg (α:=ℝ) B]
  have hb := hg.trans_le hGB
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hm' : 8*((k:ℝ)+1) ≤ (m:ℝ)*δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have norm : ∑ x : ↥(words A B), μ x.val = 1 := by
    rw [univ_eq_attach,sum_attach]
    simpa only [List.nil_append,h0] using cylinder_total μ hc B []
  obtain ⟨C,hc',h⟩ := realise_lengths hb D hd (fun d h => (hr d h).trans hGB)
    Subtype.val (fun x : ↥(words A B) => (mem_words _ _).mp x.property)
    (fun x => μ x.val) (fun x => hn _) norm m hm
  refine ⟨C,hc',?_⟩
  intro v hv
  have ha : 4*((k:ℝ)+1)/(m:ℝ) ≤ δ/2 := by
    rw [div_le_iff₀ (by positivity : 0 < (m:ℝ))]
    linarith only [hm']
  have ht' : ((v.length-1:ℕ):ℝ)/(B:ℝ) ≤ δ/2 := by
    rw [div_le_iff₀ (by positivity : 0 < (B:ℝ))]
    have hl : v.length - 1 ≤ G := (Nat.sub_le _ _).trans (hr _ hv)
    linarith only [hB,(Nat.cast_le (α:=ℝ)).mpr hl]
  have er := (h v hv).trans_le ha
  have ej := (join_error μ hn hc ht h0 hb v).trans ht'
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_lt_of_le er ej).trans_eq (add_halves δ))

theorem stationary_two (μ : List A → ℝ) (hn : ∀ x, 0 ≤ μ x) (h0 : μ [] = 1)
    (hc : consistent μ) (ht : stationary μ) (hg : 0 < G) (hr : r ≤ G)
    (hδ : 0 < δ) (h1 : δ < 1) :
    ∃ C : Circle A, C.size = 2 * ⌈24/δ⌉₊ * ⌈2*(G:ℝ)/δ⌉₊ ∧
      ∀ v : List A, v.length = r ∨ v.length = G → |C.mass v - μ v| < δ := by
  have hd : ({r,G} : Finset ℕ).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  have h := stationary_lengths μ hn h0 hc ht hg hδ h1 {r,G} hd (by simp [hr])
  norm_num at h
  exact h

theorem stationary_all (μ : List A → ℝ) (hn : ∀ x, 0 ≤ μ x) (h0 : μ [] = 1)
    (hc : consistent μ) (ht : stationary μ) (hg : 0 < G) (hδ : 0 < δ) (h1 : δ < 1) :
    ∃ C : Circle A, C.size = 2 * ⌈8*((G:ℝ)+1)/δ⌉₊ * ⌈2*(G:ℝ)/δ⌉₊ ∧
      ∀ v : List A, v.length ≤ G → |C.mass v - μ v| < δ := by
  have hd : (Icc 1 G).card ≤ G := by simp
  obtain ⟨C,hsize,h⟩ := stationary_lengths μ hn h0 hc ht hg hδ h1 (Icc 1 G) hd
    (fun _ hd' => (mem_Icc.mp hd').2)
  refine ⟨C,hsize,?_⟩
  intro v hv
  rcases Nat.eq_zero_or_pos v.length with he|hp
  · simpa only [List.length_eq_zero_iff.mp he,C.root,h0,sub_self,abs_zero] using hδ
  · exact h v (mem_Icc.mpr ⟨hp,hv⟩)

theorem product_two (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (hg : 0 < G) (hr : r ≤ G) (hδ : 0 < δ) :
    ∃ C : Circle A, C.size = 2 * ⌈12/δ⌉₊ * G ∧
      ∀ v : List A, v.length = r ∨ v.length = G → |C.mass v - wordMass p v| < δ := by
  let m := ⌈12/δ⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have ht : stationary (wordMass p) := by
    intro v
    simp only [wordMass,← sum_mul,hs,one_mul]
  have reg : Regular p (wordMass p) G := by
    refine ⟨?_,?_,fun u _ v => wordMass_append p u v⟩
    · intro v
      induction v with
      | nil => exact zero_le_one
      | cons a v ih => exact mul_nonneg (hp a) ih
    · intro u
      simp only [wordMass_append,wordMass,mul_one,← mul_sum,hs]
  have he : r+(G-r) = G := Nat.add_sub_of_le hr
  obtain ⟨C,hsize,h⟩ := build_approx (wordMass p) p hg le_rfl he.le reg (fun _ _ => rfl) m hm
  refine ⟨C,hsize,?_⟩
  intro v hv
  have h' := h v (by rw [he]; exact hv)
  have hmean : avg (wordMass p) G v = wordMass p v := by
    simp only [avg,stationary_slice _ ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (by positivity)
  rw [hmean] at h'
  apply h'.trans_le
  rw [div_le_iff₀ (by positivity : 0 < (m:ℝ)),mul_comm]
  exact (div_le_iff₀ hδ).mp (Nat.le_ceil _)

end Observer
end

-- RHPointMass.lean

/-! An isolated occurrence of a past fixes the entire continuation.
The comparison distribution on future words can be arbitrary. -/
noncomputable section
namespace Observer
open Finset
variable {A : Type} [Fintype A] [DecidableEq A] (C : Circle A)

theorem single_future (u : List A) (hu : (C.size:ℝ) * C.mass u = 1) (n : ℕ) :
    ∃ z ∈ words A n, C.mass (u++z) = C.mass u ∧
      ∀ v ∈ (words A n).erase z, C.mass (u++v) = 0 := by
  let f (v : List A) := C.mass (u++v)
  have total : ∑ v ∈ words A n, f v = C.mass u := cylinder_total C.mass C.consis n u
  have hn : C.mass u ≠ 0 := by intro e; rw [e,mul_zero] at hu; norm_num at hu
  obtain ⟨z,hz,hnz⟩ := exists_ne_zero_of_sum_ne_zero (total.trans_ne hn)
  have he : f z = C.mass u := by
    apply le_antisymm
    · exact (single_le_sum (f:=f) (fun _ _ => C.nonneg _) hz).trans_eq total
    · apply le_of_mul_le_mul_left _ (show 0 < (C.size:ℝ) by exact_mod_cast C.positive)
      rw [hu]
      exact C.quantum _ (lt_of_le_of_ne (C.nonneg _) hnz.symm)
  refine ⟨z,hz,he,?_⟩
  intro v hv
  have hv' := single_le_sum (f:=f) (fun _ _ => C.nonneg _) hv
  rw [sum_erase_eq_sub hz,total,he,sub_self] at hv'
  exact le_antisymm hv' (C.nonneg _)

theorem single_error (u : List A) (hu : (C.size:ℝ) * C.mass u = 1) (n : ℕ)
    (q : List A → ℝ) (hn : ∀ v ∈ words A n, 0 ≤ q v) (hs : ∑ v ∈ words A n, q v = 1) :
    ∃ z ∈ words A n, C.mass (u++z) = C.mass u ∧
      (∑ v ∈ words A n, |C.mass (u++v)/C.mass u - q v|) / 2 = 1 - q z ∧
      (∀ v ∈ words A n, |C.mass (u++v) - C.mass u * q v| ≤ C.mass u * (1-q z)) ∧
      |C.mass (u++z) - C.mass u * q z| = C.mass u * (1-q z) := by
  obtain ⟨z,hz,he,off⟩ := single_future C u hu n
  have hpos : C.mass u ≠ 0 := by intro e; rw [e,mul_zero] at hu; norm_num at hu
  have hq := sub_nonneg.mpr ((single_le_sum hn hz).trans_eq hs)
  have her : ∑ v ∈ (words A n).erase z, q v = 1-q z := by rw [sum_erase_eq_sub hz,hs]
  have hit : |C.mass (u++z) - C.mass u * q z| = C.mass u * (1-q z) := by
    rw [he]
    rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_of_le_one_right (C.nonneg _)
      (sub_nonneg.mp hq))),mul_sub,mul_one]
  refine ⟨z,hz,he,?_,?_,hit⟩
  · rw [← add_sum_erase _ _ hz,he,div_self hpos,abs_of_nonneg hq]
    have each (v : List A) (hv : v ∈ (words A n).erase z) :
        |C.mass (u++v)/C.mass u - q v| = q v := by
      rw [off v hv,zero_div,zero_sub,abs_neg,abs_of_nonneg (hn v (mem_of_mem_erase hv))]
    rw [sum_congr rfl each,her]
    ring
  · intro v hv
    by_cases h : v = z
    · exact h.symm ▸ hit.le
    have hv' := mem_erase.mpr ⟨h,hv⟩
    have hl := single_le_sum (f:=q) (fun t ht => hn t (mem_of_mem_erase ht)) hv'
    rw [off v hv',zero_sub,abs_neg,abs_of_nonneg (mul_nonneg (C.nonneg _) (hn v hv))]
    exact mul_le_mul_of_nonneg_left (hl.trans_eq her) (C.nonneg _)

end Observer
end

-- RHSeparation.lean

/-! Absolute cylinder errors and total variation after every past, on
the very same binary circle. The assertions include shorter cylinders. -/
noncomputable section
namespace Observer
open Finset

theorem binary_cycles (r : ℕ) :
    ∃ C : Circle Bool, C.size = 2^r ∧
      ∀ u : List Bool, u.length = r → C.mass u = 1/(2:ℝ)^r := by
  obtain ⟨C,hs,h⟩ := full_cycle (A:=Bool) r
  rw [Fintype.card_bool,Nat.cast_ofNat] at hs h
  exact ⟨C,by exact_mod_cast hs,h⟩

variable {r : ℕ} (C : Circle Bool) (hs : C.size = 2^r)
    (hp : ∀ u : List Bool, u.length = r → C.mass u = 1/(2:ℝ)^r)
include hp

theorem binary_short (v : List Bool) (hv : v.length ≤ r) :
    C.mass v = 1/(2:ℝ)^v.length := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hv
  rw [← cylinder_total C.mass C.consis d v]
  have each (w : List Bool) (hw : w ∈ words Bool d) :
      C.mass (v++w) = 1/(2:ℝ)^(v.length+d) :=
    hp _ (by rw [List.length_append,(mem_words _ _).mp hw])
  rw [sum_congr rfl each,sum_const,nsmul_eq_mul,word_count,Fintype.card_bool,Nat.cast_ofNat,
    pow_add]
  field_simp
  exact mul_comm _ _

include hs
theorem de_bruijn_gap (u : List Bool) (hu : u.length = r) (n : ℕ) :
    ∃ z ∈ words Bool n, C.mass (u++z) = C.mass u ∧
      (∑ v ∈ words Bool n, |C.mass (u++v)/C.mass u - 1/(2:ℝ)^n|) / 2 = 1-1/(2:ℝ)^n ∧
      (∀ v ∈ words Bool n, |C.mass (u++v) - 1/(2:ℝ)^(r+n)| ≤
        1/(2:ℝ)^r * (1-1/(2:ℝ)^n)) ∧
      |C.mass (u++z) - 1/(2:ℝ)^(r+n)| = 1/(2:ℝ)^r * (1-1/(2:ℝ)^n) := by
  have h1 : (C.size:ℝ) * C.mass u = 1 := by
    rw [hs,hp u hu,Nat.cast_pow,Nat.cast_ofNat,mul_div_cancel₀ _ (by positivity)]
  have total : ∑ _v ∈ words Bool n, 1/(2:ℝ)^n = 1 := by
    rw [sum_const,nsmul_eq_mul,word_count,Fintype.card_bool,Nat.cast_ofNat,
      mul_div_cancel₀ _ (by positivity)]
  have h := single_error C u h1 n (fun _ => 1/(2:ℝ)^n) (by intros; positivity) total
  have he : C.mass u * (1/(2:ℝ)^n) = 1/(2:ℝ)^(r+n) := by
    rw [hp u hu,pow_add,div_mul_div_comm,one_mul]
  rw [← hp u hu]
  simpa only [he] using h

theorem de_bruijn_all (n : ℕ) (w : List Bool) (hw : w.length ≤ r+n) :
    |C.mass w - 1/(2:ℝ)^w.length| ≤ 1/(2:ℝ)^r * (1-1/(2:ℝ)^n) := by
  rcases le_total w.length r with hl|hl
  · rw [binary_short C hp w hl,sub_self,abs_zero]
    exact mul_nonneg (by positivity)
      (sub_nonneg.mpr (div_le_self zero_le_one (one_le_pow₀ (by norm_num))))
  let d := w.length-r
  have hd : r+d = w.length := Nat.add_sub_of_le hl
  obtain ⟨_,_,_,_,bound,_⟩ := de_bruijn_gap C hs hp (w.take r)
    (by rw [List.length_take,min_eq_left hl]) d
  have hb := bound (w.drop r) ((mem_words _ _).mpr (by rw [List.length_drop]))
  rw [List.take_append_drop,hd] at hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sub_le_sub_left
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (show d ≤ n by omega))

omit hp hs in
theorem de_bruijn_20_10 :
    ∃ D : Circle Bool, D.size = 1048576 ∧
      (∀ w : List Bool, w.length ≤ 30 → |D.mass w - 1/(2:ℝ)^w.length| < 1/1000000) ∧
      ∀ u : List Bool, u.length = 20 → D.mass u = 1/1048576 ∧
        (∑ v ∈ words Bool 10, |D.mass (u++v)/D.mass u - 1/(2:ℝ)^10|) / 2 = 1023/1024 := by
  obtain ⟨D,hD,h⟩ := binary_cycles 20
  refine ⟨D,by norm_num at hD; exact hD,?_,?_⟩
  · intro w hw
    exact (de_bruijn_all D hD h 10 w hw).trans_lt (by norm_num)
  · intro u hu
    obtain ⟨_,_,_,he,_,_⟩ := de_bruijn_gap D hD h u hu 10
    exact ⟨(h u hu).trans (by norm_num),he.trans (by norm_num)⟩

end Observer
end

-- RHSplice.lean

/-! Add any number of phases to a ring by changing one old successor. -/
noncomputable section
namespace Observer
open Equiv Finset

theorem splice_perm {I J : Type} [Fintype I] [Fintype J]
    (σ : Perm I) (τ : Perm J) (hs : ∀ x y, σ.SameCycle x y) (ht : ∀ x y, τ.SameCycle x y)
    (a : I) (b : J) :
    ∃ g : Perm (I ⊕ J), (∀ x y, g.SameCycle x y) ∧
      ∀ i, i ≠ a → g (Sum.inl i) = Sum.inl (σ i) := by
  classical
  let f : Perm (I ⊕ J) := Equiv.sumCongr σ τ
  have hl (i : I) (n : ℕ) : (f^n) (Sum.inl i) = Sum.inl ((σ^n) i) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',pow_succ' σ,Perm.mul_apply,Perm.mul_apply,ih]; rfl
  have hr (j : J) (n : ℕ) : (f^n) (Sum.inr j) = Sum.inr ((τ^n) j) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',pow_succ' τ,Perm.mul_apply,Perm.mul_apply,ih]; rfl
  have h : ¬f.SameCycle (.inl a) (.inr b) := by
    intro he
    obtain ⟨n,_,_,e⟩ := Perm.SameCycle.exists_pow_eq f he
    rw [hl] at e
    exact Sum.inl_ne_inr e
  let g := f * swap (Sum.inl a) (Sum.inr b)
  obtain ⟨hab,sub⟩ := cycle_join f h
  have reach (x : I ⊕ J) : g.SameCycle (.inl a) x := by
    cases x with
    | inl i =>
      obtain ⟨n,_,_,e⟩ := Perm.SameCycle.exists_pow_eq σ (hs a i)
      apply sub
      rw [← e,← hl]
      exact (Perm.SameCycle.refl f _).pow_right
    | inr j =>
      obtain ⟨n,_,_,e⟩ := Perm.SameCycle.exists_pow_eq τ (ht b j)
      apply hab.trans
      apply sub
      rw [← e,← hr]
      exact (Perm.SameCycle.refl f _).pow_right
  refine ⟨g,fun x y => (reach x).symm.trans (reach y),?_⟩
  intro i hi
  unfold g
  rw [Perm.mul_apply,swap_apply_of_ne_of_ne (by simp [hi]) (by simp)]
  rfl

variable {A I J : Type} [DecidableEq A]

theorem hit_bounds (σ : Perm I) (a : I → A) (v : List A) (x : I) :
    0 ≤ hit σ a v x ∧ hit σ a v x ≤ 1 := by
  induction v generalizing x with
  | nil => simp [hit]
  | cons i v ih =>
    rw [hit]
    split
    · exact ih _
    · simp

theorem splice_error [Fintype I] (σ : Perm I) (a : I → A) (g : Perm (I ⊕ J))
    (b : I ⊕ J → A) (hb : ∀ i, b (.inl i) = a i) (z : I)
    (hg : ∀ i, i ≠ z → g (.inl i) = .inl (σ i)) (v : List A) :
    (∑ i, |hit g b v (.inl i) - hit σ a v i|) ≤ v.length := by
  classical
  induction v with
  | nil => simp [hit]
  | cons x v ih =>
    let e (i : I) := |hit g b v (.inl i) - hit σ a v i|
    have eq (i : I) (_ : i ∈ univ) :
        |hit g b (x::v) (.inl i) - hit σ a (x::v) i| ≤
          e (σ i) + if i = z then (1:ℝ) else 0 := by
      by_cases hi : i = z
      · rw [if_pos hi]
        have hp : 0 ≤ e (σ i) := abs_nonneg _
        obtain ⟨h1,h2⟩ := hit_bounds g b (x::v) (.inl i)
        obtain ⟨h3,h4⟩ := hit_bounds σ a (x::v) i
        rw [abs_le]
        constructor <;> linarith
      · rw [if_neg hi,add_zero,hit,hit,hb,hg i hi]
        split
        · exact le_rfl
        · simpa only [sub_self,abs_zero] using (abs_nonneg (hit g b v (.inl (σ i)) -
            hit σ a v (σ i)))
    apply (sum_le_sum eq).trans
    rw [sum_add_distrib,Equiv.sum_comp σ e,sum_ite_eq',if_pos (mem_univ _),
      List.length_cons,Nat.cast_succ]
    exact add_le_add_right ih _

end Observer
end

-- RHPad.lean

/-! The frequency change from inserting a run in a single cycle.
We compare the new starts to the old frequency, so normalisation is free. -/
noncomputable section
namespace Observer
open Finset
variable {A : Type} [DecidableEq A] (C : Circle A)

theorem Circle.bound (v : List A) : C.mass v ≤ 1 := by
  have hp : 0 < (C.size:ℝ) := by exact_mod_cast C.positive
  change (∑ i, hit C.step C.letter v i) / (C.size:ℝ) ≤ 1
  rw [div_le_iff₀ hp,one_mul]
  apply (sum_le_sum (fun i _ => (hit_bounds C.step C.letter v i).2)).trans
  simp [Circle.size]

theorem Circle.total (v : List A) :
    (C.size:ℝ) * C.mass v = ∑ i, hit C.step C.letter v i :=
  mul_div_cancel₀ _ (by exact_mod_cast C.positive.ne')

theorem pad (R : ℕ) :
    ∃ D : Circle A, D.size = C.size+R ∧
      ∀ v : List A, |D.mass v - C.mass v| ≤ ((v.length:ℝ) + R) / D.size := by
  classical
  cases R with
  | zero =>
    refine ⟨C,rfl,?_⟩
    intro v
    rw [sub_self,abs_zero]
    positivity
  | succ t =>
    let J := Unit × Fin (t+1)
    let z := Classical.arbitrary C.Phase
    obtain ⟨g,hg,h⟩ := splice_perm C.step (loop t) C.cyclic (loop_cyclic t) z ((),0)
    let b : C.Phase ⊕ J → A := Sum.elim C.letter (fun _ => C.letter z)
    let D : Circle A := ⟨C.Phase ⊕ J,inferInstance,inferInstance,g,hg,b⟩
    have hs : D.size = C.size+(t+1) := by simp [D,Circle.size,J]
    refine ⟨D,hs,?_⟩
    intro v
    let l (i : C.Phase) := hit g b v (Sum.inl i)
    let r (j : J) := hit g b v (Sum.inr j)
    have old : |(∑ i, l i) - (C.size:ℝ)*C.mass v| ≤ v.length := by
      rw [C.total,← sum_sub_distrib]
      exact (abs_sum_le_sum_abs _ _).trans (splice_error C.step C.letter g b
        (fun _ => rfl) z h v)
    have add : |(∑ j, r j) - (↑(t+1:ℕ):ℝ)*C.mass v| ≤ ↑(t+1:ℕ) := by
      have unit (j : J) (_ : j ∈ univ) : |r j-C.mass v| ≤ 1 := by
        have hb : 0 ≤ r j ∧ r j ≤ 1 := hit_bounds g b v _
        rw [abs_le]
        constructor <;> linarith [C.nonneg v,C.bound v]
      have he : ∑ _j : J, C.mass v = (↑(t+1:ℕ):ℝ)*C.mass v := by simp [J]
      rw [← he,← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans ((sum_le_sum unit).trans _)
      simp [J]
    have exactD : (D.size:ℝ)*D.mass v = (∑ i, l i) + ∑ j, r j := by
      rw [D.total]
      exact Fintype.sum_sum_type (hit g b v)
    have hpos : 0 < (D.size:ℝ) := by exact_mod_cast D.positive
    rw [le_div_iff₀ hpos,mul_comm,← abs_of_pos hpos,← abs_mul,
      mul_sub,exactD,hs,Nat.cast_add C.size,add_mul,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add old add)

end Observer
end

-- RHPrescribed.lean

/-! A uniform polynomial threshold for *every* prescribed length. -/
noncomputable section
namespace Observer
open Finset
variable {A : Type} [Fintype A] [DecidableEq A]
variable {G k : ℕ} {δ : ℝ}

theorem stationary_prescribed (μ : List A → ℝ) (hn : ∀ x, 0 ≤ μ x) (h0 : μ [] = 1)
    (hc : consistent μ) (ht : stationary μ) (hg : 0 < G) (hδ : 0 < δ) (h1 : δ < 1)
    (D : Finset ℕ) (hd : D.card ≤ k) (hr : ∀ d ∈ D, d ≤ G)
    (N : ℕ) (hN : 2 * ⌈2*(G:ℝ)/δ⌉₊ * ⌈(8*((k:ℝ)+1)+3)/δ⌉₊ ≤ N) :
    ∃ C : Circle A, C.size = N ∧
      ∀ v : List A, v.length ∈ D → |C.mass v - μ v| < δ := by
  let B := ⌈2*(G:ℝ)/δ⌉₊
  let m := N / (2*B)
  let R := N % (2*B)
  have hg' : 0 < (G:ℝ) := by positivity
  have hB : 2*(G:ℝ) ≤ (B:ℝ)*δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hGB : G ≤ B := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    nlinarith [Nat.cast_nonneg (α:=ℝ) B]
  have hb := hg.trans_le hGB
  have hb2 : 0 < 2*B := by positivity
  have upper : ⌈(8*((k:ℝ)+1)+3)/δ⌉₊ ≤ m := (Nat.le_div_iff_mul_le hb2).mpr
    (by rw [mul_comm]; exact hN)
  have hm : 0 < m := (Nat.ceil_pos.mpr (by positivity)).trans_le upper
  have hm' : 8*((k:ℝ)+1)+3 ≤ (m:ℝ)*δ :=
    (div_le_iff₀ hδ).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr upper))
  have hrem : R < 2*B := Nat.mod_lt _ hb2
  have he : 2*m*B + R = N := by
    rw [mul_right_comm,add_comm]
    exact Nat.mod_add_div N (2*B)
  have norm : ∑ x : ↥(words A B), μ x.val = 1 := by
    rw [univ_eq_attach,sum_attach]
    simpa only [List.nil_append,h0] using cylinder_total μ hc B []
  obtain ⟨C,hc',h⟩ := realise_lengths hb D hd (fun d h => (hr d h).trans hGB)
    Subtype.val (fun x : ↥(words A B) => (mem_words _ _).mp x.property)
    (fun x => μ x.val) (fun x => hn _) norm m hm
  obtain ⟨Q,hq,padded⟩ := pad C R
  have size : Q.size = N := by rw [hq,hc',he]
  refine ⟨Q,size,?_⟩
  intro v hv
  have hsize : 2*(m:ℝ)*B ≤ (Q.size:ℝ) := by
    exact_mod_cast (show 2*m*B ≤ Q.size by rw [hq,hc']; omega)
  have hi : v.length + R ≤ 3*B := by
    have hl := hr _ hv
    omega
  have ha : |Q.mass v-C.mass v| ≤ 3/(2*(m:ℝ)) := by
    apply (padded v).trans
    rw [div_le_div_iff₀ (show 0 < (Q.size:ℝ) by exact_mod_cast Q.positive) (by positivity)]
    have hi' : (v.length:ℝ)+R ≤ 3*(B:ℝ) := by exact_mod_cast hi
    linarith only [mul_le_mul_of_nonneg_right hi' (show 0 ≤ 2*(m:ℝ) by positivity),hsize]
  have budget : 3/(2*(m:ℝ)) + 4*((k:ℝ)+1)/m ≤ δ/2 := by
    have hm0 : 0 < (m:ℝ) := by positivity
    rw [show 4*((k:ℝ)+1)/m = 8*((k:ℝ)+1)/(2*m) by field_simp; ring,
      ← add_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hm']
  have ht' : ((v.length-1:ℕ):ℝ)/(B:ℝ) ≤ δ/2 := by
    rw [div_le_iff₀ (by positivity : 0 < (B:ℝ))]
    have hl : v.length - 1 ≤ G := (Nat.sub_le _ _).trans (hr _ hv)
    linarith only [hB,(Nat.cast_le (α:=ℝ)).mpr hl]
  have ej := (join_error μ hn hc ht h0 hb v).trans ht'
  have ep := (add_lt_add_of_le_of_lt ha (h v hv)).trans_le budget
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_lt_of_le
    ((abs_sub_le _ _ _).trans_lt ep) ej).trans_eq (add_halves δ))

theorem stationary_all_prescribed (μ : List A → ℝ) (hn : ∀ x, 0 ≤ μ x) (h0 : μ [] = 1)
    (hc : consistent μ) (ht : stationary μ) (hg : 0 < G) (hδ : 0 < δ) (h1 : δ < 1)
    (N : ℕ) (hN : 2 * ⌈2*(G:ℝ)/δ⌉₊ * ⌈(8*((G:ℝ)+1)+3)/δ⌉₊ ≤ N) :
    ∃ C : Circle A, C.size = N ∧
      ∀ v : List A, v.length ≤ G → |C.mass v - μ v| < δ := by
  have hd : (Icc 1 G).card ≤ G := by simp
  obtain ⟨C,hsize,h⟩ := stationary_prescribed μ hn h0 hc ht hg hδ h1 (Icc 1 G) hd
    (fun _ hd' => (mem_Icc.mp hd').2) N hN
  refine ⟨C,hsize,?_⟩
  intro v hv
  rcases Nat.eq_zero_or_pos v.length with he|hp
  · simpa only [List.length_eq_zero_iff.mp he,C.root,h0,sub_self,abs_zero] using hδ
  · exact h v (mem_Icc.mpr ⟨hp,hv⟩)

end Observer
end

-- RHFigures.lean
/-! Direct finite checks for the illustrations. H is true and T is false.
The extra copy supplies the wrap at the end of the drawn ring. -/
namespace Observer.Figures

abbrev H := true
abbrev T := false
def ring : List Bool := [T,T,T,H,T,H,H,H]

def readings (u : List Bool) (n : Nat) : List (List Bool) :=
  let starts := (List.range ring.length).map (fun i => (ring ++ ring).drop i)
  (starts.filter (fun s => s.take u.length == u)).map (fun s => (s.drop u.length).take n)

def triples : List (List Bool) :=
  [ [H,H,H], [H,H,T], [H,T,H], [H,T,T], [T,H,H], [T,H,T], [T,T,H], [T,T,T] ]

theorem memory :
    ring.length = 8 ∧ (triples.map (fun v => (readings [] 3).count v)) = [1,1,1,1,1,1,1,1] ∧
    readings [T,T] 1 = [[T],[H]] ∧ readings [T,T,T] 1 = [[H]] := by
  decide +kernel

def stop (v : List Bool) : Bool := (v.take 1 == [H]) || (v.take 3 == [T,H,H])
def kept (v : List Bool) : Bool := stop v && (readings [T] 3).contains v

theorem restriction :
    readings [T] 3 = [[T,T,H],[T,H,T],[H,T,H],[H,H,H]] ∧
    triples.filter stop = [[H,H,H],[H,H,T],[H,T,H],[H,T,T],[T,H,H]] ∧
    triples.filter kept = [[H,H,H],[H,T,H]] ∧
    (readings [T] 3).filter stop = [[H,T,H],[H,H,H]] ∧
    (readings [T] 3).filter kept = (readings [T] 3).filter stop := by
  decide +kernel

end Observer.Figures

-- RHCompress.lean

/-! Floating variables with an exact total. A chain of columns can be
bracketed by two representatives per occupied bin, even at jumps. -/
noncomputable section
namespace Observer.Rounding
open Finset
variable {X K : Type} [Fintype X] [Fintype K]

def chain (a : X → K → ℝ) :=
  ∀ i j, (∀ x, a x i ≤ a x j) ∨ (∀ x, a x j ≤ a x i)

def dot (a : X → K → ℝ) (p : X → ℝ) (k : K) := ∑ x, p x * a x k

omit [Fintype K] in
theorem compress (a : X → K → ℝ) (S : Finset K) (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    ∃ q : X → ℝ, (∀ x, 0 ≤ q x ∧ q x ≤ 1) ∧ (∑ x, q x) = ∑ x, p x ∧
      (∀ x, x ∉ active p → q x = p x) ∧ (active q).card ≤ S.card + 1 ∧
      ∀ k ∈ S, dot a q k = dot a p k := by
  classical
  by_cases h : S.card + 1 < (active p).card
  · let b (x : X) (o : Option K) := o.elim 1 (a x)
    let T := insert none (S.image some)
    have ht : T.card < (active p).card := by
      exact lt_of_le_of_lt ((card_insert_le _ _).trans
        (Nat.add_le_add_right card_image_le 1)) h
    obtain ⟨u,hu,hsub,hfix,hzero⟩ := slide b p hp T ht
    obtain ⟨q,hq,hs,hf,hc,he⟩ := compress a S u hu
    have hn := hzero none (by simp [T])
    refine ⟨q,hq,hs.trans (by simpa [b] using hn),?_,hc,?_⟩
    · exact fun x hx => (hf x fun h' => hx (hsub.1 h')).trans (hfix x hx)
    · intro k hk
      exact (he k hk).trans (hzero (some k) (by simp [T,hk]))
  · exact ⟨p,hp,rfl,fun _ _ => rfl,le_of_not_gt h,fun _ _ => rfl⟩
termination_by (active p).card
decreasing_by exact card_lt_card hsub

theorem bracket (a : X → K → ℝ) (ha : chain a) (bin : K → ℕ) (t : ℕ)
    (hb : ∀ k, bin k ≤ t) :
    ∃ S : Finset K, S.card ≤ 2*(t+1) ∧ ∀ k, ∃ i ∈ S, ∃ j ∈ S,
      bin i = bin k ∧ bin j = bin k ∧ ∀ x, a x i ≤ a x k ∧ a x k ≤ a x j := by
  classical
  let f (k : K) := ∑ x, a x k
  have mono (i j : K) (h : f i ≤ f j) : ∀ x, a x i ≤ a x j := by
    rcases ha i j with hu|hu
    · exact hu
    intro x
    by_contra! he
    exact (not_lt.mpr h) (sum_lt_sum (fun y _ => hu y) ⟨x,mem_univ _,he⟩)
  let D := univ.image bin
  have hd : D.card ≤ t+1 := by
    rw [← card_range (t+1)]
    apply card_le_card
    intro z hz
    obtain ⟨k,_,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (Nat.lt_succ_of_le (hb k))
  have choosePair (z : ℕ) (hz : z ∈ D) :
      ∃ i j, bin i = z ∧ bin j = z ∧ ∀ k, bin k = z → f i ≤ f k ∧ f k ≤ f j := by
    let T := univ.filter (fun k => bin k = z)
    obtain ⟨k,_,hk⟩ := mem_image.mp hz
    have hT : T.Nonempty := ⟨k,by simp [T,hk]⟩
    obtain ⟨i,hi,hmin⟩ := exists_min_image T f hT
    obtain ⟨j,hj,hmax⟩ := exists_max_image T f hT
    exact ⟨i,j,(mem_filter.mp hi).2,(mem_filter.mp hj).2,fun l hl =>
      ⟨hmin l (by simp [T,hl]),hmax l (by simp [T,hl])⟩⟩
  choose i j hh using choosePair
  let L (z : ↥D) := i z.val z.property
  let U (z : ↥D) := j z.val z.property
  refine ⟨(D.attach.image L) ∪ (D.attach.image U),?_,?_⟩
  · apply (card_union_le _ _).trans
    apply (Nat.add_le_add card_image_le card_image_le).trans
    rw [card_attach,two_mul]
    exact Nat.add_le_add hd hd
  intro k
  let z : ↥D := ⟨bin k,mem_image_of_mem _ (mem_univ _)⟩
  obtain ⟨hl,hu,h⟩ := hh z.val z.property
  obtain ⟨hm,hn⟩ := h k rfl
  exact ⟨L z,mem_union_left _ (mem_image_of_mem _ (mem_attach _ _)),
    U z,mem_union_right _ (mem_image_of_mem _ (mem_attach _ _)),hl,hu,
    fun x => ⟨mono _ _ hm x,mono _ _ hn x⟩⟩

end Observer.Rounding
end

-- RHGrid.lean

/-! Bracket once by the target totals. On later passes bracket by the
unweighted totals of the remaining fractional entries. -/
noncomputable section
namespace Observer.Rounding
open Finset
variable {X K : Type} [Fintype X] [Fintype K]
variable (a : X → K → ℝ) (ha : chain a) (hb : ∀ x k, 0 ≤ a x k ∧ a x k ≤ 1)

include ha hb in
theorem grid (p w : X → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (hw : ∀ x, 0 ≤ w x)
    (hw' : ∀ x ∈ active p, p x ≤ w x)
    (L : ℝ) (hl : 0 < L) (t : ℕ) (ht : (∑ x, w x) < ((t:ℝ)+1)*L) :
    ∃ q : X → ℝ, (∀ x, 0 ≤ q x ∧ q x ≤ 1) ∧ (∑ x, q x) = ∑ x, p x ∧
      (active q).card ≤ 2*(t+1)+1 ∧ ∀ k, |dot a q k - dot a p k| ≤ L := by
  classical
  let bin (k : K) := ⌊dot a w k / L⌋₊
  have hn (k : K) : 0 ≤ dot a w k := sum_nonneg fun x _ => mul_nonneg (hw x) (hb x k).1
  have hb' (k : K) : bin k ≤ t := by
    apply Nat.le_of_lt_succ
    apply (Nat.floor_lt (div_nonneg (hn k) hl.le)).mpr
    rw [div_lt_iff₀ hl,Nat.cast_succ]
    exact lt_of_le_of_lt (sum_le_sum fun x _ => mul_le_of_le_one_right (hw x) (hb x k).2) ht
  obtain ⟨S,hs,cover⟩ := bracket a ha bin t hb'
  obtain ⟨q,hq,he,hf,hc,fix⟩ := compress a S p hp
  refine ⟨q,hq,he,hc.trans (Nat.add_le_add_right hs 1),?_⟩
  intro k
  obtain ⟨i,hi,j,hj,bi,bj,h⟩ := cover k
  have gap : dot a w j - dot a w i ≤ L := by
    have h1 : (bin i:ℝ)*L ≤ dot a w i :=
      (le_div_iff₀ hl).mp (Nat.floor_le (div_nonneg (hn i) hl.le))
    have h2 : dot a w j < ((bin j:ℝ)+1)*L := (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one _)
    rw [bi] at h1
    rw [bj] at h2
    linarith
  let d (x : X) := q x - p x
  have err (l : K) : dot a d l = dot a q l - dot a p l := by
    simp only [dot,d,sub_mul,sum_sub_distrib]
  have lo (x : X) : -w x ≤ d x := by
    by_cases hx : x ∈ active p
    · unfold d
      linarith [(hq x).1,hw' x hx]
    · simp only [d,hf x hx,sub_self,neg_nonpos]
      exact hw x
  have a1 : dot a d i - dot a d k ≤ dot a w j - dot a w i := by
    simp only [dot,← sum_sub_distrib]
    apply sum_le_sum
    intro x _
    nlinarith [(h x).1,(h x).2,mul_nonneg (hw x) (sub_nonneg.mpr (h x).2),
      mul_nonneg (sub_nonneg.mpr (lo x)) (sub_nonneg.mpr (h x).1)]
  have a2 : dot a d k - dot a d j ≤ dot a w j - dot a w i := by
    simp only [dot,← sum_sub_distrib]
    apply sum_le_sum
    intro x _
    nlinarith [(h x).1,(h x).2,mul_nonneg (hw x) (sub_nonneg.mpr (h x).1),
      mul_nonneg (sub_nonneg.mpr (lo x)) (sub_nonneg.mpr (h x).2)]
  rw [err,err,fix i hi] at a1
  rw [err,err,fix j hj] at a2
  rw [abs_le]
  constructor <;> linarith only [gap,a1,a2]

theorem finish_total (p : X → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (m : ℕ) (hs : (∑ x, p x) = m) (hc : (active p).card ≤ 1) :
    ∀ x, p x = 0 ∨ p x = 1 := by
  classical
  intro x
  by_contra h
  have hx : x ∈ active p := (mem_active _ _).mpr
    ⟨lt_of_le_of_ne (hp x).1 (fun e => h (Or.inl e.symm)),
      lt_of_le_of_ne (hp x).2 (fun e => h (Or.inr e))⟩
  let S := univ.filter (fun y => p y = 1)
  have eq (y : X) : p y = (if p y = 1 then 1 else 0) + (if x=y then p x else 0) := by
    by_cases he : x = y
    · subst y
      simp [show p x ≠ 1 from fun e => h (Or.inr e)]
    rw [if_neg he,add_zero]
    split
    · assumption
    by_contra h0
    have hy : y ∈ active p := (mem_active _ _).mpr
      ⟨lt_of_le_of_ne (hp y).1 (Ne.symm h0),lt_of_le_of_ne (hp y).2 (by assumption)⟩
    exact he (card_le_one.mp hc x hx y hy)
  rw [sum_congr rfl (fun y _ => eq y),sum_add_distrib,sum_boole,sum_ite_eq,if_pos (mem_univ _)] at hs
  change (S.card:ℝ) + p x = m at hs
  obtain ⟨hl,hu⟩ := (mem_active _ _).mp hx
  have h1 : S.card < m := by exact_mod_cast (show (S.card:ℝ) < m by linarith)
  have h2 : m < S.card+1 := by exact_mod_cast (show (m:ℝ) < S.card+1 by linarith)
  omega

end Observer.Rounding
end

-- RHHalve.lean

/-! A cardinality-preserving version of monotone matrix rounding. -/
noncomputable section
namespace Observer.Rounding
open Finset
variable {X K : Type} [Fintype X] [Fintype K]
variable (a : X → K → ℝ) (ha : chain a) (hb : ∀ x k, 0 ≤ a x k ∧ a x k ≤ 1)

include ha hb in
theorem halve (h m : ℕ) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (hs : (∑ x, p x) = m) (hc : (active p).card ≤ 2^h + 6) :
    ∃ q : X → ℝ, (∀ x, q x = 0 ∨ q x = 1) ∧ (∑ x, q x) = m ∧
      ∀ k, |dot a q k - dot a p k| ≤ 8*((h:ℝ)+1) := by
  classical
  induction h generalizing p with
  | zero =>
    obtain ⟨q,hq,he,hf,hc',_⟩ := compress a ∅ p hp
    refine ⟨q,finish_total q hq m (he.trans hs) (by simpa using hc'),he.trans hs,?_⟩
    intro k
    have h : (∑ x ∈ active p, a x k) < 8 := by
      apply lt_of_le_of_lt (sum_le_sum (fun x _ => (hb x k).2))
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast (show (active p).card < 8 by norm_num at hc; omega)
    have h' := small.bound (by norm_num) (light (fun x => (hb x k).1) hq hf h)
    simpa [dot,error] using h'.le
  | succ h ih =>
    let w (x : X) : ℝ := if x ∈ active p then 1 else 0
    let t := (active p).card / 8
    have ht : (∑ x, w x) < ((t:ℝ)+1)*8 := by
      simp only [w,sum_boole,filter_mem_eq_inter,univ_inter]
      exact_mod_cast (show (active p).card < (t+1)*8 by unfold t; omega)
    obtain ⟨u,hu,he,hc',herr⟩ := grid a ha hb p w hp
      (by intro x; unfold w; split <;> norm_num)
      (fun x hx => by simpa [w,hx] using (hp x).2) 8 (by norm_num) t ht
    have hd : (active u).card ≤ 2^h+6 := by
      rw [pow_succ] at hc
      unfold t at hc'
      omega
    obtain ⟨q,hq,hq',e⟩ := ih u hu (he.trans hs) hd
    refine ⟨q,hq,hq',?_⟩
    intro k
    apply (abs_sub_le _ (dot a u k) _).trans
    rw [Nat.cast_succ]
    linarith only [e k,herr k]

include ha hb in
theorem chain_round (m t h : ℕ) (hm : 0 < m) (ht : 0 < t) (hh : 2*t ≤ 2^h)
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (hs : (∑ x, p x) = m) :
    ∃ S : Finset X, S.card = m ∧
      ∀ k, |(∑ x ∈ S, a x k) - dot a p k| ≤ (m:ℝ)/t + 8*((h:ℝ)+1) := by
  classical
  have ht' : 0 < (t:ℝ) := by positivity
  have h' : (∑ x, p x) < ((t:ℝ)+1)*((m:ℝ)/t) := by
    rw [hs,add_mul,one_mul,mul_div_cancel₀ _ ht'.ne']
    exact lt_add_of_pos_right _ (by positivity)
  obtain ⟨u,hu,he,hc,herr⟩ := grid a ha hb p p hp (fun x => (hp x).1)
    (fun _ _ => le_rfl) _ (by positivity) t h'
  obtain ⟨q,hq,hs',e⟩ := halve a ha hb h m u hu (he.trans hs) (by omega)
  let S := univ.filter (fun x => q x = 1)
  have eq (x : X) : q x = if q x = 1 then 1 else 0 := by
    rcases hq x with hh|hh <;> simp [hh]
  rw [sum_congr rfl (fun x _ => eq x),sum_boole] at hs'
  refine ⟨S,Nat.cast_injective (R:=ℝ) hs',?_⟩
  intro k
  have heq : (∑ x ∈ S, a x k) = dot a q k := by
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    rcases hq x with e'|e' <;> simp [e']
  rw [heq]
  apply (abs_sub_le _ (dot a u k) _).trans
  exact (add_le_add (e k) (herr k)).trans_eq (add_comm _ _)

end Observer.Rounding
end

-- RHSample.lean

noncomputable section
namespace Observer.Rounding
open Finset
variable {I X K : Type} [Fintype I] [Fintype X] [Fintype K]

theorem sample_chain (a : X → K → ℝ) (ha : chain a)
    (hb : ∀ x k, 0 ≤ a x k ∧ a x k ≤ 1) (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hs : (∑ x, p x) = 1)
    (m t h : ℕ) (hi : Fintype.card I = m) (hm : 0 < m) (ht : 0 < t) (hh : 2*t ≤ 2^h) :
    ∃ f : I → X, ∀ k,
      |(∑ i, a (f i) k) - (m:ℝ) * dot a p k| ≤ (m:ℝ)/t + 8*((h:ℝ)+1) := by
  classical
  let b (z : I × X) := a z.2
  let w (z : I × X) := p z.2
  have h' : chain b := by
    intro i j
    rcases ha i j with e|e
    · exact Or.inl fun x => e x.2
    · exact Or.inr fun x => e x.2
  have hw (z : I × X) : 0 ≤ w z ∧ w z ≤ 1 :=
    ⟨hp _,(single_le_sum (fun x _ => hp x) (mem_univ z.2)).trans_eq hs⟩
  have hsum : ∑ z, w z = (m:ℝ) := by
    rw [Fintype.sum_prod_type]
    simp [w,hs,hi]
  obtain ⟨S,hS,e⟩ := chain_round b h' (fun z => hb z.2) m t h hm ht hh w hw hsum
  let g : I ≃ ↥S := Fintype.equivOfCardEq (by simp [hi,hS])
  refine ⟨fun i => (g i).val.2,?_⟩
  intro k
  have h1 : (∑ i, a (g i).val.2 k) = ∑ z ∈ S, b z k := by
    rw [Equiv.sum_comp g (fun z : ↥S => b z.val k),univ_eq_attach,
      sum_attach S (fun z => b z k)]
  have h2 : dot b w k = (m:ℝ) * dot a p k := by
    unfold dot
    rw [Fintype.sum_prod_type]
    simp [w,b,hi]
  rw [h1,← h2]
  exact e k

end Observer.Rounding
end

-- RHCuts.lean

/-! All cylinders are differences of two initial segments. Count just
the first L starts in each block, shared across all requested lengths. -/
noncomputable section
namespace Observer
open Finset Rounding
variable {A : Type}

theorem take_order [LinearOrder A] (n : ℕ) {x y : List A} (h : x ≤ y) :
    x.take n ≤ y.take n := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    rcases h.lt_or_eq with e|e
    · change List.Lex (· < ·) x y at e
      cases e with
      | nil => exact le_of_lt (List.nil_lt_cons _ _)
      | rel he => exact le_of_lt (List.Lex.rel he)
      | cons he => exact List.cons_le_cons _ (ih (le_of_lt he))
    · exact e ▸ le_rfl

def scores (L : ℕ) (x : List A) (f : List A → ℝ) :=
  (∑ i : Fin L, f (x.drop i.val)) / (L:ℝ)

variable [Fintype A] [DecidableEq A]
def cutKeys (A : Type) [Fintype A] [DecidableEq A] (G : ℕ) :=
  Bool × ↥((range (G+1)).biUnion (words A))

theorem score_chain {L G : ℕ} (hl : 0 < L) :
    ∃ a : List A → cutKeys A G → ℝ, chain a ∧
      (∀ x k, 0 ≤ a x k ∧ a x k ≤ 1) ∧
      ∀ v : List A, v.length ≤ G → ∃ i j, ∀ x, scores L x (fun y => occurs y v) =
        a x j - a x i := by
  letI : LinearOrder A := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  let D (k : cutKeys A G) (y : List A) := y.take k.2.val.length < k.2.val ∨
    (k.1 = true ∧ y.take k.2.val.length = k.2.val)
  have down (k : cutKeys A G) (x y : List A) (h : x ≤ y) (hy : D k y) : D k x := by
    have he := take_order k.2.val.length h
    rcases hy with h'|⟨h',e⟩
    · exact Or.inl (he.trans_lt h')
    · exact (he.trans_eq e).lt_or_eq.imp_right (fun z => ⟨h',z⟩)
  classical
  let r (k : cutKeys A G) (y : List A) : ℝ := if D k y then 1 else 0
  let a (x : List A) (k : cutKeys A G) := scores L x (r k)
  refine ⟨a,?_,?_,?_⟩
  · have mono (i j : cutKeys A G) (h : ∀ y, D i y → D j y) : ∀ x, a x i ≤ a x j := by
      intro x
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro u _
      by_cases he : D i (x.drop u.val)
      · simp [r,he,h _ he]
      · simp only [r,if_neg he]
        split <;> norm_num
    intro i j
    by_cases h : ∀ y, D i y → D j y
    · exact Or.inl (mono i j h)
    push_neg at h
    obtain ⟨x,hx,hx'⟩ := h
    right
    apply mono
    intro y hy
    rcases le_total y x with e|e
    · exact down _ _ _ e hx
    · exact (hx' (down _ _ _ e hy)).elim
  · intro x k
    have hh (u : Fin L) : 0 ≤ r k (x.drop u.val) ∧ r k (x.drop u.val) ≤ 1 := by
      unfold r
      split <;> norm_num
    refine ⟨div_nonneg (sum_nonneg (fun i _ => (hh i).1)) (by positivity),?_⟩
    apply (div_le_iff₀ (by positivity : 0 < (L:ℝ))).mpr
    exact (sum_le_sum (fun i _ => (hh i).2)).trans_eq (by simp)
  · intro v hv
    let u : ↥((range (G+1)).biUnion (words A)) :=
      ⟨v,mem_biUnion.mpr ⟨v.length,mem_range.mpr (by omega),(mem_words _ _).mpr rfl⟩⟩
    refine ⟨(false,u),(true,u),?_⟩
    intro x
    unfold a scores
    rw [← sub_div,← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    by_cases h : (x.drop i.val).take v.length = v
    · simp [r,D,u,occurs,h]
    · simp [r,D,u,occurs,h]

end Observer
end

-- RHInterior.lean

noncomputable section
namespace Observer
open Finset Rounding
variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I]
variable {L G B m t h : ℕ}

def interior (L : ℕ) (x v : List A) := scores L x (fun y => occurs y v)

theorem expected_interior (μ : List A → ℝ) (hc : consistent μ) (ht : stationary μ)
    (hl : 0 < L) (v : List A) (hv : L + v.length ≤ B + 1) :
    ∑ x : ↥(words A B), μ x.val * interior L x.val v = μ v := by
  rw [univ_eq_attach,sum_attach (words A B) (fun x => μ x * interior L x v)]
  simp only [interior,scores,← mul_div_assoc,mul_sum,← sum_div]
  rw [sum_comm]
  have he (i : Fin L) :
      (∑ x ∈ words A B, μ x * occurs (x.drop i.val) v) = μ v :=
    (slice_sum μ hc _ _ v (by omega)).trans (stationary_slice μ ht _ _)
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem select_interior (μ : List A → ℝ) (hn : ∀ x, 0 ≤ μ x) (h0 : μ [] = 1)
    (hc : consistent μ) (ht : stationary μ) (hl : 0 < L) (hB : L+G ≤ B+1)
    (hi : Fintype.card I = m) (hm : 0 < m) (hp : 0 < t) (hh : 2*t ≤ 2^h) :
    ∃ u : I → List A, (∀ i, (u i).length = B) ∧
      ∀ v : List A, v.length ≤ G →
      |(∑ i, interior L (u i) v) - (m:ℝ)*μ v| ≤ 2*((m:ℝ)/t + 8*((h:ℝ)+1)) := by
  obtain ⟨a,ha,hb,hv⟩ := score_chain (A:=A) (G:=G) hl
  letI : Fintype (cutKeys A G) := by unfold cutKeys; infer_instance
  let b (x : ↥(words A B)) := a x.val
  let p (x : ↥(words A B)) := μ x.val
  have h' : chain b := by
    intro i j
    rcases ha i j with e|e
    · exact Or.inl fun x => e x.val
    · exact Or.inr fun x => e x.val
  have norm : ∑ x, p x = 1 := by
    unfold p
    rw [univ_eq_attach,sum_attach]
    simpa only [List.nil_append,h0] using cylinder_total μ hc B []
  obtain ⟨f,e⟩ := sample_chain b h' (fun x => hb x.val) p (fun x => hn _) norm m t h hi hm hp hh
  refine ⟨fun i => (f i).val,fun i => (mem_words _ _).mp (f i).property,?_⟩
  intro v hv'
  obtain ⟨i,j,eq⟩ := hv v hv'
  have av : dot b p j - dot b p i = μ v := by
    rw [← expected_interior μ hc ht hl v (B:=B) (by omega)]
    unfold dot
    simp only [interior,eq,mul_sub,sum_sub_distrib,b,p]
  have eq' (k : I) : interior L (f k).val v = b (f k) j - b (f k) i := eq _
  simp only [eq',sum_sub_distrib]
  rw [← av,abs_le]
  constructor <;> linarith only [(abs_le.mp (e i)).1,(abs_le.mp (e i)).2,
    (abs_le.mp (e j)).1,(abs_le.mp (e j)).2]

end Observer
end

-- RHInternalRing.lean

/-! Restore all starting positions on one cycle. Each omitted start
can change a comparison with its target by at most one count. -/
noncomputable section
namespace Observer
open Finset
variable {A I : Type} [DecidableEq A] [Fintype I] {B L d : ℕ}

theorem internal_cost (x y v : List A) (hx : x.length = B)
    (hl : 0 < L) (hB : L+d = B) (hv : L+v.length ≤ B+1)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    |blockCount B x y v - (B:ℝ)*z - L*(interior L x v-z)| ≤ (d:ℝ) := by
  let f (i : ℕ) := occurs (x.drop i ++ y) v
  have h : ∑ i ∈ range L, f i = (L:ℝ) * interior L x v := by
    unfold interior scores
    rw [mul_div_cancel₀ _ (by positivity),Fin.sum_univ_eq_sum_range
      (fun i => occurs (x.drop i) v)]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    exact occurs_append _ _ _ (by rw [List.length_drop,hx]; omega)
  have eq : blockCount B x y v = (L:ℝ)*interior L x v + ∑ i ∈ range d, f (L+i) := by
    change (∑ i : Fin B, f i.val) = _
    rw [Fin.sum_univ_eq_sum_range f,← hB,sum_range_add,h]
  have e : blockCount B x y v - (B:ℝ)*z - L*(interior L x v-z) =
      ∑ i ∈ range d, (f (L+i)-z) := by
    rw [eq,← hB,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_add]
    ring
  rw [e]
  apply (abs_sum_le_sum_abs _ _).trans
  have he (i : ℕ) (_ : i ∈ range d) : |f (L+i)-z| ≤ 1 := by
    unfold f occurs
    rw [abs_le]
    split <;> constructor <;> linarith
  exact (sum_le_sum he).trans_eq (by simp)

theorem internal_circle [Nonempty I] (σ : Equiv.Perm I) (cy : ∀ i j, σ.SameCycle i j)
    (u : I → List A) (hu : ∀ i, (u i).length = B) (hb : 0 < B)
    (hl : 0 < L) (hB : L+d = B) {m : ℕ} (hi : Fintype.card I = m) :
    ∃ C : Circle A, C.size = m*B ∧
      ∀ (v : List A) (z E : ℝ), L+v.length ≤ B+1 → 0 ≤ z → z ≤ 1 → 0 ≤ E →
        |(∑ i, interior L (u i) v) - (m:ℝ)*z| ≤ m*E →
        |C.mass v - z| ≤ E + (d:ℝ)/B := by
  cases B with
  | zero => omega
  | succ b =>
    let C : Circle A := ⟨I × Fin (b+1),inferInstance,inferInstance,
      expand σ b,expand_cyclic σ b cy,blockLetter u hu⟩
    have hs : C.size = m*(b+1) := by simp [C,Circle.size,hi]
    refine ⟨C,hs,?_⟩
    intro v z E hv hz hz' hE he
    have hh : (C.size:ℝ)*C.mass v = ∑ i, blockCount (b+1) (u i) (u (σ i)) v :=
      (C.total v).trans (block_sum σ u hu v (by omega))
    let g (i : I) := blockCount (b+1) (u i) (u (σ i)) v - (↑(b+1:ℕ):ℝ)*z -
      L*(interior L (u i) v-z)
    have upper : |∑ i, g i| ≤ (m:ℝ)*d := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply (sum_le_sum (fun i _ => internal_cost _ (u (σ i)) v (hu i) hl hB hv hz hz')).trans_eq
      simp [hi]
    have eq : (C.size:ℝ)*(C.mass v-z) =
        (∑ i, g i) + (L:ℝ)*((∑ i, interior L (u i) v)-m*z) := by
      rw [mul_sub,hh]
      simp only [g,sum_sub_distrib,← mul_sum,sum_const,card_univ,hi,nsmul_eq_mul,hs,Nat.cast_mul]
      ring
    have hp : 0 < (C.size:ℝ) := by exact_mod_cast C.positive
    apply le_of_mul_le_mul_left _ hp
    rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,eq]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) L)]
    apply (add_le_add upper (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (L:ℝ)))).trans
    have hL : (L:ℝ) ≤ ↑(b+1:ℕ) := by exact_mod_cast (show L ≤ b+1 by omega)
    rw [hs,Nat.cast_mul,mul_add,mul_assoc (m:ℝ) _ ((d:ℝ)/_),mul_div_cancel₀ _ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hL (show 0 ≤ (m:ℝ)*E by positivity)]

end Observer
end

-- RHLinear.lean

/-! A linear threshold in G for every prescribed period. -/
noncomputable section
namespace Observer
open Finset
variable {A : Type} [Fintype A] [DecidableEq A]
variable {G t h : ℕ} {δ : ℝ}

theorem linear_prescribed (μ : List A → ℝ) (hn : ∀ x, 0 ≤ μ x) (h0 : μ [] = 1)
    (hc : consistent μ) (ht : stationary μ) (hg : 0 < G) (hδ : 0 < δ) (h1 : δ < 1)
    (hp : 8 ≤ (t:ℝ)*δ) (hh : 2*t ≤ 2^h)
    (N : ℕ) (hN : ⌈2*(G:ℝ)/δ⌉₊ * (9*t*(h+1)) ≤ N) :
    ∃ C : Circle A, C.size = N ∧ ∀ v : List A, v.length ≤ G → |C.mass v - μ v| < δ := by
  let B := ⌈2*(G:ℝ)/δ⌉₊
  let m := N / B
  let R := N % B
  let L := B - (G-1)
  have hg' : 0 < (G:ℝ) := by positivity
  have hB : 2*(G:ℝ) ≤ (B:ℝ)*δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hGB : G ≤ B := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    nlinarith [Nat.cast_nonneg (α:=ℝ) B]
  have hb := hg.trans_le hGB
  have hl : 0 < L := by unfold L; omega
  have hd : L+(G-1) = B := by unfold L; omega
  have upper : 9*t*(h+1) ≤ m := (Nat.le_div_iff_mul_le hb).mpr
    (by rw [mul_comm]; exact hN)
  have hp' : 0 < t := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero,zero_mul] at hp
    norm_num at hp
  have hm : 0 < m := lt_of_lt_of_le (by positivity) upper
  have hrem : R < B := Nat.mod_lt _ hb
  have he : m*B + R = N := by
    rw [mul_comm,add_comm]
    exact Nat.mod_add_div N B
  obtain ⟨l,hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hi : Fintype.card (Unit × Fin (l+1)) = m := by simp [hm']
  obtain ⟨u,hu,e⟩ := select_interior (G:=G) (B:=B) μ hn h0 hc ht hl
    (by omega) hi hm hp' hh
  obtain ⟨C,hc',err⟩ := internal_circle (loop l) (loop_cyclic l) u hu hb hl hd hi
  obtain ⟨Q,hq,padded⟩ := pad C R
  refine ⟨Q,by rw [hq,hc',he],?_⟩
  intro v hv
  have hsize : (m:ℝ)*B ≤ (Q.size:ℝ) := by
    exact_mod_cast (show m*B ≤ Q.size by rw [hq,hc']; omega)
  have ha : |Q.mass v-C.mass v| ≤ 2/(m:ℝ) := by
    apply (padded v).trans
    rw [div_le_div_iff₀ (show 0 < (Q.size:ℝ) by exact_mod_cast Q.positive) (by positivity)]
    have hi' : (v.length:ℝ)+R ≤ 2*(B:ℝ) := by
      exact_mod_cast (show v.length + R ≤ 2*B by omega)
    linarith only [mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg (α:=ℝ) m),hsize]
  let E := 2/(t:ℝ) + 16*((h:ℝ)+1)/m
  have norm : ∑ x ∈ words A v.length, μ x = 1 := by
    simpa only [List.nil_append,h0] using cylinder_total μ hc v.length []
  have hv' : μ v ≤ 1 := (single_le_sum (f:=μ) (fun x _ => hn x)
    ((mem_words v.length v).mpr rfl)).trans_eq norm
  have er := err v (μ v) E (by omega) (hn _) hv' (by unfold E; positivity)
    ((e v hv).trans_eq (by unfold E; field_simp; ring))
  have hj : (↑(G-1:ℕ):ℝ)/B < δ/2 := by
    rw [div_lt_iff₀ (by positivity : 0 < (B:ℝ))]
    linarith only [hB,(Nat.cast_lt (α:=ℝ)).mpr (show G-1 < G by omega)]
  have budget : 2/(m:ℝ) + E ≤ δ/2 := by
    have hu' : 9*(t:ℝ)*(h+1) ≤ m := by exact_mod_cast upper
    have ha' : (16*((h:ℝ)+1)+2)/m ≤ 2/(t:ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hu',show 0 ≤ (t:ℝ)*h by positivity]
    have ht' : 4/(t:ℝ) ≤ δ/2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hp]
    rw [add_div] at ha'
    unfold E
    linarith only [ha',ht',show 4/(t:ℝ) = 2/t+2/t by rw [← add_div]; norm_num]
  apply (abs_sub_le _ (C.mass v) _).trans_lt
  linarith only [ha,er,hj,budget]

def blockQuota (δ : ℝ) : ℕ :=
  let t := ⌈8/δ⌉₊
  9*t*(Nat.clog 2 (2*t)+1)

theorem stationary_linear (μ : List A → ℝ) (hn : ∀ x, 0 ≤ μ x) (h0 : μ [] = 1)
    (hc : consistent μ) (ht : stationary μ) (hg : 0 < G) (hδ : 0 < δ) (h1 : δ < 1)
    (N : ℕ) (hN : ⌈2*(G:ℝ)/δ⌉₊ * blockQuota δ ≤ N) :
    ∃ C : Circle A, C.size = N ∧ ∀ v : List A, v.length ≤ G → |C.mass v - μ v| < δ :=
  linear_prescribed μ hn h0 hc ht hg hδ h1
    ((div_le_iff₀ hδ).mp (Nat.le_ceil (8/δ))) (Nat.le_pow_clog (by decide : 1 < 2) _) N hN

theorem uniform_linear (hδ : 0 < δ) (h1 : δ < 1) :
    ∃ M : ℕ, ∀ (X : Type) [Fintype X] [DecidableEq X] (μ : List X → ℝ),
      (∀ x, 0 ≤ μ x) → μ [] = 1 → consistent μ → stationary μ →
      ∀ g > 0, ∀ N ≥ g*M, ∃ C : Circle X, C.size = N ∧
        ∀ v : List X, v.length ≤ g → |C.mass v - μ v| < δ := by
  refine ⟨⌈2/δ⌉₊ * blockQuota δ,?_⟩
  intro X _ _ μ hn h0 hc ht g hg N hN
  apply stationary_linear μ hn h0 hc ht hg hδ h1 N
  rw [← mul_assoc] at hN
  apply le_trans _ hN
  apply Nat.mul_le_mul_right
  rw [Nat.ceil_le,Nat.cast_mul,mul_comm 2,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)

end Observer
end

-- RHRuns.lean

/-! A nonempty proper set of starts on one cycle loses a member under
the next shift. Applied at each shorter run length, this counts both joins. -/
noncomputable section
namespace Observer
open Finset
variable {A : Type} [DecidableEq A] (C : Circle A)

theorem hit_one (v : List A) (s : C.Phase) :
    hit C.step C.letter v s = 0 ∨ hit C.step C.letter v s = 1 := by
  induction v generalizing s with
  | nil => exact Or.inr rfl
  | cons a v ih =>
    rw [hit]
    split
    · exact ih _
    · exact Or.inl rfl

theorem start_of_mass (v : List A) (h : 0 < C.mass v) :
    ∃ s, hit C.step C.letter v s = 1 := by
  have he : (∑ s, hit C.step C.letter v s) ≠ 0 := by
    rw [← C.total]
    exact mul_ne_zero (by exact_mod_cast C.positive.ne') h.ne'
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero he
  exact ⟨i,(hit_one C v i).resolve_left hi⟩

theorem exit_start (v : List A) (s u : C.Phase)
    (hs : hit C.step C.letter v s = 1) (hu : hit C.step C.letter v u = 0) :
    ∃ i, hit C.step C.letter v i = 1 ∧ hit C.step C.letter v (C.step i) = 0 := by
  classical
  by_contra he
  obtain ⟨k,_,_,rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq C.step (C.cyclic s u)
  have hh (j : ℕ) : hit C.step C.letter v ((C.step^j) s) = 1 := by
    induction j with
    | zero => simpa using hs
    | succ j ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact (hit_one C v _).resolve_left (fun h => he ⟨_,ih,h⟩)
  exact zero_ne_one (hu.symm.trans (hh k))

theorem run_shorter (a : A) (k : ℕ) (s : C.Phase) :
    hit C.step C.letter (List.replicate (k+1) a) s ≤
      hit C.step C.letter (List.replicate k a) s := by
  induction k generalizing s with
  | zero => exact (hit_bounds _ _ _ _).2
  | succ k ih =>
    rw [List.replicate_succ,hit]
    conv_rhs => rw [List.replicate_succ,hit]
    split
    · exact ih _
    · exact le_rfl

theorem run_loss (a : A) (u : C.Phase) (hu : C.letter u ≠ a) (G : ℕ) (hg : 0 < G)
    (s : C.Phase) (hs : hit C.step C.letter (List.replicate G a) s = 1) :
    (↑(G-1:ℕ):ℝ) ≤ C.size * (C.mass [a] - C.mass (List.replicate G a)) := by
  classical
  induction G with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · simp [h]
    let v := List.replicate k a
    have hs' : hit C.step C.letter v s = 1 :=
      le_antisymm (hit_bounds _ _ _ _).2 (hs ▸ run_shorter C a k s)
    have hu' : hit C.step C.letter v u = 0 := by
      obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero h
      simp [v,hl,List.replicate_succ,hit,hu]
    obtain ⟨i,hi,he⟩ := exit_start C v s u hs' hu'
    have hi' : hit C.step C.letter (List.replicate (k+1) a) i = 0 := by
      rw [List.replicate_succ,hit]
      split
      · exact he
      · rfl
    have step : 1 ≤ (C.size:ℝ)*(C.mass v-C.mass (List.replicate (k+1) a)) := by
      rw [mul_sub,C.total,C.total,← sum_sub_distrib]
      apply le_trans _ (single_le_sum (fun j _ => sub_nonneg.mpr (run_shorter C a k j)) (mem_univ i))
      change 1 ≤ hit C.step C.letter v i - _
      rw [hi,hi',sub_zero]
    have prev := ih (by omega) hs'
    change (↑(k-1:ℕ):ℝ) ≤ C.size * (C.mass [a] - C.mass v) at prev
    rw [show k+1-1 = k-1+1 by omega,Nat.cast_add,Nat.cast_one]
    linarith only [step,prev]

end Observer
end

-- RHMixture.lean

/-! A single binary stationary source witnesses the lower bound for
every G and every accuracy below one half. -/
noncomputable section
namespace Observer
open Finset

def fixedLaw (a : Bool) := wordMass (fun i => if i = a then 1 else 0)
def twoConstants (w : List Bool) := (fixedLaw false w + fixedLaw true w)/2

theorem twoConstants_law : (∀ w, 0 ≤ twoConstants w) ∧ twoConstants [] = 1 ∧
    consistent twoConstants ∧ stationary twoConstants := by
  have nn (a : Bool) (w : List Bool) : 0 ≤ fixedLaw a w := by
    induction w with
    | nil => simp [fixedLaw,wordMass]
    | cons i w ih =>
      unfold fixedLaw at *
      rw [wordMass]
      split <;> simp [ih]
  refine ⟨fun w => div_nonneg (add_nonneg (nn _ _) (nn _ _)) (by norm_num),
    by norm_num [twoConstants,fixedLaw,wordMass],?_,?_⟩
  · intro w
    simp only [twoConstants,fixedLaw,Fintype.sum_bool,wordMass_append,wordMass]
    norm_num
    ring
  · intro w
    simp only [twoConstants,fixedLaw,Fintype.sum_bool,wordMass]
    norm_num
    ring

theorem twoConstants_pure (G : ℕ) (hg : 0 < G) (a : Bool) :
    twoConstants (List.replicate G a) = 1/2 := by
  have same (b : Bool) (k : ℕ) : fixedLaw b (List.replicate k b) = 1 := by
    induction k with
    | zero => simp [fixedLaw,wordMass]
    | succ k ih => simp [List.replicate_succ,fixedLaw,wordMass] at ih ⊢; exact ih
  have diff (b c : Bool) (h : c ≠ b) : fixedLaw b (List.replicate G c) = 0 := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
    simp [fixedLaw,List.replicate_succ,wordMass,h]
  cases a <;> simp [twoConstants,same,diff false true (by decide),diff true false (by decide)]

theorem pure_lower (C : Circle Bool) {G : ℕ} (hg : 0 < G) {δ : ℝ}
    (hd : 0 < δ) (h1 : δ < 1/2)
    (he : ∀ a, 1/2-δ < C.mass (List.replicate G a)) :
    (↑(G-1:ℕ):ℝ)/δ < C.size := by
  have h (a : Bool) : ∃ s, hit C.step C.letter (List.replicate G a) s = 1 :=
    start_of_mass C _ ((sub_pos.mpr h1).trans (he a))
  have cost (a : Bool) :
      (↑(G-1:ℕ):ℝ) ≤ C.size * (C.mass [a] - C.mass (List.replicate G a)) := by
    obtain ⟨s,hs⟩ := h a
    obtain ⟨u,hu⟩ := h (!a)
    have hu' : C.letter u ≠ a := by
      intro hh
      obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
      cases a <;> simp [hl,List.replicate_succ,hit,hh] at hu
    exact run_loss C a u hu' G hg s hs
  have hs : C.mass [true] + C.mass [false] = 1 := by
    simpa only [Fintype.sum_bool,C.root] using C.shifts []
  have hpos : 0 < (C.size:ℝ) := by exact_mod_cast C.positive
  rw [div_lt_iff₀ hd]
  linarith only [cost false,cost true,mul_lt_mul_of_pos_left (he true) hpos,
    mul_lt_mul_of_pos_left (he false) hpos,congrArg ((C.size:ℝ) * ·) hs]

theorem stationary_linear_lower (C : Circle Bool) {G : ℕ} (hg : 0 < G) {δ : ℝ}
    (hd : 0 < δ) (h1 : δ < 1/2)
    (he : ∀ v : List Bool, v.length ≤ G → |C.mass v - twoConstants v| < δ) :
    (↑(G-1:ℕ):ℝ)/δ < C.size := by
  apply pure_lower C hg hd h1
  intro a
  have e := (abs_lt.mp (he (List.replicate G a) (by simp))).1
  rw [twoConstants_pure G hg] at e
  linarith

end Observer
end

-- RHSplitRows.lean

/-! Divide the sorted list of masses into unit rows. Each initial
segment of the order fills whole rows, then at most one partial row. -/
noncomputable section
namespace Observer.Rank
open Finset
variable {X Y : Type} [LinearOrder Y] {N : ℕ}

def part (i : Fin N) (z : ℝ) := min ((i.val:ℝ)+1) z - min (i.val:ℝ) z

theorem part_mono (i : Fin N) : Monotone (part i) := by
  intro u v huv
  unfold part
  simp only [min_def]
  split_ifs <;> linarith

theorem part_sum (z : ℝ) (h : 0 ≤ z) (h' : z ≤ N) :
    ∑ i : Fin N, part i z = z := by
  let f (i : ℕ) := min (i:ℝ) z
  have e (i : Fin N) : part i z = f (i.val+1)-f i.val := by simp [f,part]
  rw [sum_congr rfl (fun i _ => e i),Fin.sum_univ_eq_sum_range
    (fun i => f (i+1)-f i),sum_range_sub]
  simp [f,min_eq_right h',min_eq_left h]

def Cut (c : Y → ℝ) := Antitone c ∧ ∀ y, c y = 0 ∨ c y = 1

theorem split_rows (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (key : X → Y)
    (S : Finset X) (hs : (∑ x ∈ S, p x) ≤ N) :
    ∃ M : Fin N → X → ℝ,
      (∀ i, ∀ x ∈ S, 0 ≤ M i x) ∧
      (∀ x ∈ S, ∑ i, M i x = p x) ∧
      (∀ i, ∑ x ∈ S, M i x = part i (∑ x ∈ S, p x)) ∧
      ∀ c : Y → ℝ, Cut c → ∀ i, ∑ x ∈ S, M i x * c (key x) =
        part i (∑ x ∈ S, p x * c (key x)) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : S.Nonempty
    · obtain ⟨z,hz,hmax⟩ := exists_max_image S key he
      let T := S.erase z
      let u := ∑ x ∈ T, p x
      let v := ∑ x ∈ S, p x
      have eq : v = p z + u := (add_sum_erase S p hz).symm
      have hu : 0 ≤ u := sum_nonneg fun x _ => hp x
      have huv : u ≤ v := by rw [eq]; exact le_add_of_nonneg_left (hp z)
      obtain ⟨M,hn,hp',hr,hc⟩ := ih T (erase_ssubset hz) (huv.trans hs)
      let R (i : Fin N) (x : X) := if x=z then part i v - part i u else M i x
      have ri (i : Fin N) : R i z = part i v - part i u := if_pos rfl
      have rx (i : Fin N) (x : X) (hx : x ∈ T) : R i x = M i x :=
        if_neg (mem_erase.mp hx).1
      have row (i : Fin N) : ∑ x ∈ S, R i x = part i v := by
        rw [← add_sum_erase S _ hz,ri,sum_congr rfl (rx i),hr]
        exact sub_add_cancel _ _
      refine ⟨R,?_,?_,row,?_⟩
      · intro i x hx
        by_cases e : x=z
        · rw [e,ri]
          exact sub_nonneg.mpr (part_mono i huv)
        have hx' : x ∈ T := mem_erase.mpr ⟨e,hx⟩
        rw [rx i x hx']
        exact hn i x hx'
      · intro x hx
        by_cases e : x=z
        · rw [e,sum_congr rfl (fun i _ => ri i),sum_sub_distrib,part_sum v (hu.trans huv) hs,
            part_sum u hu (huv.trans hs),eq,add_sub_cancel_right]
        have hx' : x ∈ T := mem_erase.mpr ⟨e,hx⟩
        rw [sum_congr rfl (fun i _ => rx i x hx'),hp' _ hx']
      · intro c h i
        rcases h.2 (key z) with h0|h1
        · rw [← add_sum_erase S (fun x => R i x * c (key x)) hz,
            ← add_sum_erase S (fun x => p x * c (key x)) hz,h0,mul_zero,mul_zero,
            zero_add,zero_add,sum_congr rfl (fun x hx => congrArg (· * c (key x)) (rx i x hx))]
          exact hc c h i
        · have keep (x : X) (hx : x ∈ S) : c (key x) = 1 := by
            have hh := h.1 (hmax x hx)
            rcases h.2 (key x) with e|e <;> linarith
          have cut (b : X → ℝ) : ∑ x ∈ S, b x * c (key x) = ∑ x ∈ S, b x :=
            sum_congr rfl (fun x hx => by rw [keep x hx,mul_one])
          rw [cut,cut,row]
    · rw [not_nonempty_iff_eq_empty.mp he]
      have zer (i : Fin N) : part i 0 = 0 := by
        rw [part,min_eq_right (by positivity),min_eq_right (by positivity),sub_self]
      exact ⟨fun _ _ => 0,by simp,by simp,by simp [zer],by simp [zer]⟩

end Observer.Rank
end

-- RHMatch.lean

/-! Match the two orders using the shared atoms as witnesses. -/
noncomputable section
namespace Observer.Rank
open Finset Equiv
variable {X I : Type} [Fintype X] [Fintype I]

theorem match_rows (M R : I → X → ℝ) (hm : ∀ i x, 0 ≤ M i x) (hr : ∀ i x, 0 ≤ R i x)
    (sm : ∀ i, ∑ x, M i x = 1) (sr : ∀ i, ∑ x, R i x = 1)
    (bal : ∀ x, ∑ i, M i x = ∑ i, R i x) :
    ∃ f : Perm I, ∃ W : I → X, ∀ i, 0 < M i (W i) ∧ 0 < R (f i) (W i) := by
  classical
  let t (i : I) := univ.filter (fun j => ∃ x, 0 < M i x ∧ 0 < R j x)
  have hall (S : Finset I) : S.card ≤ (S.biUnion t).card := by
    let D := univ.filter (fun x => ∃ i ∈ S, 0 < M i x)
    have h1 (i : I) (hi : i ∈ S) : (∑ x ∈ D, M i x) = 1 := by
      rw [← sm i]
      apply sum_subset (subset_univ _)
      intro x _ hx
      exact (hm i x).eq_or_lt.resolve_right (fun e =>
        hx (mem_filter.mpr ⟨mem_univ _,i,hi,e⟩)) |>.symm
    have h2 (x : X) (hx : x ∈ D) : (∑ i ∈ S, M i x) ≤ ∑ j ∈ S.biUnion t, R j x := by
      obtain ⟨i,hi,e⟩ := (mem_filter.mp hx).2
      apply (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun j _ _ => hm j x)).trans
      rw [bal]
      apply le_of_eq
      symm
      apply sum_subset (subset_univ _)
      intro j _ hj
      exact ((hr j x).eq_or_lt.resolve_right (fun h => hj (mem_biUnion.mpr
        ⟨i,hi,mem_filter.mpr ⟨mem_univ _,x,e,h⟩⟩))).symm
    have h3 (j : I) (_ : j ∈ S.biUnion t) : (∑ x ∈ D, R j x) ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun x _ _ => hr j x)).trans_eq (sr j)
    have h4 := sum_le_sum h2
    rw [sum_comm,sum_comm (s:=D),sum_congr rfl h1] at h4
    exact_mod_cast (show (S.card:ℝ) ≤ (S.biUnion t).card by simpa using h4.trans (sum_le_sum h3))
  obtain ⟨f,hf,hs⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  choose W he using fun i => (mem_filter.mp (hs i)).2
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),W,he⟩

end Observer.Rank
end

-- RHRanks.lean

noncomputable section
namespace Observer.Rank
open Finset Equiv
variable {X Y : Type} [Fintype X] [LinearOrder Y] {N : ℕ}

def AtCut (z : ℝ) (i : Fin N) (b : ℝ) :=
  (b = 1 ∧ (i.val:ℝ) < z) ∨ (b = 0 ∧ z < i.val+1)

theorem part_unit (i : Fin N) : part i N = 1 := by
  have hi : (i.val:ℝ)+1 ≤ N := by exact_mod_cast i.isLt
  rw [part,min_eq_left hi,min_eq_left (by linarith)]
  ring

theorem cut_at (M p : X → ℝ) (key : X → Y) (c : Y → ℝ) (hc : Cut c)
    (i : Fin N) (x : X) (hx : 0 < M x) (h : ∀ y, 0 ≤ M y) (hs : ∑ y, M y = 1)
    (he : ∑ y, M y * c (key y) = part i (∑ y, p y * c (key y))) :
    AtCut (∑ y, p y * c (key y)) i (c (key x)) := by
  let z := ∑ y, p y * c (key y)
  change _ = part i z at he
  rcases hc.2 (key x) with e|e
  · refine Or.inr ⟨e,?_⟩
    have lt : (∑ y, M y * c (key y)) < ∑ y, M y := by
      apply sum_lt_sum
      · intro y _
        rcases hc.2 (key y) with r|r <;> simp [r,h y]
      · exact ⟨x,mem_univ _,by simpa [e] using hx⟩
    rw [he,hs] at lt
    change z < _
    by_contra! hn
    rw [part,min_eq_left hn,min_eq_left (by linarith)] at lt
    linarith
  · refine Or.inl ⟨e,?_⟩
    have pos : 0 < ∑ y, M y * c (key y) := by
      apply sum_pos'
      · intro y _
        rcases hc.2 (key y) with r|r <;> simp [r,h y]
      · exact ⟨x,mem_univ _,by simpa [e] using hx⟩
    rw [he] at pos
    change _ < z
    by_contra! hn
    rw [part,min_eq_right (by linarith),min_eq_right hn] at pos
    linarith

theorem rank_pair (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = N)
    (src dst : X → Y) :
    ∃ f : Perm (Fin N), ∃ W : Fin N → X, ∀ c : Y → ℝ, Cut c → ∀ i,
      AtCut (∑ x, p x * c (src x)) i (c (src (W i))) ∧
      AtCut (∑ x, p x * c (dst x)) i (c (dst (W (f i)))) := by
  obtain ⟨M,hm,h1,sm,cm⟩ := split_rows p hp src univ hs.le
  obtain ⟨R,hr,h2,sr,cr⟩ := split_rows p hp dst univ hs.le
  have hm' (i x) := hm i x (mem_univ _)
  have hr' (i x) := hr i x (mem_univ _)
  have m1 (i) : ∑ x, M i x = 1 := by rw [sm,hs,part_unit]
  have r1 (i) : ∑ x, R i x = 1 := by rw [sr,hs,part_unit]
  obtain ⟨g,W,he⟩ := match_rows M R hm' hr' m1 r1
    (fun x => (h1 x (mem_univ _)).trans (h2 x (mem_univ _)).symm)
  refine ⟨g.symm,W,?_⟩
  intro c hc i
  have hi := (he (g.symm i)).2
  rw [apply_symm_apply] at hi
  exact ⟨cut_at _ p src c hc i _ (he i).1 (hm' i) (m1 i) (cm c hc i),
    cut_at _ p dst c hc i _ hi (hr' i) (r1 i) (cr c hc i)⟩

end Observer.Rank
end

-- RHEdges.lean

/-! Two ways of rounding the same boundary can differ on just one row. -/
noncomputable section
namespace Observer.Rank
open Finset
variable {N : ℕ} {z : ℝ} {a b : Fin N → ℝ}

def Tracks (z : ℝ) (a : Fin N → ℝ) :=
  ∀ i, 0 ≤ a i ∧ a i ≤ 1 ∧ (z ≤ i.val → a i = 0) ∧ ((i.val:ℝ)+1 ≤ z → a i = 1)

theorem tracks_of_at (h : ∀ i, AtCut z i (a i)) : Tracks z a := by
  intro i
  rcases h i with ⟨e,he⟩|⟨e,he⟩ <;> rw [e] <;> refine ⟨by norm_num,by norm_num,?_,?_⟩ <;>
    intro h' <;> linarith

theorem Tracks.anti (ha : Tracks z a) : Antitone a := by
  intro i j h
  rcases h.eq_or_lt with e|e
  · rw [e]
  have he : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from e)
  rcases le_total z (j.val:ℝ) with hz|hz
  · rw [(ha j).2.2.1 hz]
    exact (ha i).1
  · rw [(ha i).2.2.2 (he.trans hz)]
    exact (ha j).2.1

theorem boundary (ha : Tracks z a) (hb : Tracks z b) : ∑ i, |a i-b i| ≤ 1 := by
  classical
  let D := univ.filter (fun i : Fin N => (i.val:ℝ) < z ∧ z < i.val+1)
  have hc : D.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨l,u⟩ := (mem_filter.mp hi).2
    obtain ⟨l',u'⟩ := (mem_filter.mp hj).2
    have e : i.val < j.val+1 := by exact_mod_cast l.trans u'
    have e' : j.val < i.val+1 := by exact_mod_cast l'.trans u
    exact Fin.ext (by omega)
  have eq : ∑ i ∈ D, |a i-b i| = ∑ i, |a i-b i| := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    by_cases h : (i.val:ℝ) < z
    · have h' : (i.val:ℝ)+1 ≤ z := le_of_not_gt fun he =>
        hi (mem_filter.mpr ⟨mem_univ _,h,he⟩)
      rw [(ha i).2.2.2 h',(hb i).2.2.2 h',sub_self,abs_zero]
    · rw [(ha i).2.2.1 (le_of_not_gt h),(hb i).2.2.1 (le_of_not_gt h),sub_self,abs_zero]
  rw [← eq]
  have le (i : Fin N) (_ : i ∈ D) : |a i-b i| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [(ha i).1,(ha i).2.1,(hb i).1,(hb i).2.1]
  apply (sum_le_sum le).trans
  simpa using (Nat.cast_le (α:=ℝ)).mpr hc

theorem Tracks.count (ha : Tracks z a) (hz : 0 ≤ z) (hn : z ≤ N) :
    |(∑ i, a i)-z| ≤ 1 := by
  have hp : Tracks z (fun i : Fin N => part i z) := by
    intro i
    simp only [part]
    refine ⟨?_,?_,?_,?_⟩
    · exact sub_nonneg.mpr (min_le_min_right _ (by linarith))
    · simp only [min_def]
      split_ifs <;> linarith
    · intro h
      rw [min_eq_right (by linarith),min_eq_right h,sub_self]
    · intro h
      rw [min_eq_left h,min_eq_left (by linarith)]
      ring
  have he := (abs_sum_le_sum_abs _ _).trans (boundary ha hp)
  rw [sum_sub_distrib,part_sum z hz hn] at he
  exact he

end Observer.Rank
end

-- RHAdjacent.lean

/-! Join cycles by one pass through adjacent ranks. The bound is
simultaneous for all decreasing scalar tests on these ranks. -/
noncomputable section
namespace Observer.Rank
open Equiv Perm Finset
variable {N : ℕ}

def cost (f : Perm (Fin N)) (b a : Fin N → ℝ) := ∑ x, |b (f x) - a x|

theorem swap_cost (f : Perm (Fin N)) (b a : Fin N → ℝ) (ha : Antitone a)
    (i j : Fin N) (h : i < j) :
    cost (f * swap i j) b a ≤ cost f b a + 2*(a i-a j) := by
  let g := swap i j
  let d (x : Fin N) := if x=i then a i-a j else 0
  let e (x : Fin N) := if x=j then a i-a j else 0
  have he (x : Fin N) : |a (g x)-a x| = d x + e x := by
    have hle := ha h.le
    by_cases hi : x=i
    · simp [g,d,e,hi,h.ne,abs_of_nonpos (sub_nonpos.mpr hle)]
    by_cases hj : x=j
    · simp [g,d,e,hj,h.ne',abs_of_nonneg (sub_nonneg.mpr hle)]
    simp [g,d,e,hi,hj,swap_apply_of_ne_of_ne hi hj]
  have bound (x : Fin N) (_ : x ∈ univ) :
      |b ((f * swap i j) x)-a x| ≤ |b (f (g x))-a (g x)| + (d x + e x) := by
    rw [← he]
    exact abs_sub_le _ _ _
  apply (sum_le_sum bound).trans
  rw [sum_add_distrib,Equiv.sum_comp g (fun x => |b (f x)-a x|),sum_add_distrib]
  simp only [d,e,sum_ite_eq',mem_univ,if_true,cost,two_mul,le_refl]

theorem join_ranks (f : Perm (Fin N)) (hn : 0 < N) :
    ∃ g : Perm (Fin N), (∀ i j, g.SameCycle i j) ∧
      ∀ (b a : Fin N → ℝ), Antitone a → (∀ i, 0 ≤ a i ∧ a i ≤ 1) →
        cost g b a ≤ cost f b a + 2 := by
  let z : Fin N := ⟨0,hn⟩
  have pass (k : ℕ) (hk : k < N) : ∃ g : Perm (Fin N),
      (∀ i : Fin N, i.val ≤ k → g.SameCycle z i) ∧
      ∀ (b a : Fin N → ℝ), Antitone a →
        cost g b a ≤ cost f b a + 2*(a z-a ⟨k,hk⟩) := by
    induction k with
    | zero =>
      refine ⟨f,?_,?_⟩
      · intro i hi
        rw [show i = z from Fin.ext (Nat.eq_zero_of_le_zero hi)]
      · intro b a _
        simp [z]
    | succ k ih =>
      let i : Fin N := ⟨k,by omega⟩
      let j : Fin N := ⟨k+1,hk⟩
      have hij : i < j := Nat.lt_succ_self k
      obtain ⟨g,cy,le⟩ := ih (by omega)
      have extend (r : Perm (Fin N)) (old : ∀ x y, g.SameCycle x y → r.SameCycle x y)
          (edge : r.SameCycle i j) (x : Fin N) (hx : x.val ≤ k+1) : r.SameCycle z x := by
        rcases Nat.eq_or_lt_of_le hx with he|he
        · rw [show x = j from Fin.ext he]
          exact (old _ _ (cy i le_rfl)).trans edge
        exact old _ _ (cy x (by omega))
      by_cases h : g.SameCycle i j
      · refine ⟨g,extend g (fun _ _ e => e) h,?_⟩
        intro b a ha
        exact (le b a ha).trans (by change _ ≤ _ + 2*(a z-a j); linarith only [ha hij.le])
      obtain ⟨edge,old⟩ := cycle_join g h
      refine ⟨g * swap i j,extend _ old edge,?_⟩
      intro b a ha
      have h' : cost g b a ≤ cost f b a + 2*(a z-a i) := le b a ha
      change _ ≤ _ + 2*(a z-a j)
      linarith only [h',swap_cost g b a ha i j hij]
  obtain ⟨g,cy,le⟩ := pass (N-1) (by omega)
  refine ⟨g,fun i j => (cy i (by omega)).symm.trans (cy j (by omega)),?_⟩
  intro b a ha hb
  exact (le b a ha).trans (by linarith [(hb z).2,(hb ⟨N-1,by omega⟩).1])

end Observer.Rank
end

-- RHAlign.lean

noncomputable section
namespace Observer.Rank
open Equiv Finset
variable {X Y : Type} [Fintype X] [LinearOrder Y] {N : ℕ}

theorem align (hn : 0 < N) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = N)
    (src dst : X → Y) :
    ∃ σ : Perm (Fin N), (∀ i j, σ.SameCycle i j) ∧ ∃ W : Fin N → X,
      ∀ c : Y → ℝ, Cut c → (∑ x, p x * c (src x)) = ∑ x, p x * c (dst x) →
        |(∑ i, c (src (W i))) - ∑ x, p x * c (src x)| ≤ 1 ∧
        ∑ i, |c (dst (W i)) - c (src (W (σ i)))| ≤ 3 := by
  obtain ⟨f,W,pair⟩ := rank_pair p hp hs src dst
  obtain ⟨g,cy,hg⟩ := join_ranks f hn
  refine ⟨g⁻¹,fun i j => (cy i j).inv,W,?_⟩
  intro c hc bal
  let a (i : Fin N) := c (src (W i))
  let b (i : Fin N) := c (dst (W i))
  let z := ∑ x, p x * c (src x)
  have ha : Tracks z a := tracks_of_at (fun i => (pair c hc i).1)
  have hb : Tracks z (fun i => b (f i)) := by
    unfold z
    rw [bal]
    exact tracks_of_at (fun i => (pair c hc i).2)
  constructor
  · have he (x : X) : 0 ≤ p x * c (src x) ∧ p x * c (src x) ≤ p x := by
      rcases hc.2 (src x) with e|e <;> simp [e,hp x]
    exact ha.count (sum_nonneg fun x _ => (he x).1)
      ((sum_le_sum fun x _ => (he x).2).trans_eq hs)
  · have e := hg b a ha.anti (fun i => ⟨(ha i).1,(ha i).2.1⟩)
    have h : cost f b a ≤ 1 := boundary hb ha
    have he : ∑ i, |b i - a (g⁻¹ i)| = cost g b a := by
      rw [← Equiv.sum_comp g (fun i => |b i - a (g⁻¹ i)|)]
      simp only [Perm.inv_apply_self,cost]
    change (∑ i, |b i - a (g⁻¹ i)|) ≤ 3
    rw [he]
    linarith only [e,h]

end Observer.Rank
end

-- RHPrefixRanks.lean

/-! The two orders have the same cutoff masses through length G.
Subtracting two cut indicators turns the comparison into a word test. -/
noncomputable section
namespace Observer.Rank
open Equiv Finset
variable {A : Type}

theorem word_cuts [d : DecidableEq A] [LinearOrder A] {G : ℕ} (v : List A)
    (hv : v.length ≤ G) :
    ∃ l r : List A → ℝ, Cut l ∧ Cut r ∧
      (∀ x, l (x.take G) = l x) ∧ (∀ x, r (x.take G) = r x) ∧
      (∀ x, @occurs A d x v = r x - l x) := by
  let l (x : List A) : ℝ := if x.take v.length < v then 1 else 0
  let r (x : List A) : ℝ := if x.take v.length ≤ v then 1 else 0
  refine ⟨l,r,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_⟩
  · intro x y h
    have e := take_order v.length h
    unfold l
    by_cases he : y.take v.length < v
    · simp [he,e.trans_lt he]
    · rw [if_neg he]
      split <;> norm_num
  · intro x
    unfold l
    split <;> simp
  · intro x y h
    have e := take_order v.length h
    unfold r
    by_cases he : y.take v.length ≤ v
    · simp [he,e.trans he]
    · rw [if_neg he]
      split <;> norm_num
  · intro x
    unfold r
    split <;> simp
  · intro x
    simp [l,List.take_take,min_eq_left hv,min_eq_right hv]
  · intro x
    simp [r,List.take_take,min_eq_left hv,min_eq_right hv]
  · intro x
    rcases lt_trichotomy (x.take v.length) v with h|h|h
    · simp [occurs,r,l,h,h.le,h.ne]
    · simp [occurs,r,l,h]
    · simp [occurs,r,l,not_le.mpr h,not_lt.mpr h.le,h.ne']

variable [Fintype A] [DecidableEq A] {G N : ℕ}

theorem shifted_cut (μ : List A → ℝ) (hc : consistent μ) (ht : stationary μ)
    (c : List A → ℝ) (h : ∀ x, c (x.take G) = c x) :
    ∑ x ∈ words A (G+1), μ x * c x = ∑ x ∈ words A (G+1), μ x * c x.tail := by
  have e := project_sum μ hc (show G ≤ G+1 by omega) c
  simp only [h] at e
  rw [e,word_split,sum_comm]
  simp only [List.tail_cons,← sum_mul,ht _]

theorem word_ranks (μ : List A → ℝ) (hn : ∀ x, 0 ≤ μ x) (h0 : μ [] = 1)
    (hc : consistent μ) (ht : stationary μ) (G : ℕ) (hN : 0 < N) :
    ∃ σ : Perm (Fin N), (∀ i j, σ.SameCycle i j) ∧ ∃ W : Fin N → List A,
      (∀ i, (W i).length = G+1) ∧
      ∀ v : List A, v.length ≤ G →
        |(∑ i, occurs (W i) v) - (N:ℝ)*μ v| ≤ 2 ∧
        ∑ i, |occurs (W i).tail v - occurs (W (σ i)) v| ≤ 6 := by
  let p (x : ↥(words A (G+1))) := (N:ℝ) * μ x.val
  have hs : ∑ x, p x = (N:ℝ) := by
    unfold p
    rw [univ_eq_attach,sum_attach _ (fun x => (N:ℝ)*μ x),← mul_sum]
    have norm : ∑ x ∈ words A (G+1), μ x = 1 := by
      simpa only [List.nil_append,h0] using cylinder_total μ hc (G+1) []
    rw [norm,mul_one]
  letI : LinearOrder A := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  obtain ⟨σ,cy,W,he⟩ := align hN p (fun x => mul_nonneg (Nat.cast_nonneg _) (hn _)) hs
    Subtype.val (fun x => x.val.tail)
  refine ⟨σ,cy,fun i => (W i).val,fun i => (mem_words _ _).mp (W i).property,?_⟩
  intro v hv
  have aux (c : List A → ℝ) (cd : Cut c) (ck : ∀ x, c (x.take G) = c x) :
      |(∑ i, c (W i).val) - (N:ℝ)*∑ x ∈ words A (G+1), μ x * c x| ≤ 1 ∧
      ∑ i, |c (W i).val.tail - c (W (σ i)).val| ≤ 3 := by
    have eq (f : List A → ℝ) : ∑ x, p x * f x.val =
        (N:ℝ)*∑ x ∈ words A (G+1), μ x * f x := by
      unfold p
      simp only [mul_assoc,← mul_sum]
      rw [univ_eq_attach,sum_attach _ (fun x => μ x * f x)]
    have e := he c cd (by rw [eq,eq (fun x => c x.tail),shifted_cut μ hc ht c ck])
    rw [eq] at e
    exact e
  obtain ⟨l,r,cl,cr,hl,hr,eq⟩ := word_cuts v hv
  obtain ⟨sl,dl⟩ := aux l cl hl
  obtain ⟨sr,dr⟩ := aux r cr hr
  constructor
  · rw [← prefix_sum μ hc (G+1) v (by omega)]
    simp only [eq,mul_sub,sum_sub_distrib]
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp sl).1,(abs_le.mp sl).2,
      (abs_le.mp sr).1,(abs_le.mp sr).2]
  · have e (i : Fin N) (_ : i ∈ univ) :
        |occurs (W i).val.tail v - occurs (W (σ i)).val v| ≤
        |r (W i).val.tail-r (W (σ i)).val| + |l (W i).val.tail-l (W (σ i)).val| := by
      rw [eq,eq,sub_sub_sub_comm]
      exact abs_sub _ _
    apply (sum_le_sum e).trans
    rw [sum_add_distrib]
    linarith only [dl,dr]

end Observer.Rank
end

-- RHPropagate.lean

/-! Read one letter per matched word. A shift can introduce at most six
new disagreements at each step down the word. -/
noncomputable section
namespace Observer.Rank
open Equiv Finset
variable {A : Type} [DecidableEq A] {N : ℕ}

theorem propagate (σ : Perm (Fin N)) (a : Fin N → A) (W : Fin N → List A)
    (ha : ∀ i, W i = a i :: (W i).tail)
    (he : ∀ v : List A, v.length ≤ N →
      ∑ i, |occurs (W i).tail v - occurs (W (σ i)) v| ≤ 6)
    (v : List A) (hv : v.length ≤ N) :
    ∑ i, |hit σ a v i - occurs (W i) v| ≤ 6*(↑(v.length-1:ℕ):ℝ) := by
  induction v with
  | nil => simp [hit,occurs]
  | cons x v ih =>
    have eq (i) : occurs (W i) (x::v) =
        if a i=x then occurs (W i).tail v else 0 := by
      conv_lhs => rw [ha i,occurs_cons]
    by_cases h : v = []
    · subst v
      have empty (y : List A) : occurs y [] = 1 := by simp [occurs]
      simp [eq,hit,empty]
    have hv' : v.length ≤ N := by simp at hv; omega
    have hl : 0 < v.length := List.length_pos_of_ne_nil h
    have le (i : Fin N) (_ : i ∈ univ) :
        |hit σ a (x::v) i - occurs (W i) (x::v)| ≤
        |hit σ a v (σ i)-occurs (W (σ i)) v| + |occurs (W i).tail v-occurs (W (σ i)) v| := by
      rw [hit,eq]
      split
      · rw [abs_sub_comm (occurs (W i).tail v)]
        exact abs_sub_le _ _ _
      · rw [sub_self,abs_zero]
        positivity
    apply (sum_le_sum le).trans
    rw [sum_add_distrib,Equiv.sum_comp σ (fun i => |hit σ a v i - occurs (W i) v|),
      List.length_cons,show v.length+1-1 = v.length-1+1 by omega,Nat.cast_add,Nat.cast_one]
    linarith only [he v hv',ih hv']

end Observer.Rank
end

-- RHOptimal.lean

/-! One ring of each prescribed size, simultaneously for words of every
length. Together with the two-constant law this gives matching orders. -/
noncomputable section
namespace Observer
open Finset
variable {A : Type} [Fintype A] [DecidableEq A] {G N : ℕ} {δ : ℝ}

theorem all_word_counts (μ : List A → ℝ) (hn : ∀ x, 0 ≤ μ x) (h0 : μ [] = 1)
    (hc : consistent μ) (ht : stationary μ) (hN : 0 < N) :
    ∃ C : Circle A, C.size = N ∧ ∀ v : List A,
      |(N:ℝ)*C.mass v - N*μ v| ≤ 6*(↑(v.length-1:ℕ):ℝ)+2 := by
  obtain ⟨σ,cy,W,hw,err⟩ := Rank.word_ranks μ hn h0 hc ht N hN
  have first (i) : ∃ a, W i = a :: (W i).tail := by
    have hl := hw i
    cases e : W i with
    | nil => simp [e] at hl
    | cons a v => exact ⟨a,rfl⟩
  choose a ha using first
  letI : NeZero N := ⟨hN.ne'⟩
  let C : Circle A := ⟨Fin N,inferInstance,inferInstance,σ,cy,a⟩
  have hs : C.size = N := Fintype.card_fin N
  refine ⟨C,hs,?_⟩
  intro v
  by_cases hv : v.length ≤ N
  · have h := Rank.propagate σ a W ha (fun w hw' => (err w hw').2) v hv
    have e : (N:ℝ)*C.mass v = ∑ i, hit σ a v i := by
      have hh := C.total v
      rw [hs] at hh
      exact hh
    rw [e]
    apply (abs_sub_le _ (∑ i, occurs (W i) v) _).trans
    apply add_le_add _ (err v hv).1
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans h
  · have norm : ∑ x ∈ words A v.length, μ x = 1 := by
      simpa only [List.nil_append,h0] using cylinder_total μ hc v.length []
    have hu : μ v ≤ 1 := (single_le_sum (f:=μ) (fun x _ => hn x)
      ((mem_words v.length v).mpr rfl)).trans_eq norm
    have h : |C.mass v-μ v| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith only [C.nonneg v,C.bound v,hn v,hu]
    have hl : (N:ℝ) ≤ ↑(v.length-1:ℕ) :=
      Nat.cast_le.mpr (show N ≤ v.length-1 by omega)
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N)]
    linarith only [hl,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) N),
      Nat.cast_nonneg (α:=ℝ) N]

theorem stationary_optimal_order (μ : List A → ℝ) (hn : ∀ x, 0 ≤ μ x) (h0 : μ [] = 1)
    (hc : consistent μ) (ht : stationary μ) (hd : 0 < δ)
    (hN : (6*(↑(G-1:ℕ):ℝ)+2)/δ < N) :
    ∃ C : Circle A, C.size = N ∧ ∀ v : List A, v.length ≤ G → |C.mass v - μ v| < δ := by
  have hp : 0 < (N:ℝ) := lt_trans (by positivity) hN
  obtain ⟨C,hs,h⟩ := all_word_counts μ hn h0 hc ht (Nat.cast_pos.mp hp)
  refine ⟨C,hs,?_⟩
  intro v hv
  have e := h v
  rw [← mul_sub,abs_mul,abs_of_pos hp] at e
  apply lt_of_mul_lt_mul_left _ hp.le
  apply lt_of_le_of_lt e
  apply lt_of_le_of_lt _ ((div_lt_iff₀ hd).mp hN)
  have hv' : (↑(v.length-1:ℕ):ℝ) ≤ ↑(G-1:ℕ) := Nat.cast_le.mpr (by omega)
  linarith

end Observer
end

-- RHScaleWindow.lean

noncomputable section
namespace Observer

/-- A prescribed size works for every stationary law on every finite alphabet. -/
def adequate (G N : ℕ) (δ : ℝ) : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] (μ : List A → ℝ),
    (∀ w, 0 ≤ μ w) → μ [] = 1 → consistent μ → stationary μ →
    ∃ C : Circle A, C.size = N ∧ ∀ v : List A, v.length ≤ G → |C.mass v - μ v| < δ

theorem window_bounds {G : ℕ} {δ : ℝ} (hg : 2 ≤ G) (hd : 0 < δ) (hh : δ < 1/2)
    (N : ℕ) :
    (6*(G:ℝ)/δ ≤ N → adequate G N δ) ∧
    (adequate G N δ → (G:ℝ)/(2*δ) < N) := by
  have he : (↑(G-1:ℕ):ℝ)+1 = G := by exact_mod_cast (show G-1+1 = G by omega)
  constructor
  · intro h A _ _ μ hn h0 hc ht
    apply stationary_optimal_order μ hn h0 hc ht hd
    apply lt_of_lt_of_le _ h
    exact (div_lt_div_iff_of_pos_right hd).mpr (by linarith)
  · intro h
    obtain ⟨hn,h0,hc,ht⟩ := twoConstants_law
    obtain ⟨C,rfl,hC⟩ := h Bool twoConstants hn h0 hc ht
    have hit := stationary_linear_lower C (by omega : 0 < G) hd hh hC
    rw [div_lt_iff₀ hd] at hit
    rw [div_lt_iff₀ (by positivity)]
    linarith only [he,hit,show (2:ℝ) ≤ G by exact_mod_cast hg]

end Observer
end

-- RHMatchFigure.lean

/-! Each of the three ranks has width four in the diagram. Each of
the four cyclic readings of 0011 has width three in the same units. -/
namespace Observer.Figures

def four : Fin 4 → List ℕ :=
  ![[0,0,1,1],[0,1,1,0],[1,0,0,1],[1,1,0,0]]

def byTail : Fin 4 → Fin 4 := ![2,0,3,1]
def chosen : Fin 3 → Fin 4 := ![0,2,3]
def target : Fin 3 → Fin 4 := ![1,0,2]
def beforeJoin : Fin 3 → Fin 3 := ![1,0,2]
def afterJoin : Fin 3 → Fin 3 := ![2,0,1]

def meets (i : Fin 3) (w : Fin 4) : Prop :=
  4*i.val < 3*(w.val+1) ∧ 3*w.val < 4*(i.val+1)

theorem matching_example :
    (∀ i : Fin 4, four (![1,3,0,2] i) = (four i).tail ++ [((four i).headD 0)]) ∧
    (∀ i j : Fin 4, i < j → four i < four j ∧
      (four (byTail i)).tail < (four (byTail j)).tail) ∧
    (∀ i, meets i (chosen i) ∧ meets (beforeJoin i) (target i) ∧
      byTail (target i) = chosen i) ∧
    (∀ i, afterJoin i = Equiv.swap (1 : Fin 3) 2 (beforeJoin i)) ∧
    (∀ i, afterJoin (afterJoin (afterJoin i)) = i ∧ afterJoin i ≠ i) ∧
    (∀ i : Fin 3, (four (chosen (afterJoin^[i.val] 0))).headD 0 = ![0,1,1] (i : Fin 3)) := by
  unfold meets
  decide

end Observer.Figures

-- RHTile.lean

/-! A floating-variable proof of two-family laminar rounding. An integral
total divides the fractional variables into cells with no singletons. -/
noncomputable section
namespace Observer.PairRound
open Finset
variable {X : Type} [DecidableEq X]

def whole (z : ℝ) := ∃ n : ℤ, z = n

theorem whole.sub {x y : ℝ} (hx : whole x) (hy : whole y) : whole (x-y) := by
  obtain ⟨m,rfl⟩ := hx
  obtain ⟨n,rfl⟩ := hy
  exact ⟨m-n,by simp⟩

def nested (F : Finset (Finset X)) :=
  ∀ s ∈ F, ∀ t ∈ F, s ⊆ t ∨ t ⊆ s ∨ Disjoint s t

def total (p : X → ℝ) (s : Finset X) := ∑ x ∈ s, p x

theorem cut_total (p : X → ℝ) (s a : Finset X) :
    total p (s ∩ a) + total p (s \ a) = total p s := by
  unfold total
  rw [← sum_union (by exact disjoint_left.mpr fun x hx hy =>
    (mem_sdiff.mp hy).2 (mem_inter.mp hx).2 : Disjoint (s ∩ a) (s \ a))]
  congr 1
  ext
  simp only [mem_union,mem_inter,mem_sdiff]
  tauto

theorem tile (p : X → ℝ) (F : Finset (Finset X)) (hf : nested F) (s : Finset X)
    (hx : ∀ x ∈ s, ¬ whole (p x)) (hs : whole (total p s))
    (ht : ∀ b ∈ F, whole (total p (s ∩ b))) :
    ∃ D : Finset (Finset X), (∀ t ∈ D, t.Nonempty ∧ t ⊆ s) ∧ 2*D.card ≤ s.card ∧
      (∀ d : X → ℝ, ∑ t ∈ D, total d t = total d s) ∧
      ∀ d : X → ℝ, (∀ t ∈ D, total d t = 0) → ∀ b ∈ F, total d (s ∩ b) = 0 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : ∃ a ∈ F, (s ∩ a).Nonempty ∧ (s \ a).Nonempty
    · obtain ⟨a,ha,hi,ho⟩ := he
      have li : s ∩ a ⊂ s := by
        obtain ⟨x,hx⟩ := ho
        exact ⟨inter_subset_left,fun h => (mem_sdiff.mp hx).2
          (mem_inter.mp (h (mem_sdiff.mp hx).1)).2⟩
      have lo : s \ a ⊂ s := by
        obtain ⟨x,hx⟩ := hi
        exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2⟩
      have h1 (b : Finset X) (hb : b ∈ F) : whole (total p (s ∩ a ∩ b)) := by
        rw [inter_assoc]
        rcases hf a ha b hb with h|h|h
        · rw [inter_eq_left.mpr h]
          exact ht a ha
        · rw [inter_eq_right.mpr h]
          exact ht b hb
        · rw [disjoint_iff_inter_eq_empty.mp h]
          exact ⟨0,by simp [total]⟩
      have diff (d : X → ℝ) (b : Finset X) :
          total d (s ∩ a ∩ b) + total d ((s \ a) ∩ b) = total d (s ∩ b) := by
        rw [show s ∩ a ∩ b = s ∩ b ∩ a by ext; simp; tauto,
          show (s \ a) ∩ b = (s ∩ b) \ a by ext; simp; tauto]
        exact cut_total _ _ _
      have h2 (b : Finset X) (hb : b ∈ F) : whole (total p ((s \ a) ∩ b)) := by
        have h := (ht b hb).sub (h1 b hb)
        rw [← diff,add_sub_cancel_left] at h
        exact h
      have hh := hs.sub (ht a ha)
      rw [← cut_total p s a,add_sub_cancel_left] at hh
      obtain ⟨D,hd,cd,sd,zd⟩ := ih _ li (fun x h => hx x (li.1 h)) (ht a ha) h1
      obtain ⟨E,he,ce,se,ze⟩ := ih _ lo (fun x h => hx x (lo.1 h)) hh h2
      have hde : Disjoint D E := by
        apply disjoint_left.mpr
        intro b h h'
        obtain ⟨x,hx⟩ := (hd b h).1
        exact (mem_sdiff.mp ((he b h').2 hx)).2 (mem_inter.mp ((hd b h).2 hx)).2
      refine ⟨D ∪ E,?_,?_,?_,?_⟩
      · intro t ht'
        rcases mem_union.mp ht' with h|h
        · exact ⟨(hd t h).1,Subset.trans (hd t h).2 li.1⟩
        · exact ⟨(he t h).1,Subset.trans (he t h).2 lo.1⟩
      · rw [card_union_of_disjoint hde]
        have h := card_sdiff_add_card_inter s a
        omega
      · intro d
        rw [sum_union hde,sd,se,cut_total]
      · intro d h b hb
        rw [← diff,zd d (fun t ht' => h t (mem_union_left _ ht')) b hb,
          ze d (fun t ht' => h t (mem_union_right _ ht')) b hb,add_zero]
    · by_cases h : s.Nonempty
      · have card : 2 ≤ s.card := by
          have hp := card_pos.mpr h
          by_contra! hn
          obtain ⟨x,rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
          exact hx x (mem_singleton_self _) (by simpa [total] using hs)
        refine ⟨{s},by simp [h],by simpa using card,by simp,?_⟩
        intro d hz b hb
        by_cases h0 : (s ∩ b).Nonempty
        · have eq : s \ b = ∅ := not_nonempty_iff_eq_empty.mp (fun h' => he ⟨b,hb,h0,h'⟩)
          have hh := cut_total d s b
          rw [eq,hz s (mem_singleton_self _)] at hh
          simpa [total] using hh
        · simp [not_nonempty_iff_eq_empty.mp h0,total]
      · rw [not_nonempty_iff_eq_empty.mp h]
        exact ⟨∅,by simp,by simp,by simp [total],by simp [total]⟩

end Observer.PairRound
end

-- RHDirection.lean

noncomputable section
namespace Observer.PairRound
open Finset
variable {X : Type} [Fintype X] [DecidableEq X]

omit [Fintype X] in
theorem inactive (p : X → ℝ) (s : Finset X) (hs : ∀ x ∈ s, whole (p x)) :
    whole (total p s) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp [total]⟩
  | @insert x s hx ih =>
    obtain ⟨a,ha⟩ := hs x (mem_insert_self _ _)
    obtain ⟨b,hb⟩ := ih (fun y hy => hs y (mem_insert_of_mem hy))
    unfold total at *
    exact ⟨a+b,by rw [sum_insert hx,ha,hb,Int.cast_add]⟩

def tests (F H : Finset (Finset X)) :=
  insert univ (F ∪ H ∪ univ.image (fun x : X => ({x} : Finset X)))

theorem direction (p : X → ℝ) (F H : Finset (Finset X)) (hf : nested F) (hh : nested H)
    (hs : whole (total p univ)) (hn : ∃ x, ¬ whole (p x)) :
    ∃ d : X → ℝ, (∃ x, d x ≠ 0) ∧ ∀ t ∈ tests F H, whole (total p t) → total d t = 0 := by
  classical
  let s := univ.filter (fun x => ¬ whole (p x))
  have clean (x : X) (hx : x ∈ s) := (mem_filter.mp hx).2
  have remove (t : Finset X) (h : whole (total p t)) : whole (total p (s ∩ t)) := by
    have ho : whole (total p (t \ s)) := by
      apply inactive
      intro x hx
      by_contra h
      exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    have he := h.sub ho
    rw [← cut_total p t s,add_sub_cancel_right,inter_comm] at he
    exact he
  have h0 : whole (total p s) := by simpa using remove _ hs
  let tight (L : Finset (Finset X)) := L.filter (fun t => whole (total p t))
  have nest (L : Finset (Finset X)) (hL : nested L) : nested (tight L) :=
    fun i hi j hj => hL i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
  obtain ⟨D,_,cd,sd,zd⟩ := tile p (tight F) (nest F hf) s clean h0
    (fun t ht => remove t (mem_filter.mp ht).2)
  obtain ⟨E,_,ce,se,ze⟩ := tile p (tight H) (nest H hh) s clean h0
    (fun t ht => remove t (mem_filter.mp ht).2)
  obtain ⟨x,hx⟩ := hn
  have hx' : x ∈ s := by simp [s,hx]
  have epos : E.Nonempty := by
    by_contra! h
    have h := not_nonempty_iff_eq_empty.mp h
    have e := se (fun _ => 1)
    simp only [h,sum_empty,total,sum_const,nsmul_eq_mul,mul_one] at e
    have hp : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr (show s.Nonempty from ⟨_,hx'⟩)
    linarith
  obtain ⟨u,hu⟩ := epos
  have hT : (D ∪ E.erase u).card < s.card := by
    apply (card_union_le _ _).trans_lt
    rw [card_erase_of_mem hu]
    have := card_pos.mpr (show E.Nonempty from ⟨_,hu⟩)
    omega
  let a (x : X) (t : Finset X) : ℝ := if x ∈ t then 1 else 0
  obtain ⟨d,⟨y,_,hy⟩,fix,hz⟩ := Rounding.kernel _ _ a hT
  have zero (t : Finset X) (ht : t ∈ D ∪ E.erase u) : total d t = 0 := by
    have h := hz t ht
    simp only [a,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter] at h
    exact h
  have hd (t : Finset X) (ht : t ∈ D) := zero t (mem_union_left _ ht)
  have hds : total d s = 0 := (sd d).symm.trans (sum_eq_zero hd)
  have he' (t : Finset X) (ht : t ∈ E.erase u) := zero t (mem_union_right _ ht)
  have he (t : Finset X) (ht : t ∈ E) : total d t = 0 := by
    by_cases e : t = u
    · have h := se d
      rw [← add_sum_erase E _ hu,sum_eq_zero he',add_zero,hds] at h
      exact e.symm ▸ h
    · exact he' t (mem_erase.mpr ⟨e,ht⟩)
  have restore (t : Finset X) : total d (s ∩ t) = total d t := by
    apply sum_subset inter_subset_right
    intro i hi hi'
    exact fix i (fun h => hi' (mem_inter.mpr ⟨h,hi⟩))
  refine ⟨d,⟨y,hy⟩,?_⟩
  intro t ht hi
  rcases mem_insert.mp ht with rfl|h
  · rw [← restore,inter_univ,hds]
  rcases mem_union.mp h with h|h
  · rw [← restore]
    rcases mem_union.mp h with h|h
    · exact zd d hd _ (mem_filter.mpr ⟨h,hi⟩)
    · exact ze d he _ (mem_filter.mpr ⟨h,hi⟩)
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    simp only [total,sum_singleton] at hi ⊢
    exact fix i (fun e => clean i e hi)

end Observer.PairRound
end

-- RHInterval.lean

noncomputable section
namespace Observer.PairRound

def within (a b : ℝ) := ∀ n : ℤ, (↑n ≤ a → ↑n ≤ b) ∧ (a ≤ ↑n → b ≤ ↑n)

theorem within.trans {a b c : ℝ} (h : within a b) (e : within b c) : within a c :=
  fun n => ⟨fun u => (e n).1 ((h n).1 u),fun u => (e n).2 ((h n).2 u)⟩

theorem within.fixed {a b : ℝ} (h : within a b) (e : whole a) : b = a := by
  obtain ⟨m,rfl⟩ := e
  exact le_antisymm ((h m).2 le_rfl) ((h m).1 le_rfl)

theorem within.band {a b : ℝ} (h : within a b) :
    (⌊a⌋:ℝ) ≤ b ∧ b ≤ (⌊a⌋:ℝ)+1 := by
  refine ⟨(h _).1 (Int.floor_le a),?_⟩
  rw [← Int.cast_one,← Int.cast_add]
  apply (h _).2
  simpa using (Int.lt_floor_add_one a).le

theorem within.close {a b : ℝ} (h : within a b) : |b-a| < 1 := by
  rcases (Int.floor_le a).eq_or_lt with e|e
  · rw [h.fixed ⟨_,e.symm⟩]; norm_num
  exact abs_lt.mpr ⟨by linarith [h.band.1,Int.lt_floor_add_one a],by linarith [h.band.2]⟩

theorem inside {a b : ℝ} (ha : ¬ whole a)
    (hl : (⌊a⌋:ℝ) ≤ b) (hu : b ≤ (⌊a⌋:ℝ)+1) : within a b := by
  intro m
  constructor
  · intro h
    exact le_trans (by exact_mod_cast Int.le_floor.mpr h : (m:ℝ) ≤ ⌊a⌋) hl
  · intro h
    have hm : ⌊a⌋ + 1 ≤ m := Int.floor_lt.mpr (h.lt_of_ne fun e => ha ⟨m,e⟩)
    exact le_trans hu (by exact_mod_cast hm)

def step (x y : ℝ) :=
  if 0 < y then ((⌊x⌋:ℝ)+1-x)/y else (x-(⌊x⌋:ℝ))/(-y)

theorem step_spec {x y : ℝ} (hx : ¬ whole x) (hy : y ≠ 0) :
    0 < step x y ∧ whole (x+step x y*y) ∧
    ∀ r, 0 < r → r ≤ step x y → within x (x+r*y) := by
  have hi := Int.lt_floor_add_one x
  have lo := (Int.floor_le x).lt_of_ne (fun e => hx ⟨_,e.symm⟩)
  unfold step
  split_ifs with h
  · refine ⟨div_pos (by linarith) h,⟨⌊x⌋+1,?_⟩,?_⟩
    · rw [div_mul_cancel₀ _ hy,Int.cast_add,Int.cast_one]; ring
    · intro r hr hu
      exact inside hx (by linarith [mul_pos hr h]) (by linarith [(le_div_iff₀ h).mp hu])
  · have hn := neg_pos.mpr ((le_of_not_gt h).lt_of_ne hy)
    refine ⟨div_pos (by linarith) hn,⟨⌊x⌋,?_⟩,?_⟩
    · rw [div_neg_eq_neg_div,neg_mul,div_mul_cancel₀ _ hy]; ring
    · intro r hr hu
      exact inside hx (by linarith [(le_div_iff₀ hn).mp hu]) (by linarith [mul_pos hr hn])

end Observer.PairRound
end

-- RHRoundBoth.lean

noncomputable section
namespace Observer.PairRound
open Finset
open scoped Classical
variable {X : Type} [Fintype X] [DecidableEq X]

theorem test_point (F H : Finset (Finset X)) (x : X) : {x} ∈ tests F H :=
  mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨x,mem_univ _,rfl⟩))

theorem two_families (F H : Finset (Finset X)) (hf : nested F) (hh : nested H)
    (p : X → ℝ) (hs : whole (total p univ)) :
    ∃ q : X → ℝ, (∀ x, whole (q x)) ∧ ∀ t ∈ tests F H, within (total p t) (total q t) := by
  classical
  by_cases hi : ∀ x, whole (p x)
  · exact ⟨p,hi,fun _ _ _ => ⟨id,id⟩⟩
  obtain ⟨d,⟨x,hx⟩,fix⟩ := direction p F H hf hh hs (not_forall.mp hi)
  let U := (tests F H).filter fun t => total d t ≠ 0
  have he : U.Nonempty := ⟨{x},mem_filter.mpr ⟨test_point F H _,by simpa [total]⟩⟩
  let f (t : Finset X) := step (total p t) (total d t)
  obtain ⟨s,hs',hl⟩ := exists_min_image U f he
  have spec (t : Finset X) (ht : t ∈ U) := by
    obtain ⟨ht,hz⟩ := mem_filter.mp ht
    exact step_spec (fun h => hz (fix t ht h)) hz
  let v (i : X) := p i + f s * d i
  have val (t : Finset X) : total v t = total p t + f s * total d t := by
    simp only [total,v,sum_add_distrib,mul_sum]
  have keep (t : Finset X) (ht : t ∈ tests F H) : within (total p t) (total v t) := by
    rw [val]
    by_cases hz : total d t = 0
    · rw [hz,mul_zero,add_zero]; exact fun _ => ⟨id,id⟩
    have hu : t ∈ U := mem_filter.mpr ⟨ht,hz⟩
    exact (spec t hu).2.2 _ (spec s hs').1 (hl t hu)
  have still (t : Finset X) (ht : t ∈ tests F H) (h : whole (total p t)) : whole (total v t) := by
    rwa [(keep t ht).fixed h]
  have gain : whole (total v s) := by rw [val]; exact (spec s hs').2.1
  have dec : ((tests F H).filter fun t => ¬ whole (total v t)).card <
      ((tests F H).filter fun t => ¬ whole (total p t)).card := by
    apply Finset.card_lt_card
    apply (ssubset_iff_of_subset ?_).mpr
    · obtain ⟨ht,hz⟩ := mem_filter.mp hs'
      exact ⟨s,mem_filter.mpr ⟨ht,fun h => hz (fix _ ht h)⟩,fun h => (mem_filter.mp h).2 gain⟩
    · intro t ht
      obtain ⟨ht,hz⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨ht,fun h => hz (still _ ht h)⟩
  obtain ⟨q,hq,h⟩ := two_families F H hf hh v (still _ (mem_insert_self _ _) hs)
  exact ⟨q,hq,fun t ht => (keep t ht).trans (h t ht)⟩
termination_by ((tests F H).filter fun t => ¬ whole (total p t)).card

theorem sample (F H : Finset (Finset X)) (hf : nested F) (hh : nested H)
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (N : ℕ) (hs : total p univ = N) :
    ∃ S : Finset X, S.card = N ∧ ∀ t ∈ F ∪ H, within (total p t) ↑(S ∩ t).card := by
  have hw : whole (total p univ) := ⟨N,by simp [hs]⟩
  obtain ⟨q,hq,h⟩ := two_families F H hf hh p hw
  let S := univ.filter fun x => q x = 1
  have idq (x : X) : q x = if x ∈ S then 1 else 0 := by
    have he := h _ (test_point F H x)
    simp only [total,sum_singleton] at he
    have h0 : 0 ≤ q x := by simpa using (he 0).1 (by simpa using (hp x).1)
    have h1 : q x ≤ 1 := by simpa using (he 1).2 (by simpa using (hp x).2)
    obtain ⟨m,hm⟩ := hq x
    rw [hm] at h0 h1
    have hl : 0 ≤ m := by exact_mod_cast h0
    have hu : m ≤ 1 := by exact_mod_cast h1
    rcases (show m = 0 ∨ m = 1 by omega) with rfl|rfl <;> simp [S,hm]
  have cv (t : Finset X) : total q t = ↑(S ∩ t).card := by
    unfold total
    conv_lhs => arg 2; ext x; rw [idq x]
    rw [← sum_filter,filter_mem_eq_inter,inter_comm]
    simp
  have eq := (h _ (mem_insert_self _ _)).fixed hw
  rw [cv,inter_univ,hs] at eq
  refine ⟨S,by exact_mod_cast eq,fun t ht => ?_⟩
  rw [← cv]
  exact h _ (mem_insert_of_mem (mem_union_left _ ht))

end Observer.PairRound
end

-- RHTreeSets.lean

noncomputable section
namespace Observer.Sharp
open Finset PairRound
variable {A X : Type} [DecidableEq A]

theorem binary (x v : List A) : occurs x v = 0 ∨ occurs x v = 1 := by
  unfold occurs
  split <;> simp

theorem shorter (v w x : List A) (hl : v.length ≤ w.length)
    (hv : occurs x v = 1) (hw : occurs x w = 1) :
    ∀ y, occurs y w = 1 → occurs y v = 1 := by
  simp [occurs] at hv hw ⊢
  intro y hy
  calc
    _ = (y.take w.length).take v.length := by rw [List.take_take,min_eq_left hl]
    _ = (x.take w.length).take v.length := by rw [hy,hw]
    _ = v := by rw [List.take_take,min_eq_left hl,hv]

theorem compare (v w : List A) :
    (∀ x, occurs x v = 1 → occurs x w = 1) ∨
    (∀ x, occurs x w = 1 → occurs x v = 1) ∨
    (∀ x, occurs x v = 1 → occurs x w = 0) := by
  by_cases h : ∃ x, occurs x v = 1 ∧ occurs x w = 1
  · obtain ⟨x,hv,hw⟩ := h
    rcases le_total v.length w.length with e|e
    · exact .inr (.inl (shorter v w x e hv hw))
    · exact .inl (shorter w v x e hw hv)
  exact .inr (.inr (fun x hx => (binary x w).resolve_right fun hw => h ⟨x,hx,hw⟩))

variable [Fintype X] [DecidableEq X]

def cell (W : X → List A) (v : List A) := univ.filter fun i => occurs (W i) v = 1

theorem cells (W : X → List A) (V : Finset (List A)) : nested (V.image (cell W)) := by
  intro s hs t ht
  obtain ⟨v,_,rfl⟩ := mem_image.mp hs
  obtain ⟨w,_,rfl⟩ := mem_image.mp ht
  rcases compare v w with h|h|h
  · exact .inl (fun i hi => mem_filter.mpr ⟨mem_univ _,h _ (mem_filter.mp hi).2⟩)
  · exact .inr (.inl (fun i hi => mem_filter.mpr ⟨mem_univ _,h _ (mem_filter.mp hi).2⟩))
  · right; right
    apply disjoint_left.mpr
    intro i hi hj
    have e := h (W i) (mem_filter.mp hi).2
    have e' : occurs (W i) w = 1 := (mem_filter.mp hj).2
    exact zero_ne_one (e.symm.trans e')

omit [DecidableEq X] in
theorem cell_total (p : X → ℝ) (W : X → List A) (v : List A) :
    total p (cell W v) = ∑ i, p i * occurs (W i) v := by
  rw [total,cell,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rcases binary (W i) v with h|h <;> simp [h]

theorem cell_count (S : Finset X) (W : X → List A) (v : List A) :
    ↑(S ∩ cell W v).card = ∑ i ∈ S, occurs (W i) v := by
  rw [← filter_mem_eq_inter,← sum_boole]
  refine sum_congr rfl fun i _ => ?_
  rcases binary (W i) v with h|h <;> simp [cell,h]

variable [Fintype A]
def levels (A : Type) [Fintype A] [DecidableEq A] (N : ℕ) :=
  (range (N+1)).biUnion (words A)

theorem mem_levels (v : List A) (N : ℕ) : v ∈ levels A N ↔ v.length ≤ N := by
  simp [levels,mem_biUnion,mem_words,Nat.lt_succ_iff]

end Observer.Sharp
end

-- RHViews.lean

noncomputable section
namespace Observer.Sharp
open Finset PairRound
variable {A I : Type} [DecidableEq A] [Fintype A] [Fintype I]

theorem views (μ : List A → ℝ) (hn : ∀ x, 0 ≤ μ x) (h0 : μ [] = 1)
    (hc : consistent μ) (ht : stationary μ) (N : ℕ) (hi : Fintype.card I = N) :
    ∃ W : I → List A, (∀ i, (W i).length = N+1) ∧
    ∀ v : List A, v.length ≤ N →
      within ((N:ℝ)*μ v) (∑ i, occurs (W i) v) ∧
      within ((N:ℝ)*μ v) (∑ i, occurs (W i).tail v) := by
  classical
  let B := words A (N+1)
  let Y := I × ↥B
  let L (z : Y) := z.2.val
  let R (z : Y) := (L z).tail
  let p (z : Y) := μ (L z)
  have norm : ∑ x ∈ B, μ x = 1 := by
    simpa only [List.nil_append,h0] using cylinder_total μ hc (N+1) []
  have hp (z : Y) : 0 ≤ p z ∧ p z ≤ 1 :=
    ⟨hn _,(single_le_sum (fun x _ => hn x) z.2.property).trans_eq norm⟩
  have counts (c : List A → ℝ) :
      ∑ z, p z * c (L z) = (N:ℝ) * ∑ x ∈ B, μ x * c x := by
    have eq : ∑ x : ↥B, μ x.val * c x.val = ∑ x ∈ B, μ x * c x := by
      rw [univ_eq_attach,sum_attach B (fun x => μ x * c x)]
    rw [Fintype.sum_prod_type]
    simp only [p,L,eq,sum_const,card_univ,hi,nsmul_eq_mul]
  have hs : total p univ = N := by simpa [total,norm] using counts (fun _ => 1)
  let V := levels A N
  obtain ⟨S,hS,h⟩ := sample _ _ (cells L V) (cells R V) p hp N hs
  let g : I ≃ ↥S := Fintype.equivOfCardEq (by simp [hi,hS])
  refine ⟨fun i => L (g i).val,fun i => (mem_words _ _).mp (g i).val.2.property,?_⟩
  intro v hv
  have hv' := (mem_levels v _).mpr hv
  have work (f : Y → List A) (hf : cell f v ∈ V.image (cell L) ∪ V.image (cell R))
      (hμ : ∑ z, p z * occurs (f z) v = (N:ℝ)*μ v) :
      within ((N:ℝ)*μ v) (∑ i, occurs (f (g i).val) v) := by
    have e := h _ hf
    rw [cell_total,hμ,cell_count] at e
    rw [Equiv.sum_comp g (fun z : ↥S => occurs (f z.val) v),univ_eq_attach,
      sum_attach S (fun z => occurs (f z) v)]
    exact e
  have hcut (x : List A) : occurs (x.take N) v = occurs x v := by
    simp [occurs,List.take_take,min_eq_left hv]
  have hsum : ∑ x ∈ B, μ x * occurs x v = μ v := prefix_sum μ hc _ v (by omega)
  constructor
  · apply work L (mem_union_left _ (mem_image_of_mem _ hv'))
    rw [counts (fun x => occurs x v),hsum]
  · apply work R (mem_union_right _ (mem_image_of_mem _ hv'))
    unfold R
    rw [counts (fun x => occurs x.tail v),← Rank.shifted_cut (G := N) μ hc ht (fun x => occurs x v) hcut,hsum]

end Observer.Sharp
end

-- RHReconnect.lean

noncomputable section
namespace Observer.Sharp
open Equiv Perm
variable {I : Type} [Fintype I] [DecidableEq I]

def tour (f : Perm I) := ∀ i j, f.SameCycle i j

theorem reconnect (f : Perm I) (h : tour f) (i j k : I) :
    tour (f * swap i j) ∨ tour (f * swap i j * swap i k) ∨
      tour (f * swap i j * swap j k) := by
  let g := f * swap i j
  have cover (x : I) : g.SameCycle i x ∨ g.SameCycle j x := by
    obtain ⟨n,h1,h2,rfl⟩ := SameCycle.exists_pow_eq f (h i x)
    clear h1 h2
    induction n with
    | zero => left; simpa using SameCycle.refl g i
    | succ n ih =>
      rw [pow_succ',Perm.mul_apply]
      by_cases e : (f^n) i = i
      · right; rw [e]; simpa [g] using (SameCycle.refl g j).apply_right
      by_cases e' : (f^n) i = j
      · left; rw [e']; simpa [g] using (SameCycle.refl g i).apply_right
      rw [show f ((f^n) i) = g ((f^n) i) from (congrArg f (swap_apply_of_ne_of_ne e e')).symm]
      exact ih.imp (fun t => t.apply_right) (fun t => t.apply_right)
  have full (r : Perm I) (e : r.SameCycle i j)
      (sub : ∀ x y, g.SameCycle x y → r.SameCycle x y) : tour r := by
    have all (x) : r.SameCycle i x :=
      (cover x).elim (sub i x) (fun t => e.trans (sub j x t))
    exact fun x y => (all x).symm.trans (all y)
  by_cases hij : g.SameCycle i j
  · exact .inl (full g hij fun _ _ => id)
  right
  rcases cover k with hik|hjk
  · obtain ⟨e,sub⟩ := cycle_join g (show ¬g.SameCycle j k from
      fun h' => hij (hik.trans h'.symm))
    exact .inr (full _ ((sub _ _ hik).trans e.symm) sub)
  · obtain ⟨e,sub⟩ := cycle_join g (show ¬g.SameCycle i k from
      fun h' => hij (h'.trans hjk.symm))
    exact .inl (full _ (e.trans (sub _ _ hjk).symm) sub)

end Observer.Sharp
end

-- RHImprove.lean

noncomputable section
namespace Observer.Sharp
open Finset Equiv Perm
variable {I A : Type} [DecidableEq A] (W : I → List A) (f : Perm I) (v : List A)

def enter (i : I) := occurs (W i).tail v = 0 ∧ occurs (W (f i)) v = 1
def leave (i : I) := occurs (W i).tail v = 1 ∧ occurs (W (f i)) v = 0
def cross (i : I) := leave W f v i ∨ enter W f v i

variable [Fintype I] [DecidableEq I]

theorem improve (hf : tour f) (i j k : I) (hi : leave W f v i) (hj : enter W f v j)
    (hk : cross W f v k) (ki : k ≠ i) (kj : k ≠ j) :
    ∃ g : Perm I, tour g ∧ (∀ x, g x = f x ∨ cross W f v x) ∧
    ∃ x, cross W f v x ∧ occurs (W x).tail v = 1 ∧ occurs (W (g x)) v = 1 := by
  have ij : i ≠ j := by
    rintro rfl
    exact one_ne_zero (hi.1.symm.trans hj.1)
  have outside (x : I) (h : ¬cross W f v x) : x ≠ i ∧ x ≠ j ∧ x ≠ k :=
    ⟨fun e => h (e.symm ▸ Or.inl hi),fun e => h (e.symm ▸ Or.inr hj),fun e => h (e.symm ▸ hk)⟩
  rcases reconnect f hf i j k with h|h|h
  · refine ⟨_,h,?_,i,Or.inl hi,hi.1,by simpa using hj.2⟩
    intro x
    apply or_iff_not_imp_right.mpr
    intro hx
    obtain ⟨a,b,_⟩ := outside x hx
    simp [swap_apply_of_ne_of_ne a b]
  · refine ⟨_,h,?_,?_⟩
    · intro x
      apply or_iff_not_imp_right.mpr
      intro hx
      obtain ⟨a,b,c⟩ := outside x hx
      simp [swap_apply_of_ne_of_ne a b,swap_apply_of_ne_of_ne a c]
    · rcases hk with hk|hk
      · exact ⟨k,Or.inl hk,hk.1,by simpa using hj.2⟩
      · exact ⟨i,Or.inl hi,hi.1,by simpa [swap_apply_of_ne_of_ne ki kj] using hk.2⟩
  · refine ⟨_,h,?_,i,Or.inl hi,hi.1,by simpa [swap_apply_of_ne_of_ne ij ki.symm] using hj.2⟩
    intro x
    apply or_iff_not_imp_right.mpr
    intro hx
    obtain ⟨a,b,c⟩ := outside x hx
    simp [swap_apply_of_ne_of_ne a b,swap_apply_of_ne_of_ne b c]

end Observer.Sharp
end

-- RHScore.lean

noncomputable section
namespace Observer.Sharp
open Finset Equiv
variable {I A : Type} [DecidableEq A] [Fintype I] (W : I → List A)
  (f g : Perm I) (v : List A)

def credit (i : I) := occurs (W i).tail v * occurs (W (f i)) v

def score := ∑ i, credit W f v i

omit [Fintype I] in
theorem base_zero (i : I) (h : cross W f v i) :
    credit W f v i = 0 := by
  rcases h with h|h
  · simp [credit,h.2]
  · simp [credit,h.1]

theorem weak (hc : ∀ i, g i = f i ∨ cross W f v i) (w : List A) :
    score W f w ≤ score W g w := by
  have low (u : ∀ x, occurs x v = 0 → occurs x w = 0) :
      score W f w ≤ score W g w := by
    apply sum_le_sum
    intro i _
    unfold credit
    rcases hc i with e|e|e
    · rw [e]
    · rw [u _ e.2,mul_zero]
      rcases binary (W i).tail w with a|a <;> rcases binary (W (g i)) w with b|b <;> simp [a,b]
    · rw [u _ e.1,zero_mul,zero_mul]
  rcases compare v w with h|h|h
  · have aux : ∑ i, (credit W f w i - occurs (W (f i)) w) ≤
        ∑ i, (credit W g w i - occurs (W (g i)) w) := by
      apply sum_le_sum
      intro i _
      unfold credit
      rcases hc i with e|e|e
      · rw [e]
      · simp [h _ e.1]
      · rw [h _ e.2]
        rcases binary (W i).tail w with a|a <;>
          rcases binary (W (g i)) w with b|b <;> norm_num [a,b]
    rw [sum_sub_distrib,sum_sub_distrib,Equiv.sum_comp f (fun i => occurs (W i) w),
      Equiv.sum_comp g (fun i => occurs (W i) w)] at aux
    exact (sub_le_sub_iff_right _).mp aux
  · exact low (fun x e => (binary x w).resolve_right fun a => zero_ne_one (e.symm.trans (h x a)))
  · apply sum_le_sum
    intro i _
    unfold credit
    rcases hc i with e|e|e
    · rw [e]
    · rw [h _ e.1,zero_mul,zero_mul]
    · rw [h _ e.2,mul_zero]
      rcases binary (W i).tail w with a|a <;> rcases binary (W (g i)) w with b|b <;> simp [a,b]

theorem strong (hc : ∀ i, g i = f i ∨ cross W f v i) (x : I)
    (hx : cross W f v x) (ha : occurs (W x).tail v = 1) (hb : occurs (W (g x)) v = 1) :
    score W f v < score W g v := by
  apply sum_lt_sum
  · intro i _
    rcases hc i with e|e
    · simp [credit,e]
    · rw [base_zero W f v i e]
      rcases binary (W i).tail v with a|a <;>
        rcases binary (W (g i)) v with b|b <;> simp [credit,a,b]
  · exact ⟨x,mem_univ _,by rw [base_zero W f v x hx]; simp [credit,ha,hb]⟩

theorem best (start : Perm I) (hs : tour start) (V : Finset (List A)) :
    ∃ r : Perm I, tour r ∧ ∀ u ∈ V, ∀ i j k, leave W r u i → enter W r u j →
      cross W r u k → k = i ∨ k = j := by
  classical
  let cand := univ.filter (tour (I := I))
  obtain ⟨r,hr,hm⟩ := exists_max_image cand (fun r => ∑ u ∈ V, score W r u)
    ⟨start,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  have ht := (mem_filter.mp hr).2
  refine ⟨r,ht,?_⟩
  intro u hu i j k hi hj hk
  by_contra! h
  obtain ⟨s,hs,hc,x,hx,ha,hb⟩ := improve W r u ht i j k hi hj hk h.1 h.2
  exact not_lt_of_ge (hm s (mem_filter.mpr ⟨mem_univ _,hs⟩))
    (sum_lt_sum (fun w _ => weak W r s u hc w) ⟨u,hu,strong W r s u hc x hx ha hb⟩)

end Observer.Sharp
end

-- RHExcess.lean

noncomputable section
namespace Observer.Sharp
open Finset PairRound Equiv
variable {I A : Type} [Fintype I]

def excess (X Y : I → ℝ) := ∑ i, max (X i - Y i) 0

theorem one_way (X Y : I → ℝ) (x : ℝ)
    (hx : ∀ i, X i = 0 ∨ X i = 1) (hy : ∀ i, Y i = 0 ∨ Y i = 1)
    (px : within x (∑ i, X i)) (py : within x (∑ i, Y i))
    (hu : ∀ i j k, X i = 1 ∧ Y i = 0 → X j = 0 ∧ Y j = 1 →
      X k = 1 ∧ Y k = 0 → k = i ∨ k = j) : excess X Y ≤ 1 := by
  classical
  have zero (i : I) (h : ¬(X i = 1 ∧ Y i = 0)) : max (X i - Y i) 0 = 0 := by
    rcases hx i with a|a <;> rcases hy i with b|b <;> norm_num [a,b] at h ⊢
  by_cases hi : ∃ i, X i = 1 ∧ Y i = 0
  · obtain ⟨i,hi⟩ := hi
    by_cases hj : ∃ j, X j = 0 ∧ Y j = 1
    · obtain ⟨j,hj⟩ := hj
      unfold excess
      rw [sum_eq_single i]
      · simp [hi.1,hi.2]
      · intro k _ hne
        apply zero
        intro hk
        have hkj := (hu i j k hi hj hk).resolve_left hne
        exact one_ne_zero (hk.1.symm.trans (hkj.symm ▸ hj.1))
      · simp
    · have eq (i) (_ : i ∈ univ) : max (X i - Y i) 0 = X i - Y i := by
        have hn : ¬(X i = 0 ∧ Y i = 1) := fun t => hj ⟨i,t⟩
        rcases hx i with a|a <;> rcases hy i with b|b <;> norm_num [a,b] at hn ⊢
      rw [excess,sum_congr rfl eq,sum_sub_distrib]
      linarith only [px.band.2,py.band.1]
  · rw [excess,sum_eq_zero fun i _ => zero i (fun h => hi ⟨i,h⟩)]
    exact zero_le_one

variable [DecidableEq A] [Fintype A]
theorem matched (μ : List A → ℝ) (hn : ∀ x, 0 ≤ μ x) (h0 : μ [] = 1)
    (hc : consistent μ) (ht : stationary μ) (N : ℕ) (hi : Fintype.card I = N)
    (start : Perm I) (hs : tour start) :
    ∃ f : Perm I, tour f ∧ ∃ W : I → List A, (∀ i, (W i).length = N+1) ∧
    ∀ v : List A, v.length ≤ N →
      |(∑ i, occurs (W i) v) - (N:ℝ)*μ v| < 1 ∧
      excess (fun i => occurs (W i).tail v) (fun i => occurs (W (f i)) v) ≤ 1 ∧
      excess (fun i => occurs (W (f i)) v) (fun i => occurs (W i).tail v) ≤ 1 := by
  obtain ⟨W,hW,h⟩ := views μ hn h0 hc ht N hi
  obtain ⟨f,hf,hbest⟩ := best W start hs (levels A N)
  refine ⟨f,hf,W,hW,?_⟩
  intro v hv
  obtain ⟨hp,hq⟩ := h v hv
  have hr : within ((N:ℝ)*μ v) (∑ i, occurs (W (f i)) v) := by
    rw [Equiv.sum_comp f (fun i => occurs (W i) v)]; exact hp
  have e := hbest v ((mem_levels _ _).mpr hv)
  exact ⟨hp.close,one_way _ _ _ (fun i => binary _ _) (fun i => binary _ _) hq hr
    (fun i j k a b c => e i j k a b (.inl c)),
    one_way _ _ _ (fun i => binary _ _) (fun i => binary _ _) hr hq
    (fun i j k a b c => (e j i k b.symm a.symm (.inr c.symm)).symm)⟩

end Observer.Sharp
end

-- RHReadSharp.lean

noncomputable section
namespace Observer.Sharp
open Finset Equiv
variable {I A : Type} [Fintype I] [DecidableEq A]

theorem split_excess (X Y Z : I → ℝ) (a : I → A) (b : A) :
    excess (fun i => if a i = b then X i else 0) (fun i => if a i = b then Z i else 0)
    ≤ excess X Y + excess Y Z := by
  unfold excess
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h0 := le_max_right (X i-Y i) 0
  have h1 := le_max_right (Y i-Z i) 0
  dsimp only
  split
  · apply max_le
    · linarith only [le_max_left (X i-Y i) 0,le_max_left (Y i-Z i) 0]
    · exact add_nonneg h0 h1
  · simpa using add_nonneg h0 h1

theorem rotated (f : Perm I) (X Y : I → ℝ) :
    excess (fun i => X (f i)) (fun i => Y (f i)) = excess X Y :=
  Equiv.sum_comp f (fun i => max (X i - Y i) 0)

theorem read_ring (f : Perm I) (a : I → A) (W : I → List A) (N : ℕ)
    (ha : ∀ i, W i = a i :: (W i).tail)
    (hm : ∀ v : List A, v.length ≤ N →
      excess (fun i => occurs (W i).tail v) (fun i => occurs (W (f i)) v) ≤ 1 ∧
      excess (fun i => occurs (W (f i)) v) (fun i => occurs (W i).tail v) ≤ 1)
    (v : List A) (hv : v.length ≤ N) :
    excess (hit f a v) (fun i => occurs (W i) v) ≤ ↑(v.length-1:ℕ) ∧
    excess (fun i => occurs (W i) v) (hit f a v) ≤ ↑(v.length-1:ℕ) := by
  induction v with
  | nil => simp [excess,hit,occurs]
  | cons b v ih =>
    have eq (i) : occurs (W i) (b::v) =
        if a i=b then occurs (W i).tail v else 0 := by
      conv_lhs => rw [ha i,occurs_cons]
    by_cases h : v = []
    · subst v
      have empty (y : List A) : occurs y [] = 1 := by simp [occurs]
      simp [excess,eq,hit,empty]
    have hv' : v.length ≤ N := by simp at hv; omega
    have hl := List.length_pos_of_ne_nil h
    have e1 := rotated f (hit f a v) (fun i => occurs (W i) v)
    have e2 := rotated f (fun i => occurs (W i) v) (hit f a v)
    simp only [List.length_cons,show v.length+1-1 = v.length-1+1 by omega,
      Nat.cast_add,Nat.cast_one,eq,hit]
    constructor
    · exact (split_excess _ (fun i => occurs (W (f i)) v) _ a b).trans
        (add_le_add (e1.trans_le (ih hv').1) (hm v hv').2)
    · rw [add_comm]
      exact (split_excess _ (fun i => occurs (W (f i)) v) _ a b).trans
        (add_le_add (hm v hv').1 (e2.trans_le (ih hv').2))

theorem discrepancy (X Y : I → ℝ) (b : ℝ) (h : excess X Y ≤ b) (k : excess Y X ≤ b) :
    |(∑ i, X i) - ∑ i, Y i| ≤ b := by
  have aux (U V : I → ℝ) : (∑ i, U i) - ∑ i, V i ≤ excess U V := by
    rw [← sum_sub_distrib]
    exact sum_le_sum (fun _ _ => le_max_left _ _)
  exact abs_le.mpr ⟨by linarith only [(aux Y X).trans k],(aux X Y).trans h⟩

end Observer.Sharp
end

-- RHSharp.lean

noncomputable section
namespace Observer
open Finset
variable {A : Type} [Fintype A] [DecidableEq A] {G N : ℕ} {δ : ℝ}

theorem sharp_counts (μ : List A → ℝ) (hn : ∀ x, 0 ≤ μ x) (h0 : μ [] = 1)
    (hc : consistent μ) (ht : stationary μ) (hN : 0 < N) :
    ∃ C : Circle A, C.size = N ∧ ∀ v : List A, v ≠ [] →
      |(N:ℝ)*C.mass v - N*μ v| < v.length := by
  cases N with
  | zero => omega
  | succ n =>
    exact upper (n+1) (loop n) (loop_cyclic n) (by simp)
where
  upper {I : Type} [Fintype I] [Nonempty I] (N : ℕ) (start : Equiv.Perm I)
      (htour : Sharp.tour start) (hi : Fintype.card I = N) :
      ∃ C : Circle A, C.size = N ∧ ∀ v : List A, v ≠ [] →
        |(N:ℝ)*C.mass v - N*μ v| < v.length := by
    obtain ⟨σ,cy,W,hw,err⟩ := Sharp.matched μ hn h0 hc ht N hi start htour
    have first (i) : ∃ a, W i = a :: (W i).tail := by
      have hl := hw i
      cases e : W i with
      | nil => simp [e] at hl
      | cons a v => exact ⟨a,rfl⟩
    choose a ha using first
    let C : Circle A := ⟨I,inferInstance,inferInstance,σ,cy,a⟩
    have hs : C.size = N := hi
    refine ⟨C,hs,?_⟩
    intro v hne
    by_cases hv : v.length ≤ N
    · have h := Sharp.read_ring σ a W N ha (fun w hw' => (err w hw').2) v hv
      have e : (N:ℝ)*C.mass v = ∑ i, hit σ a v i := by
        have hh := C.total v
        rw [hs] at hh
        exact hh
      rw [e]
      apply lt_of_le_of_lt (abs_sub_le _ (∑ i, occurs (W i) v) _)
      have hl := List.length_pos_of_ne_nil hne
      have eq : (↑(v.length-1:ℕ):ℝ)+1 = ↑v.length := by
        exact_mod_cast Nat.sub_add_cancel hl
      exact (add_lt_add_of_le_of_lt (Sharp.discrepancy _ _ _ h.1 h.2) (err v hv).1).trans_eq eq
    · have norm : ∑ x ∈ words A v.length, μ x = 1 := by
        simpa only [List.nil_append,h0] using cylinder_total μ hc v.length []
      have hu : μ v ≤ 1 := (single_le_sum (f:=μ) (fun x _ => hn x)
        ((mem_words v.length v).mpr rfl)).trans_eq norm
      have h : |C.mass v-μ v| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith only [C.nonneg v,C.bound v,hn v,hu]
      rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N)]
      exact (mul_le_of_le_one_right (Nat.cast_nonneg _) h).trans_lt
        (Nat.cast_lt.mpr (lt_of_not_ge hv))

theorem stationary_sharp_length (μ : List A → ℝ) (hn : ∀ x, 0 ≤ μ x) (h0 : μ [] = 1)
    (hc : consistent μ) (ht : stationary μ) (hd : 0 < δ)
    (hg : 0 < G) (hN : (G:ℝ)/δ ≤ N) :
    ∃ C : Circle A, C.size = N ∧ ∀ v : List A, v.length ≤ G → |C.mass v - μ v| < δ := by
  have hp : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hN
  obtain ⟨C,hs,h⟩ := sharp_counts μ hn h0 hc ht (Nat.cast_pos.mp hp)
  refine ⟨C,hs,?_⟩
  intro v hv
  by_cases hne : v = []
  · simpa [hne,C.root,h0] using hd
  have e := h v hne
  rw [← mul_sub,abs_mul,abs_of_pos hp] at e
  apply lt_of_mul_lt_mul_left _ hp.le
  exact e.trans_le ((Nat.cast_le.mpr hv).trans ((div_le_iff₀ hd).mp hN))

end Observer
end

-- RHConstantLaw.lean

noncomputable section
namespace Observer.Sharp
open Finset
variable {A : Type} [Fintype A] [DecidableEq A] {G : ℕ}

def repeatMass (a : A) := wordMass (fun i => if i = a then 1 else 0)
def constantLaw (w : List A) := (∑ a, repeatMass a w) / Fintype.card A

theorem constant_law [Nonempty A] :
    (∀ w : List A, 0 ≤ constantLaw w) ∧ constantLaw ([] : List A) = 1 ∧
    consistent (constantLaw (A := A)) ∧ stationary (constantLaw (A := A)) := by
  have nn (a : A) (w : List A) : 0 ≤ repeatMass a w := by
    induction w with
    | nil => simp [repeatMass,wordMass]
    | cons i w ih =>
      unfold repeatMass at *
      rw [wordMass]
      split <;> simp [ih]
  refine ⟨fun w => div_nonneg (sum_nonneg fun _ _ => nn _ w) (Nat.cast_nonneg _),?_,?_,?_⟩
  · have hd : (Fintype.card A:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [constantLaw,repeatMass,wordMass,hd]
  · intro w
    unfold constantLaw
    rw [← sum_div,sum_comm]
    simp [repeatMass,wordMass_append,wordMass,← mul_sum]
  · intro w
    unfold constantLaw
    rw [← sum_div,sum_comm]
    simp [repeatMass,wordMass,← sum_mul]

theorem constant_pure (a : A) (hg : 0 < G) :
    constantLaw (List.replicate G a) = 1 / (Fintype.card A:ℝ) := by
  have same (k : ℕ) : repeatMass a (List.replicate k a) = 1 := by
    induction k with
    | zero => simp [repeatMass,wordMass]
    | succ k ih => simp [List.replicate_succ,repeatMass,wordMass] at ih ⊢; exact ih
  have diff (b : A) (_ : b ∈ univ) (h : b ≠ a) : repeatMass b (List.replicate G a) = 0 := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
    simp [repeatMass,List.replicate_succ,wordMass,h.symm]
  rw [constantLaw,sum_eq_single a diff (by simp),same]

theorem missing [Nontrivial A] (C : Circle A) (hg : 0 < G)
    (hs : C.size < Fintype.card A * G) : ∃ a, C.mass (List.replicate G a) = 0 := by
  by_contra! h
  have pos (a : A) := (C.nonneg (List.replicate G a)).lt_of_ne (h a).symm
  have cost (a : A) (_ : a ∈ univ) : (G:ℝ) ≤ C.size * C.mass [a] := by
    obtain ⟨s,he⟩ := start_of_mass C _ (pos a)
    obtain ⟨b,hb⟩ := exists_ne a
    obtain ⟨u,hu⟩ := start_of_mass C _ (pos b)
    have hu' : C.letter u ≠ a := by
      intro hh
      obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
      simp [hl,List.replicate_succ,hit,hh,hb.symm] at hu
    have hl := run_loss C a u hu' G hg s he
    have hg' : (↑(G-1:ℕ):ℝ) + 1 = G := by exact_mod_cast Nat.sub_add_cancel hg
    linarith only [hl,hg',C.quantum _ (pos a)]
  have tot : ∑ a, C.mass [a] = 1 := by simpa only [C.root] using C.shifts []
  have e := sum_le_sum cost
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum,tot,mul_one] at e
  exact (not_le_of_gt hs) (by exact_mod_cast e)

end Observer.Sharp
end

-- RHSharpLower.lean

noncomputable section
namespace Observer
open Sharp

theorem sharp_lower {d G : ℕ} (hd : 2 ≤ d) (hg : 0 < G) :
    0 < d*G-1 ∧ ∀ C : Circle (Fin d), C.size = d*G-1 →
      ∃ v : List (Fin d), v.length = G ∧
        |(C.size:ℝ)*C.mass v - C.size*constantLaw v| = (G:ℝ)-1/d := by
  have hp : 2 ≤ d*G := le_trans hd (Nat.le_mul_of_pos_right d hg)
  refine ⟨by omega,?_⟩
  intro C hs
  haveI : Nontrivial (Fin d) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by
    intro e
    have := congrArg Fin.val e
    contradiction⟩⟩
  obtain ⟨a,ha⟩ := missing C hg (by rw [Fintype.card_fin]; omega)
  refine ⟨List.replicate G a,List.length_replicate ..,?_⟩
  rw [ha,constant_pure a hg,Fintype.card_fin,mul_zero,zero_sub,abs_neg,abs_of_nonneg (by positivity),
    hs,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_one]
  have h : (d:ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  field_simp
  ring

theorem sharp_supremum {G : ℕ} (hg : 0 < G) (b : ℝ) (hb : b < G) :
    ∃ d N : ℕ, 2 ≤ d ∧ 0 < N ∧ ∃ μ : List (Fin d) → ℝ,
      (∀ w, 0 ≤ μ w) ∧ μ [] = 1 ∧ consistent μ ∧ stationary μ ∧
      ∀ C : Circle (Fin d), C.size = N → ∃ v : List (Fin d), v.length = G ∧
        b < |(N:ℝ)*C.mass v - N*μ v| := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/((G:ℝ)-b))
  let d := n+2
  have hd : 2 ≤ d := by omega
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨hnn,h0,hc,ht⟩ := constant_law (A := Fin d)
  obtain ⟨hp,h⟩ := sharp_lower hd hg
  refine ⟨d,d*G-1,hd,hp,constantLaw,hnn,h0,hc,ht,?_⟩
  intro C hs
  obtain ⟨w,hw,he⟩ := h C hs
  refine ⟨w,hw,?_⟩
  rw [← hs,he]
  have hn' := (div_lt_iff₀ (sub_pos.mpr hb)).mp hn
  have e : 1/(d:ℝ) < G-b := by
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < d)]
    unfold d
    push_cast
    linarith
  linarith

theorem binary_coefficient (c b : ℝ) (hc : c < 1) :
    ∃ G N : ℕ, 0 < G ∧ 0 < N ∧ ∃ μ : List (Fin 2) → ℝ,
      (∀ w, 0 ≤ μ w) ∧ μ [] = 1 ∧ consistent μ ∧ stationary μ ∧
      ∀ C : Circle (Fin 2), C.size = N → ∃ v : List (Fin 2), v.length = G ∧
        c * (↑(G-1:ℕ):ℝ) + b < |(N:ℝ)*C.mass v - N*μ v| := by
  obtain ⟨n,hn⟩ := exists_nat_gt (b/(1-c))
  obtain ⟨hp,h⟩ := sharp_lower (d := 2) (G := n+1) le_rfl (by omega)
  obtain ⟨hnn,h0,hcons,ht⟩ := constant_law (A := Fin 2)
  refine ⟨n+1,2*(n+1)-1,by omega,hp,constantLaw,hnn,h0,hcons,ht,?_⟩
  intro C hs
  obtain ⟨v,hv,he⟩ := h C hs
  refine ⟨v,hv,?_⟩
  rw [← hs,he,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  linarith only [(div_lt_iff₀ (sub_pos.mpr hc)).mp hn]

end Observer
end

-- RHSharpWindow.lean

noncomputable section
namespace Observer

theorem sharp_window {G N : ℕ} {δ : ℝ} (hg : 0 < G) (hd : 0 < δ) (hh : δ < 1/2) :
    ((G:ℝ)/δ ≤ N → adequate G N δ) ∧
    (adequate G N δ → (↑(G-1:ℕ):ℝ)/δ < N) := by
  constructor
  · intro h A _ _ μ hn h0 hc ht
    exact stationary_sharp_length μ hn h0 hc ht hd hg h
  · intro h
    obtain ⟨hn,h0,hc,ht⟩ := twoConstants_law
    obtain ⟨C,rfl,hC⟩ := h Bool twoConstants hn h0 hc ht
    exact stationary_linear_lower C hg hd hh hC

/-- Even for a binary alphabet no strictly smaller coefficient works for
all windows. The accuracy can be fixed beforehand. -/
theorem sharp_window_coefficient {δ c : ℝ} (hd : 0 < δ) (hh : δ < 1/2) (hc : c < 1)
    (K : ℕ) :
    ∃ G : ℕ, K < G ∧ ∀ C : Circle Bool,
      (∀ v : List Bool, v.length ≤ G → |C.mass v - twoConstants v| < δ) →
      c * G / δ < C.size := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(1-c))
  let G := n+K+1
  refine ⟨G,by omega,?_⟩
  intro C h
  apply lt_trans _ (stationary_linear_lower C (by omega : 0 < G) hd hh h)
  rw [div_lt_div_iff_of_pos_right hd]
  have hn' := (div_lt_iff₀ (sub_pos.mpr hc)).mp hn
  have hK := mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (sub_pos.mpr hc).le
  unfold G
  rw [Nat.add_sub_cancel]
  push_cast
  linarith

end Observer
end

-- RHBinaryRound.lean

noncomputable section
namespace Observer.PairRound
open Finset
open scoped Classical
variable {X : Type} [Fintype X] [DecidableEq X]

theorem segment (x : ℝ) (m : ℤ) :
    ∃ a : ℝ, ∀ y : ℝ, within x y → |y-m| = a*(y-m) := by
  rcases le_total (m:ℝ) x with e|e
  · exact ⟨1,fun y h => by rw [one_mul,abs_of_nonneg (sub_nonneg.mpr ((h m).1 e))]⟩
  exact ⟨-1,fun y h => by rw [neg_one_mul,abs_of_nonpos (sub_nonpos.mpr ((h m).2 e))]⟩

theorem directed (p : X → ℝ) (F H : Finset (Finset X)) (hf : nested F) (hh : nested H)
    (hs : whole (total p univ)) (hn : ∃ x, ¬ whole (p x)) (A B : Finset X) (a b : ℝ) :
    ∃ d : X → ℝ, (∃ x, d x ≠ 0) ∧
      (∀ t ∈ tests F H, whole (total p t) → total d t = 0) ∧ a*total d A + b*total d B ≤ 0 := by
  obtain ⟨d,⟨x,hx⟩,fix⟩ := direction p F H hf hh hs hn
  rcases le_total (a*total d A + b*total d B) 0 with e|e
  · exact ⟨d,⟨x,hx⟩,fix,e⟩
  have rev (t) : total (-d) t = -total d t := by simp [total,sum_neg_distrib]
  exact ⟨-d,⟨x,by simp [hx]⟩,fun t ht h => by rw [rev,fix _ ht h,neg_zero],
    by rw [rev,rev]; linarith only [e]⟩

theorem two_targets (F H : Finset (Finset X)) (hf : nested F) (hh : nested H)
    (A B : Finset X) (hA : A ∈ tests F H) (hB : B ∈ tests F H) (m n : ℤ)
    (p : X → ℝ) (hs : whole (total p univ)) (hloss : |total p A-m| + |total p B-n| < 1) :
    ∃ q : X → ℝ, (∀ x, whole (q x)) ∧ |total q A-m| + |total q B-n| < 1 ∧ ∀ t ∈ tests F H, within (total p t) (total q t) := by
  classical
  by_cases hi : ∀ x, whole (p x)
  · exact ⟨p,hi,hloss,fun _ _ _ => ⟨id,id⟩⟩
  obtain ⟨a,ha⟩ := segment (total p A) m
  obtain ⟨b,hb⟩ := segment (total p B) n
  obtain ⟨d,⟨x,hx⟩,fix,down⟩ := directed p F H hf hh hs (not_forall.mp hi) A B a b
  let U := (tests F H).filter fun t => total d t ≠ 0
  have he : U.Nonempty := ⟨{x},mem_filter.mpr ⟨test_point F H _,by simpa [total]⟩⟩
  let f (t : Finset X) := step (total p t) (total d t)
  obtain ⟨s,hs',hl⟩ := exists_min_image U f he
  have spec (t : Finset X) (ht : t ∈ U) := by
    obtain ⟨ht,hz⟩ := mem_filter.mp ht
    exact step_spec (fun h => hz (fix t ht h)) hz
  let v (i : X) := p i + f s * d i
  have val (t : Finset X) : total v t = total p t + f s * total d t := by
    simp only [total,v,sum_add_distrib,mul_sum]
  have keep (t : Finset X) (ht : t ∈ tests F H) : within (total p t) (total v t) := by
    rw [val]
    by_cases hz : total d t = 0
    · rw [hz,mul_zero,add_zero]; exact fun _ => ⟨id,id⟩
    have hu : t ∈ U := mem_filter.mpr ⟨ht,hz⟩
    exact (spec t hu).2.2 _ (spec s hs').1 (hl t hu)
  have still (t : Finset X) (ht : t ∈ tests F H) (h : whole (total p t)) : whole (total v t) := by
    rwa [(keep t ht).fixed h]
  have gain : whole (total v s) := by rw [val]; exact (spec s hs').2.1
  have dec : ((tests F H).filter fun t => ¬ whole (total v t)).card <
      ((tests F H).filter fun t => ¬ whole (total p t)).card := by
    apply Finset.card_lt_card
    apply (ssubset_iff_of_subset ?_).mpr
    · obtain ⟨ht,hz⟩ := mem_filter.mp hs'
      exact ⟨s,mem_filter.mpr ⟨ht,fun h => hz (fix _ ht h)⟩,fun h => (mem_filter.mp h).2 gain⟩
    · intro t ht
      obtain ⟨ht,hz⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨ht,fun h => hz (still _ ht h)⟩
  have near : |total v A-m| + |total v B-n| < 1 := by
    rw [ha _ (keep A hA),hb _ (keep B hB),val,val]
    rw [ha _ (fun _ => ⟨id,id⟩),hb _ (fun _ => ⟨id,id⟩)] at hloss
    have e : 0 < f s := (spec s hs').1
    linarith only [mul_nonpos_of_nonneg_of_nonpos e.le down,hloss]
  obtain ⟨q,hq,hg,h⟩ := two_targets F H hf hh A B hA hB m n v (still _ (mem_insert_self _ _) hs) near
  exact ⟨q,hq,hg,fun t ht => (keep t ht).trans (h t ht)⟩
termination_by ((tests F H).filter fun t => ¬ whole (total p t)).card

theorem pinned (F H : Finset (Finset X)) (hf : nested F) (hh : nested H)
    (A B : Finset X) (hA : A ∈ F ∪ H) (hB : B ∈ F ∪ H) (m n : ℤ)
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (N : ℕ) (hs : total p univ = N)
    (hloss : |total p A-m| + |total p B-n| < 1) :
    ∃ S : Finset X, (↑(S ∩ A).card : ℝ) = m ∧ (↑(S ∩ B).card : ℝ) = n ∧
    ∀ t ∈ F ∪ H, within (total p t) ↑(S ∩ t).card := by
  have hw : whole (total p univ) := ⟨N,by simp [hs]⟩
  have mem (t) (ht : t ∈ F ∪ H) : t ∈ tests F H :=
    mem_insert_of_mem (mem_union_left _ ht)
  obtain ⟨q,hq,hg,h⟩ := two_targets F H hf hh A B (mem A hA) (mem B hB) m n p hw hloss
  let S := univ.filter fun x => q x = 1
  have idq (x : X) : q x = if x ∈ S then 1 else 0 := by
    have he := h _ (test_point F H x)
    simp only [total,sum_singleton] at he
    have h0 : 0 ≤ q x := by simpa using (he 0).1 (by simpa using (hp x).1)
    have h1 : q x ≤ 1 := by simpa using (he 1).2 (by simpa using (hp x).2)
    obtain ⟨m,hm⟩ := hq x
    rw [hm] at h0 h1
    have hl : 0 ≤ m := by exact_mod_cast h0
    have hu : m ≤ 1 := by exact_mod_cast h1
    rcases (show m = 0 ∨ m = 1 by omega) with rfl|rfl <;> simp [S,hm]
  have cv (t : Finset X) : total q t = ↑(S ∩ t).card := by
    unfold total
    conv_lhs => arg 2; ext x; rw [idq x]
    rw [← sum_filter,filter_mem_eq_inter,inter_comm]
    simp
  rw [cv,cv] at hg
  have int (r : ℕ) (k : ℤ) (hk : |(r:ℝ)-k| < 1) : (r:ℝ) = k := by
    obtain ⟨lo,hi⟩ := abs_lt.mp hk
    have hlo : -1 < (r:ℤ)-k := by exact_mod_cast lo
    have hhi : (r:ℤ)-k < 1 := by exact_mod_cast hi
    exact_mod_cast (show (r:ℤ) = k by omega)
  refine ⟨S,int _ _ (by linarith only [hg,abs_nonneg ((↑(S ∩ B).card:ℝ)-n)]),
    int _ _ (by linarith only [hg,abs_nonneg ((↑(S ∩ A).card:ℝ)-m)]),fun t ht => ?_⟩
  rw [← cv]
  exact h _ (mem_insert_of_mem (mem_union_left _ ht))

end Observer.PairRound
end

-- RHBinaryPool.lean

noncomputable section
namespace Observer.Bits
open Finset Sharp
variable {X : Type} [Fintype X] [DecidableEq X]

def pool (L : X → List Bool) (S : Bool → Finset X) :=
  univ.filter fun i => ∃ b, i ∈ S b ∧ occurs (L i).tail [b] = 1

theorem subdivide (w : List Bool) (hw : 2 ≤ w.length) :
    ∃ a b z, w = a::b::z := by
  rcases w with _|⟨a,_|⟨b,z⟩⟩
  · simp at hw
  · simp at hw
  · exact ⟨_,_,_,rfl⟩

theorem partition (L : X → List Bool) (hl : ∀ i, 2 ≤ (L i).length) (S : Finset X) :
    (S.card:ℝ) = ↑(S ∩ cell (fun i => (L i).tail) [true]).card +
      ↑(S ∩ cell (fun i => (L i).tail) [false]).card := by
  rw [cell_count,cell_count,← sum_add_distrib]
  have h (i : X) (_ : i ∈ S) :
      occurs (L i).tail [true] + occurs (L i).tail [false] = 1 := by
    obtain ⟨a,b,z,e⟩ := subdivide _ (hl i)
    cases b <;> simp [e,occurs]
  rw [sum_congr rfl h]; simp

theorem restrict_cell (L : X → List Bool) (S : Bool → Finset X)
    (W : X → List Bool) (v : List Bool) (b : Bool)
    (hb : ∀ i, occurs (W i) v = 1 → occurs (L i).tail [b] = 1) :
    pool L S ∩ cell W v = S b ∩ cell W v := by
  ext i
  simp only [mem_inter,cell,mem_filter,mem_univ,true_and,pool]
  constructor
  · rintro ⟨⟨a,ha,he⟩,hi⟩
    have eq := hb i hi
    have h : a = b := by
      simp [occurs] at he eq
      simpa using he.symm.trans eq
    exact ⟨h ▸ ha,hi⟩
  · exact fun h => ⟨⟨b,h.1,hb i h.2⟩,h.2⟩

theorem on_tail (L : X → List Bool) (S : Bool → Finset X) (b : Bool) (z : List Bool) :
    pool L S ∩ cell (fun i => (L i).tail) (b::z) =
      S b ∩ cell (fun i => (L i).tail) (b::z) := by
  apply restrict_cell
  intro i hi
  simp [occurs] at hi ⊢
  have := congrArg (List.take 1) hi
  simpa [List.take_take] using this

theorem on_pair (L : X → List Bool) (S : Bool → Finset X)
    (a b : Bool) (z : List Bool) :
    pool L S ∩ cell L (a::b::z) = S b ∩ cell L (a::b::z) := by
  apply restrict_cell
  intro i hi
  cases e : L i with
  | nil => simp [e,occurs] at hi
  | cons c w =>
    simp [occurs,e] at hi
    simp [occurs]
    have := congrArg (List.take 1) hi.2
    simpa [List.take_take] using this

end Observer.Bits
end

-- RHBinaryViews.lean

noncomputable section
namespace Observer.Bits
open Finset PairRound Sharp
variable {I : Type} [Fintype I]

theorem proposals (μ : List Bool → ℝ) (hn : ∀ x, 0 ≤ μ x) (h0 : μ [] = 1)
    (hc : consistent μ) (ht : stationary μ) (N : ℕ) (hN : 2 ≤ N) (hi : Fintype.card I = N)
    (n : Bool → ℤ) (m : ℤ) (sum : (n true:ℝ)+n false = N)
    (near : ∀ b, |(N:ℝ)*μ [b]-n b| + |(N:ℝ)*μ [!b,b]-m| < 1) :
    ∃ W : I → List Bool, (∀ i, (W i).length = N+1) ∧
    (∀ b, ∑ i, occurs (W i).tail [b] = (n b:ℝ)) ∧
    (∀ b, ∑ i, occurs (W i) [!b,b] = (m:ℝ)) ∧
    ∀ v : List Bool, 2 ≤ v.length → v.length ≤ N →
      within ((N:ℝ)*μ v) (∑ i, occurs (W i) v) ∧
      within ((N:ℝ)*μ v) (∑ i, occurs (W i).tail v) := by
  classical
  let B := words Bool (N+1)
  let Y := I × ↥B
  let L (z : Y) := z.2.val
  let R (z : Y) := (L z).tail
  let p (z : Y) := μ (L z)
  have norm : ∑ x ∈ B, μ x = 1 := by
    simpa only [List.nil_append,h0] using cylinder_total μ hc (N+1) []
  have hp (z : Y) : 0 ≤ p z ∧ p z ≤ 1 :=
    ⟨hn _,(single_le_sum (fun x _ => hn x) z.2.property).trans_eq norm⟩
  have counts (c : List Bool → ℝ) :
      ∑ z, p z * c (L z) = (N:ℝ) * ∑ x ∈ B, μ x * c x := by
    have eq : ∑ x : ↥B, μ x.val * c x.val = ∑ x ∈ B, μ x * c x := by
      rw [univ_eq_attach,sum_attach B (fun x => μ x * c x)]
    rw [Fintype.sum_prod_type]
    simp only [p,L,eq,sum_const,card_univ,hi,nsmul_eq_mul]
  have hs : total p univ = N := by simpa [total,norm] using counts (fun _ => 1)
  let V := levels Bool N
  let F := V.image (cell L)
  let H := V.image (cell R)
  have pref (v : List Bool) (hv : v.length ≤ N) : total p (cell L v) = (N:ℝ)*μ v := by
    rw [cell_total,counts (fun x => occurs x v)]
    exact congrArg ((N:ℝ)*·) (prefix_sum μ hc _ v (by omega))
  have suf (v : List Bool) (hv : v.length ≤ N) : total p (cell R v) = (N:ℝ)*μ v := by
    have hcut (x : List Bool) : occurs (x.take N) v = occurs x v := by
      simp [occurs,List.take_take,min_eq_left hv]
    rw [cell_total]
    unfold R
    rw [counts (fun x => occurs x.tail v),← Rank.shifted_cut μ hc ht (fun x => occurs x v) hcut]
    exact congrArg ((N:ℝ)*·) (prefix_sum μ hc _ v (by omega))
  have ml (v : List Bool) (hv : v.length ≤ N) : cell L v ∈ F ∪ H :=
    mem_union_left _ (mem_image_of_mem _ ((mem_levels _ _).mpr hv))
  have mr (v : List Bool) (hv : v.length ≤ N) : cell R v ∈ F ∪ H :=
    mem_union_right _ (mem_image_of_mem _ ((mem_levels _ _).mpr hv))
  have chooseb (b : Bool) := pinned F H (cells L V) (cells R V)
      _ _ (mr [b] (by simp; omega)) (ml [!b,b] (by simpa using hN)) (n b) m p hp N hs
      (by rw [pref _ (by simpa using hN),suf _ (by simp; omega)]; exact near b)
  choose S ht1 ht2 hround using chooseb
  let D := pool L S
  have full (i) : (L i).length = N+1 := (mem_words _ _).mp i.2.property
  have hd : D.card = N := by
    have h := partition L (fun i => by rw [full]; omega) D
    unfold D at h
    rw [on_tail,on_tail,ht1,ht1,sum] at h
    exact_mod_cast h
  let g : I ≃ ↥D := Fintype.equivOfCardEq (by simp [hi,hd])
  have re (W : Y → List Bool) (v : List Bool) :
      ∑ i, occurs (W (g i).val) v = (↑(D ∩ cell W v).card:ℝ) := by
    rw [cell_count,Equiv.sum_comp g (fun z : ↥D => occurs (W z.val) v),univ_eq_attach,
      sum_attach D (fun z => occurs (W z) v)]
  refine ⟨fun i => L (g i).val,fun i => full _,?_,?_,?_⟩
  · intro b
    rw [re R]
    exact (congrArg (fun s : Finset Y => (s.card:ℝ)) (on_tail L S b [])).trans (ht1 b)
  · intro b
    rw [re L]
    exact (congrArg (fun s : Finset Y => (s.card:ℝ)) (on_pair L S (!b) b [])).trans (ht2 b)
  · intro v hl hv
    obtain ⟨a,b,z,rfl⟩ := subdivide v hl
    rw [re L,re R]
    constructor
    · rw [← pref _ hv]
      unfold D
      rw [on_pair]
      exact hround b _ (ml _ hv)
    · rw [← suf _ hv]
      unfold D R
      rw [on_tail]
      exact hround a _ (mr _ hv)

end Observer.Bits
end

-- RHBinaryStart.lean

noncomputable section
namespace Observer.Bits
open Finset Equiv Sharp
variable {I : Type} [Fintype I]

theorem balance (W : I → List Bool) (hw : ∀ i, 2 ≤ (W i).length)
    (m : ℤ) (hs : ∀ b, ∑ i, occurs (W i) [!b,b] = (m:ℝ)) (x : Bool) :
    ∑ i, occurs (W i) [x] = ∑ i, occurs (W i).tail [x] := by
  have e (i) (_ : i ∈ univ) : occurs (W i) [x] - occurs (W i).tail [x] =
      occurs (W i) [!(!x),!x] - occurs (W i) [!x,x] := by
    obtain ⟨a,b,z,h⟩ := subdivide _ (hw i)
    cases a <;> cases b <;> cases x <;> simp [h,occurs]
  have eq := sum_congr rfl e
  rw [sum_sub_distrib,sum_sub_distrib,hs,hs,sub_self] at eq
  exact sub_eq_zero.mp eq

theorem permute (a b : I → Bool) (h : ∀ x, ∑ i, (if a i = x then (1:ℝ) else 0) =
    ∑ i, (if b i = x then (1:ℝ) else 0)) :
    ∃ f : Perm I, ∀ i, b i = a (f i) := by
  classical
  let g (x : Bool) : {i // b i = x} ≃ {i // a i = x} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    have e := h x
    rw [sum_boole,sum_boole] at e
    exact_mod_cast e.symm)
  let f := (sigmaFiberEquiv b).symm.trans ((sigmaCongrRight g).trans (sigmaFiberEquiv a))
  exact ⟨f,fun i => (g (b i) ⟨i,rfl⟩).property.symm⟩

def aligned (W : I → List Bool) (f : Perm I) :=
  ∀ i x, occurs (W i).tail [x] = occurs (W (f i)) [x]

theorem start (W : I → List Bool) (hw : ∀ i, 2 ≤ (W i).length)
    (m : ℤ) (hm : 0 < m) (hs : ∀ b, ∑ i, occurs (W i) [!b,b] = (m:ℝ)) :
    ∃ f : Perm I, tour f ∧ aligned W f := by
  classical
  choose a b z h using fun i => subdivide _ (hw i)
  have eq (x : Bool) : ∑ i, (if a i = x then (1:ℝ) else 0) =
      ∑ i, (if b i = x then (1:ℝ) else 0) := by
    simpa [h,occurs] using balance W hw m hs x
  have flip (x : Bool) : ∃ i, a i = !x ∧ b i = x := by
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero
      ((hs x).trans_ne (by exact_mod_cast hm.ne' : (m:ℝ) ≠ 0))
    exact ⟨i,by simpa [h,occurs] using hi⟩
  obtain ⟨u,_,_⟩ := flip true
  have reach (M : I → Prop) (hu : M u)
      (step : ∀ x y, M x → b x = a y → M y) (y : I) : M y := by
    by_cases e : b u = a y
    · exact step u y hu e
    obtain ⟨j,hj,hj'⟩ := flip (a y)
    have he : b u = a j := by rw [hj]; revert e; cases b u <;> cases a y <;> simp
    exact step j y (step u j hu he) hj'
  obtain ⟨f,hf,ht⟩ := one_tour a b u (permute a b eq) reach
  exact ⟨f,ht,fun i x => by simp [h,occurs,hf]⟩

end Observer.Bits
end

-- RHBinaryTour.lean

noncomputable section
namespace Observer.Bits
open Finset Equiv Sharp PairRound
variable {I : Type} [Fintype I] (W : I → List Bool)

theorem preserve (f g : Perm I) (hf : aligned W f)
    (he : ∀ b, score W f [b] ≤ score W g [b]) : aligned W g := by
  intro i b
  have eq : score W f [b] = ∑ j, occurs (W j).tail [b] := by
    apply sum_congr rfl
    intro j _
    rw [Sharp.credit,← hf j b]
    rcases binary (W j).tail [b] with h|h <;> simp [h]
  have eq' : ∑ j, occurs (W (g j)) [b] = score W f [b] := by
    rw [eq,Equiv.sum_comp g (fun j => occurs (W j) [b])]
    simp only [hf _ b,Equiv.sum_comp f (fun j => occurs (W j) [b])]
  have le1 (j) (_ : j ∈ univ) : Sharp.credit W g [b] j ≤ occurs (W j).tail [b] := by
    rcases binary (W j).tail [b] with a|a <;>
      rcases binary (W (g j)) [b] with h|h <;> simp [Sharp.credit,a,h]
  have le2 (j) (_ : j ∈ univ) : Sharp.credit W g [b] j ≤ occurs (W (g j)) [b] := by
    rcases binary (W j).tail [b] with a|a <;>
      rcases binary (W (g j)) [b] with h|h <;> simp [Sharp.credit,a,h]
  have h1 := (sum_eq_sum_iff_of_le le1).mp
    (le_antisymm (sum_le_sum le1) (eq.symm.trans_le (he b))) i (mem_univ _)
  have h2 := (sum_eq_sum_iff_of_le le2).mp
    (le_antisymm (sum_le_sum le2) (eq'.trans_le (he b))) i (mem_univ _)
  exact h1.symm.trans h2

theorem best_aligned (f : Perm I) (hs : tour f) (ha : aligned W f) (V : Finset (List Bool)) :
    ∃ r : Perm I, tour r ∧ aligned W r ∧ ∀ u ∈ V, ∀ i j k, leave W r u i → enter W r u j →
      cross W r u k → k = i ∨ k = j := by
  classical
  let cand := univ.filter fun r => tour r ∧ aligned W r
  obtain ⟨r,hr,hm⟩ := exists_max_image cand (fun r => ∑ u ∈ V, score W r u)
    ⟨f,mem_filter.mpr ⟨mem_univ _,hs,ha⟩⟩
  obtain ⟨ht,hal⟩ := (mem_filter.mp hr).2
  refine ⟨r,ht,hal,?_⟩
  intro u hu i j k hi hj hk
  by_contra! h
  obtain ⟨s,hs,hc,x,hx,ha,hb⟩ := improve W r u ht i j k hi hj hk h.1 h.2
  have ok := preserve W r s hal (fun b => weak W r s u hc [b])
  exact not_lt_of_ge (hm s (mem_filter.mpr ⟨mem_univ _,hs,ok⟩))
    (sum_lt_sum (fun w _ => weak W r s u hc w) ⟨u,hu,strong W r s u hc x hx ha hb⟩)

theorem joins (f : Perm I) (N : ℕ) (hs : tour f) (ha : aligned W f)
    (p : List Bool → ℝ)
    (h : ∀ v : List Bool, 2 ≤ v.length → v.length ≤ N →
      within (p v) (∑ i, occurs (W i) v) ∧ within (p v) (∑ i, occurs (W i).tail v)) :
    ∃ r : Perm I, tour r ∧ aligned W r ∧
    ∀ v : List Bool, 2 ≤ v.length → v.length ≤ N →
      excess (fun i => occurs (W i).tail v) (fun i => occurs (W (r i)) v) ≤ 1 ∧
      excess (fun i => occurs (W (r i)) v) (fun i => occurs (W i).tail v) ≤ 1 := by
  obtain ⟨r,hr,ha,hbest⟩ := best_aligned W f hs ha (levels Bool N)
  refine ⟨r,hr,ha,?_⟩
  intro v hl hv
  obtain ⟨hp,hq⟩ := h v hl hv
  have he : within (p v) (∑ i, occurs (W (r i)) v) := by
    rw [Equiv.sum_comp r (fun i => occurs (W i) v)]; exact hp
  have e := hbest v ((mem_levels _ _).mpr hv)
  exact ⟨one_way _ _ _ (fun i => binary _ _) (fun i => binary _ _) hq he
    (fun i j k a b c => e i j k a b (.inl c)),
    one_way _ _ _ (fun i => binary _ _) (fun i => binary _ _) he hq
    (fun i j k a b c => (e j i k b.symm a.symm (.inr c.symm)).symm)⟩

end Observer.Bits
end

-- RHBinaryRead.lean

noncomputable section
namespace Observer.Bits
open Finset Equiv Sharp
variable {I : Type} [Fintype I]

theorem read_aligned (f : Perm I) (a : I → Bool) (W : I → List Bool) (N : ℕ)
    (ha : ∀ i, W i = a i :: (W i).tail)
    (hal : aligned W f)
    (hm : ∀ v : List Bool, 2 ≤ v.length → v.length ≤ N →
      excess (fun i => occurs (W i).tail v) (fun i => occurs (W (f i)) v) ≤ 1 ∧
      excess (fun i => occurs (W (f i)) v) (fun i => occurs (W i).tail v) ≤ 1)
    (v : List Bool) (hv : v.length ≤ N) :
    excess (hit f a v) (fun i => occurs (W i) v) ≤ ↑(v.length-2:ℕ) ∧
    excess (fun i => occurs (W i) v) (hit f a v) ≤ ↑(v.length-2:ℕ) := by
  induction v with
  | nil => simp [excess,hit,occurs]
  | cons b v ih =>
    have eq (i) : occurs (W i) (b::v) =
        if a i=b then occurs (W i).tail v else 0 := by
      conv_lhs => rw [ha i,occurs_cons]
    by_cases h : v = []
    · subst v
      have empty (y : List Bool) : occurs y [] = 1 := by simp [occurs]
      simp [excess,eq,hit,empty]
    have hv' : v.length ≤ N := by simp at hv; omega
    by_cases small : v.length < 2
    · obtain ⟨x,rfl⟩ : ∃ x, v = [x] := by
        cases v with
        | nil => contradiction
        | cons x xs => cases xs <;> simp only [List.length_cons,List.length_nil] at small <;> first | exact ⟨x,rfl⟩ | omega
      have match2 (i) : occurs (W i) [b,x] = hit f a [b,x] i := by
        rw [eq,hal i x,ha (f i),occurs_cons]
        simp [hit,occurs]
      simp only [match2,excess,sub_self,max_self,sum_const_zero]
      simp

    have e1 := rotated f (hit f a v) (fun i => occurs (W i) v)
    have e2 := rotated f (fun i => occurs (W i) v) (hit f a v)
    simp only [List.length_cons,show v.length+1-2 = v.length-2+1 by omega,
      Nat.cast_add,Nat.cast_one,eq,hit]
    constructor
    · exact (split_excess _ (fun i => occurs (W (f i)) v) _ a b).trans
        (add_le_add (e1.trans_le (ih hv').1) (hm v (by omega) hv').2)
    · rw [add_comm]
      exact (split_excess _ (fun i => occurs (W (f i)) v) _ a b).trans
        (add_le_add (hm v (by omega) hv').1 (e2.trans_le (ih hv').2))

end Observer.Bits
end

-- RHBinaryLaw.lean

noncomputable section
namespace Observer.Bits
open Finset PairRound
variable {N : ℕ}

structure Law (μ : List Bool → ℝ) : Prop where
  nn : ∀ w, 0 ≤ μ w
  root : μ [] = 1
  right : consistent μ
  left : stationary μ

variable {μ : List Bool → ℝ}

theorem Law.letters (h : Law μ) : μ [true] + μ [false] = 1 := by
  simpa only [Fintype.sum_bool,h.root] using h.left []

theorem Law.flip (h : Law μ) (b : Bool) : μ [!b,b] = μ [false,true] := by
  have e := h.left [true]
  have f := h.right [true]
  simp only [Fintype.sum_bool,List.cons_append,List.nil_append] at e f
  cases b <;> simp
  linarith

theorem Law.before (h : Law μ) (v z : List Bool) : μ (v ++ z) ≤ μ v :=
  (single_le_sum (f := fun u => μ (v ++ u)) (fun _ _ => h.nn _) ((mem_words z.length z).mpr rfl)).trans_eq
    (cylinder_total μ h.right _ v)

theorem Law.drop (h : Law μ) (a : Bool) (w : List Bool) : μ (a::w) ≤ μ w :=
  (single_le_sum (f := fun i => μ (i::w)) (fun _ _ => h.nn _) (mem_univ a)).trans_eq (h.left w)

theorem Law.bound (h : Law μ) (v) : μ v ≤ 1 := by simpa [h.root] using h.before [] v

theorem Law.switch (h : Law μ) (a : Bool) : μ [a,!a] = μ [false,true] := by
  simpa using h.flip (!a)

theorem Law.mixed (h : Law μ) (a : Bool) (z : List Bool)
    (hz : z ≠ List.replicate z.length a) : μ (a::z) ≤ μ [false,true] := by
  induction z with
  | nil => simp at hz
  | cons b z ih =>
    by_cases hab : a = b
    · subst b
      exact (h.drop _ _).trans (ih (by simpa [List.replicate_succ] using hz))
    · have e : b = !a := by revert hab; cases a <;> cases b <;> simp
      subst b
      exact (h.before [a,!a] z).trans_eq (h.switch a)

theorem Law.run (h : Law μ) (a : Bool) (k : ℕ) :
    μ [a] - (k:ℝ)*μ [false,true] ≤ μ (List.replicate (k+1) a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let z := List.replicate k a
    have e : μ (a::a::z) + μ ((!a)::a::z) = μ (a::z) := by
      have t := h.left (a::z)
      rw [Fintype.sum_bool] at t
      cases a <;> simpa [add_comm] using t
    have f : μ ((!a)::a::z) ≤ μ [false,true] := (h.before [!a,a] z).trans_eq (h.flip _)
    rw [List.replicate_succ] at ih
    rw [List.replicate_succ,List.replicate_succ,Nat.cast_add,Nat.cast_one]
    unfold z at *
    linarith

theorem circle_law (C : Circle Bool) : Law C.mass := ⟨C.nonneg,C.root,C.consis,C.shifts⟩

theorem counts_whole (C : Circle Bool) (v : List Bool) : whole ((C.size:ℝ)*C.mass v) := by
  classical
  rw [C.total]
  apply inactive
  intro i _
  rcases hit_one C v i with e|e
  · exact ⟨0,by simpa using e⟩
  · exact ⟨1,by simpa using e⟩

theorem shrink {x : ℝ} (h : whole x) (k : ℕ) (he : |x| < (k:ℝ)+1) : |x| ≤ (k:ℝ) := by
  obtain ⟨m,rfl⟩ := h
  have hb : |m| < (k:ℤ)+1 := by exact_mod_cast he
  exact_mod_cast (show |m| ≤ (k:ℤ) by omega)

end Observer.Bits
end

-- RHBinaryMix.lean

noncomputable section
namespace Observer.Bits
open Finset PairRound
variable {N : ℕ} {μ ν : List Bool → ℝ}

theorem point_law (a : Bool) : Law (fixedLaw a) := by
  constructor
  · intro w
    induction w with
    | nil => simp [fixedLaw,wordMass]
    | cons i w ih =>
      unfold fixedLaw at *
      rw [wordMass]
      split <;> simp [ih]
  · simp [fixedLaw,wordMass]
  · intro w
    simp [fixedLaw,wordMass_append,wordMass,← mul_sum]
  · intro w
    simp [fixedLaw,wordMass,← sum_mul]

theorem point_pure (a b : Bool) (k : ℕ) :
    fixedLaw a (List.replicate (k+1) b) = if b = a then 1 else 0 := by
  by_cases e : b = a
  · subst b
    induction k with
    | zero => simp [fixedLaw,wordMass]
    | succ k ih =>
      rw [List.replicate_succ]
      simp [fixedLaw,wordMass] at ih ⊢
      exact ih
  · rw [List.replicate_succ]
    simp [fixedLaw,wordMass,e]

theorem Law.mix (h : Law μ) (h' : Law ν) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (tot : p+q = 1) : Law (fun v => p*μ v + q*ν v) := by
  refine ⟨fun v => add_nonneg (mul_nonneg hp (h.nn v)) (mul_nonneg hq (h'.nn v)),?_,?_,?_⟩
  · simpa [h.root,h'.root] using tot
  · intro w
    rw [sum_add_distrib,← mul_sum,← mul_sum,h.right w,h'.right w]
  · intro w
    rw [sum_add_distrib,← mul_sum,← mul_sum,h.left w,h'.left w]

def still (N : ℕ) (t : Bool → ℝ) (v : List Bool) :=
  t true / (N:ℝ) * fixedLaw true v + t false / (N:ℝ) * fixedLaw false v

theorem still_law (hN : 0 < N) (t : Bool → ℝ) (ht : ∀ b, 0 ≤ t b)
    (hs : t true + t false = N) : Law (still N t) := by
  exact (point_law true).mix (point_law false) _ _
    (div_nonneg (ht _) (Nat.cast_nonneg _)) (div_nonneg (ht _) (Nat.cast_nonneg _))
    (by rw [← add_div,hs,div_self (by positivity)])

theorem still_pure (hN : 0 < N) (t : Bool → ℝ) (a : Bool) (k : ℕ) :
    (N:ℝ)*still N t (List.replicate (k+1) a) = t a := by
  have hp : (N:ℝ) ≠ 0 := by positivity
  cases a <;> simp [still,point_pure,mul_div_cancel₀ _ hp]

theorem still_switch (N : ℕ) (t : Bool → ℝ) : still N t [false,true] = 0 := by
  simp [still,fixedLaw,wordMass]

theorem nearest (h : Law μ) (N : ℕ) : ∃ n : Bool → ℤ,
    (∀ b, 0 ≤ (n b:ℝ)) ∧ (n true:ℝ)+n false = N ∧
    ∀ b, |(N:ℝ)*μ [b]-n b| ≤ 1/2 := by
  let n (b : Bool) : ℤ := if b then round ((N:ℝ)*μ [true]) else N - round ((N:ℝ)*μ [true])
  have eq : (n true:ℝ)+n false = N := by simp [n]
  have near (b) : |(N:ℝ)*μ [b]-n b| ≤ 1/2 := by
    have he : |(N:ℝ)*μ [true]-n true| ≤ 1/2 := abs_sub_round _
    cases b
    · rw [abs_le] at he ⊢
      have hl := congrArg ((N:ℝ)*·) h.letters
      dsimp only at hl
      constructor <;> linarith
    · exact he
  refine ⟨n,?_,eq,near⟩
  intro b
  have e : (-1:ℝ) < n b := by
    linarith [(abs_le.mp (near b)).2,mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (h.nn [b])]
  have e' : (-1:ℤ) < n b := by exact_mod_cast e
  exact_mod_cast (show 0 ≤ n b by omega)

end Observer.Bits
end

-- RHBinaryRare.lean

noncomputable section
namespace Observer.Bits
open PairRound
variable {N : ℕ} {μ : List Bool → ℝ}

theorem exact_letters (hN : 0 < N) (n : Bool → ℤ)
    (hn : ∀ a, 0 ≤ (n a:ℝ)) (ht : (n true:ℝ)+n false = N) :
    ∃ C : Circle Bool, C.size = N ∧ (∀ a, (N:ℝ)*C.mass [a] = n a) ∧
      ∀ a (k : ℕ), (n a:ℝ)-k ≤ N*C.mass (List.replicate (k+1) a) := by
  let t (a : Bool) : ℝ := n a
  have h := still_law hN t hn ht
  obtain ⟨C,hs,hc⟩ := sharp_counts _ h.nn h.root h.right h.left hN
  have e (a) (k : ℕ) :
      |(N:ℝ)*C.mass (List.replicate (k+1) a) - n a| ≤ k := by
    have ec := hc (List.replicate (k+1) a) (by simp [List.replicate_succ])
    rw [still_pure hN,List.length_replicate,Nat.cast_add,Nat.cast_one] at ec
    apply shrink _ k ec
    rw [← hs]
    exact (counts_whole C _).sub ⟨n a,rfl⟩
  refine ⟨C,hs,fun a => sub_eq_zero.mp (by simpa using e a 0),?_⟩
  intro a k
  linarith only [(abs_le.mp (e a k)).1]

theorem rare (h : Law μ) (hN : 0 < N) (hx : (N:ℝ)*μ [false,true] ≤ 1) :
    ∃ C : Circle Bool, C.size = N ∧ ∀ v : List Bool, v ≠ [] →
      |(N:ℝ)*C.mass v - N*μ v| ≤ (v.length:ℝ)-1/2 := by
  obtain ⟨n,hn,ht,he⟩ := nearest h N
  obtain ⟨C,hs,hc,hl⟩ := exact_letters hN n hn ht
  refine ⟨C,hs,?_⟩
  rintro (_|⟨a,z⟩) hne
  · contradiction
  have np := Nat.cast_nonneg (α:=ℝ) N
  have nk := Nat.cast_nonneg (α:=ℝ) z.length
  have e := abs_le.mp (he a)
  have x := mul_le_mul_of_nonneg_left (h.before [a] z) np
  have y := mul_le_mul_of_nonneg_left ((circle_law C).before [a] z) np
  simp only [List.cons_append,List.nil_append,hc] at x y
  rw [List.length_cons,Nat.cast_add,Nat.cast_one,abs_le]
  by_cases ez : z = List.replicate z.length a
  · have lo := hl a z.length
    have hi := mul_le_mul_of_nonneg_left (h.run a z.length) np
    rw [List.replicate_succ,← ez] at lo hi
    constructor
    · linarith only [lo,e.2,x]
    · linarith only [e.1,y,hi,mul_le_mul_of_nonneg_left hx nk]
  · have hpos : (1:ℝ) ≤ z.length := by
      exact_mod_cast (show 1 ≤ z.length from List.length_pos_of_ne_nil (fun t => by simp [t] at ez))
    have t := (mul_le_mul_of_nonneg_left (h.mixed a z ez) np).trans hx
    have q := (mul_le_mul_of_nonneg_left ((circle_law C).mixed a z ez) np)
    have lim : (N:ℝ)*C.mass [false,true] ≤ 1 := by
      have r := hl false 1
      have s := C.consis [false]
      simp [List.replicate_succ] at r
      simp only [Fintype.sum_bool,List.cons_append,List.nil_append] at s
      have hf := hc false
      rw [← s,mul_add] at hf
      linarith only [hf,r]
    constructor
    · linarith only [t,hpos,mul_nonneg np (C.nonneg (a::z))]
    · linarith only [q,lim,hpos,mul_nonneg np (h.nn (a::z))]

end Observer.Bits
end

-- RHBinaryShift.lean

noncomputable section
namespace Observer.Bits
open PairRound
variable {N : ℕ} {μ : List Bool → ℝ}

theorem perturb (h : Law μ) (hN : 0 < N) (hx : 1 < (N:ℝ)*μ [false,true])
    (n : Bool → ℤ) (hn : ∀ a, 0 ≤ (n a:ℝ)) (ht : (n true:ℝ)+n false = N)
    (he : ∀ b, |(N:ℝ)*μ [b]-n b| ≤ 1/2) :
    ∃ ν : List Bool → ℝ, Law ν ∧ (∀ v, |(N:ℝ)*ν v - N*μ v| ≤ 1/2) ∧
    ∃ m : ℤ, 0 < m ∧ ∀ b, |(N:ℝ)*ν [b]-n b| + |(N:ℝ)*ν [!b,b]-m| < 1 := by
  let t (b : Bool) : ℝ := n b
  let ρ := still N t
  have hr := still_law hN t hn ht
  let r := 1/(2*(N:ℝ))
  have np : (1:ℝ) ≤ N := by exact_mod_cast hN
  have rp : 0 < r := by unfold r; positivity
  have eq : (N:ℝ)*r = 1/2 := by unfold r; field_simp; ring
  have r1 : r ≤ 1/2 := by linarith only [eq,mul_le_mul_of_nonneg_right np rp.le]
  let ν (v) := (1-r)*μ v + r*ρ v
  have hv : Law ν := h.mix hr _ _ (by linarith) rp.le (by ring)
  have close (v) : |(N:ℝ)*ν v - N*μ v| ≤ 1/2 := by
    have e : (N:ℝ)*ν v - N*μ v = (N:ℝ)*r*(ρ v-μ v) := by unfold ν; ring
    have c : 0 ≤ ρ v := hr.nn _
    have l : ρ v ≤ 1 := hr.bound _
    rw [e,eq,abs_le]
    constructor <;> linarith only [c,l,h.nn v,h.bound v]
  let m := round ((N:ℝ)*ν [false,true])
  have em : |(N:ℝ)*ν [false,true]-m| ≤ 1/2 := abs_sub_round _
  have pos : 0 < (m:ℝ) := by
    linarith only [hx,(abs_le.mp (close [false,true])).1,(abs_le.mp em).2]
  refine ⟨ν,hv,close,m,by exact_mod_cast pos,?_⟩
  intro b
  rw [hv.flip b]
  have first : (N:ℝ)*ρ [b] = n b := by simpa [ρ,t] using still_pure hN t b 0
  have idn : (N:ℝ)*ν [b]-n b = (1-r)*((N:ℝ)*μ [b]-n b) := by
    unfold ν
    rw [← first]; ring
  rw [idn,abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1-r)]
  linarith only [em,rp,mul_le_mul_of_nonneg_left (he b) (by linarith : 0 ≤ 1-r)]

end Observer.Bits
end

-- RHBinaryUpper.lean

noncomputable section
namespace Observer.Bits
open Sharp
variable {N : ℕ} {μ : List Bool → ℝ}

theorem frequent (h : Law μ) (hN : 0 < N) (hx : 1 < (N:ℝ)*μ [false,true]) :
    ∃ C : Circle Bool, C.size = N ∧ ∀ v : List Bool, v ≠ [] →
      |(N:ℝ)*C.mass v - N*μ v| ≤ (v.length:ℝ)-1/2 := by
  have hN' : 2 ≤ N := by
    have e := hx.trans_le (mul_le_of_le_one_right (Nat.cast_nonneg _) (h.bound _))
    have e' : 1 < N := by exact_mod_cast e
    omega
  obtain ⟨n,hn,ht,he⟩ := nearest h N
  obtain ⟨ν,hν,close,m,hm,near⟩ := perturb h hN hx n hn ht he
  obtain ⟨W,hw,hn',hm',hp⟩ := proposals ν hν.nn hν.root hν.right hν.left N hN'
    (Fintype.card_fin N) n m ht near
  have hw' (i) : 2 ≤ (W i).length := by rw [hw]; omega
  obtain ⟨s,hs,ha⟩ := start W hw' m hm hm'
  obtain ⟨f,hf,hal,hj⟩ := joins W s N hs ha (fun v => (N:ℝ)*ν v) hp
  have first (i) : ∃ a, W i = a :: (W i).tail := by
    obtain ⟨a,b,z,e⟩ := subdivide (W i) (hw' i)
    exact ⟨a,by simp [e]⟩
  choose a ha using first
  letI : NeZero N := ⟨hN.ne'⟩
  let C : Circle Bool := ⟨Fin N,inferInstance,inferInstance,f,hf,a⟩
  have size : C.size = N := Fintype.card_fin N
  refine ⟨C,size,?_⟩
  intro v hv
  by_cases len : v.length ≤ N
  · have hread := read_aligned f a W N ha hal hj v len
    have e : (N:ℝ)*C.mass v = ∑ i, hit f a v i := by
      have hh := C.total v
      rw [size] at hh
      exact hh
    rw [e]
    have d := discrepancy _ _ _ hread.1 hread.2
    by_cases hl : 2 ≤ v.length
    · have one := (hp v hl len).1.close
      have l : (↑(v.length-2:ℕ):ℝ)+2 = v.length := by exact_mod_cast Nat.sub_add_cancel hl
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp d,abs_lt.mp one,abs_le.mp (close v),l]
    · obtain ⟨b,rfl⟩ : ∃ b, v = [b] := by
        rcases v with _|⟨b,_|⟨u,v⟩⟩
        · contradiction
        · exact ⟨b,rfl⟩
        · simp at hl
      rw [balance W hw' m hm' b,hn'] at d
      simp only [List.length_singleton,Nat.reduceSub,Nat.cast_zero] at d
      rw [sub_eq_zero.mp (abs_nonpos_iff.mp d),abs_sub_comm]
      simpa using (he b).trans (by norm_num : (1:ℝ)/2 ≤ 1-1/2)
  · have le : (N:ℝ)+1 ≤ v.length := by
      exact_mod_cast (show N+1 ≤ v.length by omega)
    have np := Nat.cast_nonneg (α:=ℝ) N
    rw [abs_le]
    constructor <;> linarith only [le,mul_nonneg np (C.nonneg v),mul_nonneg np (h.nn v),
      mul_le_of_le_one_right np (C.bound v),mul_le_of_le_one_right np (h.bound v)]

end Observer.Bits

namespace Observer

theorem binary_counts {N : ℕ} (μ : List Bool → ℝ) (hn : ∀ w, 0 ≤ μ w) (h0 : μ [] = 1)
    (hc : consistent μ) (ht : stationary μ) (hN : 0 < N) :
    ∃ C : Circle Bool, C.size = N ∧ ∀ v : List Bool, v ≠ [] →
      |(N:ℝ)*C.mass v - N*μ v| ≤ (v.length:ℝ)-1/2 := by
  have h : Bits.Law μ := ⟨hn,h0,hc,ht⟩
  exact (le_or_gt ((N:ℝ)*μ [false,true]) 1).elim
    (Bits.rare h hN) (Bits.frequent h hN)

end Observer
end

-- RHBinaryRuns.lean

noncomputable section
namespace Observer.Bits
open Finset
variable {N : ℕ} {μ : List Bool → ℝ}

theorem letter_witness (C : Circle Bool) (b : Bool) (h : 0 < C.mass [b]) :
    ∃ i, C.letter i = b := by
  obtain ⟨i,hi⟩ := start_of_mass C [b] h
  exact ⟨i,by simpa [hit] using hi⟩

theorem cost (C : Circle Bool) (a : Bool) (ha : 0 < C.mass [!a]) (j : ℕ) (hj : 0 < j)
    (hp : 0 < C.mass (List.replicate j a)) :
    (j:ℝ)-1 ≤ C.size * (C.mass [a]-C.mass (List.replicate j a)) := by
  obtain ⟨i,hi⟩ := letter_witness C (!a) ha
  obtain ⟨u,hu⟩ := start_of_mass C _ hp
  have hn : C.letter i ≠ a := by rw [hi]; cases a <;> simp
  rw [← Nat.cast_one,← Nat.cast_sub hj]
  exact run_loss C _ i hn j hj u hu

theorem Law.other (h : Law μ) (b : Bool) : μ [b] + μ [!b] = 1 := by
  cases b <;> simpa [add_comm] using h.letters

theorem Law.marginal (h : Law μ) (b : Bool) (k : ℕ) (hk : 0 < k) :
    μ (List.replicate k b) ≤ μ [b] := by
  cases k with
  | zero => omega
  | succ k =>
    rw [List.replicate_succ]
    exact h.before [b] _

theorem Law.one (h : Law μ) (b : Bool) (he : μ [b] = 1) (k : ℕ) :
    μ (List.replicate k b) = 1 := by
  cases k with
  | zero => simpa using h.root
  | succ k =>
    have hz : μ [false,true] = 0 := by
      have e : μ [!b,b] ≤ μ [!b] := h.before [!b] [b]
      rw [h.flip] at e
      linarith only [e,h.other b,he,h.nn [false,true]]
    have lo := h.run b k
    rw [hz,mul_zero,sub_zero,he] at lo
    exact le_antisymm (h.bound _) lo

theorem blocks (a : Bool) (L : ℕ) (hl : 0 < L) (hr : L < N) :
    ∃ C : Circle Bool, C.size = N ∧ (N:ℝ)*C.mass [a] = L ∧
      ∀ k : ℕ, 0 < k → (N:ℝ)*C.mass (List.replicate k a) = max ((L:ℝ)+1-k) 0 := by
  let n (b : Bool) : ℤ := if b = a then L else ↑(N-L)
  have h (b) : 0 ≤ (n b:ℝ) := by unfold n; split <;> positivity
  have hs : (n true:ℝ)+n false = N := by
    cases a <;> simp [n,Nat.cast_sub hr.le]
  obtain ⟨C,sz,hc,lo⟩ := exact_letters (hl.trans hr) n h hs
  have ea : (N:ℝ)*C.mass [a] = L := by simpa [n] using hc a
  have ep : 0 < C.mass [!a] := by
    have e : 0 < (N:ℝ)*C.mass [!a] := by
      rw [hc]
      have d : (!a) ≠ a := by cases a <;> simp
      simp [n,d,hr]
    exact pos_of_mul_pos_right e (Nat.cast_nonneg _)
  refine ⟨C,sz,ea,?_⟩
  intro k hk
  have low : (L:ℝ)+1-k ≤ N*C.mass (List.replicate k a) := by
    cases k with
    | zero => omega
    | succ k =>
      have e := lo a k
      simp only [n,if_true,Int.cast_natCast] at e
      push_cast
      linarith
  refine le_antisymm ?_ (max_le low (mul_nonneg (Nat.cast_nonneg _) (C.nonneg _)))
  rcases (C.nonneg (List.replicate k a)).eq_or_lt with e|e
  · rw [← e,mul_zero]; exact le_max_right _ _
  · have u := cost C a ep k hk e
    rw [sz,mul_sub,ea] at u
    exact le_trans (by linarith : _ ≤ (L:ℝ)+1-k) (le_max_left _ _)

theorem constant_circle (hN : 0 < N) (a : Bool) :
    ∃ C : Circle Bool, C.size = N ∧ ∀ k, C.mass (List.replicate k a) = 1 := by
  let n (b : Bool) : ℤ := if b = a then N else 0
  obtain ⟨C,sz,hc,_⟩ := exact_letters hN n (by intro b; unfold n; split <;> simp)
    (by cases a <;> simp [n])
  have he : (N:ℝ)*C.mass [a] = (N:ℝ)*1 := by simpa [n] using hc a
  exact ⟨C,sz,(circle_law C).one a (mul_left_cancel₀ (by positivity : (N:ℝ) ≠ 0) he)⟩

end Observer.Bits
end

-- RHBinaryLower.lean

noncomputable section
namespace Observer.Bits
open PairRound
variable {N G : ℕ} {B : ℝ}

def tests (through : Bool) (G : ℕ) (v : List Bool) :=
  v.length = G ∨ through = true ∧ 0 < v.length ∧ v.length ≤ G

def possible (through : Bool) (N G : ℕ) (B : ℝ) :=
  ∀ μ, Law μ → ∃ C : Circle Bool, C.size = N ∧ ∀ v, tests through G v →
    |(N:ℝ)*C.mass v - N*μ v| ≤ B

def forced (through : Bool) (N G : ℕ) (B : ℝ) :=
  ∃ μ, Law μ ∧ ∀ C : Circle Bool, C.size = N → ∃ v, tests through G v ∧
    B ≤ |(N:ℝ)*C.mass v - N*μ v|

theorem test_pure (through : Bool) (a : Bool) (k : ℕ) :
    tests through k (List.replicate k a) := .inl (List.length_replicate ..)

theorem long_lower (through : Bool) (hg : 0 < G) (hs : 2*G ≤ N+1) :
    forced through N G ((G:ℝ)-1/2) := by
  have hN : 0 < N := by omega
  let t (a : Bool) : ℝ := if a then (G:ℝ)-1/2 else N-((G:ℝ)-1/2)
  have size : 2*(G:ℝ) ≤ N+1 := by exact_mod_cast hs
  have tot : t true + t false = N := by simp [t]
  have lo (a) : (G:ℝ)-1/2 ≤ t a := by unfold t; split <;> linarith
  have hp (a) : 0 ≤ t a := by linarith [lo a,show 1 ≤ (G:ℝ) by exact_mod_cast hg]
  refine ⟨still N t,still_law hN t hp tot,?_⟩
  intro C hC
  have e (a) : (N:ℝ)*still N t (List.replicate G a) = t a := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
    rw [hk]; exact still_pure hN t _ _
  by_contra! h
  have he (a) := h _ (test_pure through a G)
  have high (a) : t a - ((G:ℝ)-1/2) < N*C.mass (List.replicate G a) := by
    have u := he a
    rw [e] at u
    linarith only [(abs_lt.mp u).1]
  have pos (a) : 0 < C.mass (List.replicate G a) :=
    pos_of_mul_pos_right ((sub_nonneg.mpr (lo a)).trans_lt (high a)) (Nat.cast_nonneg _)
  have fee (a) : t a - 1/2 < N*C.mass [a] := by
    have r := cost C a ((pos (!a)).trans_le ((circle_law C).marginal _ _ hg)) G hg (pos a)
    rw [hC,mul_sub] at r
    linarith only [high a,r]
  have sum : (N:ℝ)*C.mass [true] + N*C.mass [false] = N := by
    rw [← mul_add,(circle_law C).letters,mul_one]
  have ht := fee true
  have hf := fee false
  simp only [t,if_true,Bool.false_eq_true,if_false] at ht hf
  obtain ⟨m,hm⟩ := counts_whole C [true]
  rw [hC] at hm
  have h1 : (m:ℝ) < G := by linarith
  have h2 : (G:ℝ)-1 < m := by linarith
  have h1' : m < (G:ℤ) := by exact_mod_cast h1
  have h2' : (G:ℤ)-1 < m := by exact_mod_cast h2
  omega

theorem short_lower (through : Bool) (hg : 0 < G) (hs : N < 2*G) :
    forced through N G ((N:ℝ)/2) := by
  obtain ⟨nn,root,hc,ht⟩ := twoConstants_law
  refine ⟨twoConstants,⟨nn,root,hc,ht⟩,?_⟩
  intro C hC
  obtain ⟨a,ha⟩ := Sharp.missing C hg (by simpa [hC] using hs)
  refine ⟨_,test_pure through a G,?_⟩
  rw [ha,twoConstants_pure G hg a,mul_zero,zero_sub,abs_neg,abs_of_nonneg (by positivity)]
  exact le_of_eq (by ring)

end Observer.Bits
end

-- RHBinaryTests.lean

noncomputable section
namespace Observer.Bits
variable {N G : ℕ} {μ : List Bool → ℝ} {B : ℝ}

theorem Law.majority (h : Law μ) : ∃ a, 1/2 ≤ μ [a] := by
  rcases le_total (1/2) (μ [true]) with e|e
  · exact ⟨true,e⟩
  · exact ⟨false,by linarith [h.letters]⟩

theorem Law.rest (h : Law μ) (a : Bool) (ha : 1/2 ≤ μ [a])
    (v : List Bool) (hv : v ≠ List.replicate v.length a) : μ v ≤ 1/2 := by
  induction v with
  | nil => simp at hv
  | cons b z ih =>
    by_cases e : b = a
    · subst b
      exact (h.drop _ _).trans (ih (by simpa [List.replicate_succ] using hv))
    have hb : b = !a := by revert e; cases b <;> cases a <;> simp
    rw [hb]
    exact (h.before [!a] z).trans (by linarith only [ha,h.other a])

theorem reduction (through : Bool) (hg : 0 < G) (hB : (N:ℝ)/2 ≤ B) (h : Law μ)
    (a : Bool) (ha : 1/2 ≤ μ [a]) (C : Circle Bool) (hc : 1/2 ≤ C.mass [a])
    (he : ∀ k : ℕ, 0 < k → k ≤ G → (k = G ∨ through = true) →
      |(N:ℝ)*C.mass (List.replicate k a) - N*μ (List.replicate k a)| ≤ B)
    (v) (hv : tests through G v) : |(N:ℝ)*C.mass v - N*μ v| ≤ B := by
  by_cases hx : v = List.replicate v.length a
  · obtain ⟨p,q,r⟩ : 0 < v.length ∧ v.length ≤ G ∧ (v.length = G ∨ through = true) := by
      rcases hv with e|⟨e,hp,hl⟩
      · exact ⟨e.symm ▸ hg,e.le,.inl e⟩
      · exact ⟨hp,hl,.inr e⟩
    exact hx.symm ▸ he v.length p q r
  · have np := Nat.cast_nonneg (α:=ℝ) N
    rw [abs_le]
    constructor <;> linarith only [hB,mul_le_mul_of_nonneg_left (h.rest _ ha v hx) np,
      mul_le_mul_of_nonneg_left ((circle_law C).rest _ hc v hx) np,
      mul_nonneg np (h.nn v),mul_nonneg np (C.nonneg v)]

theorem Law.longer (h : Law μ) (a : Bool) {i j : ℕ} (hij : i ≤ j) :
    μ (List.replicate j a) ≤ μ (List.replicate i a) := by
  have e := h.before (List.replicate i a) (List.replicate (j-i) a)
  rwa [← List.replicate_add,Nat.add_sub_of_le hij] at e

theorem all_same (through : Bool) (hN : 0 < N) (hg : 0 < G) (hB : (N:ℝ)/2 ≤ B)
    (h : Law μ) (a : Bool) (ha : 1/2 ≤ μ [a])
    (he : (N:ℝ)-B ≤ N*μ (List.replicate G a)) :
    ∃ C : Circle Bool, C.size = N ∧ ∀ v, tests through G v →
      |(N:ℝ)*C.mass v - N*μ v| ≤ B := by
  obtain ⟨C,sz,hc⟩ := constant_circle hN a
  have ca : C.mass [a] = 1 := by simpa using hc 1
  refine ⟨C,sz,reduction through hg hB h a ha C (by rw [ca]; norm_num) ?_⟩
  intro k _ hk _
  rw [hc,mul_one,abs_le]
  have np := Nat.cast_nonneg (α:=ℝ) N
  exact ⟨by linarith [mul_le_of_le_one_right np (h.bound (List.replicate k a))],
    by linarith [mul_le_mul_of_nonneg_left (h.longer a hk) np]⟩

theorem fixed_half (hN : 2 ≤ N) (hs : N+1 < 2*G) : possible false N G ((N:ℝ)/2) := by
  intro μ h
  have hg : 0 < G := by omega
  obtain ⟨a,ha⟩ := h.majority
  by_cases he : (N:ℝ)-N/2 ≤ N*μ (List.replicate G a)
  · exact all_same false (by omega) hg le_rfl h a ha he
  let L := (N+1)/2
  have l : 0 < L := by omega
  have r : L < N := by omega
  have lo : (N:ℝ) ≤ 2*L := by exact_mod_cast (show N ≤ 2*L by omega)
  obtain ⟨C,sz,hl,hm⟩ := blocks a L l r
  have ca : 1/2 ≤ C.mass [a] := by
    apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ) by positivity)
    linarith
  refine ⟨C,sz,reduction false hg le_rfl h a ha C ca ?_⟩
  intro k hk _ eq
  have ke := eq.resolve_right (by decide)
  subst k
  have lg : (L:ℝ)+1 ≤ G := by exact_mod_cast (show L+1 ≤ G by omega)
  rw [hm G hg,max_eq_right (by linarith),abs_le]
  constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (h.nn (List.replicate G a))]

end Observer.Bits
end

-- RHBinaryChord.lean

noncomputable section
namespace Observer.Bits
variable {N G : ℕ} {μ : List Bool → ℝ} {B : ℝ}

theorem Law.loss (h : Law μ) (a : Bool) (j : ℕ) :
    μ (List.replicate j a) - μ (List.replicate (j+1) a) = μ ((!a)::List.replicate j a) := by
  have e := h.left (List.replicate j a)
  rw [List.replicate_succ]
  rw [Fintype.sum_bool] at e
  cases a <;> simp <;> linarith

theorem Law.decreasing (h : Law μ) (a : Bool) {i j : ℕ} (hij : i ≤ j) :
    μ ((!a)::List.replicate j a) ≤ μ ((!a)::List.replicate i a) := by
  have e := h.before ((!a)::List.replicate i a) (List.replicate (j-i) a)
  rwa [List.cons_append,← List.replicate_add,Nat.add_sub_of_le hij] at e

theorem Law.average (h : Law μ) (a : Bool) (k : ℕ) :
    (k:ℝ)*μ ((!a)::List.replicate k a) ≤ 1-μ (List.replicate k a) := by
  induction k with
  | zero => simp [h.root]
  | succ k ih =>
    have e := mul_le_mul_of_nonneg_left (h.decreasing a (Nat.le_succ k)) (Nat.cast_nonneg (α:=ℝ) k)
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [ih,e,h.decreasing a (Nat.le_succ k),h.loss a k]

theorem Law.chord (h : Law μ) (a : Bool) {k j : ℕ} (hkj : k ≤ j) :
    (k:ℝ)*(1-μ (List.replicate j a)) ≤ (j:ℝ)*(1-μ (List.replicate k a)) := by
  induction j, hkj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hej ih =>
    have e := mul_le_mul_of_nonneg_left (h.decreasing a hej) (Nat.cast_nonneg (α:=ℝ) k)
    rw [Nat.cast_add,Nat.cast_one]
    have f := congrArg (fun x => (k:ℝ)*x) (h.loss a j)
    dsimp only at f
    linarith only [ih,e,f,h.average a k]

theorem envelope (h : Law μ) (a : Bool) (hg : 0 < G) (hb : 0 ≤ B)
    (hs : (N:ℝ)*G ≤ B*(N+G)) (he : (N:ℝ)*μ (List.replicate G a) ≤ N-B)
    (k : ℕ) (hk : k ≤ G) : (N:ℝ)*μ (List.replicate k a) ≤ max ((N:ℝ)-k) 0 + B := by
  have aux (i : ℕ) (hi : i ≤ G) (hin : i ≤ N) :
      (N:ℝ)*μ (List.replicate i a) ≤ N-i+B := by
    have kn : (i:ℝ) ≤ N := by exact_mod_cast hin
    have e : (i:ℝ)*(G-B) ≤ G*B := by
      rcases le_total 0 ((G:ℝ)-B) with t|t
      · linarith only [mul_le_mul_of_nonneg_right kn t,hs]
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) t)
          (mul_nonneg (Nat.cast_nonneg _) hb)
    apply le_of_mul_le_mul_left _ (show 0 < (G:ℝ) by positivity)
    have c := mul_le_mul_of_nonneg_left (h.chord a hi) (Nat.cast_nonneg (α:=ℝ) N)
    have d := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) i)
    linarith only [e,c,d]
  rcases le_total k N with e|e
  · exact (aux k hk e).trans (add_le_add_right (le_max_left _ _) _)
  · have e' := mul_le_mul_of_nonneg_left (h.longer a e) (Nat.cast_nonneg (α:=ℝ) N)
    linarith only [e',aux N (e.trans hk) le_rfl,le_max_right ((N:ℝ)-k) 0]

end Observer.Bits
end

-- RHBinaryWindow.lean

noncomputable section
namespace Observer.Bits
open Finset
variable {N G : ℕ} {μ : List Bool → ℝ} {B : ℝ}

theorem cutoff (h : Law μ) (a : Bool) (ha : 1/2 ≤ μ [a]) (hg : 0 < G) :
    ∃ K : ℕ, 0 < K ∧ ∀ k ≤ G, k ≤ K ↔ 1/2 ≤ μ (List.replicate k a) := by
  let S := (range (G+1)).filter fun k => 1/2 ≤ μ (List.replicate k a)
  have h1 : 1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa using ha⟩
  have ne : S.Nonempty := ⟨1,h1⟩
  refine ⟨S.max' ne,le_max' S _ h1,?_⟩
  intro k hk
  exact ⟨fun e => (mem_filter.mp (max'_mem S ne)).2.trans (h.longer a e),
    fun e => le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr (by omega),e⟩)⟩

theorem through_upper (hN : 2 ≤ N) (hg : 0 < G) (hb : (N:ℝ)/2 ≤ B)
    (hs : (N:ℝ)*G ≤ B*(N+G)) : possible true N G B := by
  intro μ h
  have np := Nat.cast_nonneg (α:=ℝ) N
  obtain ⟨a,ha⟩ := h.majority
  rcases le_total ((N:ℝ)-B) ((N:ℝ)*μ (List.replicate G a)) with he|he
  · exact all_same true (by omega) hg hb h a ha he
  obtain ⟨K,hK,cut⟩ := cutoff h a ha hg
  let L := min (N-1) (K+N/2)
  have hl : 0 < L := by omega
  have hr : L < N := by omega
  have half : (N:ℝ) ≤ 2*L := by exact_mod_cast (show N ≤ 2*L by omega)
  obtain ⟨C,sz,ea,run⟩ := blocks a L hl hr
  have ca : 1/2 ≤ C.mass [a] := by
    apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ) by positivity)
    linarith
  refine ⟨C,sz,reduction true hg hb h a ha C ca ?_⟩
  intro k hpos hk _
  have p := mul_nonneg np (h.nn (List.replicate k a))
  have q := mul_nonneg np (C.nonneg (List.replicate k a))
  have p' := mul_le_of_le_one_right np (h.bound (List.replicate k a))
  have q' := mul_le_of_le_one_right np (C.bound (List.replicate k a))
  rw [abs_le]
  by_cases hle : k ≤ K
  · have t := mul_le_mul_of_nonneg_left ((cut k hk).mp hle) np
    refine ⟨?_,by linarith⟩
    rw [run k hpos]
    by_cases e : L+1 = N
    · have f : (L:ℝ)+1 = N := by exact_mod_cast e
      rw [f]
      linarith only [envelope h a hg (by linarith : 0 ≤ B) hs he k hk]
    · have r : (N:ℝ)+2*k ≤ 2*(L+1) := by
        exact_mod_cast (show N+2*k ≤ 2*(L+1) by omega)
      linarith only [r,hb,p',le_max_left ((L:ℝ)+1-k) 0]
  · have t := mul_le_mul_of_nonneg_left (le_of_not_ge (mt (cut k hk).mpr hle)) np
    refine ⟨by linarith,?_⟩
    have r : 2*((L:ℝ)+1) ≤ N+2*k := by
      exact_mod_cast (show 2*(L+1) ≤ N+2*k by omega)
    rw [run k hpos]
    have c : max ((L:ℝ)+1-k) 0 ≤ B := max_le (by linarith) (by linarith)
    linarith only [c,p]

end Observer.Bits
end

-- RHBinaryWrap.lean

noncomputable section
namespace Observer.Bits
variable {N G : ℕ}

theorem dichotomy (C : Circle Bool) (a : Bool) :
    C.mass [a] = 1 ∨ C.mass (List.replicate C.size a) = 0 := by
  have h := circle_law C
  rcases (C.nonneg [!a]).eq_or_lt with e|e
  · left; linarith only [h.other a,e]
  right
  by_contra hn
  have p := (C.nonneg _).lt_of_ne (Ne.symm hn)
  have l := cost C a e _ C.positive p
  have z := h.other a
  have eq : (C.size:ℝ)*C.mass [a] + C.size*C.mass [!a] = C.size := by
    rw [← mul_add,z,mul_one]
  linarith only [l,eq,C.quantum _ p,C.quantum _ e]

theorem wrap_lower (hn : 0 < N) (hg : N < G) :
    forced true N G ((N:ℝ)*G/(N+G)) := by
  have gp : 0 < G := by omega
  obtain ⟨D,hd,_,h⟩ := blocks (N:=N+G) false (N+G-1) (by omega) (by omega)
  have e (k : ℕ) (hp : 0 < k) (hk : k ≤ N+G) :
      ((N:ℝ)+G)*D.mass (List.replicate k false) = (N:ℝ)+G-k := by
    have eq := h k hp
    rw [Nat.cast_sub (by omega),Nat.cast_one,Nat.cast_add,sub_add_cancel] at eq
    rwa [max_eq_left (sub_nonneg.mpr (by exact_mod_cast hk))] at eq
  refine ⟨D.mass,circle_law D,?_⟩
  intro C sz
  have pp : 0 < (N:ℝ)+G := by positivity
  rcases dichotomy C false with hC|hC
  · refine ⟨_,test_pure true false G,?_⟩
    rw [(circle_law C).one false hC,mul_one,div_le_iff₀ pp]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_abs_self _) pp.le)
    have hmul := congrArg (fun x => (N:ℝ)*x) (e G gp (by omega))
    dsimp only at hmul
    linarith only [hmul]
  · rw [sz] at hC
    refine ⟨List.replicate N false,.inr ⟨rfl,by simpa using hn,by simpa using hg.le⟩,?_⟩
    rw [hC,mul_zero,zero_sub,abs_neg,div_le_iff₀ pp]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_abs_self _) pp.le)
    have hmul := congrArg (fun x => (N:ℝ)*x) (e N hn (by omega))
    dsimp only at hmul
    linarith only [hmul]

theorem singleton (through : Bool) (hg : 2 ≤ G) :
    possible through 1 G 1 ∧ forced through 1 G 1 := by
  constructor
  · intro μ h
    obtain ⟨C,sz,_⟩ := constant_circle (N:=1) (by decide) true
    refine ⟨C,sz,?_⟩
    intro v _
    rw [Nat.cast_one,one_mul,one_mul,abs_le]
    constructor <;> linarith only [C.nonneg v,C.bound v,h.nn v,h.bound v]
  · obtain ⟨D,sz,p⟩ := binary_cycles 1
    norm_num at sz
    have hz (a : Bool) : D.mass (List.replicate G a) = 0 := by
      have small (b : Bool) : D.mass [b] = 1/2 := by simpa using p [b] rfl
      have e := (dichotomy D a).resolve_left (by rw [small]; norm_num)
      exact le_antisymm (((circle_law D).longer a (show D.size ≤ G by omega)).trans_eq e) (D.nonneg _)
    refine ⟨D.mass,circle_law D,?_⟩
    intro C hc
    have h := circle_law C
    obtain ⟨a,ha⟩ := h.majority
    have eq := (dichotomy C a).resolve_right (by rw [hc]; simp; linarith)
    refine ⟨_,test_pure through a G,?_⟩
    rw [h.one a eq,hz]; norm_num

end Observer.Bits
end

-- RHBinaryExact.lean

noncomputable section
namespace Observer.Bits
variable {N G : ℕ}

def value (through : Bool) (N G : ℕ) : ℝ :=
  if 2*G ≤ N+1 then (G:ℝ)-1/2
  else if N = 1 then 1
  else if through = true ∧ N < G then (N:ℝ)*G/(N+G)
  else (N:ℝ)/2

theorem all_lengths (through : Bool) (hn : 0 < N) (hg : 0 < G) :
    possible through N G ((G:ℝ)-1/2) := by
  intro μ h
  obtain ⟨C,sz,hw⟩ := binary_counts μ h.nn h.root h.right h.left hn
  refine ⟨C,sz,?_⟩
  intro v hv
  have e : 0 < v.length ∧ v.length ≤ G := by
    rcases hv with e|⟨_,p,q⟩
    · omega
    · exact ⟨p,q⟩
  exact (hw v (List.ne_nil_of_length_pos e.1)).trans
    (sub_le_sub (Nat.cast_le.mpr e.2) le_rfl)

end Observer.Bits

namespace Observer
open Bits
variable {N G : ℕ}

/-- With 'through' false we test words of length G alone. With true we
test every nonempty word of length at most G on the same ring. -/
theorem binary_minimax (through : Bool) (hn : 0 < N) (hg : 0 < G) :
    possible through N G (value through N G) ∧ forced through N G (value through N G) := by
  by_cases e : 2*G ≤ N+1
  · rw [value,if_pos e]
    exact ⟨all_lengths through hn hg,long_lower through hg e⟩
  rw [value,if_neg e]
  by_cases one : N = 1
  · rw [if_pos one,one]
    exact singleton through (by omega)
  rw [if_neg one]
  have hN : 2 ≤ N := by omega
  cases through with
  | false =>
    rw [if_neg (by simp)]
    exact ⟨fixed_half hN (by omega),short_lower false hg (by omega)⟩
  | true =>
    by_cases w : N < G
    · rw [if_pos ⟨rfl,w⟩]
      have p : 0 < (N:ℝ)+G := by positivity
      have le : (N:ℝ) ≤ G := by exact_mod_cast w.le
      have hb : (N:ℝ)/2 ≤ (N:ℝ)*G/(N+G) := by
        rw [le_div_iff₀ p]
        linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α:=ℝ) N)]
      exact ⟨through_upper hN hg hb (by rw [div_mul_cancel₀ _ p.ne']),wrap_lower hn w⟩
    · rw [if_neg (fun h => w h.2)]
      have le : (G:ℝ) ≤ N := by exact_mod_cast le_of_not_gt w
      refine ⟨through_upper hN hg le_rfl ?_,short_lower true hg (by omega)⟩
      linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α:=ℝ) N)]

def binaryAdequate (G N : ℕ) (δ : ℝ) : Prop :=
  ∀ μ : List Bool → ℝ, (∀ w, 0 ≤ μ w) → μ [] = 1 → consistent μ → stationary μ →
    ∃ C : Circle Bool, C.size = N ∧ ∀ v : List Bool, v.length ≤ G → |C.mass v - μ v| < δ

theorem binary_threshold (hn : 0 < N) (hg : 0 < G) {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/2) :
    binaryAdequate G N δ ↔ ((G:ℝ)-1/2)/δ < N := by
  have np : 0 < (N:ℝ) := by positivity
  rw [div_lt_iff₀ hd]
  constructor
  · intro h
    have obstruction (B : ℝ) (hb : forced true N G B) : B < N*δ := by
      obtain ⟨μ,hμ,hf⟩ := hb
      obtain ⟨C,sz,he⟩ := h μ hμ.nn hμ.root hμ.right hμ.left
      obtain ⟨v,hv,hl⟩ := hf C sz
      have len : v.length ≤ G := hv.elim (fun e => e.le) (fun t => t.2.2)
      rw [← mul_sub,abs_mul,abs_of_pos np] at hl
      exact hl.trans_lt (mul_lt_mul_of_pos_left (he v len) np)
    by_cases e : 2*G ≤ N+1
    · exact obstruction _ (long_lower true hg e)
    · have bad := obstruction _ (short_lower true hg (by omega : N < 2*G))
      linarith only [bad,mul_le_mul_of_nonneg_left hu np.le]
  · intro he μ nn root hc ht
    obtain ⟨C,sz,hw⟩ := all_lengths true hn hg μ ⟨nn,root,hc,ht⟩
    refine ⟨C,sz,?_⟩
    intro v hv
    by_cases e : v = []
    · simpa [e,C.root,root] using hd
    have le := hw v (.inr ⟨rfl,List.length_pos_of_ne_nil e,hv⟩)
    rw [← mul_sub,abs_mul,abs_of_pos np] at le
    exact lt_of_mul_lt_mul_left (le.trans_lt he) np.le

end Observer
end

-- RHFixedQuota.lean

noncomputable section
namespace Observer.Fixed
open Finset
variable {A : Type} [Fintype A] [DecidableEq A]

/-- Fill integer intervals up to any prescribed total between the endpoint sums. -/
theorem fill (l u : A → ℤ) (h : ∀ a, l a ≤ u a) (n : ℤ)
    (hl : ∑ a, l a ≤ n) (hu : n ≤ ∑ a, u a) :
    ∃ f : A → ℤ, (∀ a, l a ≤ f a ∧ f a ≤ u a) ∧ ∑ a, f a = n := by
  by_cases e : ∑ a, l a = n
  · exact ⟨l,fun a => ⟨le_rfl,h a⟩,e⟩
  have hs : ∑ a, l a < ∑ a, u a := (lt_of_le_of_ne hl e).trans_le hu
  obtain ⟨a,_,ha⟩ := exists_lt_of_sum_lt hs
  let l' (i : A) := l i + if i = a then 1 else 0
  have eq : ∑ i, l' i = ∑ i, l i + 1 := by simp [l',sum_add_distrib]
  have step (i) : l i ≤ l' i ∧ l' i ≤ u i := by
    dsimp [l']
    split
    · subst i; omega
    · simp [h]
  obtain ⟨f,hf,hg⟩ := fill l' u (fun i => (step i).2) n (by omega) hu
  exact ⟨f,fun i => ⟨(step i).1.trans (hf i).1,(hf i).2⟩,hg⟩
termination_by (n - ∑ a, l a).toNat
decreasing_by
  change (n - ∑ i, l' i).toNat < (n - ∑ i, l i).toNat
  rw [eq]
  omega

def unit (A : Type) [Fintype A] : ℝ := 1 / Fintype.card A

omit [DecidableEq A] in
theorem sizes (hd : 2 ≤ Fintype.card A) :
    0 < unit A ∧ unit A ≤ 1/2 ∧ (Fintype.card A:ℝ) * unit A = 1 := by
  have h : (2:ℝ) ≤ Fintype.card A := by exact_mod_cast hd
  have t : (0:ℝ) < Fintype.card A := by linarith
  unfold unit
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) h,
    mul_one_div_cancel t.ne'⟩

theorem apportion (hd : 2 ≤ Fintype.card A) (p : A → ℝ) (N : ℕ)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = N) :
    ∃ f : A → ℤ, (∀ i, 0 ≤ (f i:ℝ)) ∧ (∑ i, (f i:ℝ)) = N ∧
      ∀ i, |p i - f i| ≤ 1 - unit A := by
  haveI : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨he,hs,h1⟩ := sizes hd
  let l (i : A) := ⌈p i - (1-unit A)⌉
  let u (i : A) := ⌊p i + (1-unit A)⌋
  have lp (i) : (l i:ℝ) < p i + unit A := by
    dsimp only [l]
    linarith only [Int.ceil_lt_add_one (p i - (1-unit A))]
  have up (i) : p i - unit A < u i := by
    dsimp only [u]
    linarith only [Int.lt_floor_add_one (p i + (1-unit A))]
  have bound (i) : l i ≤ u i :=
    Int.le_floor.mpr (by linarith only [lp i,hs])
  have hl : ∑ i, l i < (N:ℤ)+1 := by
    have e := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => lp i)
    rw [sum_add_distrib,ht,sum_const,card_univ,nsmul_eq_mul,h1] at e
    exact_mod_cast e
  have hu : (N:ℤ)-1 < ∑ i, u i := by
    have e := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => up i)
    rw [sum_sub_distrib,ht,sum_const,card_univ,nsmul_eq_mul,h1] at e
    exact_mod_cast e
  obtain ⟨f,hf,hg⟩ := fill l u bound N (by omega) (by omega)
  have near (i) : |p i - f i| ≤ 1 - unit A := by
    have a := Int.ceil_le.mp (hf i).1
    have b := Int.le_floor.mp (hf i).2
    rw [abs_le]
    constructor <;> linarith only [a,b]
  refine ⟨f,?_,by exact_mod_cast hg,near⟩
  intro i
  have h : (-1:ℝ) < f i := by linarith only [he,hp i,(abs_le.mp (near i)).2]
  have hh : (-1:ℤ) < f i := by exact_mod_cast h
  exact_mod_cast (show 0 ≤ f i by omega)

end Observer.Fixed
end

-- RHFixedLaw.lean

noncomputable section
namespace Observer.Fixed
open Finset PairRound Sharp
variable {A : Type} [Fintype A] [DecidableEq A] {N : ℕ}

structure Law (μ : List A → ℝ) : Prop where
  nn : ∀ w, 0 ≤ μ w
  root : μ [] = 1
  right : consistent μ
  left : stationary μ

variable {μ : List A → ℝ}

theorem Law.before (h : Law μ) (v z : List A) : μ (v ++ z) ≤ μ v :=
  (single_le_sum (f := fun u => μ (v ++ u)) (fun _ _ => h.nn _) ((mem_words z.length z).mpr rfl)).trans_eq
    (cylinder_total μ h.right _ v)

omit [DecidableEq A] in
theorem Law.drop (h : Law μ) (a : A) (w : List A) : μ (a::w) ≤ μ w :=
  (single_le_sum (f := fun i => μ (i::w)) (fun _ _ => h.nn _) (mem_univ a)).trans_eq (h.left w)

def exits (μ : List A → ℝ) (a : A) := μ [a] - μ [a,a]

theorem Law.run (h : Law μ) (a : A) (k : ℕ) :
    μ [a] - (k:ℝ)*exits μ a ≤ μ (List.replicate (k+1) a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let z := List.replicate k a
    have sub (b : A) (_ : b ∈ univ.erase a) : μ (b::a::z) ≤ μ [b,a] :=
      h.before [b,a] z
    have e := sum_le_sum sub
    have ext := add_sum_erase univ (fun b => μ (b::a::z)) (mem_univ a)
    have init := add_sum_erase univ (fun b => μ [b,a]) (mem_univ a)
    rw [h.left] at ext init
    rw [List.replicate_succ] at ih
    rw [List.replicate_succ,List.replicate_succ,Nat.cast_add,Nat.cast_one]
    unfold z at *
    unfold exits at *
    linarith only [ih,e,ext,init]

theorem Law.mixed (h : Law μ) (a : A) (z : List A)
    (hz : z ≠ List.replicate z.length a) : μ (a::z) ≤ exits μ a := by
  induction z with
  | nil => simp at hz
  | cons b z ih =>
    by_cases hab : a = b
    · subst b
      exact (h.drop _ _).trans (ih (by simpa [List.replicate_succ] using hz))
    have e := h.right [a]
    simp only [List.cons_append,List.nil_append] at e
    have ha := add_sum_erase univ (fun i => μ [a,i]) (mem_univ a)
    have hb := single_le_sum (f := fun i => μ [a,i]) (fun i _ => h.nn _)
      (mem_erase.mpr ⟨Ne.symm hab,mem_univ b⟩)
    apply (h.before [a,b] z).trans
    unfold exits
    linarith only [e,ha,hb]

theorem circle_law (C : Circle A) : Law C.mass := ⟨C.nonneg,C.root,C.consis,C.shifts⟩

omit [Fintype A] in
theorem counts_whole (C : Circle A) (v : List A) : whole ((C.size:ℝ)*C.mass v) := by
  classical
  rw [C.total]
  apply inactive
  intro i _
  rcases hit_one C v i with e|e
  · exact ⟨0,by simpa using e⟩
  · exact ⟨1,by simpa using e⟩

def mixture (N : ℕ) (t : A → ℝ) (v : List A) := (∑ a, t a * repeatMass a v) / N

theorem mix_law (hN : 0 < N) (t : A → ℝ) (ht : ∀ a, 0 ≤ t a)
    (hs : ∑ a, t a = N) : Law (mixture N t) := by
  have nn (a : A) (w : List A) : 0 ≤ repeatMass a w := by
    induction w with
    | nil => simp [repeatMass,wordMass]
    | cons i w ih =>
      unfold repeatMass at *
      rw [wordMass]
      split <;> simp [ih]
  refine ⟨fun w => div_nonneg (sum_nonneg fun a _ => mul_nonneg (ht a) (nn a w))
    (Nat.cast_nonneg _),?_,?_,?_⟩
  · simp [mixture,repeatMass,wordMass,hs,div_self (by positivity : (N:ℝ) ≠ 0)]
  · intro w
    unfold mixture
    rw [← sum_div,sum_comm]
    simp [repeatMass,wordMass_append,wordMass,← mul_sum]
  · intro w
    unfold mixture
    rw [← sum_div,sum_comm]
    simp [repeatMass,wordMass,← mul_sum]

theorem mix_pure (hN : 0 < N) (t : A → ℝ) (a : A) (k : ℕ) :
    (N:ℝ)*mixture N t (List.replicate (k+1) a) = t a := by
  have same (m : ℕ) : repeatMass a (List.replicate m a) = 1 := by
    induction m with
    | zero => simp [repeatMass,wordMass]
    | succ m ih => simp [List.replicate_succ,repeatMass,wordMass] at ih ⊢; exact ih
  have diff (b : A) (_ : b ∈ univ) (h : b ≠ a) :
      t b * repeatMass b (List.replicate (k+1) a) = 0 := by
    simp [List.replicate_succ,repeatMass,wordMass,h.symm]
  rw [mixture,mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0),
    sum_eq_single a diff (by simp),same,mul_one]

end Observer.Fixed
end

-- RHFixedSparse.lean

noncomputable section
namespace Observer.Fixed
open Finset PairRound
variable {A : Type} [Fintype A] [DecidableEq A] {N : ℕ} {μ : List A → ℝ}

theorem exact_letters (hN : 0 < N) (n : A → ℤ)
    (hn : ∀ a, 0 ≤ (n a:ℝ)) (ht : ∑ a, (n a:ℝ) = N) :
    ∃ C : Circle A, C.size = N ∧ (∀ a, (N:ℝ)*C.mass [a] = n a) ∧
      ∀ a (k : ℕ), (n a:ℝ)-k ≤ N*C.mass (List.replicate (k+1) a) := by
  let t (a : A) : ℝ := n a
  have h := mix_law hN t hn ht
  obtain ⟨C,hs,hc⟩ := sharp_counts _ h.nn h.root h.right h.left hN
  have e (a) (k : ℕ) :
      |(N:ℝ)*C.mass (List.replicate (k+1) a) - n a| ≤ k := by
    have ec := hc (List.replicate (k+1) a) (by simp [List.replicate_succ])
    rw [mix_pure hN,List.length_replicate,Nat.cast_add,Nat.cast_one] at ec
    apply Bits.shrink _ k ec
    rw [← hs]
    exact (counts_whole C _).sub ⟨n a,rfl⟩
  refine ⟨C,hs,fun a => sub_eq_zero.mp (by simpa using e a 0),?_⟩
  intro a k
  linarith only [(abs_le.mp (e a k)).1]

theorem rounded (hd : 2 ≤ Fintype.card A) (h : Law μ) (hN : 0 < N) :
    ∃ C : Circle A, C.size = N ∧ (∀ a, |(N:ℝ)*μ [a] - N*C.mass [a]| ≤ 1 - unit A) ∧
      ∀ a, (N:ℝ)*exits C.mass a ≤ 1 := by
  have ht : ∑ a, (N:ℝ)*μ [a] = N := by
    rw [← mul_sum,h.left [],h.root,mul_one]
  obtain ⟨n,hn,hs,he⟩ := apportion hd _ N
    (fun a => mul_nonneg (Nat.cast_nonneg _) (h.nn [a])) ht
  obtain ⟨C,sz,letters,run⟩ := exact_letters hN n hn hs
  refine ⟨C,sz,fun a => by rw [letters]; exact he a,fun a => ?_⟩
  have r := run a 1
  simp [List.replicate_succ] at r
  rw [exits,mul_sub,letters]
  linarith only [r]

/-- The same construction works when each letter has at most one expected
departure in N starts. A one-letter test needs no departure bound. -/
theorem sparse_word (hd : 2 ≤ Fintype.card A) (h : Law μ)
    (C : Circle A) (q : ∀ a, |(N:ℝ)*μ [a] - N*C.mass [a]| ≤ 1 - unit A)
    (hc : ∀ a, (N:ℝ)*exits C.mass a ≤ 1)
    (v : List A) (hne : v ≠ []) (hx : 2 ≤ v.length → ∀ a, (N:ℝ)*exits μ a ≤ 1) :
    |(N:ℝ)*C.mass v - N*μ v| ≤ (v.length:ℝ) - unit A := by
  rcases v with _|⟨a,z⟩
  · contradiction
  by_cases empty : z = []
  · subst z; simpa [abs_sub_comm] using q a
  have hp : 1 ≤ z.length := List.length_pos_of_ne_nil empty
  have hpos : (1:ℝ) ≤ z.length := by exact_mod_cast hp
  have limit := hx (by simp; omega) a
  have np := Nat.cast_nonneg (α:=ℝ) N
  have nk := Nat.cast_nonneg (α:=ℝ) z.length
  have e := abs_le.mp (q a)
  have x := mul_le_mul_of_nonneg_left (h.before [a] z) np
  have y := mul_le_mul_of_nonneg_left ((circle_law C).before [a] z) np
  simp only [List.cons_append,List.nil_append] at x y
  rw [List.length_cons,Nat.cast_add,Nat.cast_one,abs_le]
  by_cases ez : z = List.replicate z.length a
  · have lo := mul_le_mul_of_nonneg_left ((circle_law C).run a z.length) np
    have hi := mul_le_mul_of_nonneg_left (h.run a z.length) np
    rw [List.replicate_succ,← ez] at lo hi
    constructor
    · linarith only [lo,e.2,x,mul_le_mul_of_nonneg_left (hc a) nk]
    · linarith only [e.1,y,hi,mul_le_mul_of_nonneg_left limit nk]
  · have t := (mul_le_mul_of_nonneg_left (h.mixed a z ez) np).trans limit
    have u := (mul_le_mul_of_nonneg_left ((circle_law C).mixed a z ez) np).trans (hc a)
    have hu := (sizes hd).2.1
    constructor
    · linarith only [t,hpos,hu,mul_nonneg np (C.nonneg (a::z))]
    · linarith only [u,hpos,hu,mul_nonneg np (h.nn (a::z))]

end Observer.Fixed

namespace Observer
open Fixed
variable {A : Type} [Fintype A] [DecidableEq A] {N : ℕ}

theorem sparse_counts (hd : 2 ≤ Fintype.card A) (μ : List A → ℝ)
    (hn : ∀ w, 0 ≤ μ w) (ho : μ [] = 1) (hr : consistent μ) (hl : stationary μ)
    (hN : 0 < N) (hx : ∀ a, (N:ℝ)*(μ [a]-μ [a,a]) ≤ 1) :
    ∃ C : Circle A, C.size = N ∧ ∀ v : List A, v ≠ [] →
      |(N:ℝ)*C.mass v - N*μ v| ≤ (v.length:ℝ) - 1/Fintype.card A := by
  have h : Law μ := ⟨hn,ho,hr,hl⟩
  obtain ⟨C,hc,q,b⟩ := rounded hd h hN
  exact ⟨C,hc,fun v hv => sparse_word hd h C q b v hv (fun _ => hx)⟩

end Observer
end

-- RHFixedLower.lean

noncomputable section
namespace Observer.Fixed
open Finset
variable {A : Type} [Fintype A] [DecidableEq A] {N G : ℕ}

/-- Give each letter an integer quota at least G, for a total of N+1. -/
theorem quotas [Nonempty A] (hs : Fintype.card A * G ≤ N+1) :
    ∃ m : A → ℕ, (∀ a, G ≤ m a) ∧ ∑ a, m a = N+1 := by
  obtain ⟨b⟩ := ‹Nonempty A›
  refine ⟨fun a => G + if a = b then N+1-Fintype.card A*G else 0,
    fun a => Nat.le_add_right _ _,?_⟩
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul]
  simp only [sum_ite_eq',mem_univ,if_true]
  omega

theorem deficit (C : Circle A) (hC : C.size = N) (m : A → ℕ) (hm : ∑ a, m a = N+1) :
    ∃ a, (N:ℝ)*C.mass [a] ≤ (m a:ℝ)-1 := by
  by_contra! h
  have large (a) : (m a:ℝ) ≤ (N:ℝ)*C.mass [a] := by
    obtain ⟨i,hi⟩ := counts_whole C [a]
    rw [hC] at hi
    have e := (h a).trans_eq hi
    have j : (m a:ℤ)-1 < i := by exact_mod_cast e
    rw [hi]
    exact_mod_cast (show (m a:ℤ) ≤ i by omega)
  have e := sum_le_sum (fun a (_ : a ∈ univ) => large a)
  have tot : ∑ a, C.mass [a] = 1 := by simpa only [C.root] using C.shifts []
  rw [← mul_sum,tot,mul_one,← Nat.cast_sum,hm,Nat.cast_add,Nat.cast_one] at e
  linarith only [e]

omit [Fintype A] in
theorem loss [Nontrivial A] (C : Circle A) (a : A) (hg : 0 < G)
    (pos : ∀ i, 0 < C.mass (List.replicate G i)) :
    (G:ℝ)-1 ≤ C.size * (C.mass [a] - C.mass (List.replicate G a)) := by
  obtain ⟨s,he⟩ := start_of_mass C _ (pos a)
  obtain ⟨b,hb⟩ := exists_ne a
  obtain ⟨u,hu⟩ := start_of_mass C _ (pos b)
  have hu' : C.letter u ≠ a := by
    intro hh
    obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
    simp [hl,List.replicate_succ,hit,hh,hb.symm] at hu
  have hl := run_loss C a u hu' G hg s he
  rwa [Nat.cast_sub hg,Nat.cast_one] at hl

end Observer.Fixed

namespace Observer
open Fixed Finset
variable {A : Type} [Fintype A] [DecidableEq A] {N G : ℕ}

/-- Sharpness for every sufficiently large prescribed size, already among
mixtures of constant sequences. The attaining law may vary with N. -/
theorem fixed_lower (hd : 2 ≤ Fintype.card A) (hg : 0 < G)
    (hs : Fintype.card A * G ≤ N+1) :
    ∃ μ : List A → ℝ, (∀ v, 0 ≤ μ v) ∧ μ [] = 1 ∧ consistent μ ∧ stationary μ ∧
      (∀ a, μ [a] = μ [a,a]) ∧
      ∀ C : Circle A, C.size = N → ∃ v : List A, v.length = G ∧
        (G:ℝ) - 1/Fintype.card A ≤ |(N:ℝ)*C.mass v - N*μ v| := by
  haveI : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp hd
  have large := le_trans hd (Nat.le_mul_of_pos_right (Fintype.card A) hg)
  have hN : 0 < N := by omega
  have np : (0:ℝ) < N := by positivity
  obtain ⟨m,lo,tot⟩ := quotas hs
  obtain ⟨_,hu,eq⟩ := sizes hd
  let t (a : A) := (m a:ℝ) - unit A
  have nn (a) : 0 ≤ t a := by
    have h : (1:ℝ) ≤ m a := by exact_mod_cast (show 1 ≤ m a from le_trans hg (lo a))
    dsimp [t]
    linarith only [h,hu]
  have ts : ∑ a, t a = N := by
    unfold t
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,eq,← Nat.cast_sum,tot]
    push_cast
    ring
  have law := mix_law hN t nn ts
  refine ⟨mixture N t,law.nn,law.root,law.right,law.left,?_,?_⟩
  · intro a
    apply mul_left_cancel₀ np.ne'
    exact (mix_pure hN t a 0).trans (mix_pure hN t a 1).symm
  intro C sz
  have target (a) : (N:ℝ)*mixture N t (List.replicate G a) = (m a:ℝ) - unit A := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
    rw [hk]
    exact mix_pure hN t a k
  suffices ∃ a, N*C.mass (List.replicate G a) ≤ (m a:ℝ) - G by
    obtain ⟨a,ha⟩ := this
    refine ⟨List.replicate G a,List.length_replicate ..,?_⟩
    rw [target]
    apply le_trans _ (neg_le_abs _)
    unfold unit
    linarith only [ha]
  by_cases h : ∀ a, 0 < C.mass (List.replicate G a)
  · obtain ⟨a,ha⟩ := deficit C sz m tot
    have hl := loss C a hg h
    rw [sz,mul_sub] at hl
    exact ⟨a,by linarith only [ha,hl]⟩
  push_neg at h
  obtain ⟨a,ha⟩ := h
  exact ⟨a,(mul_nonpos_of_nonneg_of_nonpos np.le ha).trans
    (sub_nonneg.mpr (Nat.cast_le.mpr (lo a)))⟩

end Observer
end

-- RHFixedSlots.lean

noncomputable section
namespace Observer.Fixed
open Finset
variable {A : Type} [Fintype A] [DecidableEq A]

abbrev Copies (m : A → ℕ) := Σ a, Fin (m a)
abbrev Slots (c : A → A → ℕ) := Σ a, Copies (c a)
abbrev Bins (r s : A → ℕ) := Copies r ⊕ Copies s

theorem copies_sum (m : A → ℕ) (U : Finset A) :
    (∑ x : Copies m, if x.1 ∈ U then 1 else 0) = ∑ a ∈ U, m a := by
  rw [Fintype.sum_sigma]
  apply Eq.trans (b := ∑ a, if a ∈ U then m a else 0)
  · apply sum_congr rfl
    intro a _
    by_cases h : a ∈ U <;> simp [h]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

theorem slots_sum (c : A → A → ℕ) (U V : Finset A) :
    (∑ x : Slots c, if x.1 ∈ U ∧ x.2.1 ∈ V then 1 else 0) =
      ∑ a ∈ U, ∑ b ∈ V, c a b := by
  rw [Fintype.sum_sigma]
  apply Eq.trans (b := ∑ a, if a ∈ U then ∑ b ∈ V, c a b else 0)
  · apply sum_congr rfl
    intro a _
    by_cases e : a ∈ U
    · simpa only [e,true_and,if_true] using copies_sum (c a) V
    · simp [e]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

open scoped Classical in
theorem bins_sum (r s : A → ℕ) (U V : Finset A) :
    (∑ x : Bins r s, if Sum.elim (fun a => a.1 ∈ U) (fun b => b.1 ∈ V) x
       then 1 else 0) = (∑ a ∈ U, r a) + ∑ b ∈ V, s b := by
  classical
  rw [Fintype.sum_sum_type]
  rw [← copies_sum r U,← copies_sum s V]
  apply congrArg₂ (fun x y : ℕ => x+y)
  · apply sum_congr rfl
    intro x _
    by_cases h : x.1 ∈ U <;> simp [h]
  · apply sum_congr rfl
    intro x _
    by_cases h : x.1 ∈ V <;> simp [h]

def allowed {c : A → A → ℕ} {r s : A → ℕ} (x : Slots c) (y : Bins r s) : Prop :=
  Sum.elim (fun a => a.1 = x.1) (fun b => b.1 = x.2.1) y

open scoped Classical in
theorem slot_match (c : A → A → ℕ) (r s : A → ℕ)
    (ht : (∑ a, ∑ b, c a b) = (∑ a, r a) + ∑ b, s b)
    (hc : ∀ U V : Finset A, (∑ a ∈ U, ∑ b ∈ V, c a b) ≤
      (∑ a ∈ U, r a) + ∑ b ∈ V, s b) :
    ∃ f : Slots c ≃ Bins r s, ∀ x, allowed x (f x) := by
  let t (x : Slots c) : Finset (Bins r s) := univ.filter (allowed x)
  have hall (S : Finset (Slots c)) : S.card ≤ (S.biUnion t).card := by
    let U := S.image fun x => x.1
    let V := S.image fun x => x.2.1
    have low : S.card ≤ (∑ a ∈ U, ∑ b ∈ V, c a b) := by
      rw [← slots_sum,sum_boole]
      apply card_le_card
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩
    apply (low.trans (hc U V)).trans
    rw [← bins_sum,sum_boole]
    apply card_le_card
    intro y hy
    have e := (mem_filter.mp hy).2
    rcases y with a|b
    · obtain ⟨x,hx,he⟩ := mem_image.mp (show a.1 ∈ U from e)
      exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,he.symm⟩⟩
    · obtain ⟨x,hx,he⟩ := mem_image.mp (show b.1 ∈ V from e)
      exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,he.symm⟩⟩
  obtain ⟨f,hf,h⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  have eq : Fintype.card (Slots c) = Fintype.card (Bins r s) := by
    simpa [Slots,Bins,Copies,Fintype.card_sigma] using ht
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,eq⟩),
    fun x => (mem_filter.mp (h x)).2⟩

end Observer.Fixed
end

-- RHFixedMatch.lean

noncomputable section
namespace Observer.Fixed
open Finset
variable {A : Type} [Fintype A] [DecidableEq A]

open scoped Classical in
theorem match_counts (c : A → A → ℕ) (r s : A → ℕ)
    (ht : (∑ a, ∑ b, c a b) = (∑ a, r a) + ∑ b, s b)
    (hc : ∀ U V : Finset A, (∑ a ∈ U, ∑ b ∈ V, c a b) ≤
      (∑ a ∈ U, r a) + ∑ b ∈ V, s b) :
    ∃ z : A → A → ℕ, (∀ i j, z i j ≤ c i j) ∧
      (∀ i, (∑ j, z i j) + r i = ∑ j, c i j) ∧ ∀ j, ∑ i, z i j = s j := by
  obtain ⟨f,hf⟩ := slot_match c r s ht hc
  let val (y : Bins r s) : ℕ := Sum.elim (fun _ => 0) (fun _ => 1) y
  let z (i j : A) := ∑ k : Fin (c i j), val (f ⟨i,j,k⟩)
  have lim (x) : val x ≤ 1 := by cases x <;> simp [val]
  have le (i j) : z i j ≤ c i j := by
    exact (sum_le_sum (fun k _ => lim (f ⟨i,j,k⟩))).trans_eq (by simp)
  refine ⟨z,le,?_,?_⟩
  · intro i
    let wt (y : Bins r s) : ℕ := Sum.elim (fun a => if a.1 = i then 1 else 0) (fun _ => 0) y
    have row (x : Slots c) : wt (f x) = if x.1 = i then 1 - val (f x) else 0 := by
      have e := hf x
      cases h : f x with
      | inl a =>
        rw [h] at e
        have eq : a.1 = x.1 := e
        simp [wt,val,eq]
      | inr b => simp [wt,val]
    have left : ∑ y, wt y = r i := by
      rw [Fintype.sum_sum_type]
      simpa [wt] using copies_sum r {i}
    have eq := (Equiv.sum_comp f wt).trans left
    rw [Fintype.sum_sigma, sum_eq_single i (fun a _ h => by simp [row,h]) (by simp),
      Fintype.sum_sigma] at eq
    simp only [row,if_true] at eq
    have step (j) : z i j + (∑ k : Fin (c i j), (1 - val (f ⟨i,j,k⟩))) = c i j := by
      unfold z
      rw [← sum_add_distrib]
      simp [Nat.add_sub_of_le (lim _)]
    rw [← eq,← sum_add_distrib]
    exact sum_congr rfl fun j _ => step j
  · intro j
    let wt (y : Bins r s) : ℕ := Sum.elim (fun _ => 0) (fun b => if b.1 = j then 1 else 0) y
    have col (x : Slots c) : wt (f x) = if x.2.1 = j then val (f x) else 0 := by
      have e := hf x
      cases h : f x with
      | inl a => simp [wt,val]
      | inr b =>
        rw [h] at e
        have eq : b.1 = x.2.1 := e
        simp [wt,val,eq]
    have right : ∑ y, wt y = s j := by
      rw [Fintype.sum_sum_type]
      simpa [wt] using copies_sum s {j}
    have eq := (Equiv.sum_comp f wt).trans right
    rw [Fintype.sum_sigma] at eq
    rw [← eq]
    apply sum_congr rfl
    intro a _
    rw [Fintype.sum_sigma,sum_eq_single j]
    · simp only [col,z,if_true]
    · intro b _ h
      simp [col,h]
    · simp

end Observer.Fixed
end

-- RHFixedMatrix.lean

noncomputable section
namespace Observer.Fixed
open Finset
variable {A : Type} [Fintype A] [DecidableEq A]

def slab (p : A → A → ℝ) (U V : Finset A) := ∑ a ∈ U, ∑ b ∈ V, p a b

theorem split_row (p : A → A → ℝ) (U V : Finset A) :
    (∑ a ∈ U, ∑ b, p a b) = slab p U V + slab p U Vᶜ := by
  unfold slab
  rw [← sum_add_distrib]
  exact sum_congr rfl fun a _ => (sum_add_sum_compl V _).symm

theorem split_col (p : A → A → ℝ) (U V : Finset A) :
    (∑ b ∈ V, ∑ a, p a b) = slab p U V + slab p Uᶜ V := by
  rw [sum_comm]
  exact (sum_add_sum_compl U _).symm

theorem transport (n : A → ℝ) (l u : A → A → ℝ)
    (hn : ∀ a, PairRound.whole (n a)) (hl : ∀ a b, PairRound.whole (l a b))
    (hu : ∀ a b, PairRound.whole (u a b)) (h : ∀ a b, 0 ≤ l a b ∧ l a b ≤ u a b)
    (cut : ∀ U V : Finset A, (∑ a ∈ U, n a) - (∑ b ∈ Vᶜ, n b) ≤
      slab u U V - slab l Uᶜ Vᶜ) :
    ∃ x : A → A → ℕ, (∀ a b, l a b ≤ x a b ∧ (x a b:ℝ) ≤ u a b) ∧
      (∀ a, ∑ b, (x a b:ℝ) = n a) ∧ ∀ b, ∑ a, (x a b:ℝ) = n b := by
  let w (a b : A) := u a b - l a b
  let d (a) := (∑ b, u a b) - n a
  let e (b) := n b - ∑ a, l a b
  have aux (U V : Finset A) : slab w U V ≤ (∑ a ∈ U, d a) + ∑ b ∈ V, e b := by
    have hc := cut U Vᶜ
    rw [compl_compl] at hc
    unfold d e
    rw [sum_sub_distrib,sum_sub_distrib,split_row u U V,split_col l U V]
    have eq : slab w U V = slab u U V - slab l U V := by
      simp only [slab,w,sum_sub_distrib]
    rw [eq]
    linarith only [hc]
  have nat (z : ℝ) (hi : PairRound.whole z) (hz : 0 ≤ z) : ∃ k : ℕ, (k:ℝ) = z := by
    obtain ⟨j,rfl⟩ := hi
    have hj : 0 ≤ j := by exact_mod_cast hz
    exact ⟨j.toNat,by exact_mod_cast Int.toNat_of_nonneg hj⟩
  have total (f : A → ℝ) (hf : ∀ a, PairRound.whole (f a)) :
      PairRound.whole (∑ a, f a) := PairRound.inactive _ _ (fun a _ => hf a)
  choose g hg using fun a b => nat _ (hl a b) (h a b).1
  choose c hc using fun a b => nat _ ((hu a b).sub (hl a b)) (sub_nonneg.mpr (h a b).2)
  choose r hr using fun a => nat _ ((total (u a) (hu a)).sub (hn a))
    (show 0 ≤ d a by simpa [slab] using aux {a} ∅)
  choose s hs using fun b => nat _ ((hn b).sub (total _ (fun a => hl a b)))
    (show 0 ≤ e b by simpa [slab] using aux ∅ {b})
  have ht : (∑ a, ∑ b, c a b) = (∑ a, r a) + ∑ b, s b := by
    apply Nat.cast_injective (R := ℝ)
    simp only [Nat.cast_add,Nat.cast_sum,hc,hr,hs,sum_sub_distrib]
    rw [sum_comm (f := fun b a => l a b)]
    ring
  have hh (U V : Finset A) : (∑ a ∈ U, ∑ b ∈ V, c a b) ≤
      (∑ a ∈ U, r a) + ∑ b ∈ V, s b := by
    apply (Nat.cast_le (α:=ℝ)).mp
    simp only [Nat.cast_add,Nat.cast_sum,hc,hr,hs]
    exact aux U V
  obtain ⟨z,hz,row,col⟩ := match_counts c r s ht hh
  refine ⟨fun a b => g a b + z a b,?_,?_,?_⟩
  · intro a b
    rw [Nat.cast_add,hg]
    have eq := (Nat.cast_le (α:=ℝ)).mpr (hz a b)
    rw [hc] at eq
    exact ⟨le_add_of_nonneg_right (Nat.cast_nonneg _),by linarith only [eq]⟩
  · intro a
    have eq := congrArg (Nat.cast (R:=ℝ)) (row a)
    simp only [Nat.cast_add,Nat.cast_sum,hr,hc,sum_sub_distrib] at eq
    simp only [Nat.cast_add,hg,sum_add_distrib]
    linarith only [eq]
  · intro b
    simp only [Nat.cast_add,hg,sum_add_distrib,← Nat.cast_sum,col,hs]
    ring

end Observer.Fixed
end

-- RHFixedCut.lean

noncomputable section
namespace Observer.Fixed
open Finset PairRound
variable {A : Type} [Fintype A] [DecidableEq A]

def low (r x : ℝ) : ℝ := max 0 ↑⌈x - (1+r)⌉
def high (r x : ℝ) : ℝ := ↑⌊x + (1+r)⌋

theorem room {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) :
    0 ≤ low r x ∧ low r x ≤ x ∧ x + r ≤ high r x := by
  have el := Int.ceil_lt_add_one (x-(1+r))
  have eh := Int.lt_floor_add_one (x+(1+r))
  exact ⟨le_max_left _ _,max_le hx (by linarith only [el,hr]),
    by unfold high; linarith only [eh]⟩

omit [DecidableEq A] in
theorem floor_sum (f : A → ℝ) (r n : ℝ) (hr : 0 ≤ r)
    (hp : ∀ a, 0 ≤ f a) (hn : 0 ≤ n) (he : (∑ a, f a) - n ≤ r) :
    ∑ a, low r (f a) ≤ n := by
  by_cases h : ∀ a, low r (f a) = 0
  · simpa [h] using hn
  obtain ⟨a,ha⟩ := not_forall.mp h
  have hpos := lt_of_le_of_ne (room hr (hp a)).1 (Ne.symm ha)
  have d : r ≤ f a - low r (f a) := by
    unfold low at hpos ⊢
    rw [max_eq_right ((lt_max_iff.mp hpos).resolve_left (lt_irrefl _)).le]
    linarith only [Int.ceil_lt_add_one (f a-(1+r))]
  have q := single_le_sum (f:=fun i => f i - low r (f i))
    (fun i _ => sub_nonneg.mpr (room hr (hp i)).2.1) (mem_univ a)
  rw [sum_sub_distrib] at q
  exact (sub_le_sub_iff_left _).mp ((he.trans d).trans q)

theorem pair_matrix (p : A → A → ℝ) (n : A → ℤ) (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (hp : ∀ i j, 0 ≤ p i j) (hn : ∀ i, 0 ≤ (n i:ℝ))
    (ht : ∑ i, (n i:ℝ) = ∑ i, ∑ j, p i j)
    (row : ∀ i, |(∑ j, p i j) - n i| ≤ r)
    (col : ∀ j, |(∑ i, p i j) - n j| ≤ r) :
    ∃ m : A → A → ℕ, (∀ i j, |(m i j:ℝ) - p i j| ≤ 1+r) ∧
      (∀ i, ∑ j, (m i j:ℝ) = n i) ∧ ∀ j, ∑ i, (m i j:ℝ) = n j := by
  let l (i j) := low r (p i j)
  let u (i j) := high r (p i j)
  have hl (i j) : whole (l i j) := by
    unfold l low
    rcases le_total 0 (↑⌈p i j - (1+r)⌉ : ℝ) with h|h
    · rw [max_eq_right h]; exact ⟨_,rfl⟩
    rw [max_eq_left h]; exact ⟨0,by simp⟩
  have hu (i j) : whole (u i j) := ⟨_,rfl⟩
  have lub (i j) : 0 ≤ l i j ∧ l i j ≤ u i j := by
    obtain ⟨a,b,c⟩ := room hr (hp i j)
    exact ⟨a,b.trans ((le_add_of_nonneg_right hr).trans c)⟩
  have cut (U V : Finset A) : (∑ a ∈ U, (n a:ℝ)) - (∑ b ∈ Vᶜ, (n b:ℝ)) ≤
      slab u U V - slab l Uᶜ Vᶜ := by
    rcases U.eq_empty_or_nonempty with e|ne
    · subst U
      have z := sum_le_sum (s:=Vᶜ) (fun b _ => floor_sum (fun a => p a b) r (n b)
        hr (fun a => hp a b) (hn b) (abs_le.mp (col b)).2)
      rw [sum_comm] at z
      simp [slab,l,z]
    rcases V.eq_empty_or_nonempty with e|ne'
    · subst V
      have z := sum_le_sum (s:=Uᶜ) (fun a _ => floor_sum (p a) r (n a)
        hr (hp a) (hn a) (abs_le.mp (row a)).2)
      simp only [slab,l,compl_empty,sum_empty,sum_const_zero]
      rw [← sum_add_sum_compl U (fun i => (n i:ℝ))]
      linarith only [z]
    have h1 := sum_le_sum (s:=U) (fun a _ => (abs_le.mp (row a)).1)
    have h2 := sum_le_sum (s:=V) (fun b _ => (abs_le.mp (col b)).1)
    rw [sum_const,nsmul_eq_mul,sum_sub_distrib,split_row p U V] at h1
    rw [sum_const,nsmul_eq_mul,sum_sub_distrib,split_col p U V] at h2
    have h3 : slab p U V + ↑U.card * (↑V.card*r) ≤ slab u U V := by
      have h := sum_le_sum (s:=U) (fun i _ =>
        sum_le_sum (s:=V) (fun j _ => (room hr (hp i j)).2.2))
      simpa only [sum_add_distrib,sum_const,nsmul_eq_mul] using h
    have h4 : slab l Uᶜ Vᶜ ≤ slab p Uᶜ Vᶜ :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => (room hr (hp i j)).2.1
    have all := ht
    rw [← sum_add_sum_compl V (fun a => (n a:ℝ)),
      ← sum_add_sum_compl U (fun a => ∑ b, p a b),
      split_row p U V,split_row p Uᶜ V] at all
    have pu : (1:ℝ) ≤ U.card := by exact_mod_cast card_pos.mpr ne
    have pv : (1:ℝ) ≤ V.card := by exact_mod_cast card_pos.mpr ne'
    have m := mul_nonneg (mul_nonneg (sub_nonneg.mpr pu) (sub_nonneg.mpr pv)) hr
    have close : (∑ a ∈ U, (n a:ℝ)) - (∑ b ∈ Vᶜ, (n b:ℝ)) <
        slab u U V - slab l Uᶜ Vᶜ + 1 := by linarith only [h1,h2,h3,h4,m,all,hr']
    have sum_int (f : A → A → ℝ) (hf : ∀ i j, whole (f i j)) (S T : Finset A) :
        whole (slab f S T) :=
      inactive _ _ (fun i _ => inactive _ _ (fun j _ => hf i j))
    obtain ⟨k,hk⟩ := (sum_int u hu U V).sub (sum_int l hl _ _)
    rw [hk] at close ⊢
    have e : (∑ a ∈ U, n a) - (∑ b ∈ Vᶜ, n b) < k+1 := by exact_mod_cast close
    exact_mod_cast Int.le_of_lt_add_one e
  obtain ⟨m,h,rm,cm⟩ := transport (fun i => n i) l u (fun i => ⟨_,rfl⟩) hl hu lub cut
  refine ⟨m,fun i j => ?_,rm,cm⟩
  have a := (Int.le_ceil (p i j - (1+r))).trans ((le_max_right _ _).trans (h i j).1)
  have b := (h i j).2.trans (Int.floor_le (p i j + (1+r)))
  rw [abs_le]
  constructor <;> linarith only [a,b]

end Observer.Fixed
end

-- RHFixedSwap.lean

noncomputable section
namespace Observer.Fixed
open Finset Equiv Perm
variable {A I : Type} [DecidableEq A] [Fintype I]

theorem permute (a b : I → A) (h : ∀ x, ∑ i, (if a i = x then (1:ℝ) else 0) =
    ∑ i, (if b i = x then (1:ℝ) else 0)) :
    ∃ f : Perm I, ∀ i, b i = a (f i) := by
  classical
  let g (x : A) : {i // b i = x} ≃ {i // a i = x} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    have e := h x
    rw [sum_boole,sum_boole] at e
    exact_mod_cast e.symm)
  let f := (sigmaFiberEquiv b).symm.trans ((sigmaCongrRight g).trans (sigmaFiberEquiv a))
  exact ⟨f,fun i => (g (b i) ⟨i,rfl⟩).property.symm⟩

def mark (x a : A) : ℝ := if x = a then 1 else 0

def pairs (s : I → A) (f : Perm I) (a b : A) :=
  ∑ i, mark (s i) a * mark (s (f i)) b

theorem update [DecidableEq I] (s : I → A) (f : Perm I) (x y : I) (h : x ≠ y) (a b : A) :
    pairs s (f * swap x y) a b = pairs s f a b +
      (mark (s x) a - mark (s y) a) * (mark (s (f y)) b - mark (s (f x)) b) := by
  let D (i) := mark (s i) a * mark (s ((f * swap x y) i)) b -
      mark (s i) a * mark (s (f i)) b
  have sub : (∑ i, D i) = ∑ i ∈ ({x,y} : Finset I), D i := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    simp only [mem_insert,mem_singleton,not_or] at hi
    simp [D,swap_apply_of_ne_of_ne hi.1 hi.2]
  apply sub_eq_iff_eq_add'.mp
  unfold pairs
  rw [← sum_sub_distrib]
  change (∑ i, D i) = _
  rw [sub,sum_insert (by simpa using h : x ∉ ({y}:Finset I)),sum_singleton]
  simp only [D,Perm.mul_apply,swap_apply_left,swap_apply_right]
  ring

theorem row_sum [Fintype A] (s : I → A) (f : Perm I) (a : A) :
    ∑ b, pairs s f a b = ∑ i, mark (s i) a := by
  unfold pairs
  rw [sum_comm]
  simp [← mul_sum,mark]

theorem free_edge [Fintype A] (s : I → A) (f : Perm I) (p : A → A → ℝ)
    (hp : ∀ a b, 0 ≤ p a b) (r : ℝ) (hr : 0 ≤ r) (i : I)
    (row : (∑ b, p (s i) b) - (∑ j, mark (s j) (s i)) ≤ r) :
    ∃ j, s j = s i ∧ p (s i) (s (f j)) - pairs s f (s i) (s (f j)) ≤ r := by
  by_contra! h
  have pos (b) : pairs s f (s i) b ≤ p (s i) b := by
    by_cases e : ∃ j, s j = s i ∧ s (f j) = b
    · obtain ⟨j,hj,rfl⟩ := e
      have ht := h j hj
      linarith only [hr,ht]
    have z : pairs s f (s i) b = 0 := by
      apply sum_eq_zero
      intro j _
      by_cases a : s j = s i
      · have hh : s (f j) ≠ b := fun q => e ⟨j,a,q⟩
        simp [mark,hh]
      simp [mark,a]
    rw [z]
    exact hp _ _
  have t := single_le_sum (f := fun b => p (s i) b - pairs s f (s i) b)
    (fun b _ => sub_nonneg.mpr (pos b)) (mem_univ (s (f i)))
  rw [sum_sub_distrib,row_sum] at t
  exact not_lt_of_ge (t.trans row) (h i rfl)

theorem zero_pair (s : I → A) (f : Perm I) (x y : I)
    (apart : ∀ i j, s i = s j → f.SameCycle i j) (ne : ¬ f.SameCycle x y) :
    pairs s f (s x) (s (f y)) = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases h : s x = s i
  · have k : s (f i) ≠ s (f y) := by
      intro he
      have u := apart _ _ he
      rw [sameCycle_apply_left,sameCycle_apply_right] at u
      exact ne ((apart _ _ h).trans u)
    simp [mark,k]
  simp [mark,Ne.symm h]

end Observer.Fixed
end

-- RHFixedTour.lean

noncomputable section
namespace Observer.Fixed
open Finset Equiv Perm
variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I]

def acceptable (s : I → A) (f : Perm I) (p : A → A → ℝ) (r : ℝ) :=
  ∀ a b, |pairs s f a b - p a b| ≤ 1+r

omit [Fintype A] in
theorem join_valid [DecidableEq I] (s : I → A) (f : Perm I) (p : A → A → ℝ)
    (hp : ∀ a b, 0 ≤ p a b) (r : ℝ) (hr : 0 ≤ r) (ok : acceptable s f p r)
    (apart : ∀ i j, s i = s j → f.SameCycle i j)
    (x y : I) (ne : ¬ f.SameCycle x y)
    (hx : p (s x) (s (f x)) - pairs s f (s x) (s (f x)) ≤ r)
    (hy : p (s y) (s (f y)) - pairs s f (s y) (s (f y)) ≤ r) :
    acceptable s (f * swap x y) p r := by
  have h : x ≠ y := fun e => ne (e ▸ SameCycle.refl _ _)
  have a : s x ≠ s y := fun e => ne (apart _ _ e)
  have b : s (f x) ≠ s (f y) := by
    intro e
    have ht := apart _ _ e
    rw [sameCycle_apply_left,sameCycle_apply_right] at ht
    exact ne ht
  have zx := zero_pair s f x y apart ne
  have zy := zero_pair s f y x apart (fun e => ne e.symm)
  intro i j
  have eq := abs_le.mp (ok i j)
  have nn := hp i j
  rw [update _ _ _ _ h,abs_le]
  by_cases ia : s x = i
  · subst i
    by_cases jb : s (f x) = j
    · subst j
      simp only [mark,if_true,if_neg a.symm,if_neg b.symm]
      constructor <;> linarith only [eq,hx]
    by_cases jc : s (f y) = j
    · subst j
      simp only [mark,if_true,if_neg a.symm,if_neg b]
      constructor <;> linarith only [eq,zx,hr,nn]
    simpa [mark,jb,jc] using eq
  by_cases ib : s y = i
  · subst i
    by_cases jb : s (f y) = j
    · subst j
      simp only [mark,if_true,if_neg a,if_neg b]
      constructor <;> linarith only [eq,hy]
    by_cases jc : s (f x) = j
    · subst j
      simp only [mark,if_true,if_neg a,if_neg b.symm]
      constructor <;> linarith only [eq,zy,hr,nn]
    simpa [mark,jb,jc] using eq
  simpa [mark,ia,ib] using eq

theorem connected (s : I → A) (p : A → A → ℝ) (hp : ∀ a b, 0 ≤ p a b)
    (r : ℝ) (hr : 0 ≤ r) (row : ∀ a, (∑ b, p a b) - (∑ i, mark (s i) a) ≤ r)
    (start : ∃ f, acceptable s f p r) :
    ∃ f, acceptable s f p r ∧ ∀ x y, f.SameCycle x y := by
  classical
  let cand := univ.filter (fun f : Perm I => acceptable s f p r)
  let reach (f : Perm I) := univ.filter (fun x : I × I => f.SameCycle x.1 x.2)
  have hne : cand.Nonempty := by
    obtain ⟨f,hf⟩ := start
    exact ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩⟩
  obtain ⟨f,hf,hmax⟩ := exists_max_image cand (fun f => (reach f).card) hne
  have ok := (mem_filter.mp hf).2
  have stop (x y : I) (ne : ¬ f.SameCycle x y) (acc : acceptable s (f * swap x y) p r) :
      False := by
    obtain ⟨join,sub⟩ := cycle_join f ne
    have lt : reach f ⊂ reach (f * swap x y) := by
      constructor
      · exact fun ij h => mem_filter.mpr ⟨mem_univ _,sub _ _ (mem_filter.mp h).2⟩
      · intro h
        have hh : (x,y) ∈ reach (f * swap x y) := mem_filter.mpr ⟨mem_univ _,join⟩
        exact ne (mem_filter.mp (h hh)).2
    exact (not_lt_of_ge (hmax _ (mem_filter.mpr ⟨mem_univ _,acc⟩))) (card_lt_card lt)
  have apart (x y) (e : s x = s y) : f.SameCycle x y := by
    by_contra ne
    apply stop x y ne
    intro a b
    have h : x ≠ y := by rintro rfl; exact ne (SameCycle.refl _ _)
    rw [update _ _ _ _ h,e,sub_self,zero_mul,add_zero]
    exact ok a b
  refine ⟨f,ok,fun i j => ?_⟩
  obtain ⟨x,ex,hx⟩ := free_edge s f p hp r hr i (row _)
  obtain ⟨y,ey,hy⟩ := free_edge s f p hp r hr j (row _)
  rw [← ex] at hx
  rw [← ey] at hy
  apply (apart _ _ ex).symm.trans
  apply SameCycle.trans _ (apart _ _ ey)
  by_contra ne
  exact stop _ _ ne (join_valid _ _ _ hp _ hr ok apart x y ne hx hy)

end Observer.Fixed
end

-- RHFixedPairs.lean

noncomputable section
namespace Observer.Fixed
open Finset Equiv
variable {A : Type} [Fintype A] [DecidableEq A] {N : ℕ}

theorem realise_pairs (p : A → A → ℝ) (n : A → ℤ) (r : ℝ)
    (hr : 0 ≤ r) (hr' : r < 1) (hp : ∀ i j, 0 ≤ p i j) (hn : ∀ i, 0 ≤ (n i:ℝ))
    (hN : 0 < N) (ht : ∑ i, (n i:ℝ) = N) (he : ∑ i, ∑ j, p i j = N)
    (row : ∀ i, |(∑ j, p i j) - n i| ≤ r)
    (col : ∀ j, |(∑ i, p i j) - n j| ≤ r) :
    ∃ C : Circle A, C.size = N ∧ (∀ a, (N:ℝ)*C.mass [a] = n a) ∧
      ∀ a b, |(N:ℝ)*C.mass [a,b] - p a b| ≤ 1+r := by
  obtain ⟨m,hm,rm,cm⟩ := pair_matrix p n r hr hr' hp hn (ht.trans he.symm) row col
  let s (x : Slots m) := x.1
  let t (x : Slots m) := x.2.1
  have sz : Fintype.card (Slots m) = N := by
    apply Nat.cast_injective (R:=ℝ)
    simp only [Slots,Copies,Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum,rm,ht]
  haveI : Nonempty (Slots m) := Fintype.card_pos_iff.mp (sz.symm ▸ hN)
  have entry (a b) : (∑ x, mark (s x) a * mark (t x) b) = (m a b:ℝ) := by
    have e := slots_sum m {a} {b}
    simp only [mem_singleton,sum_singleton] at e
    have k := congrArg (Nat.cast (R:=ℝ)) e
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at k
    rw [← k]
    apply sum_congr rfl
    intro x _
    by_cases h : x.1 = a <;> simp [mark,s,t,h]
  have init (a) : (∑ i, mark (s i) a) = n a := by
    have e := rm a
    simp only [← entry a] at e
    rw [sum_comm] at e
    simpa [← mul_sum,mark] using e
  have dest (b) : (∑ i, mark (t i) b) = n b := by
    have e := cm b
    simp only [← entry _ b] at e
    rw [sum_comm] at e
    simpa [← sum_mul,mark] using e
  obtain ⟨f,hf⟩ := permute s t (fun a => (init a).trans (dest a).symm)
  have good : acceptable s f p r := by
    intro a b
    rw [pairs]
    simp only [← hf,entry]
    exact hm a b
  obtain ⟨g,hg,cy⟩ := connected s p hp r hr
    (fun a => by rw [init]; exact (abs_le.mp (row a)).2) ⟨f,good⟩
  let C : Circle A := ⟨Slots m,inferInstance,inferInstance,g,cy,s⟩
  have size : C.size = N := sz
  refine ⟨C,size,?_,?_⟩
  · intro a
    rw [← size,C.total]
    simpa [C,hit,mark] using init a
  · intro a b
    rw [← size,C.total]
    have eq : (∑ i, hit C.step C.letter [a,b] i) = pairs s g a b := by
      apply sum_congr rfl
      intro i _
      by_cases h : s i = a <;> simp [C,hit,mark,h]
    rw [eq]
    exact hg a b

end Observer.Fixed

namespace Observer
open Finset Fixed
variable {A : Type} [Fintype A] [DecidableEq A] {N : ℕ}

/-- Simultaneous sharp alphabet-dependent bounds for one- and two-letter tests. -/
theorem fixed_pairs (hd : 2 ≤ Fintype.card A) (μ : List A → ℝ)
    (hn : ∀ w, 0 ≤ μ w) (ho : μ [] = 1) (hr : consistent μ) (hl : stationary μ)
    (hN : 0 < N) :
    ∃ C : Circle A, C.size = N ∧ ∀ v : List A, v ≠ [] → v.length ≤ 2 →
      |(N:ℝ)*C.mass v - N*μ v| ≤ (v.length:ℝ) - 1/Fintype.card A := by
  let p (a b : A) := (N:ℝ)*μ [a,b]
  have np := Nat.cast_nonneg (α:=ℝ) N
  have h : ∑ a, (N:ℝ)*μ [a] = N := by rw [← mul_sum,hl [],ho,mul_one]
  obtain ⟨n,nn,ht,err⟩ := apportion hd _ N (fun a => mul_nonneg np (hn [a])) h
  obtain ⟨e,u,_⟩ := sizes hd
  have row (i) : ∑ j, p i j = (N:ℝ)*μ [i] := by
    unfold p
    rw [← mul_sum]
    exact congrArg ((N:ℝ)*·) (hr [i])
  have col (j) : ∑ i, p i j = (N:ℝ)*μ [j] := by
    unfold p
    rw [← mul_sum,hl [j]]
  obtain ⟨C,sz,ini,hc⟩ := realise_pairs p n (1-unit A) (by linarith only [u])
    (by linarith only [e]) (fun a b => mul_nonneg np (hn _)) nn hN ht
    (by simpa only [row] using h)
    (fun i => by rw [row]; exact err i) (fun j => by rw [col]; exact err j)
  refine ⟨C,sz,?_⟩
  rintro (_|⟨a,_|⟨b,z⟩⟩) hv len
  · contradiction
  · rw [ini,abs_sub_comm]
    simpa [unit] using err a
  · have eq : z = [] := by simpa using len
    subst z
    have t := hc a b
    rw [show 1 + (1-unit A) = 2-unit A by ring] at t
    simpa [unit,p] using t

end Observer
end
#print axioms Observer.tv_iff
#print axioms Observer.fits_iff
#print axioms Observer.moments
#print axioms Observer.log_support
#print axioms Observer.moving_cut
#print axioms Observer.lower_all
#print axioms Observer.cycle_join
#print axioms Observer.one_tour
#print axioms Observer.de_bruijn
#print axioms Observer.uniform_floor
#print axioms Observer.theorem1_uniform
#print axioms Observer.Rounding.kernel
#print axioms Observer.Rounding.slide
#print axioms Observer.Rounding.sparse
#print axioms Observer.Rounding.select
#print axioms Observer.Rounding.cycle
#print axioms Observer.expand_cyclic
#print axioms Observer.block_hit
#print axioms Observer.realise
#print axioms Observer.retain
#print axioms Observer.copy_tree
#print axioms Observer.buffer_risk_early
#print axioms Observer.windows_avg
#print axioms Observer.build_approx
#print axioms Observer.retained_mass
#print axioms Observer.offset_witness
#print axioms Observer.sees
#print axioms Observer.cheb_tail
#print axioms Observer.transport
#print axioms Observer.precision
#print axioms Observer.upper_finite
#print axioms Observer.rate_nats
#print axioms Observer.root_maximum
#print axioms Observer.theorem1_nonuniform
#print axioms Observer.variance_pos
#print axioms Observer.norm_sq
#print axioms Observer.Normal.stein_identity
#print axioms Observer.Normal.stein_limit
#print axioms Observer.Normal.stein_solution
#print axioms Observer.Normal.quantile
#print axioms Observer.Normal.interval_lower
#print axioms Observer.normal_upper
#print axioms Observer.normal_lower
#print axioms Observer.information_clt
#print axioms Observer.limited_view
#print axioms Observer.restrict_eventually
#print axioms Observer.support_eventually
#print axioms Observer.tiny_cut
#print axioms Observer.cheap_prefix
#print axioms Observer.strict_reference
#print axioms Observer.fixed_cut
#print axioms Observer.gaussian_lower
#print axioms Observer.gaussian_gap
#print axioms Observer.cal_finite
#print axioms Observer.min_cal_upper
#print axioms Observer.cal_lower
#print axioms Observer.calibrated_limit
#print axioms Observer.short_limit
#print axioms Observer.long_of_liminf
#print axioms Observer.long_limit
#print axioms Observer.theorem4
#print axioms Observer.profile_max
#print axioms Observer.Source.maximal
#print axioms Observer.Source.floor_limits
#print axioms Observer.Source.floor_mono
#print axioms Observer.Source.speed_bounds
#print axioms Observer.Source.near_floor
#print axioms Observer.Source.pay
#print axioms Observer.Source.cover_all
#print axioms Observer.Source.level_lower
#print axioms Observer.Source.count
#print axioms Observer.Source.reserve
#print axioms Observer.Source.actual_discount
#print axioms Observer.Source.integral_iff
#print axioms Observer.Source.integral_bound
#print axioms Observer.Source.integral_liminf
#print axioms Observer.one_bit
#print axioms Observer.biased_source
#print axioms Observer.biased_sd
#print axioms Observer.biased_speed
#print axioms Observer.explicit_gap
#print axioms Observer.Janus.Box.super
#print axioms Observer.Janus.Box.stop
#print axioms Observer.Janus.Box.side
#print axioms Observer.Janus.Box.path
#print axioms Observer.Janus.Box.root_box
#print axioms Observer.Janus.bias_bounds
#print axioms Observer.Janus.parameters
#print axioms Observer.Janus.test_lo
#print axioms Observer.Janus.test_hi
#print axioms Observer.Janus.bounds
#print axioms Observer.Janus.floor
#print axioms Observer.Lattice.step
#print axioms Observer.Lattice.upper
#print axioms Observer.Lattice.first_hit
#print axioms Observer.Lattice.lower
#print axioms Observer.Lattice.bracket
#print axioms Observer.Lattice.large
#print axioms Observer.Lattice.closed
#print axioms Observer.improve_one
#print axioms Observer.gain_beats_one
#print axioms Observer.copies_sum
#print axioms Observer.copies_bits
#print axioms Observer.copies_price
#print axioms Observer.copies_lub
#print axioms Observer.copies_floor
#print axioms Observer.Janus.marginal
#print axioms Observer.Janus.oblique
#print axioms Observer.Janus.parallel
#print axioms Observer.Janus.recover_encode
#print axioms Observer.Janus.encode_recover
#print axioms Observer.Janus.fresh
#print axioms Observer.Janus.read_encode
#print axioms Observer.Janus.encode_read
#print axioms Observer.Janus.fresh_pages
#print axioms Observer.Numbers.ln2
#print axioms Observer.Numbers.fair
#print axioms Observer.Numbers.fifth
#print axioms Observer.Numbers.janus_bits
#print axioms Observer.Numbers.janus_prices
#print axioms Observer.Normal.series_bounds
#print axioms Observer.Normal.area_bounds
#print axioms Observer.Normal.clear_poly
#print axioms Observer.Normal.at_zero
#print axioms Observer.Normal.normalizer
#print axioms Observer.Normal.q75
#print axioms Observer.Normal.q85
#print axioms Observer.Numbers.gap_digits
#print axioms Observer.Source.saving
#print axioms Observer.Source.exact_order
#print axioms Observer.Source.gaussian_liminf
#print axioms Observer.power_cap
#print axioms Observer.Janus.norm_vector
#print axioms Observer.Janus.oblique_dot
#print axioms Observer.Janus.axes
#print axioms Observer.joint_cont
#print axioms Observer.kraft
#print axioms Observer.D_lub
#print axioms Observer.D_error
#print axioms Observer.D_uniform
#print axioms Observer.D_scale
#print axioms Observer.Base.supermodular
#print axioms Observer.Base.laminar_constraints
#print axioms Observer.Base.cylinders
#print axioms Observer.Base.telescope
#print axioms Observer.Base.weighted
#print axioms Observer.walk_gain
#print axioms Observer.eventual_cycle
#print axioms Observer.cycle_from_past
#print axioms Observer.stationary_slice
#print axioms Observer.joined_avg
#print axioms Observer.joined_interior
#print axioms Observer.join_error
#print axioms Observer.realise_lengths
#print axioms Observer.stationary_lengths
#print axioms Observer.stationary_two
#print axioms Observer.stationary_all
#print axioms Observer.product_two
#print axioms Observer.single_future
#print axioms Observer.single_error
#print axioms Observer.binary_cycles
#print axioms Observer.binary_short
#print axioms Observer.de_bruijn_gap
#print axioms Observer.de_bruijn_all
#print axioms Observer.de_bruijn_20_10
#print axioms Observer.splice_perm
#print axioms Observer.splice_error
#print axioms Observer.pad
#print axioms Observer.stationary_prescribed
#print axioms Observer.stationary_all_prescribed
#print axioms Observer.Figures.memory
#print axioms Observer.Figures.restriction
#print axioms Observer.Rounding.compress
#print axioms Observer.Rounding.bracket
#print axioms Observer.Rounding.grid
#print axioms Observer.Rounding.finish_total
#print axioms Observer.Rounding.halve
#print axioms Observer.Rounding.chain_round
#print axioms Observer.Rounding.sample_chain
#print axioms Observer.take_order
#print axioms Observer.score_chain
#print axioms Observer.expected_interior
#print axioms Observer.select_interior
#print axioms Observer.internal_cost
#print axioms Observer.internal_circle
#print axioms Observer.linear_prescribed
#print axioms Observer.stationary_linear
#print axioms Observer.uniform_linear
#print axioms Observer.hit_one
#print axioms Observer.start_of_mass
#print axioms Observer.exit_start
#print axioms Observer.run_shorter
#print axioms Observer.run_loss
#print axioms Observer.twoConstants_law
#print axioms Observer.twoConstants_pure
#print axioms Observer.pure_lower
#print axioms Observer.stationary_linear_lower
#print axioms Observer.Rank.part_mono
#print axioms Observer.Rank.part_sum
#print axioms Observer.Rank.split_rows
#print axioms Observer.Rank.match_rows
#print axioms Observer.Rank.part_unit
#print axioms Observer.Rank.cut_at
#print axioms Observer.Rank.rank_pair
#print axioms Observer.Rank.tracks_of_at
#print axioms Observer.Rank.Tracks.anti
#print axioms Observer.Rank.boundary
#print axioms Observer.Rank.Tracks.count
#print axioms Observer.Rank.swap_cost
#print axioms Observer.Rank.join_ranks
#print axioms Observer.Rank.align
#print axioms Observer.Rank.word_cuts
#print axioms Observer.Rank.shifted_cut
#print axioms Observer.Rank.word_ranks
#print axioms Observer.Rank.propagate
#print axioms Observer.all_word_counts
#print axioms Observer.stationary_optimal_order
#print axioms Observer.window_bounds
#print axioms Observer.Figures.matching_example
#print axioms Observer.PairRound.whole.sub
#print axioms Observer.PairRound.cut_total
#print axioms Observer.PairRound.tile
#print axioms Observer.PairRound.inactive
#print axioms Observer.PairRound.direction
#print axioms Observer.PairRound.within.trans
#print axioms Observer.PairRound.within.fixed
#print axioms Observer.PairRound.within.band
#print axioms Observer.PairRound.within.close
#print axioms Observer.PairRound.inside
#print axioms Observer.PairRound.step_spec
#print axioms Observer.PairRound.test_point
#print axioms Observer.PairRound.two_families
#print axioms Observer.PairRound.sample
#print axioms Observer.Sharp.binary
#print axioms Observer.Sharp.shorter
#print axioms Observer.Sharp.compare
#print axioms Observer.Sharp.cells
#print axioms Observer.Sharp.cell_total
#print axioms Observer.Sharp.cell_count
#print axioms Observer.Sharp.mem_levels
#print axioms Observer.Sharp.views
#print axioms Observer.Sharp.reconnect
#print axioms Observer.Sharp.improve
#print axioms Observer.Sharp.base_zero
#print axioms Observer.Sharp.weak
#print axioms Observer.Sharp.strong
#print axioms Observer.Sharp.best
#print axioms Observer.Sharp.one_way
#print axioms Observer.Sharp.matched
#print axioms Observer.Sharp.split_excess
#print axioms Observer.Sharp.rotated
#print axioms Observer.Sharp.read_ring
#print axioms Observer.Sharp.discrepancy
#print axioms Observer.sharp_counts
#print axioms Observer.stationary_sharp_length
#print axioms Observer.Sharp.constant_law
#print axioms Observer.Sharp.constant_pure
#print axioms Observer.Sharp.missing
#print axioms Observer.sharp_lower
#print axioms Observer.sharp_supremum
#print axioms Observer.binary_coefficient
#print axioms Observer.sharp_window
#print axioms Observer.sharp_window_coefficient
#print axioms Observer.PairRound.segment
#print axioms Observer.PairRound.directed
#print axioms Observer.PairRound.two_targets
#print axioms Observer.PairRound.pinned
#print axioms Observer.Bits.subdivide
#print axioms Observer.Bits.partition
#print axioms Observer.Bits.restrict_cell
#print axioms Observer.Bits.on_tail
#print axioms Observer.Bits.on_pair
#print axioms Observer.Bits.proposals
#print axioms Observer.Bits.balance
#print axioms Observer.Bits.permute
#print axioms Observer.Bits.start
#print axioms Observer.Bits.preserve
#print axioms Observer.Bits.best_aligned
#print axioms Observer.Bits.joins
#print axioms Observer.Bits.read_aligned
#print axioms Observer.Bits.Law.letters
#print axioms Observer.Bits.Law.flip
#print axioms Observer.Bits.Law.before
#print axioms Observer.Bits.Law.drop
#print axioms Observer.Bits.Law.bound
#print axioms Observer.Bits.Law.switch
#print axioms Observer.Bits.Law.mixed
#print axioms Observer.Bits.Law.run
#print axioms Observer.Bits.circle_law
#print axioms Observer.Bits.counts_whole
#print axioms Observer.Bits.shrink
#print axioms Observer.Bits.point_law
#print axioms Observer.Bits.point_pure
#print axioms Observer.Bits.Law.mix
#print axioms Observer.Bits.still_law
#print axioms Observer.Bits.still_pure
#print axioms Observer.Bits.still_switch
#print axioms Observer.Bits.nearest
#print axioms Observer.Bits.exact_letters
#print axioms Observer.Bits.rare
#print axioms Observer.Bits.perturb
#print axioms Observer.Bits.frequent
#print axioms Observer.binary_counts
#print axioms Observer.Bits.letter_witness
#print axioms Observer.Bits.cost
#print axioms Observer.Bits.Law.other
#print axioms Observer.Bits.Law.marginal
#print axioms Observer.Bits.Law.one
#print axioms Observer.Bits.blocks
#print axioms Observer.Bits.constant_circle
#print axioms Observer.Bits.test_pure
#print axioms Observer.Bits.long_lower
#print axioms Observer.Bits.short_lower
#print axioms Observer.Bits.Law.majority
#print axioms Observer.Bits.Law.rest
#print axioms Observer.Bits.reduction
#print axioms Observer.Bits.Law.longer
#print axioms Observer.Bits.all_same
#print axioms Observer.Bits.fixed_half
#print axioms Observer.Bits.Law.loss
#print axioms Observer.Bits.Law.decreasing
#print axioms Observer.Bits.Law.average
#print axioms Observer.Bits.Law.chord
#print axioms Observer.Bits.envelope
#print axioms Observer.Bits.cutoff
#print axioms Observer.Bits.through_upper
#print axioms Observer.Bits.dichotomy
#print axioms Observer.Bits.wrap_lower
#print axioms Observer.Bits.singleton
#print axioms Observer.Bits.all_lengths
#print axioms Observer.binary_minimax
#print axioms Observer.binary_threshold
#print axioms Observer.Fixed.fill
#print axioms Observer.Fixed.sizes
#print axioms Observer.Fixed.apportion
#print axioms Observer.Fixed.Law.before
#print axioms Observer.Fixed.Law.drop
#print axioms Observer.Fixed.Law.run
#print axioms Observer.Fixed.Law.mixed
#print axioms Observer.Fixed.circle_law
#print axioms Observer.Fixed.counts_whole
#print axioms Observer.Fixed.mix_law
#print axioms Observer.Fixed.mix_pure
#print axioms Observer.Fixed.exact_letters
#print axioms Observer.Fixed.rounded
#print axioms Observer.Fixed.sparse_word
#print axioms Observer.sparse_counts
#print axioms Observer.Fixed.quotas
#print axioms Observer.Fixed.deficit
#print axioms Observer.Fixed.loss
#print axioms Observer.fixed_lower
#print axioms Observer.Fixed.copies_sum
#print axioms Observer.Fixed.slots_sum
#print axioms Observer.Fixed.bins_sum
#print axioms Observer.Fixed.slot_match
#print axioms Observer.Fixed.match_counts
#print axioms Observer.Fixed.split_row
#print axioms Observer.Fixed.split_col
#print axioms Observer.Fixed.transport
#print axioms Observer.Fixed.room
#print axioms Observer.Fixed.floor_sum
#print axioms Observer.Fixed.pair_matrix
#print axioms Observer.Fixed.permute
#print axioms Observer.Fixed.update
#print axioms Observer.Fixed.row_sum
#print axioms Observer.Fixed.free_edge
#print axioms Observer.Fixed.zero_pair
#print axioms Observer.Fixed.join_valid
#print axioms Observer.Fixed.connected
#print axioms Observer.Fixed.realise_pairs
#print axioms Observer.fixed_pairs
