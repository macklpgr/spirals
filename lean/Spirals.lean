import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Order.Int.ConditionallyCompleteOrder
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Rays on a circle

Directions on a circle are recorded by integers modulo `2 * N`; `x + N` is opposite to `x`, and the
integers `a, …, a + N - 1` form an open half-turn. -/

namespace Spirals
open Finset

/-- Finitely many rays, no two opposite, with distinct (negative) radii, unrolled periodically. -/
structure Rays (N : ℕ) where
  R : Set ℤ
  r : ℤ → ℤ
  per : ∀ x : ℤ, (x + 2 * N : ℤ) ∈ R ↔ x ∈ R
  rper : ∀ x, r (x + 2 * N) = r x
  anti : ∀ x ∈ R, (x + N : ℤ) ∉ R
  inj : ∀ x ∈ R, ∀ y ∈ R, r x = r y → (2 * N : ℤ) ∣ x - y
  neg : ∀ x, r x < 0

namespace Rays
variable {N : ℕ} (A : Rays N)

/-- Each ray gives two letters: a low one for a rising arm and a high one for a falling arm. -/
def val (p : ℤ × Bool) : ℤ := if p.2 then - A.r p.1 else A.r p.1

theorem val_low (x : ℤ) : A.val (x, false) = A.r x := rfl
theorem val_high (x : ℤ) : A.val (x, true) = - A.r x := rfl

/-- Letters at rays, at most one per position, with increasing values. -/
def Good (C : Finset (ℤ × Bool)) : Prop :=
  (∀ p ∈ C, p.1 ∈ A.R) ∧ (∀ p ∈ C, ∀ q ∈ C, p.1 < q.1 → A.val p < A.val q) ∧
  ∀ p ∈ C, ∀ q ∈ C, p.1 = q.1 → p = q

def In (C : Finset (ℤ × Bool)) (a b : ℤ) : Prop := ∀ p ∈ C, a ≤ p.1 ∧ p.1 < b

variable {A} in
theorem Good.mono {C D : Finset (ℤ × Bool)} (h : A.Good C) (s : D ⊆ C) : A.Good D :=
  ⟨fun p hp => h.1 p (s hp), fun p hp q hq => h.2.1 p (s hp) q (s hq),
    fun p hp q hq => h.2.2 p (s hp) q (s hq)⟩

variable {A} in
/-- Two good sets, one before the other and with smaller values, have a good union. -/
theorem Good.union {C D : Finset (ℤ × Bool)} (hC : A.Good C) (hD : A.Good D)
    (h : ∀ p ∈ C, ∀ q ∈ D, p.1 < q.1 ∧ A.val p < A.val q) : A.Good (C ∪ D) := by
  refine ⟨fun p hp => ?_, fun p hp q hq l => ?_, fun p hp q hq e => ?_⟩
  · rcases mem_union.mp hp with hp | hp
    exacts [hC.1 p hp, hD.1 p hp]
  · rcases mem_union.mp hp with hp | hp <;> rcases mem_union.mp hq with hq | hq
    · exact hC.2.1 p hp q hq l
    · exact (h p hp q hq).2
    · have := (h q hq p hp).1; omega
    · exact hD.2.1 p hp q hq l
  · rcases mem_union.mp hp with hp | hp <;> rcases mem_union.mp hq with hq | hq
    · exact hC.2.2 p hp q hq e
    · have := (h p hp q hq).1; omega
    · have := (h q hq p hp).1; omega
    · exact hD.2.2 p hp q hq e

theorem card_union_before {C D : Finset (ℤ × Bool)} (h : ∀ p ∈ C, ∀ q ∈ D, p.1 < q.1) :
    #(C ∪ D) = #C + #D :=
  card_union_of_disjoint (disjoint_left.mpr fun p hp hq => lt_irrefl _ (h p hp p hq))

open Classical in
/-- The length of a longest increasing word on `[a, b)`. -/
noncomputable def H (a b : ℤ) : ℕ :=
  ((Ico a b ×ˢ (univ : Finset Bool)).powerset.filter A.Good).sup card

theorem le_H {C : Finset (ℤ × Bool)} {a b : ℤ} (h : A.Good C) (i : In C a b) : #C ≤ A.H a b := by
  classical
  refine le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr fun p hp => ?_, h⟩)
  simpa using i p hp

theorem exists_H (a b : ℤ) : ∃ C, A.Good C ∧ In C a b ∧ #C = A.H a b := by
  classical
  have ne : ((Ico a b ×ˢ (univ : Finset Bool)).powerset.filter A.Good).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [Good]⟩⟩
  obtain ⟨C, hC, e⟩ := exists_mem_eq_sup _ ne card
  obtain ⟨h1, h2⟩ := mem_filter.mp hC
  exact ⟨C, h2, fun p hp => by simpa using mem_powerset.mp h1 hp, e.symm⟩

theorem H_mono {a a' b b' : ℤ} (h : a' ≤ a) (h' : b ≤ b') : A.H a b ≤ A.H a' b' := by
  obtain ⟨C, g, i, e⟩ := A.exists_H a b
  exact e ▸ A.le_H g fun p hp => ⟨h.trans (i p hp).1, (i p hp).2.trans_le h'⟩

theorem H_succ (x b : ℤ) : A.H x b ≤ A.H (x + 1) b + 1 := by
  obtain ⟨C, g, i, e⟩ := A.exists_H x b
  have h1 : #{p ∈ C | ¬ p.1 = x} ≤ A.H (x + 1) b :=
    A.le_H (g.mono (filter_subset _ _)) fun p hp => by
      have := i p (mem_filter.mp hp).1; have := (mem_filter.mp hp).2; omega
  have h2 : #{p ∈ C | p.1 = x} ≤ 1 := card_le_one.mpr fun p hp q hq =>
    g.2.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
      ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have := card_filter_add_card_filter_not (s := C) (fun p => p.1 = x)
  omega

theorem H_skip {x : ℤ} (b : ℤ) (hx : x ∉ A.R) : A.H x b ≤ A.H (x + 1) b := by
  obtain ⟨C, g, i, e⟩ := A.exists_H x b
  refine e ▸ A.le_H g fun p hp => ?_
  have := i p hp
  have : p.1 ≠ x := fun t => hx (t ▸ g.1 p hp)
  omega

/-- Exchanging tails. -/
theorem exchange {a a' b b' : ℤ} (h1 : a ≤ a') (h2 : a' ≤ b) (h3 : b ≤ b') :
    A.H a b' + A.H a' b ≤ A.H a b + A.H a' b' := by
  obtain ⟨P, gP, iP, eP⟩ := A.exists_H a b'
  obtain ⟨Q, gQ, iQ, eQ⟩ := A.exists_H a' b
  let X : ℤ → Prop := fun c => a' ≤ c ∧ c ≤ b ∧
    ∀ p ∈ P, p.1 < c → ∀ q ∈ Q, c ≤ q.1 → A.val p < A.val q
  obtain ⟨c, ⟨c1, c2, hA⟩, least⟩ := Int.exists_least_of_bdd (P := X) ⟨a', fun z hz => hz.1⟩
    ⟨b, h2, le_rfl, fun p _ _ q hq t => by have := iQ q hq; omega⟩
  have hB : ∀ q ∈ Q, q.1 < c → ∀ p ∈ P, c ≤ p.1 → A.val q < A.val p := by
    intro q hq l p hp t
    have : ¬ X (c - 1) := fun z => by have := least _ z; omega
    have : ¬ ∀ p ∈ P, p.1 < c - 1 → ∀ q ∈ Q, c - 1 ≤ q.1 → A.val p < A.val q := fun z =>
      this ⟨by have := iQ q hq; omega, by omega, z⟩
    push Not at this
    obtain ⟨p0, hp0, l0, q0, hq0, t0, v⟩ := this
    have e : q0.1 = c - 1 := by
      by_contra ne
      have := hA p0 hp0 (by omega) q0 hq0 (by omega); omega
    have v1 : A.val q ≤ A.val q0 := by
      rcases eq_or_ne q.1 q0.1 with z | z
      · rw [gQ.2.2 q hq q0 hq0 z]
      · exact (gQ.2.1 q hq q0 hq0 (by omega)).le
    have v2 := gP.2.1 p0 hp0 p hp (by omega)
    omega
  have n1 := card_filter_add_card_filter_not (s := P) (fun p => p.1 < c)
  have n2 := card_filter_add_card_filter_not (s := Q) (fun p => p.1 < c)
  have o1 : ∀ p ∈ ({p ∈ P | p.1 < c} : Finset _), ∀ q ∈ ({q ∈ Q | ¬ q.1 < c} : Finset _),
      p.1 < q.1 ∧ A.val p < A.val q := fun p hp q hq => by
    obtain ⟨p1, p2⟩ := mem_filter.mp hp
    obtain ⟨q1, q2⟩ := mem_filter.mp hq
    exact ⟨by omega, hA p p1 p2 q q1 (by omega)⟩
  have o2 : ∀ p ∈ ({p ∈ Q | p.1 < c} : Finset _), ∀ q ∈ ({q ∈ P | ¬ q.1 < c} : Finset _),
      p.1 < q.1 ∧ A.val p < A.val q := fun p hp q hq => by
    obtain ⟨p1, p2⟩ := mem_filter.mp hp
    obtain ⟨q1, q2⟩ := mem_filter.mp hq
    exact ⟨by omega, hB p p1 p2 q q1 (by omega)⟩
  have l1 := A.le_H (a := a) (b := b)
    ((gP.mono (filter_subset _ _)).union (gQ.mono (filter_subset _ _)) o1) fun p hp => by
      rcases mem_union.mp hp with hp | hp <;> obtain ⟨p1, p2⟩ := mem_filter.mp hp
      · have := iP p p1; omega
      · have := iQ p p1; omega
  have l2 := A.le_H (a := a') (b := b')
    ((gQ.mono (filter_subset _ _)).union (gP.mono (filter_subset _ _)) o2) fun p hp => by
      rcases mem_union.mp hp with hp | hp <;> obtain ⟨p1, p2⟩ := mem_filter.mp hp
      · have := iQ p p1; omega
      · have := iP p p1; omega
  rw [card_union_before fun p hp q hq => (o1 p hp q hq).1] at l1
  rw [card_union_before fun p hp q hq => (o2 p hp q hq).1] at l2
  omega

/-! ### Marks -/

/-- `1` if removing the first position of the half-turn at `x` shortens the longest word. -/
noncomputable def mark (x : ℤ) : ℤ := A.H x (x + N) - A.H (x + 1) (x + N)

theorem mark_nonneg (x : ℤ) : 0 ≤ A.mark x := by
  have := A.H_mono (a := x + 1) (a' := x) (b := x + N) (by omega) le_rfl
  unfold mark; omega

theorem mark_zero {x : ℤ} (hx : x ∉ A.R) : A.mark x = 0 := by
  have := A.H_skip (x + N) hx; have := A.mark_nonneg x
  unfold mark at *; omega

theorem mark_le (x : ℤ) : A.mark x ≤ 1 := by
  have := A.H_succ x (x + N); unfold mark; omega

end Rays

theorem int_up {m : ℤ} {P : ∀ n, m ≤ n → Prop} (base : P m le_rfl)
    (succ : ∀ n (h : m ≤ n), P n h → P (n + 1) (h.trans (by omega))) (n : ℤ) (h : m ≤ n) : P n h := by
  obtain ⟨k, rfl⟩ := Int.le.dest h
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have := succ _ (by omega) (ih (by omega))
    have e : m + ((k + 1 : ℕ) : ℤ) = m + (k : ℤ) + 1 := by push_cast; ring
    simpa only [e] using this

theorem int_down {m : ℤ} {P : ∀ n, n ≤ m → Prop} (base : P m le_rfl)
    (pred : ∀ n (h : n ≤ m), P n h → P (n - 1) (le_trans (by omega) h)) (n : ℤ) (h : n ≤ m) :
    P n h := by
  obtain ⟨k, e⟩ := Int.le.dest h
  obtain rfl : n = m - k := by omega
  clear e
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have := pred _ (by omega) (ih (by omega))
    have e : m - ((k + 1 : ℕ) : ℤ) = m - (k : ℤ) - 1 := by push_cast; ring
    simpa only [e] using this

/-- Every integer sequence has a summatory function. -/
theorem exists_sum (m : ℤ → ℤ) : ∃ l : ℤ → ℤ, ∀ x, l (x + 1) = l x + m x := by
  refine ⟨fun x => ∑ i ∈ Ico 0 x, m i - ∑ i ∈ Ico x 0, m i, fun x => ?_⟩
  rcases le_or_gt 0 x with h | h
  · have e1 : Ico (x + 1) 0 = ∅ := Ico_eq_empty (by omega)
    have e2 : Ico x 0 = ∅ := Ico_eq_empty (by omega)
    have e3 : Ico 0 (x + 1) = insert x (Ico 0 x) := by ext i; simp only [mem_Ico, mem_insert]; omega
    simp only [e1, e2, e3, sum_empty]
    rw [sum_insert (by simp)]; ring
  · have e1 : Ico 0 (x + 1) = ∅ := Ico_eq_empty (by omega)
    have e2 : Ico 0 x = ∅ := Ico_eq_empty (by omega)
    have e3 : Ico x 0 = insert x (Ico (x + 1) 0) := by ext i; simp only [mem_Ico, mem_insert]; omega
    simp only [e1, e2, e3, sum_empty]
    rw [sum_insert (by simp)]; ring

namespace Rays
variable {N : ℕ} (A : Rays N)

/-! ### Turning the circle -/

theorem perk (k x : ℤ) : (x + 2 * N * k : ℤ) ∈ A.R ↔ x ∈ A.R := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih => rw [← ih, ← A.per (x + 2 * N * i)]; ring_nf
  | pred i ih => rw [← ih, ← A.per (x + 2 * N * (-i - 1))]; ring_nf

theorem rperk (k x : ℤ) : A.r (x + 2 * N * k) = A.r x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih => rw [← ih, ← A.rper (x + 2 * N * i)]; ring_nf
  | pred i ih => rw [← ih, ← A.rper (x + 2 * N * (-i - 1))]; ring_nf

/-- Translate a set of letters. -/
def sh (T : ℤ) (C : Finset (ℤ × Bool)) : Finset (ℤ × Bool) := C.image fun p => (p.1 + T, p.2)

theorem mem_sh {T : ℤ} {C : Finset (ℤ × Bool)} {p : ℤ × Bool} :
    p ∈ sh T C ↔ (p.1 - T, p.2) ∈ C := by
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := mem_image.mp h
    simpa using hq
  · exact fun h => mem_image.mpr ⟨_, h, by simp⟩

theorem card_sh (T : ℤ) (C : Finset (ℤ × Bool)) : #(sh T C) = #C :=
  card_image_of_injective _ fun p q h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) h.2

variable {A} in
theorem Good.sh {C : Finset (ℤ × Bool)} (h : A.Good C) (k : ℤ) : A.Good (sh (2 * N * k) C) := by
  have v : ∀ p : ℤ × Bool, A.val (p.1 - 2 * N * k, p.2) = A.val p := fun p => by
    have := A.rperk k (p.1 - 2 * N * k)
    rw [sub_add_cancel] at this
    simp [val, this]
  refine ⟨fun p hp => ?_, fun p hp q hq l => ?_, fun p hp q hq e => ?_⟩
  · have := h.1 _ (mem_sh.mp hp)
    rw [← A.perk k] at this
    simpa using this
  · rw [← v p, ← v q]
    exact h.2.1 _ (mem_sh.mp hp) _ (mem_sh.mp hq) (by simpa using l)
  · have := h.2.2 _ (mem_sh.mp hp) _ (mem_sh.mp hq) (by simp [e])
    simp only [Prod.mk.injEq] at this
    exact Prod.ext e this.2

theorem H_sh_le (k a b : ℤ) : A.H a b ≤ A.H (a + 2 * N * k) (b + 2 * N * k) := by
  obtain ⟨C, g, i, e⟩ := A.exists_H a b
  rw [← e, ← card_sh (2 * N * k)]
  refine A.le_H (g.sh k) fun p hp => ?_
  have := i _ (mem_sh.mp hp)
  simp only at this; omega

theorem H_sh (a b : ℤ) : A.H (a + 2 * N) (b + 2 * N) = A.H a b := by
  have h1 := A.H_sh_le 1 a b
  have h2 := A.H_sh_le (-1) (a + 2 * N) (b + 2 * N)
  simp only [mul_one, mul_neg, add_neg_cancel_right] at h1 h2
  omega

theorem mark_sh (x : ℤ) : A.mark (x + 2 * N) = A.mark x := by
  unfold mark
  rw [← A.H_sh x, ← A.H_sh (x + 1)]
  ring_nf

section Labels
variable {A} {s : ℕ} (hs : ∀ a, A.H a (a + N) ≤ s) {l : ℤ → ℤ} (hl : ∀ x, l (x + 1) = l x + A.mark x)
include hl

theorem l_mono {x y : ℤ} (h : x ≤ y) : l x ≤ l y := by
  induction y, h using int_up with
  | base => exact le_rfl
  | succ y _ ih => rw [hl]; have := A.mark_nonneg y; omega

theorem l_turn (x : ℤ) : l (x + 2 * N) = l x + (l (2 * N) - l 0) := by
  induction x using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have h1 := hl (i + 2 * N); have h2 := hl i; have h3 := A.mark_sh i
    rw [show (i : ℤ) + 1 + 2 * N = i + 2 * N + 1 by ring]; omega
  | pred i ih =>
    have h1 := hl (-i - 1 + 2 * N); have h2 := hl (-i - 1); have h3 := A.mark_sh (-i - 1)
    rw [show -(i : ℤ) - 1 + 2 * N + 1 = -i + 2 * N by ring] at h1
    rw [show -(i : ℤ) - 1 + 1 = -i by ring] at h2
    omega

theorem l_turns (k x : ℤ) : l (x + 2 * N * k) = l x + k * (l (2 * N) - l 0) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have := l_turn hl (x + 2 * N * i)
    rw [show x + 2 * N * ((i : ℤ) + 1) = x + 2 * N * i + 2 * N by ring, this, ih]; ring
  | pred i ih =>
    have := l_turn hl (x + 2 * N * (-i - 1))
    rw [show x + 2 * N * (-(i : ℤ) - 1) + 2 * N = x + 2 * N * (-i) by ring, ih] at this
    linarith

include hs in
/-- The bound for words on arbitrary intervals. -/
theorem H_le (hN : 0 < N) {a b : ℤ} (h : a ≤ b) : (A.H a b : ℤ) ≤ s + l (b - N) - l a := by
  have base : (A.H (b - N) b : ℤ) ≤ s + l (b - N) - l (b - N) := by
    have := hs (b - N); rw [sub_add_cancel] at this; omega
  rcases le_total (b - N) a with t | t
  · induction a, t using int_up with
    | base => exact base
    | succ a t ih =>
      have h1 := ih (by omega)
      have h2 := A.exchange (a := a) (a' := a + 1) (b := b) (b' := a + N) (by omega) h (by omega)
      have h3 := hl a
      unfold mark at h3; omega
  · induction a, t using int_down with
    | base => exact base
    | pred a t ih =>
      have h1 := ih (by omega)
      have h2 := A.exchange (a := a - 1) (a' := a) (b := a - 1 + N) (b' := b)
        (by omega) (by omega) (by omega)
      have h3 := hl (a - 1)
      unfold mark at h3
      rw [sub_add_cancel] at h3; omega

omit hl
variable (A l) in
/-- `v` is a value offered to the first label by a rising arm that ends at `x`. -/
def Rise (x v : ℤ) : Prop := ∃ (a : ℤ) (C : Finset (ℤ × Bool)), A.Good C ∧
  (∀ p ∈ C, p.2 = false ∧ a ≤ p.1 ∧ p.1 ≤ x) ∧ (x, false) ∈ C ∧ v = l a + #C

variable (A l s) in
/-- `v` is a value offered to the second label by a falling arm that starts at `x`. -/
def Fall (x v : ℤ) : Prop := ∃ (b : ℤ) (C : Finset (ℤ × Bool)), A.Good C ∧
  (∀ p ∈ C, p.2 = true ∧ x ≤ p.1 ∧ p.1 < b) ∧ (x, true) ∈ C ∧ v = s + 1 + l (b - N) - #C

theorem good_one {x : ℤ} (hx : x ∈ A.R) (t : Bool) : A.Good {(x, t)} := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [hx]

theorem rise_one {x : ℤ} (hx : x ∈ A.R) : Rise A l x (l x + 1) :=
  ⟨x, {(x, false)}, good_one hx _, by simp, by simp, by simp⟩

theorem fall_one {x : ℤ} (hx : x ∈ A.R) : Fall A s l x (s + l (x + 1 - N)) :=
  ⟨x + 1, {(x, true)}, good_one hx _, by simp, by simp, by simp; ring⟩

theorem val_le {C : Finset (ℤ × Bool)} (g : A.Good C) {p q : ℤ × Bool} (hp : p ∈ C) (hq : q ∈ C)
    (h : p.1 ≤ q.1) : A.val p ≤ A.val q := by
  rcases eq_or_lt_of_le h with e | e
  · rw [g.2.2 p hp q hq e]
  · exact (g.2.1 p hp q hq e).le

theorem low_lt_high {p q : ℤ × Bool} (hp : p.2 = false) (hq : q.2 = true) :
    A.val p < A.val q := by
  have := A.neg p.1; have := A.neg q.1; simp [val, hp, hq]; omega

include hs hl in
theorem rise_le_fall (hN : 0 < N) {x u w : ℤ} (h1 : Rise A l x u) (h2 : Fall A s l x w) :
    u ≤ w := by
  obtain ⟨a, C, gC, iC, xC, rfl⟩ := h1
  obtain ⟨b, D, gD, iD, xD, rfl⟩ := h2
  have e := card_erase_of_mem xD
  have p := card_pos.mpr ⟨_, xD⟩
  have o : ∀ p ∈ C, ∀ q ∈ D.erase (x, true), p.1 < q.1 ∧ A.val p < A.val q := by
    intro p hp q hq
    obtain ⟨ne, hq⟩ := mem_erase.mp hq
    have := iC p hp; have := iD q hq
    have : q.1 ≠ x := fun t => ne (Prod.ext t (by tauto))
    exact ⟨by omega, low_lt_high (by tauto) (by tauto)⟩
  have h := A.le_H (a := a) (b := b) (gC.union (gD.mono (erase_subset _ _)) o) fun p hp => by
    have x1 := iC _ xC; have x2 := iD _ xD
    rcases mem_union.mp hp with hp | hp
    · have := iC p hp; simp only at *; omega
    · have := iD p (mem_of_mem_erase hp); simp only at *; omega
  rw [card_union_before fun p hp q hq => (o p hp q hq).1] at h
  have := H_le hs hl hN (a := a) (b := b) (by
    have x1 := iC _ xC; have x2 := iD _ xD; simp only at *; omega)
  omega

variable (A l) in
noncomputable def U (x : ℤ) : ℤ := sSup {v | Rise A l x v}
variable (A l s) in
noncomputable def W (x : ℤ) : ℤ := sInf {v | Fall A s l x v}

include hs hl in
theorem U_mem (hN : 0 < N) {x : ℤ} (hx : x ∈ A.R) : Rise A l x (U A l x) :=
  Int.csSup_mem (s := {v | Rise A l x v}) ⟨_, rise_one hx⟩
    ⟨_, fun _ h => rise_le_fall hs hl hN h (fall_one hx)⟩

include hs hl in
theorem le_U (hN : 0 < N) {x v : ℤ} (hx : x ∈ A.R) (h : Rise A l x v) : v ≤ U A l x :=
  le_csSup (s := {v | Rise A l x v}) ⟨_, fun _ h => rise_le_fall hs hl hN h (fall_one hx)⟩ h

include hs hl in
theorem W_mem (hN : 0 < N) {x : ℤ} (hx : x ∈ A.R) : Fall A s l x (W A s l x) :=
  Int.csInf_mem (s := {v | Fall A s l x v}) ⟨_, fall_one hx⟩
    ⟨_, fun _ h => rise_le_fall hs hl hN (rise_one hx) h⟩

include hs hl in
theorem W_le (hN : 0 < N) {x v : ℤ} (hx : x ∈ A.R) (h : Fall A s l x v) : W A s l x ≤ v :=
  csInf_le (s := {v | Fall A s l x v}) ⟨_, fun _ h => rise_le_fall hs hl hN (rise_one hx) h⟩ h

include hs hl in
theorem U_lt (hN : 0 < N) {x y : ℤ} (hx : x ∈ A.R) (hy : y ∈ A.R) (h : x < y)
    (hr : A.r x < A.r y) : U A l x < U A l y := by
  obtain ⟨a, C, g, i, xC, e⟩ := U_mem hs hl hN hx
  have o : ∀ p ∈ C, ∀ q ∈ ({(y, false)} : Finset (ℤ × Bool)), p.1 < q.1 ∧ A.val p < A.val q := by
    intro p hp q hq
    rw [mem_singleton.mp hq]
    have := i p hp
    have v := val_le g hp xC (by simp only; omega)
    rw [val_low] at v ⊢
    exact ⟨by simp only; omega, by omega⟩
  have := le_U hs hl hN hy (v := l a + #(C ∪ {(y, false)}))
    ⟨a, _, g.union (good_one hy _) o, fun p hp => by
      rcases mem_union.mp hp with hp | hp
      · have := i p hp; exact ⟨this.1, this.2.1, by omega⟩
      · have := i _ xC
        rw [mem_singleton.mp hp]; exact ⟨rfl, by simp only at *; omega, le_rfl⟩, by simp, rfl⟩
  rw [card_union_before fun p hp q hq => (o p hp q hq).1] at this
  simp at this; omega

include hs hl in
theorem W_lt (hN : 0 < N) {x y : ℤ} (hx : x ∈ A.R) (hy : y ∈ A.R) (h : x < y)
    (hr : A.r y < A.r x) : W A s l x < W A s l y := by
  obtain ⟨b, C, g, i, yC, e⟩ := W_mem hs hl hN hy
  have o : ∀ p ∈ ({(x, true)} : Finset (ℤ × Bool)), ∀ q ∈ C, p.1 < q.1 ∧ A.val p < A.val q := by
    intro p hp q hq
    rw [mem_singleton.mp hp]
    have := i q hq
    have v := val_le g yC hq (by simp only; omega)
    rw [val_high] at v ⊢
    exact ⟨by simp only; omega, by omega⟩
  have := W_le hs hl hN hx (v := s + 1 + l (b - N) - #({(x, true)} ∪ C))
    ⟨b, _, (good_one hx _).union g o, fun p hp => by
      rcases mem_union.mp hp with hp | hp
      · have := i _ yC
        rw [mem_singleton.mp hp]; exact ⟨rfl, le_rfl, by simp only at *; omega⟩
      · have := i p hp; exact ⟨this.1, by omega, this.2.2⟩, by simp, rfl⟩
  rw [card_union_before fun p hp q hq => (o p hp q hq).1] at this
  simp at this; omega

include hl in
theorem Rise.turn {x v : ℤ} (h : Rise A l x v) (k : ℤ) :
    Rise A l (x + 2 * N * k) (v + k * (l (2 * N) - l 0)) := by
  obtain ⟨a, C, g, i, xC, rfl⟩ := h
  refine ⟨a + 2 * N * k, sh (2 * N * k) C, g.sh k, fun p hp => ?_, mem_sh.mpr (by simpa using xC), ?_⟩
  · have := i _ (mem_sh.mp hp); simp only at this; exact ⟨this.1, by omega, by omega⟩
  · rw [card_sh, l_turns hl]; ring

include hl in
theorem Fall.turn {x v : ℤ} (h : Fall A s l x v) (k : ℤ) :
    Fall A s l (x + 2 * N * k) (v + k * (l (2 * N) - l 0)) := by
  obtain ⟨b, C, g, i, xC, rfl⟩ := h
  refine ⟨b + 2 * N * k, sh (2 * N * k) C, g.sh k, fun p hp => ?_, mem_sh.mpr (by simpa using xC), ?_⟩
  · have := i _ (mem_sh.mp hp); simp only at this; exact ⟨this.1, by omega, by omega⟩
  · rw [card_sh, show b + 2 * N * k - N = b - N + 2 * N * k by ring, l_turns hl]; ring

include hs hl in
theorem U_turn (hN : 0 < N) {x : ℤ} (hx : x ∈ A.R) (k : ℤ) :
    U A l (x + 2 * N * k) = U A l x + k * (l (2 * N) - l 0) := by
  have hy := (A.perk k x).mpr hx
  have h1 := le_U hs hl hN hy ((U_mem hs hl hN hx).turn hl k)
  have h2 := (U_mem hs hl hN hy).turn hl (-k)
  rw [show x + 2 * N * k + 2 * N * -k = x by ring] at h2
  have h3 := le_U hs hl hN hx h2
  linarith

include hs hl in
theorem W_turn (hN : 0 < N) {x : ℤ} (hx : x ∈ A.R) (k : ℤ) :
    W A s l (x + 2 * N * k) = W A s l x + k * (l (2 * N) - l 0) := by
  have hy := (A.perk k x).mpr hx
  have h1 := W_le hs hl hN hy ((W_mem hs hl hN hx).turn hl k)
  have h2 := (W_mem hs hl hN hy).turn hl (-k)
  rw [show x + 2 * N * k + 2 * N * -k = x by ring] at h2
  have h3 := W_le hs hl hN hx h2
  linarith

include hs hl in
/-- The pair of labels determines the ray. -/
theorem pair (hN : 0 < N) {x y : ℤ} (hx : x ∈ A.R) (hy : y ∈ A.R) (hU : U A l x = U A l y)
    (hW : W A s l x = W A s l y) : (2 * N : ℤ) ∣ x - y := by
  wlog h : x ≤ y generalizing x y
  · have := this hy hx hU.symm hW.symm (by omega)
    rw [← dvd_neg]; simpa using this
  rcases eq_or_lt_of_le h with e | e
  · simp [e]
  rcases lt_trichotomy (A.r x) (A.r y) with t | t | t
  · have := U_lt hs hl hN hx hy e t; omega
  · exact A.inj x hx y hy t
  · have := W_lt hs hl hN hx hy e t; omega

/-! ### Labels along a longest chain -/

/-- The position of a letter in its word, counted from `1`. -/
def pos (C : Finset (ℤ × Bool)) (x : ℤ) : ℕ := #{q ∈ C | q.1 ≤ x}

theorem pos_split (C : Finset (ℤ × Bool)) (x : ℤ) : pos C x + #{q ∈ C | x < q.1} = #C := by
  have := card_filter_add_card_filter_not (s := C) (fun q => q.1 ≤ x)
  simpa [pos] using this

theorem pos_split' {C : Finset (ℤ × Bool)} (g : A.Good C) {p : ℤ × Bool} (hp : p ∈ C) :
    #{q ∈ C | q.1 < p.1} + 1 = pos C p.1 := by
  have : ({q ∈ C | q.1 ≤ p.1} : Finset _) = insert p {q ∈ C | q.1 < p.1} := by
    ext q; simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨a, b⟩
      rcases eq_or_lt_of_le b with e | e
      · exact .inl (g.2.2 q a p hp e)
      · exact .inr ⟨a, e⟩
    · rintro (rfl | ⟨a, b⟩)
      exacts [⟨hp, le_rfl⟩, ⟨a, b.le⟩]
  rw [pos, this, card_insert_of_notMem (by simp)]

include hs hl in
theorem rise_le_pos (hN : 0 < N) {C : Finset (ℤ × Bool)} {a : ℤ} (g : A.Good C)
    (i : In C a (a + N)) (hC : #C = s) {p : ℤ × Bool} (hp : p ∈ C) {v : ℤ}
    (h : Rise A l p.1 v) : v ≤ l a + pos C p.1 := by
  obtain ⟨a', D, gD, iD, xD, rfl⟩ := h
  have o : ∀ c ∈ D, ∀ q ∈ ({q ∈ C | p.1 < q.1} : Finset _), c.1 < q.1 ∧ A.val c < A.val q := by
    intro c hc q hq
    obtain ⟨q1, q2⟩ := mem_filter.mp hq
    have i1 := iD c hc
    refine ⟨by omega, ?_⟩
    rcases Bool.eq_false_or_eq_true q.2 with t | t
    · exact low_lt_high i1.1 t
    · have v1 := val_le gD hc xD i1.2.2
      have v2 := g.2.1 p hp q q1 q2
      have : p.2 = false := by
        rcases Bool.eq_false_or_eq_true p.2 with z | z
        · have := A.neg p.1; have := A.neg q.1
          simp only [val, t, z] at v2; simp at v2; omega
        · exact z
      rw [val_low] at v1
      have : A.val p = A.r p.1 := by simp [val, this]
      omega
  have k := A.le_H (a := a') (b := a + N) (gD.union (g.mono (filter_subset _ _)) o) fun c hc => by
    have x1 := iD _ xD; have x2 := i p hp; simp only at x1
    rcases mem_union.mp hc with hc | hc
    · have := iD c hc; omega
    · have := i c (mem_filter.mp hc).1; have := (mem_filter.mp hc).2; omega
  rw [card_union_before fun p hp q hq => (o p hp q hq).1] at k
  have := H_le hs hl hN (a := a') (b := a + N) (by
    have x1 := iD _ xD; have x2 := i p hp; simp only at x1; omega)
  rw [add_sub_cancel_right] at this
  have := pos_split C p.1
  omega

include hs hl in
theorem pos_le_fall (hN : 0 < N) {C : Finset (ℤ × Bool)} {a : ℤ} (g : A.Good C)
    (i : In C a (a + N)) {p : ℤ × Bool} (hp : p ∈ C) {v : ℤ}
    (h : Fall A s l p.1 v) : l a + pos C p.1 ≤ v := by
  obtain ⟨b, D, gD, iD, xD, rfl⟩ := h
  have o : ∀ q ∈ ({q ∈ C | q.1 < p.1} : Finset _), ∀ c ∈ D, q.1 < c.1 ∧ A.val q < A.val c := by
    intro q hq c hc
    obtain ⟨q1, q2⟩ := mem_filter.mp hq
    have i1 := iD c hc
    refine ⟨by omega, ?_⟩
    rcases Bool.eq_false_or_eq_true q.2 with t | t
    · have v1 := val_le gD xD hc i1.2.1
      have v2 := g.2.1 q q1 p hp q2
      have : p.2 = true := by
        rcases Bool.eq_false_or_eq_true p.2 with z | z
        · exact z
        · have := A.neg p.1; have := A.neg q.1
          simp only [val, t, z] at v2; simp at v2; omega
      rw [val_high] at v1
      have : A.val p = - A.r p.1 := by simp [val, this]
      omega
    · exact low_lt_high t i1.1
  have k := A.le_H (a := a) (b := b) ((g.mono (filter_subset _ _)).union gD o) fun c hc => by
    have x1 := iD _ xD; have x2 := i p hp; simp only at x1
    rcases mem_union.mp hc with hc | hc
    · have := i c (mem_filter.mp hc).1; have := (mem_filter.mp hc).2; omega
    · have := iD c hc; omega
  rw [card_union_before fun p hp q hq => (o p hp q hq).1] at k
  have := H_le hs hl hN (a := a) (b := b) (by
    have x1 := iD _ xD; have x2 := i p hp; simp only at x1; omega)
  have := pos_split' g hp
  omega

/-- In a word inside a half-turn the radii rise up to the largest one and then fall. -/
theorem unimodal {C : Finset (ℤ × Bool)} {a : ℤ} (g : A.Good C) (i : In C a (a + N))
    {m : ℤ × Bool} (hm : m ∈ C) (mx : ∀ q ∈ C, A.r q.1 ≤ A.r m.1) :
    (∀ p ∈ C, ∀ q ∈ C, p.1 < q.1 → q.1 ≤ m.1 → A.r p.1 < A.r q.1) ∧
    (∀ p ∈ C, ∀ q ∈ C, p.1 < q.1 → m.1 ≤ p.1 → A.r q.1 < A.r p.1) := by
  have ne : ∀ p ∈ C, ∀ q ∈ C, p.1 < q.1 → A.r p.1 ≠ A.r q.1 := by
    intro p hp q hq h e
    have d := A.inj q.1 (g.1 q hq) p.1 (g.1 p hp) e.symm
    have := Int.le_of_dvd (by omega) d
    have := i p hp; have := i q hq; omega
  constructor
  · intro p hp q hq h1 h2
    rcases eq_or_lt_of_le h2 with e | e
    · rw [e]; exact lt_of_le_of_ne (mx p hp) (e ▸ ne p hp q hq h1)
    · have v1 := g.2.1 p hp q hq h1
      have v2 := g.2.1 q hq m hm e
      have n1 := A.neg p.1; have n2 := A.neg q.1; have n3 := A.neg m.1
      have := mx q hq
      unfold val at v1 v2
      split_ifs at v1 v2 <;> omega
  · intro p hp q hq h1 h2
    rcases eq_or_lt_of_le h2 with e | e
    · rw [← e]; exact lt_of_le_of_ne (mx q hq) (e ▸ (ne p hp q hq h1).symm)
    · have v1 := g.2.1 p hp q hq h1
      have v2 := g.2.1 m hm p hp e
      have n1 := A.neg p.1; have n2 := A.neg q.1; have n3 := A.neg m.1
      have := mx p hp
      unfold val at v1 v2
      split_ifs at v1 v2 <;> omega

/-- Replace all letters by low ones, or all by high ones. -/
def relabel (t : Bool) (C : Finset (ℤ × Bool)) : Finset (ℤ × Bool) := C.image fun p => (p.1, t)

theorem relabel_good {C : Finset (ℤ × Bool)} (g : A.Good C) (t : Bool)
    (h : ∀ p ∈ C, ∀ q ∈ C, p.1 < q.1 → A.val (p.1, t) < A.val (q.1, t)) :
    A.Good (relabel t C) ∧ #(relabel t C) = #C := by
  refine ⟨⟨fun p hp => ?_, fun p hp q hq l => ?_, fun p hp q hq e => ?_⟩, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := mem_image.mp hp; exact g.1 c hc
  · obtain ⟨c, hc, rfl⟩ := mem_image.mp hp
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hq
    exact h c hc d hd l
  · obtain ⟨c, hc, rfl⟩ := mem_image.mp hp
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hq
    exact Prod.ext e rfl
  · exact card_image_of_injOn fun p hp q hq e => g.2.2 p hp q hq (Prod.mk.inj e).1

include hs hl in
/-- Along a longest chain the labels run through consecutive integers: the first label up to the
peak, the second one from the peak on. -/
theorem labels (hN : 0 < N) (h0 : 0 < s) {C : Finset (ℤ × Bool)} {a : ℤ} (g : A.Good C)
    (i : In C a (a + N)) (hC : #C = s) :
    ∃ κ : ℤ, 1 ≤ κ ∧ κ ≤ s ∧ ∀ t : ℤ, 1 ≤ t → t ≤ s → ∃ p ∈ C,
      (t ≤ κ → U A l p.1 = l a + t) ∧ (κ ≤ t → W A s l p.1 = l a + t) := by
  obtain ⟨m, hm, mx⟩ := exists_max_image C (fun q => A.r q.1) (card_pos.mp (by omega))
  obtain ⟨inc, dec⟩ := unimodal g i hm mx
  have hU : ∀ p ∈ C, p.1 ≤ m.1 → U A l p.1 = l a + pos C p.1 := by
    intro p hp h
    refine le_antisymm (rise_le_pos hs hl hN g i hC hp (U_mem hs hl hN (g.1 p hp)))
      (le_U hs hl hN (g.1 p hp) ?_)
    obtain ⟨g1, c1⟩ := relabel_good (g.mono (filter_subset (fun q => q.1 ≤ p.1) C)) false
      fun x hx y hy t => inc x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 t
        ((mem_filter.mp hy).2.trans h)
    refine ⟨a, _, g1, fun c hc => ?_, mem_image.mpr ⟨p, by simp [hp], rfl⟩, by rw [c1]; rfl⟩
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hc
    obtain ⟨d1, d2⟩ := mem_filter.mp hd
    exact ⟨rfl, (i d d1).1, d2⟩
  have hW : ∀ p ∈ C, m.1 ≤ p.1 → W A s l p.1 = l a + pos C p.1 := by
    intro p hp h
    refine le_antisymm (W_le hs hl hN (g.1 p hp) ?_)
      (pos_le_fall hs hl hN g i hp (W_mem hs hl hN (g.1 p hp)))
    obtain ⟨g1, c1⟩ := relabel_good (g.mono (filter_subset (fun q => p.1 ≤ q.1) C)) true
      fun x hx y hy t => neg_lt_neg (dec x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 t
        (h.trans (mem_filter.mp hx).2))
    refine ⟨a + N, _, g1, fun c hc => ?_, mem_image.mpr ⟨p, by simp [hp], rfl⟩, ?_⟩
    · obtain ⟨d, hd, rfl⟩ := mem_image.mp hc
      obtain ⟨d1, d2⟩ := mem_filter.mp hd
      exact ⟨rfl, d2, (i d d1).2⟩
    · rw [c1, add_sub_cancel_right]
      have h1 := pos_split' g hp
      have h2 := card_filter_add_card_filter_not (s := C) (fun q => p.1 ≤ q.1)
      simp only [not_le] at h2
      omega
  have mono : ∀ p ∈ C, ∀ q ∈ C, p.1 < q.1 → pos C p.1 < pos C q.1 := by
    intro p hp q hq h
    have := pos_split' g hq
    have : pos C p.1 ≤ #{c ∈ C | c.1 < q.1} := card_le_card fun c hc => by
      simp only [mem_filter] at hc ⊢; exact ⟨hc.1, by omega⟩
    omega
  have rng : ∀ p ∈ C, 1 ≤ pos C p.1 ∧ pos C p.1 ≤ s := fun p hp => by
    have := pos_split' g hp; have := pos_split C p.1; omega
  have surj : C.image (fun p => pos C p.1) = Icc 1 s := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun p hp => mem_Icc.mpr (rng p hp)) ?_
    rw [card_image_of_injOn, Nat.card_Icc, hC]
    · omega
    · intro p hp q hq e
      rcases lt_trichotomy p.1 q.1 with t | t | t
      · have := mono p hp q hq t; have e : pos C p.1 = pos C q.1 := e; omega
      · exact g.2.2 p hp q hq t
      · have := mono q hq p hp t; have e : pos C p.1 = pos C q.1 := e; omega
  refine ⟨pos C m.1, by exact_mod_cast (rng m hm).1, by exact_mod_cast (rng m hm).2,
    fun t t1 t2 => ?_⟩
  obtain ⟨p, hp, e⟩ := mem_image.mp (surj ▸ mem_Icc.mpr (show 1 ≤ t.toNat ∧ t.toNat ≤ s by omega) :
    t.toNat ∈ C.image fun p => pos C p.1)
  have e : (pos C p.1 : ℤ) = t := by have e : pos C p.1 = t.toNat := e; omega
  refine ⟨p, hp, fun h => ?_, fun h => ?_⟩
  · rw [← e]; refine hU p hp ?_
    by_contra z; have := mono m hm p hp (by omega); omega
  · rw [← e]; refine hW p hp ?_
    by_contra z; have := mono p hp m hm (by omega); omega

end Labels

/-! ### Hitting all longest chains -/

open Classical in
/-- The number of rays in a set of positions. -/
noncomputable def ct (N : ℕ) (S : Set ℤ) : ℕ := #{x ∈ Ico (0 : ℤ) (2 * N) | x ∈ S}

/-- The rays that have a copy with property `Q`. -/
def cl (Q : ℤ → Prop) : Set ℤ := {x | x ∈ A.R ∧ ∃ k : ℤ, Q (x + 2 * N * k)}

theorem ct_cl (Q : ℤ → Prop) (V : ℤ → ℤ) (T : Finset ℤ) (h1 : ∀ x ∈ A.R, Q x → V x ∈ T)
    (h2 : ∀ x ∈ A.R, ∀ y ∈ A.R, Q x → Q y → V x = V y → (2 * N : ℤ) ∣ x - y) :
    ct N (A.cl Q) ≤ #T := by
  classical
  let c : ℤ → ℤ := fun x => if h : ∃ k : ℤ, Q (x + 2 * N * k) then h.choose else 0
  have hc : ∀ x ∈ A.cl Q, Q (x + 2 * N * c x) := fun x hx => by
    simp only [c, dite_eq_left hx.2]; exact hx.2.choose_spec
  unfold ct
  refine card_le_card_of_injOn (fun x => V (x + 2 * N * c x)) (fun x hx => ?_) fun x hx y hy e => ?_
  · have := (mem_filter.mp hx).2
    exact h1 _ ((A.perk _ _).mpr this.1) (hc x this)
  · obtain ⟨x1, x2⟩ := mem_filter.mp hx
    obtain ⟨y1, y2⟩ := mem_filter.mp hy
    have d := h2 _ ((A.perk _ _).mpr x2.1) _ ((A.perk _ _).mpr y2.1) (hc x x2) (hc y y2) e
    have d : (2 * N : ℤ) ∣ x - y := by
      have : x - y = (x + 2 * N * c x - (y + 2 * N * c y)) - 2 * N * (c x - c y) := by ring
      rw [this]; exact dvd_sub d (dvd_mul_right _ _)
    rw [mem_Ico] at x1 y1
    obtain ⟨z, hz⟩ := d
    have : z = 0 := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with t | t <;> nlinarith
    rw [this] at hz; omega

theorem ct_union (S T : Set ℤ) : ct N (S ∪ T) ≤ ct N S + ct N T := by
  classical
  unfold ct
  refine le_trans (card_le_card fun x hx => ?_) (card_union_le _ _)
  simp only [mem_filter, mem_union, Set.mem_union] at hx ⊢
  tauto

theorem cl_turn (Q : ℤ → Prop) (x : ℤ) : (x + 2 * N : ℤ) ∈ A.cl Q ↔ x ∈ A.cl Q := by
  constructor
  · rintro ⟨h, k, q⟩
    exact ⟨(A.per x).mp h, k + 1, by convert q using 1; ring⟩
  · rintro ⟨h, k, q⟩
    exact ⟨(A.per x).mpr h, k - 1, by convert q using 1; ring⟩

/-- **Hitting set.** If no half-turn contains a chain of more than `s` rays, then some set of at
most `s` rays meets every chain of `s` rays. -/
theorem hitting {s : ℕ} (h0 : 0 < s) (hs : ∀ a, A.H a (a + N) ≤ s) :
    ∃ D : Set ℤ, (∀ x : ℤ, (x + 2 * N : ℤ) ∈ D ↔ x ∈ D) ∧ ct N D ≤ s ∧
      ∀ a C, A.Good C → In C a (a + N) → #C = s → ∃ p ∈ C, p.1 ∈ D := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · refine ⟨∅, by simp, by simp [ct], fun a C _ i e => ?_⟩
    obtain ⟨p, hp⟩ := card_pos.mp (e ▸ h0)
    have := i p hp; omega
  obtain ⟨l, hl⟩ := exists_sum A.mark
  set L := l (2 * N) - l 0 with hL
  have L0 : 0 ≤ L := by have := l_mono hl (show (0 : ℤ) ≤ 2 * N by omega); omega
  have UW : ∀ x ∈ A.R, U A l x ≤ W A s l x := fun x hx =>
    rise_le_fall hs hl hN (U_mem hs hl hN hx) (W_mem hs hl hN hx)
  have Ul : ∀ x ∈ A.R, l x + 1 ≤ U A l x := fun x hx => le_U hs hl hN hx (rise_one hx)
  have Wl : ∀ x ∈ A.R, W A s l x ≤ s + l (x + 1 - N) := fun x hx =>
    W_le hs hl hN hx (fall_one hx)
  rcases le_or_gt L s with hLs | hLs
  · -- few marks: take the rays whose labels agree
    refine ⟨A.cl fun x => U A l x = W A s l x, A.cl_turn _, ?_, fun a C g i e => ?_⟩
    · rcases eq_or_lt_of_le L0 with z | z
      · have const : ∀ x, l x = l 0 := by
          intro x
          have h1 := l_turns hl (x / (2 * N)) (x % (2 * N))
          have m0 := Int.emod_nonneg x (show (2 * N : ℤ) ≠ 0 by omega)
          have m1 := Int.emod_lt_of_pos x (show (0 : ℤ) < 2 * N by omega)
          rw [Int.emod_add_mul_ediv, ← hL, ← z] at h1
          have := l_mono hl m0; have := l_mono hl m1.le
          simp at h1; omega
        refine (A.ct_cl _ (U A l) (Icc (l 0 + 1) (l 0 + s)) (fun x hx q => ?_)
          fun x hx y hy qx qy e => pair hs hl hN hx hy e (by rw [← qx, ← qy, e])).trans (by simp)
        have h1 := Ul x hx; have h2 := Wl x hx
        have h3 := const x; have h4 := const (x + 1 - N)
        have q : U A l x = W A s l x := q
        rw [mem_Icc]; omega
      · refine (A.ct_cl _ (fun x => U A l x % L) (Ico 0 L) (fun x hx q => ?_)
          fun x hx y hy qx qy e => ?_).trans (by simp; omega)
        · exact mem_Ico.mpr ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ z⟩
        · obtain ⟨k, hk⟩ : L ∣ U A l x - U A l y := Int.ModEq.dvd (show U A l y ≡ U A l x [ZMOD L] from e.symm)
          have hy' := (A.perk k y).mpr hy
          have u := U_turn hs hl hN hy k
          have w := W_turn hs hl hN hy k
          rw [← hL] at u w
          have hk : U A l x = U A l y + k * L := by linarith
          have := pair hs hl hN hx hy' (by rw [u, hk]) (by rw [w, ← qx, ← qy, hk])
          have t : x - y = (x - (y + 2 * N * k)) + 2 * N * k := by ring
          rw [t]; exact dvd_add this (dvd_mul_right _ _)
    · obtain ⟨κ, k1, k2, h⟩ := labels hs hl hN h0 g i e
      obtain ⟨p, hp, u, w⟩ := h κ k1 k2
      exact ⟨p, hp, g.1 p hp, 0, by simp [u le_rfl, w le_rfl]⟩
  · -- many marks: cut open at a marked ray `t`
    obtain ⟨t, ht⟩ : ∃ t, A.mark t = 1 := by
      by_contra z
      push Not at z
      have : ∀ n : ℕ, l n = l 0 := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          have := hl n; have := z n; have := A.mark_le n; have := A.mark_nonneg n
          push_cast; omega
      have := this (2 * N); push_cast at this; omega
    have tR : t ∈ A.R := by by_contra z; have := A.mark_zero z; omega
    have tN : t - N ∉ A.R := fun z => A.anti _ z (by simpa using tR)
    set j := l (t + 1) with hj
    set i := j - L + s with hi
    set c := l (t - N + 1) with hc
    have j1 := hl t
    have c1 : l (t - N) = c := by have := hl (t - N); have := A.mark_zero tN; omega
    -- at most `s` marks in each half-turn
    have half : ∀ b, l b ≤ s + l (b - N) := fun b => by
      have := H_le hs hl hN (le_refl b); omega
    have c2 : j ≤ s + c := by
      have := half (t + 1); rw [show t + 1 - (N : ℤ) = t - N + 1 by ring] at this; omega
    have c3 : c + 1 ≤ i := by
      have h1 := half (t + N)
      have h2 := l_turn hl (t - N)
      rw [show t - (N : ℤ) + 2 * N = t + N by ring] at h2
      rw [add_sub_cancel_right] at h1; omega
    have xt : ∀ x, l x < j → x ≤ t := fun x h => by
      by_contra z; have := l_mono hl (show t + 1 ≤ x by omega); omega
    refine ⟨A.cl (fun x => W A s l x = i) ∪ (A.cl (fun x => i < U A l x ∧ U A l x < j ∧
        U A l x = W A s l x) ∪ A.cl fun x => U A l x = j), fun x => ?_, ?_, fun a C g inC e => ?_⟩
    · simp only [Set.mem_union, A.cl_turn]
    · have n1 := A.ct_cl (fun x => W A s l x = i) (U A l) (Icc (c + 1) i) (fun x hx q => ?_)
        fun x hx y hy qx qy e => pair hs hl hN hx hy e (qx.trans qy.symm)
      have n2 := A.ct_cl (fun x => i < U A l x ∧ U A l x < j ∧ U A l x = W A s l x) (U A l)
        (Ioo i j) (fun x hx q => mem_Ioo.mpr ⟨q.1, q.2.1⟩)
        fun x hx y hy qx qy e => pair hs hl hN hx hy e (by rw [← qx.2.2, ← qy.2.2, e])
      have n3 := A.ct_cl (fun x => U A l x = j) (W A s l) (Icc j (s + c)) (fun x hx q => ?_)
        fun x hx y hy qx qy e => pair hs hl hN hx hy (qx.trans qy.symm) e
      · refine (ct_union _ _).trans ((Nat.add_le_add_left (ct_union _ _) _).trans ?_)
        rw [Int.card_Icc] at n1 n3; rw [Int.card_Ioo] at n2
        omega
      · have h1 := UW x hx; have h2 := Wl x hx
        have h3 := xt x (by have := Ul x hx; omega)
        have h4 := l_mono hl (show x + 1 - N ≤ t - N + 1 by omega)
        rw [mem_Icc]; omega
      · have h1 := UW x hx; have h2 := Wl x hx; have h3 := Ul x hx
        have h4 : t - N ≤ x := by
          by_contra z
          have h5 := l_mono hl (show x + 1 - N + 2 * N ≤ t by omega)
          rw [l_turn hl] at h5; omega
        have h5 : x ≠ t - N := fun z => tN (z ▸ hx)
        have h6 := l_mono hl (show t - N + 1 ≤ x by omega)
        rw [mem_Icc]; omega
    · obtain ⟨κ, k1, k2, h⟩ := labels hs hl hN h0 g inC e
      -- turn the chain until one of its integers falls into `[i, j]`
      set k := (j - l a - 1) / L with hk
      have r0 := Int.emod_nonneg (j - l a - 1) (show L ≠ 0 by omega)
      have r1 := Int.emod_lt_of_pos (j - l a - 1) (show 0 < L by omega)
      have r2 := Int.emod_add_mul_ediv (j - l a - 1) L
      rw [← hk] at r2
      set ρ := (j - l a - 1) % L
      have kL : L * k = k * L := mul_comm _ _
      have uk : ∀ p ∈ C, U A l (p.1 + 2 * N * k) = U A l p.1 + k * L := fun p hp =>
        U_turn hs hl hN (g.1 p hp) k
      have wk : ∀ p ∈ C, W A s l (p.1 + 2 * N * k) = W A s l p.1 + k * L := fun p hp =>
        W_turn hs hl hN (g.1 p hp) k
      by_cases q1 : l a + κ + k * L ≤ i
      · obtain ⟨p, hp, -, w⟩ := h (i - l a - k * L) (by omega) (by omega)
        refine ⟨p, hp, .inl ⟨g.1 p hp, k, ?_⟩⟩
        show W A s l (p.1 + 2 * N * k) = i
        rw [wk p hp, w (by omega)]; ring
      by_cases q2 : j ≤ l a + κ + k * L
      · obtain ⟨p, hp, u, -⟩ := h (j - l a - k * L) (by omega) (by omega)
        refine ⟨p, hp, .inr (.inr ⟨g.1 p hp, k, ?_⟩)⟩
        show U A l (p.1 + 2 * N * k) = j
        rw [uk p hp, u (by omega)]; ring
      · obtain ⟨p, hp, u, w⟩ := h κ k1 k2
        refine ⟨p, hp, .inr (.inl ⟨g.1 p hp, k, ?_⟩)⟩
        have := u le_rfl; have := w le_rfl
        show i < U A l (p.1 + 2 * N * k) ∧ U A l (p.1 + 2 * N * k) < j ∧
          U A l (p.1 + 2 * N * k) = W A s l (p.1 + 2 * N * k)
        rw [uk p hp, wk p hp]; omega

/-- Remove a set of rays. -/
def erase (D : Set ℤ) (h : ∀ x : ℤ, (x + 2 * N : ℤ) ∈ D ↔ x ∈ D) : Rays N where
  R := A.R \ D
  r := A.r
  per x := by simp only [Set.mem_sdiff, A.per, h]
  rper := A.rper
  anti x hx t := A.anti x hx.1 t.1
  inj x hx y hy := A.inj x hx.1 y hy.1
  neg := A.neg

theorem count (s : ℕ) : ∀ A : Rays N, (∀ a, A.H a (a + N) ≤ s) → 2 * ct N A.R ≤ s * (s + 1) := by
  classical
  induction s with
  | zero =>
    intro A hs
    have : ct N A.R = 0 := by
      unfold ct
      rw [card_eq_zero, filter_eq_empty_iff]
      intro x hx xR
      have hx := mem_Ico.mp hx
      have := A.le_H (a := x) (b := x + N) (good_one xR false) (by intro p hp; simp at hp; simp [hp]; omega)
      have := hs x; simp at *; omega
    omega
  | succ s ih =>
    intro A hs
    obtain ⟨D, per, cD, hit⟩ := A.hitting (Nat.succ_pos s) hs
    have h := ih (A.erase D per) fun a => by
      obtain ⟨C, g, i, e⟩ := (A.erase D per).exists_H a (a + N)
      have g' : A.Good C := ⟨fun p hp => (g.1 p hp).1, g.2⟩
      have h1 := (A.le_H g' i).trans (hs a)
      by_contra z
      obtain ⟨p, hp, d⟩ := hit a C g' i (by omega)
      exact (g.1 p hp).2 d
    have : ct N A.R ≤ ct N (A.erase D per).R + ct N D := by
      refine le_trans (card_le_card fun x hx => ?_) (ct_union _ _)
      simp only [mem_filter] at hx ⊢
      refine ⟨hx.1, ?_⟩
      by_cases d : x ∈ D
      exacts [.inr d, .inl ⟨hx.2, d⟩]
    nlinarith

/-! ### Chains in plain terms -/

/-- A chain: rays in the half-turn that starts at `a`, with radii rising up to `m` and then
falling. -/
def Chain (X : Finset ℤ) (a m : ℤ) : Prop :=
  (∀ x ∈ X, x ∈ A.R ∧ a ≤ x ∧ x < a + N) ∧
  (∀ x ∈ X, ∀ y ∈ X, x < y → y ≤ m → A.r x < A.r y) ∧
  ∀ x ∈ X, ∀ y ∈ X, x < y → m ≤ x → A.r y < A.r x

theorem Chain.good {X : Finset ℤ} {a m : ℤ} (h : A.Chain X a m) :
    ∃ C, A.Good C ∧ In C a (a + N) ∧ #C = #X ∧ ∀ p ∈ C, p.1 ∈ X := by
  let f : ℤ → ℤ × Bool := fun x => (x, decide (m < x))
  refine ⟨X.image f, ⟨fun p hp => ?_, fun p hp q hq t => ?_, fun p hp q hq e => ?_⟩,
    fun p hp => ?_, card_image_of_injective _ fun x y e => (Prod.mk.inj e).1, fun p hp => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hp; exact (h.1 x hx).1
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hq
    have t : x < y := t
    have n1 := A.neg x; have n2 := A.neg y
    by_cases h1 : m < x
    · have := h.2.2 x hx y hy t h1.le
      have h2 : m < y := h1.trans t
      simp [val, f, h1, h2, this]
    · by_cases h2 : m < y
      · simp [val, f, h1, h2]; omega
      · have := h.2.1 x hx y hy t (by omega)
        simp [val, f, h1, h2, this]
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hq
    have e : x = y := e
    rw [e]
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hp; exact (h.1 x hx).2
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hp; exact hx

theorem H_le_of_chains {s : ℕ} (h : ∀ X a m, A.Chain X a m → #X ≤ s) (a : ℤ) :
    A.H a (a + N) ≤ s := by
  obtain ⟨C, g, i, e⟩ := A.exists_H a (a + N)
  rcases C.eq_empty_or_nonempty with z | z
  · rw [← e, z]; simp
  obtain ⟨m, hm, mx⟩ := exists_max_image C (fun q => A.r q.1) z
  obtain ⟨inc, dec⟩ := unimodal g i hm mx
  have := h (C.image Prod.fst) a m.1 ⟨fun x hx => ?_, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
  · rwa [card_image_of_injOn fun p hp q hq e => g.2.2 p hp q hq e, e] at this
  · obtain ⟨p, hp, rfl⟩ := mem_image.mp hx; exact ⟨g.1 p hp, i p hp⟩
  · obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hy
    exact inc p hp q hq
  · obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hy
    exact dec p hp q hq

/-- If every chain has at most `s` rays, there are at most `s (s + 1) / 2` rays. -/
theorem card_rays {s : ℕ} (h : ∀ X a m, A.Chain X a m → #X ≤ s) : ct N A.R ≤ s * (s + 1) / 2 := by
  have := count s A (A.H_le_of_chains h)
  omega

/-- If every chain has at most `s` rays, some `s` rays meet every chain with `s` rays. -/
theorem hitting_set {s : ℕ} (h0 : 0 < s) (h : ∀ X a m, A.Chain X a m → #X ≤ s) :
    ∃ D : Set ℤ, (∀ x : ℤ, (x + 2 * N : ℤ) ∈ D ↔ x ∈ D) ∧ ct N D ≤ s ∧
      ∀ X a m, A.Chain X a m → #X = s → ∃ x ∈ X, x ∈ D := by
  obtain ⟨D, per, c, hit⟩ := A.hitting h0 (A.H_le_of_chains h)
  refine ⟨D, per, c, fun X a m hX e => ?_⟩
  obtain ⟨C, g, i, e', sub⟩ := hX.good
  obtain ⟨p, hp, d⟩ := hit a C g i (e'.trans e)
  exact ⟨p.1, sub p hp, d⟩

end Rays

/-! ## Triples whose colour depends on the last two points

If the colour of a triple `i < j < k` depends on `j, k` only, it is a colouring of pairs, and a
set is convex exactly when the rest of it, after its first point, is a `Mono` set. -/

section Pairs
variable {α : Type*} [LinearOrder α] (P : α → α → Prop)

/-- Every element sees all later ones in one colour. -/
def Mono (X : Finset α) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x < y → x < z → (P x y ↔ P x z)

open Classical in
/-- The largest size of a `Mono` subset of `S` that contains `x`. -/
noncomputable def top (S : Finset α) (x : α) : ℕ := (S.powerset.filter fun X => Mono P X ∧ x ∈ X).sup card

open Classical in
/-- The largest size of a `Mono` subset of `S`. -/
noncomputable def big (S : Finset α) : ℕ := (S.powerset.filter (Mono P)).sup card

variable {P}

theorem Mono.sub {X Y : Finset α} (h : Mono P X) (s : Y ⊆ X) : Mono P Y :=
  fun x hx y hy z hz => h x (s hx) y (s hy) z (s hz)

theorem le_top {S X : Finset α} {x : α} (h : Mono P X) (s : X ⊆ S) (hx : x ∈ X) :
    #X ≤ top P S x := by
  classical
  exact le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr s, h, hx⟩)

theorem le_big {S X : Finset α} (h : Mono P X) (s : X ⊆ S) : #X ≤ big P S := by
  classical
  exact le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr s, h⟩)

theorem exists_top {S : Finset α} {x : α} (hx : x ∈ S) :
    ∃ X ⊆ S, Mono P X ∧ x ∈ X ∧ #X = top P S x := by
  classical
  obtain ⟨X, hX, e⟩ := exists_mem_eq_sup (S.powerset.filter fun X => Mono P X ∧ x ∈ X)
    ⟨{x}, mem_filter.mpr ⟨mem_powerset.mpr (by simpa using hx), by simp [Mono], by simp⟩⟩ card
  obtain ⟨h1, h2, h3⟩ := mem_filter.mp hX
  exact ⟨X, mem_powerset.mp h1, h2, h3, e.symm⟩

theorem exists_big (S : Finset α) : ∃ X ⊆ S, Mono P X ∧ #X = big P S := by
  classical
  obtain ⟨X, hX, e⟩ := exists_mem_eq_sup (S.powerset.filter (Mono P))
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (by simp), by simp [Mono]⟩⟩ card
  obtain ⟨h1, h2⟩ := mem_filter.mp hX
  exact ⟨X, mem_powerset.mp h1, h2, e.symm⟩

theorem Mono.cons {X : Finset α} {u : α} (h : Mono P X) (lt : ∀ x ∈ X, u < x)
    (c : ∀ x ∈ X, ∀ y ∈ X, P u x ↔ P u y) : Mono P (insert u X) := by
  intro x hx y hy z hz xy xz
  rcases mem_insert.mp hy with rfl | hy'
  · rcases mem_insert.mp hx with rfl | hx
    · exact absurd xy (lt_irrefl _)
    · exact absurd xy (lt_asymm (lt x hx))
  rcases mem_insert.mp hz with rfl | hz'
  · rcases mem_insert.mp hx with rfl | hx
    · exact absurd xz (lt_irrefl _)
    · exact absurd xz (lt_asymm (lt x hx))
  rcases mem_insert.mp hx with rfl | hx'
  · exact c y hy' z hz'
  · exact h x hx' y hy' z hz' xy xz

variable (P) in
/-- The weighted inequality, with room to spare for one more point. -/
theorem kraft (S : Finset α) : ∑ x ∈ S, (1 / 2 : ℚ) ^ top P S x + (1 / 2) ^ big P S ≤ 1 := by
  classical
  induction hn : #S using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  rcases S.eq_empty_or_nonempty with rfl | ne
  · simp only [sum_empty, zero_add]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  set u := S.min' ne with hu
  have uS : u ∈ S := min'_mem _ _
  set A := {x ∈ S.erase u | P u x} with hA
  set B := {x ∈ S.erase u | ¬ P u x} with hB
  have lt : ∀ x ∈ S.erase u, u < x := fun x hx =>
    lt_of_le_of_ne (min'_le _ _ (mem_of_mem_erase hx)) (ne_of_mem_erase hx).symm
  have cS := card_erase_of_mem uS
  have pS := card_pos.mpr ne
  have sA : A ⊆ S.erase u := filter_subset _ _
  have sB : B ⊆ S.erase u := filter_subset _ _
  have hAc := ih _ (by have := card_le_card sA; omega) A rfl
  have hBc := ih _ (by have := card_le_card sB; omega) B rfl
  -- every chain inside a part is extended by `u`
  have ext : ∀ T ⊆ S.erase u, (∀ x ∈ T, ∀ y ∈ T, P u x ↔ P u y) → ∀ X ⊆ T, Mono P X →
      Mono P (insert u X) ∧ insert u X ⊆ S ∧ #(insert u X) = #X + 1 := by
    intro T hT c X hX m
    refine ⟨m.cons (fun x hx => lt x (hT (hX hx))) fun x hx y hy => c x (hX hx) y (hX hy),
      insert_subset uS fun x hx => mem_of_mem_erase (hT (hX hx)), card_insert_of_notMem fun h => ?_⟩
    exact lt_irrefl _ (lt u (hT (hX h)))
  have cA : ∀ x ∈ A, ∀ y ∈ A, P u x ↔ P u y := fun x hx y hy =>
    iff_of_true (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have cB : ∀ x ∈ B, ∀ y ∈ B, P u x ↔ P u y := fun x hx y hy =>
    iff_of_false (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have part : ∀ T ⊆ S.erase u, (∀ x ∈ T, ∀ y ∈ T, P u x ↔ P u y) →
      ∑ x ∈ T, (1 / 2 : ℚ) ^ top P S x ≤ (∑ x ∈ T, (1 / 2 : ℚ) ^ top P T x) / 2 := by
    intro T hT c
    rw [sum_div]
    refine sum_le_sum fun x hx => ?_
    obtain ⟨X, h1, h2, h3, e⟩ := exists_top (P := P) hx
    obtain ⟨m, s, k⟩ := ext T hT c X h1 h2
    have := le_top m s (mem_insert_of_mem h3)
    calc (1 / 2 : ℚ) ^ top P S x ≤ (1 / 2) ^ (top P T x + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = _ := by rw [pow_succ]; ring
  have bigs : ∀ T ⊆ S.erase u, (∀ x ∈ T, ∀ y ∈ T, P u x ↔ P u y) →
      big P T + 1 ≤ top P S u ∧ big P T + 1 ≤ big P S := by
    intro T hT c
    obtain ⟨X, h1, h2, e⟩ := exists_big (P := P) T
    obtain ⟨m, s, k⟩ := ext T hT c X h1 h2
    have := le_top m s (mem_insert_self _ _); have := le_big m s
    omega
  have split : ∑ x ∈ S, (1 / 2 : ℚ) ^ top P S x = (1 / 2) ^ top P S u +
      (∑ x ∈ A, (1 / 2 : ℚ) ^ top P S x + ∑ x ∈ B, (1 / 2 : ℚ) ^ top P S x) := by
    rw [← add_sum_erase _ _ uS, hA, hB, sum_filter_add_sum_filter_not]
  have pA := part A sA cA
  have pB := part B sB cB
  have bA := bigs A sA cA
  have bB := bigs B sB cB
  have half : ∀ {m n : ℕ}, m + 1 ≤ n → (1 / 2 : ℚ) ^ n ≤ (1 / 2) ^ m / 2 := fun {m n} h =>
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) h).trans (by rw [pow_succ]; linarith)
  rw [split]
  rcases le_total (big P A) (big P B) with t | t
  · have h1 := half bB.1; have h2 := half bA.2; linarith
  · have h1 := half bA.1; have h2 := half bB.2; linarith

end Pairs

end Spirals
