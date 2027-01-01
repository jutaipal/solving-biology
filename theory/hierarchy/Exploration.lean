import Std

/-!
One finite allocation decision. A slot can deliver a known benefit now
or pursue an uncertain result that becomes usable after a delay.
All rates are measured in a common, explicitly chosen welfare unit.
-/
namespace Exploration

/- G k is the best total future benefit for k exploration slots, scaled
    by a common weight denominator. It may incorporate complementarities,
    adverse outcomes and the value of later decisions. Add a common
    constant to all G if an offset is needed to use natural numbers. -/
variable {B : Nat}

def score (G : Fin (B+1) → Nat) (price : Nat) (k : Fin (B+1)) :=
  G k + price * (B-k.val)

def best (G : Fin (B+1) → Nat) (price : Nat) (k : Fin (B+1)) :=
  ∀ j, score G price j ≤ score G price k

theorem expand_iff (G : Fin (B+1) → Nat) (price : Nat) (i j : Fin (B+1))
    (le : i.val ≤ j.val) :
    score G price i < score G price j ↔
      G i + price * (j.val-i.val) < G j := by
  have split : B - i.val = (j.val-i.val) + (B-j.val) := by omega
  unfold score
  rw [split,Nat.mul_add]
  omega

/-- This applies even if several projects have to succeed together.
    A test of just the first marginal gain would be insufficient. -/
theorem zero_iff (G : Fin (B+1) → Nat) (price : Nat) :
    best G price 0 ↔ ∀ j, G j ≤ G 0 + price*j.val := by
  unfold best
  apply forall_congr'
  intro j
  have e := expand_iff G price 0 j (by simp)
  simp only [Fin.val_zero,Nat.sub_zero] at e
  omega

/-- In a separable allocation a project that is successful with weight
    hits out of mass increases net benefit by rate per usable period.
    Keeping its slot in current use pays now per period during the test.
    extra is the incremental expense of exploration. -/
structure Window where
  horizon : Fin 256
  duration : Fin 256
  mass : Fin 256
  now : Fin 256
  extra : Fin 256
  deriving Repr

structure Line where
  hits : Fin 256
  rate : Fin 256

def current (w : Window) :=
  w.mass.val * (w.duration.val*w.now.val + w.extra.val)

def future (w : Window) (x : Line) :=
  (w.horizon.val - w.duration.val) * x.hits.val * x.rate.val

def explore (w : Window) (x : Line) := decide (current w < future w x)

def payoff (w : Window) (x : Line) (use : Bool) :=
  if use then future w x else current w

/-- A tie goes to the established use. Independence of success events
    is unnecessary when the contributions really add. -/
theorem per_line (w : Window) (x : Line) (choice : Bool) :
    payoff w x choice ≤ payoff w x (explore w x) := by
  simp only [payoff,explore,decide_eq_true_eq]
  cases choice <;> simp only [Bool.false_eq_true, if_false, if_true] <;> split <;> omega

def total (w : Window) (choice : Line → Bool) : List Line → Nat
  | [] => 0
  | x::xs => payoff w x (choice x) + total w choice xs

theorem portfolio (w : Window) (xs : List Line) (choice : Line → Bool) :
    total w choice xs ≤ total w (explore w) xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (per_line w x _) ih

/-- Four equally costly lines, with one success in at most one line.
    The remaining ten of twenty cases have no success. -/
def lines : List Line := [⟨4,2⟩,⟨3,2⟩,⟨2,2⟩,⟨1,2⟩]
def window (h : Fin 256) : Window := ⟨h,1,20,1,0⟩
def selected (h : Fin 256) := lines.countP (explore (window h))

theorem changing_horizon :
    selected 3 = 0 ∧ selected 4 = 1 ∧ selected 5 = 2 ∧
    selected 7 = 3 ∧ selected 12 = 4 := by decide +kernel

/-- At horizon five this also checks the expected value by summing
    the five mutually exclusive scenarios directly for every allocation. -/
def bit (b : Bool) : Nat := if b then 1 else 0
def direct (a b c d : Bool) :=
  let base := 4 - (bit a + bit b + bit c + bit d)
  4*(base+8*bit a) + 3*(base+8*bit b) + 2*(base+8*bit c) +
    (base+8*bit d) + 10*base

theorem unique_half (a b c d : Bool) :
    direct a b c d ≤ 96 ∧
    (direct a b c d = 96 ↔ a = true ∧ b = true ∧ c = false ∧ d = false) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Synergy control. Neither member is worth doing on its own,
    but the joint discovery is worth more than both slot costs. -/
def complementary (k : Fin 3) := if k = 2 then 5 else 0
theorem bundle :
    score complementary 2 1 < score complementary 2 0 ∧
    score complementary 2 0 < score complementary 2 2 := by decide

end Exploration
