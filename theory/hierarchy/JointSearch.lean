import Std

/-!
Finite adaptive welfare maximisation. A world can include a complete tape
of correlated measurement errors. Repeated rows implement integer weights.
All observations in a batch arrive together. Only their joint reply is
available to the next decision. No distribution over unseen rows is inferred.
-/
namespace JointSearch

variable {W Q R P X : Type}

def total (S : List W) (f : W → Int) : Int :=
  match S with
  | [] => 0
  | w::ws => f w + total ws f

def cell [DecidableEq R] (S : List W) (key : W → R) (a : R) :=
  S.filter fun w => decide (key w = a)

theorem split [DecidableEq R] (S : List W) (key : W → R) (a : R) (f : W → Int) :
    total S f = total (cell S key a) f +
      total (S.filter fun w => decide (key w ≠ a)) f := by
  unfold cell
  induction S with
  | nil => simp [total]
  | cons x xs ih =>
    by_cases h : key x = a <;> simp [total,h] at * <;> omega

/-- A continuation may depend only on the reply, never on the hidden row. -/
theorem combine [DecidableEq R] (S : List W) (key : W → R) (f g : W → Int)
    (localBound : ∀ a, total (cell S key a) f ≤ total (cell S key a) g) :
    total S f ≤ total S g := by
  suffices ∀ keys : List R, ∀ rows : List W, (∀ w ∈ rows, key w ∈ keys) →
      (∀ a, total (cell rows key a) f ≤ total (cell rows key a) g) →
      total rows f ≤ total rows g from
    this (S.map key) S (fun w hw => List.mem_map.mpr ⟨w,hw,rfl⟩) localBound
  intro keys
  induction keys with
  | nil =>
    rintro (_|⟨x,xs⟩) allRows _
    · exact Int.le_refl 0
    · exact False.elim (by simpa using allRows x (by simp))
  | cons r rs ih =>
    intro rows allRows h
    let rest := rows.filter fun w => decide (key w ≠ r)
    have step : total rest f ≤ total rest g := by
      apply ih
      · intro w hw
        obtain ⟨mem,ne⟩ := List.mem_filter.mp hw
        exact (List.mem_cons.mp (allRows w mem)).resolve_left (of_decide_eq_true ne)
      · intro a
        by_cases eq : a = r
        · subst a
          have none : cell rest key r = [] := by
            apply List.eq_nil_iff_forall_not_mem.mpr
            intro w hw
            obtain ⟨mem,yes⟩ := List.mem_filter.mp hw
            exact (of_decide_eq_true (List.mem_filter.mp mem).2) (of_decide_eq_true yes)
          rw [none]
          exact Int.le_refl 0
        · have same : cell rest key a = cell rows key a := by
            unfold cell rest
            rw [List.filter_filter]
            apply List.filter_congr
            intro w _
            by_cases e : key w = a <;> simp [e,eq]
          rw [same]
          exact h a
    rw [split rows key r f,split rows key r g]
    exact Int.add_le_add (h r) step

def pick (v : X → Int) (x : X) : List X → X
  | [] => x
  | y::ys =>
    let z := pick v y ys
    if v z > v x then z else x

theorem pick_spec (v : X → Int) (x : X) (xs : List X) :
    pick v x xs ∈ x::xs ∧ ∀ y ∈ x::xs, v y ≤ v (pick v x xs) := by
  induction xs generalizing x with
  | nil => simp [pick]
  | cons a l ih =>
    obtain ⟨mem,top⟩ := ih a
    rw [pick]
    split
    · refine ⟨List.mem_cons_of_mem _ mem,fun y h => ?_⟩
      rcases List.mem_cons.mp h with rfl|m
      · omega
      · exact top y m
    · refine ⟨by simp,fun y h => ?_⟩
      rcases List.mem_cons.mp h with rfl|m
      · exact Int.le_refl _
      · have := top y m
        omega

inductive Policy (Q R P : Type) where
  | stop (p : P)
  | run (q : Q) (after : R → Policy Q R P)

def Policy.first : Policy Q R P → Sum P Q
  | .stop p => .inl p
  | .run q _ => .inr q

structure Model (W Q R P : Type) where
  fallback : P
  options : List P
  batches : List Q
  cost : Q → Nat
  readout : Nat → Q → W → R
  /-- Net flow while running a batch, using remaining rounds and funds. -/
  flow : Nat → Nat → Q → W → Int
  /-- Public value of acting now, including the alternative use of money. -/
  act : Nat → Nat → P → W → Int

namespace Model
variable (D : Model W Q R P)
abbrev T (Q R P : Type) := Policy Q R P

def legal : Nat → Nat → T Q R P → Prop
  | _, _, .stop p => p ∈ D.fallback :: D.options
  | 0, _, .run _ _ => False
  | n+1, b, .run q c => q ∈ D.batches ∧ D.cost q ≤ b ∧
      ∀ r, legal n (b - D.cost q) (c r)

def payoff (w : W) : Nat → Nat → T Q R P → Int
  | n, b, .stop p => D.act n b p w
  | 0, _, .run _ _ => 0
  | n+1, b, .run q c => D.flow n b q w + payoff w n (b - D.cost q) (c (D.readout n q w))

def value (n b : Nat) (S : List W) (t : T Q R P) :=
  total S fun w => D.payoff w n b t

def ledger (w : W) : Nat → T Q R P → Nat × Nat
  | _, .stop _ => (0,0)
  | 0, .run _ _ => (0,0)
  | n+1, .run q c =>
    let z := ledger w n (c (D.readout n q w))
    (z.1+1,D.cost q+z.2)

theorem limits (n b : Nat) (t : T Q R P) (h : D.legal n b t) (w : W) :
    (D.ledger w n t).1 ≤ n ∧ (D.ledger w n t).2 ≤ b := by
  induction n generalizing b t with
  | zero =>
    cases t with
    | stop => simp [ledger]
    | run => exact False.elim h
  | succ n ih =>
    cases t with
    | stop => simp [ledger]
    | run q c =>
      rw [legal] at h
      obtain ⟨_,fit,ok⟩ := h
      have := ih _ _ (ok (D.readout n q w))
      simp only [ledger]
      omega

def offers (b : Nat) (child : Q → R → T Q R P) : List (T Q R P) :=
  D.options.map Policy.stop ++
    (D.batches.filter fun q => decide (D.cost q ≤ b)).map fun q => Policy.run q (child q)

variable [DecidableEq R]

def solve : Nat → Nat → List W → T Q R P
  | 0, b, S => pick (D.value 0 b S) (.stop D.fallback) (D.options.map Policy.stop)
  | n+1, b, S => pick (D.value (n+1) b S) (.stop D.fallback)
      (D.offers b fun q r => solve n (b - D.cost q) (cell S (D.readout n q) r))

def menu (n b : Nat) (S : List W) : List (T Q R P) :=
  .stop D.fallback :: match n with
  | 0 => D.options.map Policy.stop
  | m+1 => D.offers b fun q r => D.solve m (b - D.cost q) (cell S (D.readout m q) r)

theorem top (n b : Nat) (S : List W) :
    D.solve n b S ∈ D.menu n b S ∧
    ∀ t ∈ D.menu n b S, D.value n b S t ≤ D.value n b S (D.solve n b S) := by
  cases n <;> rw [solve,menu] <;> exact pick_spec _ _ _

theorem stop_mem (n b : Nat) (S : List W) (p : P) :
    Policy.stop p ∈ D.menu n b S ↔ p ∈ D.fallback :: D.options := by
  cases n <;> simp [menu,offers]

theorem run_mem (n b : Nat) (S : List W) (q : Q) (c : R → T Q R P) :
    Policy.run q c ∈ D.menu (n+1) b S ↔ q ∈ D.batches ∧ D.cost q ≤ b ∧
      c = fun r => D.solve n (b - D.cost q) (cell S (D.readout n q) r) := by
  simp [menu,offers,eq_comm,and_assoc]
  constructor
  · rintro ⟨a,ha,fit,rfl,h⟩
    exact ⟨ha,fit,h⟩
  · exact fun h => ⟨q,h.1,h.2.1,rfl,h.2.2⟩

end Model
end JointSearch
