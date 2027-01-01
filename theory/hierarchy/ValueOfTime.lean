import AdaptiveChoice

/-!
The six completions and five decisions are unchanged. One nonempty
batch takes one round. The experimental policy can adapt after each
round. The underlying descriptions still contain no nested rules.
-/
namespace ValueOfTime
open AdaptiveChoice SplitWitness

abbrev Reply := V × V × V

/-- The nine remaining off-diagonal cells are constant across the six
    worlds. Only these three distinct experiments supply information. -/
theorem no_other_signal (i j : World) (x y : V)
    (ha : (x,y) ≠ A) (hb : (x,y) ≠ B) (hc : (x,y) ≠ C) :
    finish i x y = finish j x y := by
  have h : ∀ u v : V, (u,v) ≠ A → (u,v) ≠ B → (u,v) ≠ C →
      ∀ r s : World, finish r u v = finish s u v := by decide +kernel
  exact h x y ha hb hc i j

inductive Batch where
  | a | b | c | ab | ac | bc | abc
  deriving DecidableEq, Repr

def size : Batch → Nat
  | .a | .b | .c => 1
  | .ab | .ac | .bc => 2
  | .abc => 3

/-- Unmeasured entries are fixed zeros, with the mask publicly known. -/
def see (i : World) : Batch → Reply
  | .a => ((triple i).1,0,0)
  | .b => (0,(triple i).2.1,0)
  | .c => (0,0,(triple i).2.2)
  | .ab => ((triple i).1,(triple i).2.1,0)
  | .ac => ((triple i).1,0,(triple i).2.2)
  | .bc => (0,(triple i).2.1,(triple i).2.2)
  | .abc => triple i

theorem measured (i : World) :
    triple i = (finish i 0 1,finish i 0 2,finish i 0 3) := by rfl

theorem insufficient (batch : Batch) (missing : batch ≠ .abc) :
    ∃ i j : World, see i batch = see j batch ∧ winner i ≠ winner j := by
  cases batch with
  | a | b | ab => exact ⟨0,1,by decide⟩
  | c | ac => exact ⟨0,2,by decide⟩
  | bc => exact ⟨1,4,by decide⟩
  | abc => contradiction

inductive Policy where
  | stop (p : Plan)
  | test (batch : Batch) (next : Reply → Policy)

def outcome (i : World) : Policy → Plan
  | .stop p => p
  | .test batch next => outcome i (next (see i batch))

def correct (p : Policy) := ∀ i, outcome i p = winner i

theorem scientific_goal (p : Policy) :
    correct p ↔ ∀ i, best (finish i) (outcome i p) := by
  simp only [correct,← verified,task,decide_eq_true_eq]
  exact ⟨fun h i => (h i).symm, fun h i => (h i).symm⟩

/-- fee per experiment, delay loss per round, all in the same units. -/
def loss (fee delay : Nat) (i : World) : Policy → Nat
  | .stop _ => 0
  | .test batch next => size batch * fee + delay + loss fee delay i (next (see i batch))

def sequential : Policy :=
  .test .c fun r =>
    if r.2.2 = 0 then .test .b (fun s => .stop (if s.2.1 = 0 then .paramY else .joint))
    else .test .a (fun s => .stop (if s.1 = 0 then .joint else .separate))

def parallel : Policy :=
  .test .abc fun r => .stop
    (if r.2.2 = 0 then (if r.2.1 = 0 then .paramY else .joint)
     else (if r.1 = 0 then .joint else .separate))

theorem both_correct : correct sequential ∧ correct parallel := by
  unfold correct
  decide +kernel

theorem prices (fee delay : Nat) (i : World) :
    loss fee delay i sequential = 2*fee + 2*delay ∧
    loss fee delay i parallel = 3*fee + delay := by
  simp only [sequential,parallel,loss,size]
  split <;> simp only [loss,size] <;> omega

theorem positive_size (batch : Batch) (fee : Nat) : fee ≤ size batch * fee := by
  cases batch <;> simp [size] <;> omega

/-- Every correct policy either orders all three tests immediately
    or must pay for at least two nonempty rounds in some world. -/
theorem lower (fee delay : Nat) (p : Policy) (ok : correct p) :
    ∃ i, min (2*fee + 2*delay) (3*fee + delay) ≤ loss fee delay i p := by
  cases p with
  | stop p =>
    have h : winner 0 = winner 1 := (ok 0).symm.trans (ok 1)
    exact False.elim ((by decide : winner 0 ≠ winner 1) h)
  | test batch next =>
    by_cases all : batch = .abc
    · subst batch
      refine ⟨0,?_⟩
      rw [loss]
      simp only [size]
      omega
    · obtain ⟨i,j,eq,ne⟩ := insufficient batch all
      have u := ok i
      have v := ok j
      rw [outcome] at u v
      rw [← eq] at v
      refine ⟨i,?_⟩
      rw [loss]
      cases h : next (see i batch) with
      | stop a =>
        rw [h,outcome] at u v
        exact False.elim (ne (u.symm.trans v))
      | test batch' next' =>
        rw [loss]
        have h1 := positive_size batch fee
        have h2 := positive_size batch' fee
        omega

def affordable (fee delay bound : Nat) :=
  ∃ p, correct p ∧ ∀ i, loss fee delay i p ≤ bound

theorem optimum (fee delay bound : Nat) :
    affordable fee delay bound ↔ min (2*fee+2*delay) (3*fee+delay) ≤ bound := by
  constructor
  · rintro ⟨p,ok,h⟩
    obtain ⟨i,u⟩ := lower fee delay p ok
    exact Nat.le_trans u (h i)
  · intro h
    by_cases high : fee < delay
    · refine ⟨parallel,both_correct.2,fun i => ?_⟩
      rw [(prices fee delay i).2]
      omega
    · refine ⟨sequential,both_correct.1,fun i => ?_⟩
      rw [(prices fee delay i).1]
      omega

theorem time_gate (fee rate duration : Nat) (i : World) :
    loss fee (rate*duration) i parallel < loss fee (rate*duration) i sequential ↔
    fee < rate*duration := by
  rw [(prices _ _ _).1,(prices _ _ _).2]
  omega

/-- A serial facility, equal durations, and a single common outcome:
    count and delay then have the same ordering. -/
theorem serial_gate (fee rate duration a n : Nat) (pos : 0 < fee + rate*duration) :
    a * (fee + rate*duration) < n * (fee + rate*duration) ↔ a < n := by
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro ge
    exact Nat.not_le_of_lt h (Nat.mul_le_mul_right _ ge)
  · exact fun h => Nat.mul_lt_mul_of_pos_right h pos

end ValueOfTime
