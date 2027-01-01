import Std

/-!
Exact adaptive experiment choice for finite candidate lists.
A decision is acceptable in a world if it is one of that world's
optimal splits. Ties remain available. Unit-cost answers are noiseless.
-/
namespace Experiment

structure Task (W Q P : Type) (k : Nat) where
  questions : List Q
  decisions : List P
  observe : W → Q → Fin k
  accept : W → P → Bool

inductive Tree (Q P : Type) (k : Nat) where
  | stop (p : P)
  | ask (q : Q) (cont : Fin k → Tree Q P k)

inductive Action (Q P : Type) where
  | stop (p : P)
  | ask (q : Q)
  deriving DecidableEq, Repr

variable {W Q P : Type} {k : Nat}

def Tree.root : Tree Q P k → Action Q P
  | .stop p => .stop p
  | .ask q _ => .ask q

def Tree.run (t : Tree Q P k) (f : Q → Fin k) : P :=
  match t with
  | .stop p => p
  | .ask q c => (c (f q)).run f

def Tree.trace (t : Tree Q P k) (f : Q → Fin k) : List Q :=
  match t with
  | .stop _ => []
  | .ask q c => q :: (c (f q)).trace f

namespace Task
variable (D : Task W Q P k)

/-- The admissible trees may ask redundant questions, even repeats.
    A lower bound against this class also covers economical policies. -/
def legal : Nat → Tree Q P k → Prop
  | _, .stop p => p ∈ D.decisions
  | 0, .ask _ _ => False
  | n+1, .ask q c => q ∈ D.questions ∧ ∀ a, legal n (c a)

def correct (S : List W) (t : Tree Q P k) :=
  ∀ w ∈ S, D.accept w (t.run (D.observe w)) = true

def solves (S : List W) (n : Nat) :=
  ∃ t, D.legal n t ∧ D.correct S t

def begins (S : List W) (n : Nat) (a : Action Q P) :=
  ∃ t, t.root = a ∧ D.legal n t ∧ D.correct S t

def branch (S : List W) (q : Q) (a : Fin k) :=
  S.filter fun w => decide (D.observe w q = a)

def shared (S : List W) (p : P) := S.all fun w => D.accept w p

theorem stop_iff (S : List W) (n : Nat) (p : P) :
    D.begins S n (.stop p) ↔ p ∈ D.decisions ∧ D.shared S p = true := by
  constructor
  · rintro ⟨t,h,ok,works⟩
    cases t with
    | ask => contradiction
    | stop x =>
      have eq : x = p := Action.stop.inj h
      subst x
      rw [legal] at ok
      exact ⟨ok,List.all_eq_true.mpr works⟩
  · rintro ⟨h,all⟩
    exact ⟨.stop p,rfl,by rw [legal]; exact h,List.all_eq_true.mp all⟩

theorem zero_ask (S : List W) (q : Q) : ¬ D.begins S 0 (.ask q) := by
  rintro ⟨t,h,ok,_⟩
  cases t with
  | ask => exact ok
  | stop => contradiction

/-- Sharp minimax recurrence. A tree exists iff one may choose a
    valid continuation after *each* possible answer to the first test. -/
theorem ask_iff (S : List W) (n : Nat) (q : Q) :
    D.begins S (n+1) (.ask q) ↔ q ∈ D.questions ∧ ∀ a, D.solves (D.branch S q a) n := by
  constructor
  · rintro ⟨t,h,ok,works⟩
    cases t with
    | stop => contradiction
    | ask x c =>
      have eq : x = q := Action.ask.inj h
      subst x
      rw [legal] at ok
      refine ⟨ok.1,fun a => ⟨c a,ok.2 a,?_⟩⟩
      intro w hw
      obtain ⟨mem,ans⟩ := List.mem_filter.mp hw
      have yes := works w mem
      rw [Tree.run,of_decide_eq_true ans] at yes
      exact yes
  · rintro ⟨mem,all⟩
    let c := fun a => Classical.choose (all a)
    have spec (a) : D.legal n (c a) ∧ D.correct (D.branch S q a) (c a) :=
      Classical.choose_spec (all a)
    refine ⟨.ask q c,rfl,⟨mem,fun a => (spec a).1⟩,?_⟩
    intro w hw
    exact (spec (D.observe w q)).2 w (List.mem_filter.mpr ⟨hw,by simp⟩)

theorem cases_iff (S : List W) (n : Nat) :
    D.solves S n ↔ ∃ a, D.begins S n a := by
  constructor
  · rintro ⟨t,h,g⟩
    exact ⟨t.root,t,rfl,h,g⟩
  · rintro ⟨a,t,_,h,g⟩
    exact ⟨t,h,g⟩

/-- A bounded decision procedure. Empty answer branches are harmless
    when the decision menu is nonempty. -/
def can : Nat → List W → Bool
  | 0, S => D.decisions.any (D.shared S)
  | n+1, S => D.decisions.any (D.shared S) ||
      D.questions.any (fun q => decide (∀ a : Fin k, can n (D.branch S q a) = true))

theorem can_iff (n : Nat) (S : List W) : D.can n S = true ↔ D.solves S n := by
  induction n generalizing S with
  | zero =>
    rw [can,List.any_eq_true,cases_iff]
    constructor
    · rintro ⟨p,mem,h⟩
      exact ⟨.stop p,(D.stop_iff S 0 p).mpr ⟨mem,h⟩⟩
    · rintro ⟨(_|_),h⟩
      · exact ⟨_,(D.stop_iff _ _ _).mp h⟩
      · exact False.elim (D.zero_ask _ _ h)
  | succ n ih =>
    rw [can,Bool.or_eq_true,List.any_eq_true,List.any_eq_true,cases_iff]
    simp only [decide_eq_true_eq,ih]
    constructor
    · rintro (⟨p,h⟩|⟨q,h⟩)
      · exact ⟨.stop p,(D.stop_iff _ _ _).mpr h⟩
      · exact ⟨.ask q,(D.ask_iff _ _ _).mpr h⟩
    · rintro ⟨(_|_),h⟩
      · exact Or.inl ⟨_,(D.stop_iff _ _ _).mp h⟩
      · exact Or.inr ⟨_,(D.ask_iff _ _ _).mp h⟩

/-- Return every admissible first move at a given depth. -/
def moves (S : List W) (n : Nat) : List (Action Q P) :=
  (D.decisions.filter (D.shared S)).map Action.stop ++
  match n with
  | 0 => []
  | m+1 => (D.questions.filter fun q =>
      decide (∀ a : Fin k, D.can m (D.branch S q a) = true)).map Action.ask

theorem moves_iff (S : List W) (n : Nat) (a : Action Q P) :
    a ∈ D.moves S n ↔ D.begins S n a := by
  cases a with
  | stop p => cases n <;> simp [moves,stop_iff]
  | ask q =>
    cases n with
    | zero => simp [moves,zero_ask]
    | succ n => simp [moves,ask_iff,can_iff]

/-- The first successful budget in 0,...,cap. -/
def depth (S : List W) (cap : Nat) :=
  (List.range (cap+1)).find? (fun n => D.can n S)

theorem first_works (S : List W) (cap n : Nat) (h : D.depth S cap = some n) :
    n ≤ cap ∧ D.solves S n ∧ ∀ m < n, ¬ D.solves S m := by
  have hn : n ∈ List.range (cap+1) := List.mem_of_find?_eq_some h
  have bound : n ≤ cap := Nat.le_of_lt_succ (List.mem_range.mp hn)
  refine ⟨bound,(D.can_iff n S).mp (List.find?_some (p := fun i => D.can i S) h),?_⟩
  intro m lt success
  obtain ⟨_,l,r,split,no⟩ := List.find?_eq_some_iff_append.mp h
  have hm : m ∈ List.range (cap+1) := List.mem_range.mpr (by omega)
  have pre : m ∈ l := by
    have sorted := List.pairwise_lt_range (n := cap+1)
    rw [split,List.pairwise_append,List.pairwise_cons] at sorted
    rw [split,List.mem_append,List.mem_cons] at hm
    rcases hm with mem|eq|mem
    · exact mem
    · omega
    · have := sorted.2.1.1 m mem
      omega
  have deny := no m pre
  simp [(D.can_iff m S).mpr success] at deny

theorem no_solution (S : List W) (cap : Nat) :
    D.depth S cap = none ↔ ∀ m ≤ cap, ¬ D.solves S m := by
  simp [depth,List.find?_eq_none,can_iff,Nat.lt_succ_iff]

/-- At the least depth these and only these first moves can be optimal.
    The correct stop condition requires one shared winner, not unanimity
    about all ties or a uniquely identified world. -/
theorem optimal_moves (S : List W) (cap n : Nat) (h : D.depth S cap = some n) :
    (∃ a, a ∈ D.moves S n) ∧
    ∀ a, a ∈ D.moves S n ↔ D.begins S n a ∧ ∀ m < n, ¬ D.solves S m := by
  obtain ⟨_,works,minimal⟩ := D.first_works S cap n h
  obtain ⟨a,first⟩ := (D.cases_iff S n).mp works
  exact ⟨⟨a,(D.moves_iff _ _ _).mpr first⟩,
    fun _ => (D.moves_iff _ _ _).trans ⟨fun g => ⟨g,minimal⟩,And.left⟩⟩

end Task
end Experiment
