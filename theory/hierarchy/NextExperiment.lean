import QuestionBound

/-! A callable selector. On small lists this computes every optimal
    first action, including tied final answers. No prior distribution. -/
namespace Experiment.Task
variable {W Q P : Type} {k : Nat} (D : Task W Q P k)

def recommend (S : List W) : Option (Nat × List (Action Q P)) :=
  (D.depth S D.questions.length).map fun n => (n, D.moves S n)

/-- The returned count is necessary and sufficient. Every returned
    choice is achievable at that count and none is omitted. -/
theorem recommend_spec (S : List W) (n : Nat) (choices : List (Action Q P))
    (answer : D.recommend S = some (n,choices)) :
    D.solves S n ∧ (∀ m < n, ¬ D.solves S m) ∧
    (∃ a, a ∈ choices) ∧ ∀ a, a ∈ choices ↔ D.begins S n a := by
  unfold recommend at answer
  cases h : D.depth S D.questions.length with
  | none => simp [h] at answer
  | some d =>
    simp only [h,Option.map_some,Option.some.inj,Prod.mk.injEq] at answer
    obtain ⟨rfl,rfl⟩ := answer
    obtain ⟨_,ok,lower⟩ := D.first_works _ _ _ h
    exact ⟨ok,lower,(D.optimal_moves _ _ _ h).1,D.moves_iff _ _⟩

theorem recommend_none [DecidableEq Q] (S : List W) (a : Fin k) :
    D.recommend S = none ↔ ∀ n, ¬ D.solves S n := by
  rw [← D.impossible_iff S a]
  simp [recommend]

/-- Recomputing after an observation strictly lowers the remaining
    worst-case budget. It can fall by more than one. -/
theorem progress (S : List W) (n : Nat) (choices : List (Action Q P))
    (answer : D.recommend S = some (n+1,choices)) (q : Q) (pick : .ask q ∈ choices)
    (a : Fin k) :
    ∃ m actions, D.recommend (D.branch S q a) = some (m,actions) ∧ m ≤ n := by
  have first := ((D.recommend_spec _ _ _ answer).2.2.2 _).mp pick
  have can := ((D.ask_iff _ _ _).mp first).2 a
  have cap : n+1 ≤ D.questions.length := by
    unfold recommend at answer
    cases h : D.depth S D.questions.length with
    | none => simp [h] at answer
    | some d =>
      rw [h] at answer
      change some (d,D.moves S d) = some (n+1,choices) at answer
      have eq : d = n+1 := congrArg Prod.fst (Option.some.inj answer)
      exact Nat.le_trans (Nat.le_of_eq eq.symm) (D.first_works _ _ _ h).1
  cases h : D.depth (D.branch S q a) D.questions.length with
  | none => exact False.elim ((D.no_solution _ _).mp h n (by omega) can)
  | some m =>
    refine ⟨m,D.moves (D.branch S q a) m,by simp [recommend,h],?_⟩
    exact Nat.le_of_not_lt (fun lt => (D.first_works _ _ _ h).2.2 n lt can)

/-- A question whose answer is already fixed cannot be a minimax
    first question when the budget is minimal and positive. -/
theorem informative (S : List W) (n : Nat) (choices : List (Action Q P))
    (answer : D.recommend S = some (n+1,choices)) (q : Q) (pick : .ask q ∈ choices)
    (a : Fin k) : ¬ ∀ w ∈ S, D.observe w q = a := by
  intro constant
  obtain ⟨_,lower,_,exactly⟩ := D.recommend_spec _ _ _ answer
  have can := ((D.ask_iff _ _ _).mp ((exactly _).mp pick)).2 a
  have same : D.branch S q a = S := by
    apply List.filter_eq_self.mpr
    intro w hw
    simp [constant w hw]
  rw [same] at can
  exact lower n (Nat.lt_succ_self _) can

end Experiment.Task
