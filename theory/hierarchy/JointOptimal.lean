import JointSearch

namespace JointSearch
variable {W Q R P : Type}

theorem add_total (S : List W) (f g : W → Int) :
    total S (fun w => f w + g w) = total S f + total S g := by
  induction S with
  | nil => simp [total]
  | cons x xs ih => simp only [total,ih]; omega

theorem on_cell [DecidableEq R] (S : List W) (key : W → R) (r : R) (f : W → R → Int) :
    total (cell S key r) (fun w => f w (key w)) = total (cell S key r) (fun w => f w r) := by
  induction S with
  | nil => rfl
  | cons x xs ih =>
    unfold cell at *
    by_cases h : key x = r <;> simp [total,h,ih]

namespace Model
variable (D : Model W Q R P) [DecidableEq R]

theorem improve (n b : Nat) (S : List W) (q : Q) (c d : R → T Q R P)
    (h : ∀ r, D.value n (b-D.cost q) (cell S (D.readout n q) r) (c r) ≤
      D.value n (b-D.cost q) (cell S (D.readout n q) r) (d r)) :
    D.value (n+1) b S (.run q c) ≤ D.value (n+1) b S (.run q d) := by
  simp only [value,payoff,add_total]
  apply Int.add_le_add_left
  apply combine S (D.readout n q)
  intro r
  rw [on_cell S _ r (fun w a => D.payoff w n (b-D.cost q) (c a)),
      on_cell S _ r (fun w a => D.payoff w n (b-D.cost q) (d a))]
  exact h r

theorem admissible (n b : Nat) (S : List W) (t : T Q R P) (h : t ∈ D.menu n b S) :
    D.legal n b t := by
  induction n generalizing b S t with
  | zero =>
    cases t with
    | stop p => exact (D.stop_mem _ _ _ _).mp h
    | run => simp [menu] at h
  | succ n ih =>
    cases t with
    | stop p => exact (D.stop_mem _ _ _ _).mp h
    | run q c =>
      obtain ⟨m,f,rfl⟩ := (D.run_mem n b S q c).mp h
      exact ⟨m,f,fun _ => ih _ _ _ (D.top _ _ _).1⟩

theorem feasible (n b : Nat) (S : List W) :
    D.legal n b (D.solve n b S) :=
  D.admissible _ _ _ _ (D.top _ _ _).1

/-- Keep the first choice fixed. Optimal continuations suffice on all replies. -/
theorem coverage (n b : Nat) (S : List W) (t : T Q R P) (ok : D.legal n b t) :
    ∃ u ∈ D.menu n b S, u.first = t.first ∧ D.value n b S t ≤ D.value n b S u := by
  induction n generalizing b S t with
  | zero =>
    cases t with
    | stop p => exact ⟨_,(D.stop_mem _ _ _ p).mpr ok,rfl,Int.le_refl _⟩
    | run => exact False.elim ok
  | succ n ih =>
    cases t with
    | stop p => exact ⟨_,(D.stop_mem _ _ _ p).mpr ok,rfl,Int.le_refl _⟩
    | run q c =>
      rw [legal] at ok
      obtain ⟨m,fit,cont⟩ := ok
      let d := fun a => D.solve n (b-D.cost q) (cell S (D.readout n q) a)
      refine ⟨.run q d,(D.run_mem _ _ _ _ _).mpr ⟨m,fit,rfl⟩,rfl,D.improve n b S q c d ?_⟩
      intro r
      obtain ⟨u,hu,_,le⟩ := ih _ (cell S (D.readout n q) r) _ (cont r)
      exact Int.le_trans le ((D.top _ _ _).2 u hu)

def optimal (n b : Nat) (S : List W) (t : T Q R P) :=
  D.legal n b t ∧ ∀ u, D.legal n b u → D.value n b S u ≤ D.value n b S t

theorem optimal_solve (n b : Nat) (S : List W) : D.optimal n b S (D.solve n b S) := by
  refine ⟨D.feasible _ _ _,fun t ok => ?_⟩
  obtain ⟨u,hu,_,h⟩ := D.coverage _ _ S _ ok
  exact Int.le_trans h ((D.top _ _ _).2 u hu)

def roots (n b : Nat) (S : List W) : List (Sum P Q) :=
  let v := D.value n b S (D.solve n b S)
  ((D.menu n b S).filter fun t => decide (D.value n b S t = v)).map Policy.first

theorem roots_iff (n b : Nat) (S : List W) (a : Sum P Q) :
    a ∈ D.roots n b S ↔ ∃ t, D.optimal n b S t ∧ t.first = a := by
  simp only [roots,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨t,⟨mem,eq⟩,first⟩
    exact ⟨t,⟨D.admissible _ _ _ t mem,fun u ok => by
      rw [eq]; exact (D.optimal_solve _ _ _).2 u ok⟩,first⟩
  · rintro ⟨t,⟨ok,high⟩,rfl⟩
    obtain ⟨u,mem,eq,h⟩ := D.coverage _ _ S _ ok
    exact ⟨u,⟨mem,Int.le_antisymm ((D.top _ _ _).2 _ mem)
      (Int.le_trans (high _ (D.feasible _ _ _)) h)⟩,eq⟩

/-- A time limit for a common positive batch duration. -/
theorem within (deadline t b : Nat) (pos : 0 < t) (S : List W) (w : W) :
    let n := deadline / t
    let z := D.ledger w n (D.solve n b S)
    z.1 * t ≤ deadline ∧ z.2 ≤ b := by
  have h := D.limits _ b _ (D.feasible (deadline/t) b S) w
  exact ⟨(Nat.le_div_iff_mul_le pos).mp h.1,h.2⟩

/-- Exact expected exploration share as a numerator and denominator.
    Requires a positive budget and a nonempty empirical distribution.
    All batch costs here are research, with remaining funds used on deployment. -/
def share (n b : Nat) (S : List W) (t : T Q R P) : Nat × Nat :=
  ((S.map fun w => (D.ledger w n t).2).sum, b*S.length)

omit [DecidableEq R] in
theorem bounded_share (n b : Nat) (S : List W) (t : T Q R P) (h : D.legal n b t) :
    (D.share n b S t).1 ≤ (D.share n b S t).2 := by
  unfold share
  induction S with
  | nil => simp
  | cons x xs ih =>
    have := (D.limits n b t h x).2
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at *
    omega

end Model
end JointSearch
