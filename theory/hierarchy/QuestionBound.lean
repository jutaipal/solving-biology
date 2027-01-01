import Experiment

namespace Experiment
variable {W Q P : Type} {k : Nat}

/-- If a second world agrees with the first at every question the tree
    actually asks in the first world, it reaches the same decision. -/
theorem Tree.agree (t : Tree Q P k) (f g : Q → Fin k)
    (h : ∀ q ∈ t.trace f, f q = g q) : t.run f = t.run g := by
  induction t with
  | stop => rfl
  | ask q c ih =>
    rw [Tree.trace] at h
    rw [Tree.run,Tree.run,← h q (by simp)]
    exact ih _ (fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem Tree.trace_bound (D : Task W Q P k) (t : Tree Q P k) (f : Q → Fin k)
    (n : Nat) (h : D.legal n t) : (t.trace f).length ≤ n := by
  induction t generalizing n with
  | stop => simp [Tree.trace]
  | ask q c ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [Task.legal] at h
      exact Nat.succ_le_succ (ih _ _ (h.2 _))

private theorem count_needs [DecidableEq Q] (qs path : List Q) (nd : qs.Nodup)
    (sub : ∀ q ∈ qs, q ∈ path) : qs.length ≤ path.length := by
  induction qs generalizing path with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have hq := sub q (by simp)
    have smaller : qs.length ≤ (path.erase q).length := by
      apply ih _ tail
      intro x hx
      have neq : x ≠ q := fun eq => fresh (eq ▸ hx)
      exact (List.mem_erase_of_ne neq).mpr (sub x (by simp [hx]))
    rw [List.length_erase_of_mem hq] at smaller
    have pos : 0 < path.length := List.length_pos_of_mem hq
    simp only [List.length_cons]
    omega

/-- Each listed question has its own foil, indistinguishable from w
    everywhere else and sharing no successful decision with w. Any
    correct adaptive tree must ask them all on the SAME execution. -/
theorem necessary [DecidableEq Q] (D : Task W Q P k) (possible : W → Prop)
    (w : W) (pw : possible w) (qs : List Q) (nd : qs.Nodup)
    (foil : ∀ q ∈ qs, ∃ v, possible v ∧
      (∀ i, i ≠ q → D.observe w i = D.observe v i) ∧
      ∀ p, D.accept w p = true → D.accept v p ≠ true)
    (t : Tree Q P k) (correct : ∀ v, possible v → D.accept v (t.run (D.observe v)) = true) :
    qs.length ≤ (t.trace (D.observe w)).length := by
  apply count_needs _ _ nd
  intro q mem
  obtain ⟨v,pv,same,disjoint⟩ := foil q mem
  apply Classical.byContradiction
  intro missing
  have eq := t.agree (D.observe w) (D.observe v) fun i hi =>
    same i (fun e => missing (e ▸ hi))
  have win := correct v pv
  rw [← eq] at win
  exact disjoint _ (correct w pw) win

/-- A matching upper bound is available when the remaining questions
    determine the table. This is only the experimental policy. The
    underlying descriptions remain flat. -/
def sweep [DecidableEq Q] (readout : (Q → Fin k) → P) :
    List Q → (Q → Fin k) → Tree Q P k
  | [], base => .stop (readout base)
  | q::qs, base => .ask q fun a =>
      sweep readout qs (fun i => if i = q then a else base i)

theorem sweep_legal [DecidableEq Q] (D : Task W Q P k) (readout : (Q → Fin k) → P)
    (ok : ∀ f, readout f ∈ D.decisions) (qs : List Q) (sub : ∀ q ∈ qs, q ∈ D.questions)
    (base : Q → Fin k) : D.legal qs.length (sweep readout qs base) := by
  induction qs generalizing base with
  | nil => exact ok _
  | cons q qs ih =>
    rw [sweep,List.length_cons,Task.legal]
    exact ⟨sub q (by simp), fun _ => ih (fun i hi => sub i (by simp [hi])) _⟩

theorem sweep_run [DecidableEq Q] (readout : (Q → Fin k) → P)
    (qs : List Q) (base f : Q → Fin k) (known : ∀ i, i ∉ qs → base i = f i) :
    (sweep readout qs base).run f = readout f := by
  induction qs generalizing base with
  | nil =>
    have eq : base = f := funext (fun i => known i (by simp))
    rw [eq]; rfl
  | cons q qs ih =>
    rw [sweep,Tree.run]
    apply ih
    intro i hi
    split
    · rename_i h
      rw [h]
    · rename_i h
      exact known i (by simp [hi,h])

theorem Tree.legal_path (D : Task W Q P k) (t : Tree Q P k) (f : Q → Fin k)
    (n : Nat) (h : D.legal n t) :
    t.run f ∈ D.decisions ∧ ∀ i ∈ t.trace f, i ∈ D.questions := by
  induction t generalizing n with
  | stop =>
    rw [Task.legal] at h
    exact ⟨h,by simp [Tree.trace]⟩
  | ask q c ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [Task.legal] at h
      obtain ⟨leaf,path⟩ := ih (f q) n (h.2 _)
      refine ⟨leaf,?_⟩
      intro i hi
      rw [Tree.trace,List.mem_cons] at hi
      rcases hi with rfl|mem
      · exact h.1
      · exact path _ mem

/-- Asking each allowed question once can simulate any legal policy.
    Hence a search up to the menu size is complete even if repeats
    were permitted, assuming a nonempty answer alphabet. -/
theorem Task.cap_suffices [DecidableEq Q] (D : Task W Q P k) (S : List W)
    (defaultAnswer : Fin k) (n : Nat) (h : D.solves S n) : D.solves S D.questions.length := by
  obtain ⟨t,legal,works⟩ := h
  let base := fun _ : Q => defaultAnswer
  refine ⟨sweep t.run D.questions base,
    sweep_legal D _ (fun f => (t.legal_path D f n legal).1) _ (fun _ h => h) _,?_⟩
  intro w hw
  let f := fun i => if i ∈ D.questions then D.observe w i else defaultAnswer
  have equal : (sweep t.run D.questions base).run (D.observe w) =
      (sweep t.run D.questions base).run f := by
    apply Tree.agree
    intro q hq
    have known := ((sweep t.run D.questions base).legal_path D (D.observe w) _
      (sweep_legal D _ (fun f => (t.legal_path D f n legal).1) _ (fun _ h => h) _)).2 q hq
    simp [f,known]
  rw [equal,sweep_run t.run D.questions base f (by intro i hi; simp [base,f,hi])]
  have keep := t.agree (D.observe w) f (by
    intro q hq
    have known := (t.legal_path D (D.observe w) n legal).2 q hq
    simp [f,known])
  rw [← keep]
  exact works w hw

theorem Task.impossible_iff [DecidableEq Q] (D : Task W Q P k) (S : List W)
    (defaultAnswer : Fin k) :
    D.depth S D.questions.length = none ↔ ∀ n, ¬ D.solves S n := by
  rw [Task.no_solution]
  exact ⟨fun h n ok => h _ (Nat.le_refl _) (D.cap_suffices S defaultAnswer n ok),
    fun h n _ => h n⟩

end Experiment
