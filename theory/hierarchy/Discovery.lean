import Std

/-!
Finite discovery races. All counts are over equiprobable records, with
replacement. Distinct species may have identical observed responses.
No procedure below reads a depth, a clade label or a species partition.
-/
namespace Discovery
variable {A B : Type}

def draws (xs : List A) : Nat → List (List A)
  | 0 => [[]]
  | r+1 => xs.flatMap (fun x => (draws xs r).map (x :: ·))

theorem size (xs : List A) (r : Nat) : (draws xs r).length = xs.length^r := by
  induction r with
  | zero => simp [draws]
  | succ r ih =>
    have aux (ys : List A) :
        (ys.flatMap (fun y => (draws xs r).map (y :: ·))).length =
          ys.length * xs.length^r := by
      induction ys with
      | nil => simp
      | cons y ys hs =>
        rw [List.flatMap_cons, List.length_append, List.length_map, hs, ih,
          List.length_cons, Nat.succ_mul, Nat.add_comm]
    rw [draws, aux, Nat.pow_succ']

/-- Number of passing validation strings of length r. -/
theorem all_count (xs : List A) (test : A → Bool) (r : Nat) :
    (draws xs r).countP (fun w => w.all test) = (xs.countP test)^r := by
  induction r with
  | zero => simp [draws]
  | succ r ih =>
    have aux (ys : List A) :
        (ys.flatMap (fun y => (draws xs r).map (y :: ·))).countP (fun w => w.all test) =
          ys.countP test * (xs.countP test)^r := by
      induction ys with
      | nil => simp
      | cons y ys hs =>
        rw [List.flatMap_cons, List.countP_append, List.countP_map, hs, List.countP_cons]
        cases hy : test y <;>
          simp [Function.comp_def, hy, ih, Nat.add_mul, Nat.add_comm]
    rw [draws, aux, Nat.pow_succ']

/-- Test whether every new specimen agrees with the first. -/
def agree [DecidableEq A] : List A → Bool
  | [] => false
  | x :: more => more.all (fun y => decide (y = x))

def freq [DecidableEq A] (xs : List A) (x : A) := xs.countP (fun y => decide (y = x))

/-- No balance assumption. The sum runs over observations, including repeats. -/
theorem collision [DecidableEq A] (xs : List A) (r : Nat) :
    (draws xs (r+1)).countP agree =
      (xs.map (fun x => (freq xs x)^r)).sum := by
  have aux (ys : List A) :
      (ys.flatMap (fun y => (draws xs r).map (y :: ·))).countP agree =
        (ys.map (fun y => (freq xs y)^r)).sum := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      rw [List.flatMap_cons, List.countP_append, List.countP_map, ih, List.map_cons,
        List.sum_cons]
      exact congrArg (· + _) (all_count xs (fun z => decide (z = y)) r)
  exact aux xs

theorem balanced [DecidableEq A] (xs : List A) (g r : Nat)
    (h : ∀ x ∈ xs, freq xs x = g) :
    (draws xs (r+1)).countP agree = xs.length*g^r := by
  rw [collision]
  have aux (ys : List A) (hys : ∀ x ∈ ys, freq xs x = g) :
      (ys.map (fun y => (freq xs y)^r)).sum = ys.length*g^r := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      rw [List.map_cons, List.sum_cons, hys y (by simp), ih (fun z hz => hys z (by simp [hz])),
        List.length_cons, Nat.succ_mul, Nat.add_comm]
  exact aux xs h

theorem one_draw [DecidableEq A] (xs : List A) :
    (draws xs 1).countP agree = xs.length := by
  have h := collision xs 0
  simp only [Nat.pow_zero] at h
  rw [h]
  clear h
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih, Nat.add_comm]

/-- An equal-frequency tier at depth d has the stated loss of weight
    relative to an equally sampled tier at the root. -/
theorem tier_odds [DecidableEq A] (xs : List A) (b d D r : Nat)
    (hd : d ≤ D) (hn : xs.length = b^D)
    (hg : ∀ x ∈ xs, freq xs x = b^(D-d)) :
    (draws xs (r+1)).countP agree * (b^d)^r = xs.length^(r+1) := by
  rw [balanced xs _ _ hg, Nat.mul_assoc, ← Nat.mul_pow, ← Nat.pow_add,
    Nat.sub_add_cancel hd, hn, Nat.pow_succ']

/-- The first *accepted* record in a sequence of independent attempts.
    All types of acceptance end the search. A rejected record triggers a retry. -/
def first (win retry : A → Bool) : List A → Bool
  | [] => false
  | x :: xs => if win x then true else retry x && first win retry xs

def multiplier (total rejected : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total^n + rejected * multiplier total rejected n

theorem first_count (tickets : List A) (win retry : A → Bool)
    (disjoint : ∀ a, win a = true → retry a = false) (n : Nat) :
    (draws tickets n).countP (first win retry) =
      tickets.countP win * multiplier tickets.length (tickets.countP retry) n := by
  induction n with
  | zero => simp [draws, first, multiplier]
  | succ n ih =>
    have aux (ys : List A) :
        (ys.flatMap (fun y => (draws tickets n).map (y :: ·))).countP (first win retry) =
          ys.countP win * tickets.length^n +
          ys.countP retry * (draws tickets n).countP (first win retry) := by
      induction ys with
      | nil => simp
      | cons y ys hs =>
        rw [List.flatMap_cons, List.countP_append, List.countP_map, hs,
          List.countP_cons, List.countP_cons]
        have next : (first win retry ∘ (y :: ·)) =
            (fun w => if win y then true else retry y && first win retry w) := rfl
        rw [next]
        cases hw : win y with
        | true =>
          simp only [disjoint y hw, if_true, Bool.false_eq_true, if_false,
            Nat.add_zero, Nat.add_mul, Nat.one_mul]
          simp [size, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
        | false =>
          cases hr : retry y <;>
            simp [Nat.add_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
    rw [draws, aux, ih, multiplier, Nat.mul_add,
      Nat.mul_left_comm (tickets.countP retry) (tickets.countP win)]

theorem positive_multiplier {n m : Nat} (h : 0 < n) (r : Nat) :
    0 < multiplier n m (r+1) := by
  rw [multiplier]
  exact Nat.lt_of_lt_of_le (Nat.pow_pos h) (Nat.le_add_right _ _)

/-- A two-trait experiment. The coin chooses which anonymous trait to examine.
    The label here is its name, never its depth or its scope. -/
def two (xs ys : List A) (r : Nat) :=
  ((draws xs (r+1)).map (fun w => (true,w))) ++
  ((draws ys (r+1)).map (fun w => (false,w)))

def won [DecidableEq A] (name : Bool) (trial : Bool × List A) :=
  decide (trial.1 = name) && agree trial.2

def miss [DecidableEq A] (trial : Bool × List A) := !agree trial.2

theorem head_to_head [DecidableEq A] (xs ys : List A) (r n : Nat)
    (gx gy : Nat) (hx : ∀ x ∈ xs, freq xs x = gx) (hy : ∀ y ∈ ys, freq ys y = gy)
    (len : xs.length = ys.length) :
    let tickets := two xs ys r
    let races := draws tickets n
    races.countP (first (won true) miss) * gy^r =
      races.countP (first (won false) miss) * gx^r := by
  intro tickets races
  have disj (b : Bool) (a : Bool × List A) (h : won b a = true) : miss a = false := by
    simp [won] at h
    simp [miss, h.2]
  have ht : tickets.countP (won true) = xs.length*gx^r := by
    unfold tickets two
    rw [List.countP_append, List.countP_map, List.countP_map]
    simpa [Function.comp_def, won] using balanced xs gx r hx
  have hf : tickets.countP (won false) = ys.length*gy^r := by
    unfold tickets two
    rw [List.countP_append, List.countP_map, List.countP_map]
    simpa [Function.comp_def, won] using balanced ys gy r hy
  unfold races
  rw [first_count _ _ _ (disj true), first_count _ _ _ (disj false), ht, hf, len]
  ac_rfl

/-- Blind proposal of a short, self-delimiting program. The first bits must
    equal its code. The remaining unused bits are free. -/
def starts : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => decide (x = y) && starts xs ys

theorem prefix_count (p : List Bool) (n : Nat) (h : p.length ≤ n) :
    (draws [false,true] n).countP (starts p) = 2^(n-p.length) := by
  induction p generalizing n with
  | nil =>
    have hfun : starts [] = (fun _ => true) := by funext w; rfl
    rw [hfun]
    simp [size]
  | cons x p ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have hp := ih n (by simpa using h)
      rw [draws]
      simp only [List.flatMap_cons, List.flatMap_nil, List.countP_append, List.countP_map]
      cases x <;> simp [Function.comp_def, starts, hp]

theorem pairs (xs : List A) (ys : List B) (p : A → Bool) (q : B → Bool) :
    (xs.flatMap (fun x => ys.map (fun y => (x,y)))).countP
      (fun xy => p xy.1 && q xy.2) = xs.countP p * ys.countP q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.countP_append, List.countP_map, ih, List.countP_cons]
    cases h : p x <;> simp [Function.comp_def, h, Nat.add_mul, Nat.add_comm]

/-- A candidate has a fixed code and an independently testable success
    predicate. The counting identity holds for each candidate. Prefix
    freeness makes the corresponding events disjoint across candidates. -/
theorem blind_program (p : List Bool) (n : Nat) (h : p.length ≤ n)
    (xs : List A) (test : A → Bool) (r : Nat) :
    let pool := (draws [false,true] n).flatMap (fun bits =>
      (draws xs r).map (fun cases => (bits,cases)))
    pool.countP (fun t => starts p t.1 && t.2.all test) =
      2^(n-p.length) * (xs.countP test)^r := by
  intro pool
  unfold pool
  rw [pairs (draws [false,true] n) (draws xs r) (starts p) (fun w => w.all test), prefix_count _ _ h, all_count]

/-- A sample missing one species cannot distinguish a constant response
    from a world with a single exception. -/
theorem hidden_exception [DecidableEq A] (xs : List A) (u : A) (hu : u ∉ xs) :
    ∃ f g : A → Bool, (∀ a, f a = false) ∧ f u ≠ g u ∧ xs.map f = xs.map g := by
  refine ⟨fun _ => false, fun a => decide (a = u), fun _ => rfl, by simp, ?_⟩
  apply List.map_congr_left
  intro a ha
  have ne : a ≠ u := by intro he; exact hu (he ▸ ha)
  simp [ne]


/-- Sum over random code tapes, each of which proposes at most one
    prediction. No need to estimate the number of competing hypotheses. -/
theorem many_bad (tapes : List B) (xs : List A) (r h : Nat)
    (bad : B → A → Bool) (low : ∀ b, xs.countP (bad b) ≤ h) :
    (tapes.flatMap (fun b => (draws xs r).map (fun w => (b,w)))).countP
      (fun t => t.2.all (bad t.1)) ≤ tapes.length*h^r := by
  induction tapes with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatMap_cons, List.countP_append, List.countP_map, List.length_cons,
      Nat.succ_mul, Nat.add_comm (_ * h^r)]
    apply Nat.add_le_add _ ih
    change (draws xs r).countP (fun w => w.all (bad b)) ≤ h^r
    rw [all_count]
    exact Nat.pow_le_pow_left (low b) r

/-- First accepted weak prediction versus a particular good program.
    A weak tape passes on at most h specimens. Mark other tapes as always
    failing the weak test. Use positive r and disjoint events to interpret as odds.
    Intermediate candidates may also stop the race. -/
theorem first_bad_odds (p : List Bool) (n : Nat) (hp : p.length ≤ n)
    (xs : List A) (r h : Nat)
    (bad : List Bool → A → Bool) (low : ∀ b, xs.countP (bad b) ≤ h)
    (good : A → Bool) (retry : List Bool × List A → Bool)
    (disjBad : ∀ t, t.2.all (bad t.1) = true → retry t = false)
    (disjGood : ∀ t, (starts p t.1 && t.2.all good) = true → retry t = false)
    (attempts : Nat) :
    let pool := (draws [false,true] n).flatMap (fun bits =>
      (draws xs r).map (fun cases => (bits,cases)))
    let races := draws pool attempts
    let weak := fun t : List Bool × List A => t.2.all (bad t.1)
    let strong := fun t : List Bool × List A => starts p t.1 && t.2.all good
    races.countP (first weak retry) * (xs.countP good)^r ≤
      races.countP (first strong retry) * (2^p.length * h^r) := by
  intro pool races weak strong
  have hw : pool.countP weak ≤ 2^n*h^r := by
    have h1 := many_bad (draws [false,true] n) xs r h bad low
    rw [size] at h1
    exact h1
  have hs : pool.countP strong = 2^(n-p.length) * (xs.countP good)^r :=
    blind_program p n hp xs good r
  unfold races
  rw [first_count pool weak retry disjBad, first_count pool strong retry disjGood, hs]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hw))
  have e : 2^n = 2^(n-p.length) * 2^p.length := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hp]
  rw [e]
  exact Nat.le_of_eq (by ac_rfl)

end Discovery
