import Std

/-!
Finite exact work at fixed output quality. Natural numbers are charged
operation counts, not estimates of wall time. A profile includes any
per-job conversion, routing and evaluation costs. Installed languages
have an additional one-time cost. The feasible-budget order includes ties.
-/
namespace Portfolio
variable {J : Type}

abbrev Profile (J : Type) := J → Nat

def total (p : Profile J) : List J → Nat
  | [] => 0
  | j :: js => p j + total p js

def best (p q : Profile J) : Profile J := fun j => min (p j) (q j)
def advantage (p q : Profile J) : Profile J := fun j => p j - q j

/-- The pointwise minimum is achievable by a concrete router. -/
def dispatch (p q : Profile J) (route : J → Bool) : Profile J :=
  fun j => if route j then p j else q j

theorem total_mono {p q : Profile J} (js : List J) (h : ∀ j ∈ js, p j ≤ q j) :
    total p js ≤ total q js := by
  induction js with
  | nil => exact Nat.le_refl _
  | cons j js ih =>
    exact Nat.add_le_add (h j (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem router_optimum (p q : Profile J) (js : List J) :
    (∃ route, total (dispatch p q route) js = total (best p q) js) ∧
    (∀ route, total (best p q) js ≤ total (dispatch p q route) js) := by
  constructor
  · refine ⟨fun j => decide (p j ≤ q j), ?_⟩
    have eq : dispatch p q (fun j => decide (p j ≤ q j)) = best p q := by
      funext j
      simp [best, dispatch, Nat.min_def]
    rw [eq]
  · intro route
    apply total_mono
    intro j _
    unfold best dispatch
    split
    · exact Nat.min_le_left _ _
    · exact Nat.min_le_right _ _

theorem saving_identity (p q : Profile J) (js : List J) :
    total (best p q) js + total (advantage p q) js = total p js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [total, total, total]
    have h : best p q j + advantage p q j = p j := by
      unfold best advantage
      omega
    omega

def single (p : Profile J) (s : Nat) (js : List J) := s + total p js
def pair (p q : Profile J) (sp sq h : Nat) (js : List J) :=
  sp + sq + h + total (best p q) js

/-- A pair must earn the price of adding the other representation
    in BOTH directions. The integration cost h is paid once. -/
theorem pair_beats_best_iff (p q : Profile J) (sp sq h : Nat) (js : List J) :
    pair p q sp sq h js < min (single p sp js) (single q sq js) ↔
      sq + h < total (advantage p q) js ∧ sp + h < total (advantage q p) js := by
  have hp := saving_identity p q js
  have hq := saving_identity q p js
  have eq : best q p = best p q := by funext j; exact Nat.min_comm _ _
  rw [eq] at hq
  unfold pair single
  omega

/-- An integer budget can separate the two optima exactly when the pair
    has strict net savings. No fixed budget is assumed to separate them. -/
theorem separating_budget_iff (p q : Profile J) (sp sq h : Nat) (js : List J) :
    (∃ B, pair p q sp sq h js ≤ B ∧ B < single p sp js ∧ B < single q sq js) ↔
      sq + h < total (advantage p q) js ∧ sp + h < total (advantage q p) js := by
  rw [← pair_beats_best_iff]
  constructor
  · rintro ⟨B,l,a,b⟩
    omega
  · intro hlt
    exact ⟨pair p q sp sq h js,Nat.le_refl _,by omega,by omega⟩

/-- Add to an incumbent while retaining it. Each offer
    is the price of one complete standalone record. -/
theorem addition_stops_iff (p q : Profile J) (base extra : Nat) (js : List J) :
    single p base js ≤ single (best p q) (base + extra) js ↔
      total (advantage p q) js ≤ extra := by
  have h := saving_identity p q js
  unfold single
  omega

/-- A floor valid for every new plan bounds the possible value of
    *any* addition. It may even be an entire library installed at once. -/
theorem all_additions_stop (inc floor new : Profile J) (base extra : Nat)
    (js : List J) (lower : ∀ j ∈ js, floor j ≤ new j)
    (margin : total (advantage inc floor) js ≤ extra) :
    single inc base js ≤ single (best inc new) (base+extra) js := by
  apply (addition_stops_iff inc new base extra js).mpr
  apply Nat.le_trans _ margin
  apply total_mono
  intro j hj
  have h := lower j hj
  unfold advantage
  omega

/-- No savings from the third representation even if one or both
    incumbents may be retired. This tests the four new nonempty subsets
    against the incumbent optimum, allowing different setup totals.
    Each record uses one direct evaluator on the original input. -/
def newChoice (c ac bc abc : Nat) := min (min c ac) (min bc abc)
def after (inc c ac bc abc : Nat) := min inc (newChoice c ac bc abc)

theorem no_third_iff (inc c ac bc abc : Nat) :
    after inc c ac bc abc = inc ↔
      inc ≤ c ∧ inc ≤ ac ∧ inc ≤ bc ∧ inc ≤ abc := by
  unfold after newChoice
  omega

/-- More generally, if the old lower bound on unit work applies to any
    replacement, the slack plus sunk setup is the most it could save. -/
theorem replacement_floor (inc floor new : Profile J) (base price : Nat)
    (js : List J) (lower : ∀ j ∈ js, floor j ≤ new j)
    (cap : base + total (advantage inc floor) js ≤ price) :
    single inc base js ≤ single new price js := by
  have h := saving_identity inc floor js
  have hle : total (best inc floor) js ≤ total new js :=
    total_mono js (fun j hj => Nat.le_trans (Nat.min_le_right _ _) (lower j hj))
  unfold single
  omega

end Portfolio
