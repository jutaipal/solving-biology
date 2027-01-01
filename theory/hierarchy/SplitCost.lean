import ProfileCount

/-! A two-part description with a paid layout, fixed-width labels
    and one literal table of final answers. -/
namespace ObservedSplit
variable {g t b n : Nat} {m r s : Fin g → Nat}

/-- Least fixed bit width for a label with a choices. -/
def width (a : Nat) := if a ≤ 1 then 0 else (a-1).log2+1

theorem width_iff (a k : Nat) : width a ≤ k ↔ a ≤ 2^k := by
  unfold width
  split
  · have : 0 < 2^k := Nat.pow_pos (by decide)
    omega
  · have h := @Nat.log2_lt (a-1) k (by omega)
    omega

theorem width_mono {a c : Nat} (h : a ≤ c) : width a ≤ width c :=
  (width_iff _ _).mpr (Nat.le_trans h ((width_iff c _).mp (Nat.le_refl _)))

/-- Store the label count minus one in width(m_i) bits. Then store
    one label per possible assignment to block i. -/
def payload (m r : Fin g → Nat) : List (Fin g) → Nat
  | [] => 0
  | i::is => width (m i) + m i * width (r i) + payload m r is

def cells (r : Fin g → Nat) : List (Fin g) → Nat
  | [] => 1
  | i::is => r i * cells r is

def cost (header columns outBits : Nat) (m r : Fin g → Nat) :=
  header + payload m r (List.finRange g) + columns * outBits * cells r (List.finRange g)

theorem monotone_cost (header columns outBits : Nat) (m : Fin g → Nat)
    (le : ∀ i, r i ≤ s i) : cost header columns outBits m r ≤ cost header columns outBits m s := by
  have parts (is : List (Fin g)) :
      payload m r is ≤ payload m s is ∧ cells r is ≤ cells s is := by
    induction is with
    | nil => simp [payload,cells]
    | cons i is ih =>
      exact ⟨Nat.add_le_add (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (width_mono (le i))) _) ih.1,
        Nat.mul_le_mul (le i) ih.2⟩
  have h := parts (List.finRange g)
  exact Nat.add_le_add (Nat.add_le_add_left h.1 _) (Nat.mul_le_mul_left _ h.2)

def bill (header : Nat) (F : Answers m t b) :=
  cost header t (width (b+1)) m (counts F)

/-- Sharp budget condition. The right side uses only the observed table
    and the coding convention. No schedule of changes is supplied. -/
theorem budget_iff (header B : Nat) (F : Answers m t b) :
    (∃ (q : Fin g → Nat) (p : Labels m q), explains (full F) p ∧
      cost header t (width (b+1)) m q ≤ B) ↔ bill header F ≤ B := by
  constructor
  · rintro ⟨q,p,ok,le⟩
    exact Nat.le_trans (monotone_cost _ _ _ _ (count_lower F p ok)) le
  · intro le
    obtain ⟨p,ok,_⟩ := attainable F
    exact ⟨counts F,p,ok,le⟩

/-- A lossy code is exact for the answer table it actually produces.
    The acceptable reconstructions may be constrained jointly. -/
theorem lossy_iff (header B : Nat) (accept : Answers m t b → Prop) :
    (∃ (q : Fin g → Nat) (p : Labels m q) (A : Answers q t b),
      accept (fun x => A (address p x)) ∧ cost header t (width (b+1)) m q ≤ B) ↔
    ∃ G, accept G ∧ bill header G ≤ B := by
  constructor
  · rintro ⟨q,p,A,ok,le⟩
    refine ⟨_,ok,(budget_iff _ _ _).mp ?_⟩
    exact ⟨q,p,⟨A,fun _ _ _ h => Option.some.inj h⟩,le⟩
  · rintro ⟨G,ok,le⟩
    obtain ⟨q,p,⟨A,h⟩,size⟩ := (budget_iff _ _ _).mpr le
    have eq : (fun x => A (address p x)) = G := by
      funext x j
      exact h x j _ rfl
    exact ⟨q,p,A,by rw [eq]; exact ok,size⟩

/-- A public candidate layout reindexes the same finite observations
    bijectively. Its header must identify the layout to the receiver. -/
structure Layout (n : Nat) where
  groups : Nat
  sizes : Fin groups → Nat
  positive : ∀ i, 0 < sizes i
  cols : Nat
  header : Nat
  index : Point sizes → Fin cols → Fin n
  onto : ∀ u, ∃ x j, index x j = u
  injective : ∀ x j y k, index x j = index y k → x = y ∧ j = k

def view (D : Fin n → Fin (b+1)) (L : Layout n) : Answers L.sizes L.cols b :=
  fun x j => D (L.index x j)

def score (D : Fin n → Fin (b+1)) (L : Layout n) := bill L.header (view D L)

def raw (n : Nat) : Layout n where
  groups := 0
  sizes := fun i => Fin.elim0 i
  positive := fun i => Fin.elim0 i
  cols := n
  header := 1
  index := fun _ j => j
  onto := fun u => ⟨fun i => Fin.elim0 i,u,rfl⟩
  injective := fun _ _ _ _ h => ⟨by funext i; exact Fin.elim0 i,h⟩

theorem raw_cost (D : Fin n → Fin (b+1)) :
    score D (raw n) = 1 + n * width (b+1) := by
  simp [score,bill,raw,cost,payload,cells]

/-- Reference search. Supply all affordable layouts, including every
    desired number of groups. Raw is the incumbent and wins exact ties. -/
def select (D : Fin n → Fin (b+1)) (inc : Layout n) : List (Layout n) → Layout n
  | [] => inc
  | L::ls => select D (if score D L < score D inc then L else inc) ls

theorem select_min (D : Fin n → Fin (b+1)) (inc : Layout n) (ls : List (Layout n)) :
    select D inc ls ∈ inc::ls ∧ ∀ L ∈ inc::ls, score D (select D inc ls) ≤ score D L := by
  induction ls generalizing inc with
  | nil => simp [select]
  | cons L ls ih =>
    rw [select]
    split
    · rename_i lt
      obtain ⟨mem,lo⟩ := ih L
      refine ⟨List.mem_cons_of_mem _ mem,?_⟩
      intro U hu
      rcases List.mem_cons.mp hu with rfl|h
      · exact Nat.le_trans (lo L (by simp)) (Nat.le_of_lt lt)
      · exact lo U h
    · rename_i ge
      obtain ⟨mem,lo⟩ := ih inc
      simp only [List.mem_cons] at mem lo ⊢
      constructor
      · exact mem.imp_right Or.inr
      · rintro U (rfl|rfl|h)
        · exact lo _ (Or.inl rfl)
        · exact Nat.le_trans (lo _ (Or.inl rfl)) (Nat.le_of_not_lt ge)
        · exact lo _ (Or.inr h)

/-- Comparison against every possible label assignment and shared
    answer table in every candidate layout, including the raw fallback. -/
theorem global_bound (D : Fin n → Fin (b+1)) (ls : List (Layout n)) (L : Layout n)
    (mem : L ∈ raw n :: ls) (q : Fin L.groups → Nat) (p : Labels L.sizes q)
    (ok : explains (full (view D L)) p) :
    score D (select D (raw n) ls) ≤ cost L.header L.cols (width (b+1)) L.sizes q :=
  Nat.le_trans ((select_min D (raw n) ls).2 L mem)
    ((budget_iff _ _ (view D L)).mp ⟨q,p,ok,Nat.le_refl _⟩)

end ObservedSplit
