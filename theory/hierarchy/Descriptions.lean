import Hierarchy

/-!
Finite description budgets. The side information, including the prediction
target and the representation convention, is held fixed. A decoder is given
extensionally. None of the proofs assumes a procedure deciding halting.
-/
namespace Descriptions
abbrev Bits := List Bool
abbrev Decoder (A : Type) := Bits → Option A
variable {A B : Type} {m n k : Nat}

def PF (D : Decoder A) := ∀ p q x y,
  D p = some x → D q = some y → p <+: q → p = q

/-- An exact or lossy target is any specified set of acceptable outputs. -/
def Fits (D : Decoder A) (ok : A → Prop) (budget : Nat) :=
  ∃ p y, D p = some y ∧ ok y ∧ p.length ≤ budget

def eitherD (D E : Decoder A) : Decoder A
  | [] => none
  | false :: p => D p
  | true :: p => E p

theorem either_pf {D E : Decoder A} (hd : PF D) (he : PF E) : PF (eitherD D E) := by
  intro p q x y hp hq pref
  cases p with
  | nil => contradiction
  | cons a p =>
    cases q with
    | nil => contradiction
    | cons b q =>
      obtain ⟨rfl,h⟩ := List.cons_prefix_cons.mp pref
      cases a
      · exact congrArg (false :: ·) (hd p q x y hp hq h)
      · exact congrArg (true :: ·) (he p q x y hp hq h)

/-- Exactly one selector bit in this construction. The descriptions of D
    and E must already be shared or charged separately. -/
theorem one_decoder (D E : Decoder A) (ok : A → Prop) (n : Nat) :
    Fits (eitherD D E) ok (n+1) ↔ Fits D ok n ∨ Fits E ok n := by
  constructor
  · rintro ⟨p,y,h,hy,hl⟩
    cases p with
    | nil => contradiction
    | cons a p =>
      have le : p.length ≤ n := Nat.le_of_succ_le_succ hl
      cases a
      · exact Or.inl ⟨p,y,h,hy,le⟩
      · exact Or.inr ⟨p,y,h,hy,le⟩
  · rintro (⟨p,y,h,hy,hl⟩|⟨p,y,h,hy,hl⟩)
    · exact ⟨false :: p,y,h,hy,Nat.succ_le_succ hl⟩
    · exact ⟨true :: p,y,h,hy,Nat.succ_le_succ hl⟩

def atom (a : A) : Decoder A
  | [] => some a
  | _ :: _ => none

theorem atom_pf (a : A) : PF (atom a) := by
  intro p q x y hp hq _
  cases p <;> cases q <;> first | rfl | contradiction

/-- Two special outputs and a universal fallback. -/
def reference (a b : A) (U : Decoder A) :=
  eitherD (atom a) (eitherD (atom b) U)

theorem reference_pf (a b : A) {U : Decoder A} (h : PF U) : PF (reference a b U) :=
  either_pf (atom_pf _) (either_pf (atom_pf _) h)

theorem simulate (a b : A) (U : Decoder A) (p : Bits) :
    reference a b U (true :: true :: p) = U p := rfl

theorem unique_shortest (a b : A) (U : Decoder A) (ok : A → Prop) (ha : ok a) :
    Fits (reference a b U) ok 1 ∧ ¬ Fits (reference a b U) ok 0 ∧
    ∀ p y, reference a b U p = some y → p.length ≤ 1 → p = [false] ∧ y = a := by
  refine ⟨⟨[false],a,rfl,ha,Nat.le_refl _⟩,?_,?_⟩
  · rintro ⟨p,y,h,_,hl⟩
    have ep := List.length_eq_zero.mp (Nat.eq_zero_of_le_zero hl)
    subst p
    contradiction
  · intro p y h hl
    cases p with
    | nil => contradiction
    | cons c p =>
      have ep := List.length_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hl))
      subst p
      cases c
      · exact ⟨rfl,(Option.some.inj h).symm⟩
      · contradiction

/-- Even the identity of the unique optimum can change with the universal
    reference, when two distinct answers meet the same loss tolerance. -/
theorem change_reference (a b : A) (U : Decoder A) (ok : A → Prop)
    (ha : ok a) (hb : ok b) (ne : a ≠ b) :
    Fits (reference a b U) ok 1 ∧ Fits (reference b a U) ok 1 ∧
    ∀ p q x y, reference a b U p = some x → reference b a U q = some y →
      p.length ≤ 1 → q.length ≤ 1 → x ≠ y := by
  refine ⟨(unique_shortest a b U ok ha).1, (unique_shortest b a U ok hb).1, ?_⟩
  intro p q x y hp hq lp lq
  rw [((unique_shortest a b U ok ha).2.2 p x hp lp).2,
      ((unique_shortest b a U ok hb).2.2 q y hq lq).2]
  exact ne

/-- Count distinct self-delimiting descriptions by padding to the budget. -/
def pad (n : Nat) (p : Bits) := p ++ List.replicate (n-p.length) false

theorem pad_length {p : Bits} (h : p.length ≤ n) : (pad n p).length = n := by
  simp [pad, Nat.add_sub_of_le h]

def binary (z : Bool) : Fin 2 := if z then 1 else 0

theorem binary_inj {a b : Bool} (h : binary a = binary b) : a = b := by
  cases a <;> cases b <;> simp_all [binary]

def wordOf (p : Bits) (h : p.length = n) : Hierarchy.Word 2 n :=
  fun i => binary (p[i.val]'(by omega))

theorem bounded_count (codes : Fin m → Bits)
    (le : ∀ i, (codes i).length ≤ n)
    (separate : ∀ i j, codes i <+: codes j → i = j) : m ≤ 2^n := by
  let W := Hierarchy.words 2 (by decide) n
  let form := fun i => wordOf (pad n (codes i)) (pad_length (le i))
  apply Hierarchy.pigeon (fun i => W.enc (form i))
  intro i j h
  have hw := congrArg W.dec h
  simp only [W.left] at hw
  have same : pad n (codes i) = pad n (codes j) := by
    apply List.ext_getElem ((pad_length (le i)).trans (pad_length (le j)).symm)
    intro v hv _
    rw [pad_length (le i)] at hv
    exact binary_inj (congrFun hw ⟨v,hv⟩)
  have a : codes i <+: pad n (codes i) := List.prefix_append _ _
  have b : codes j <+: pad n (codes i) := by rw [same]; exact List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix a b with hab|hba
  · exact separate i j hab
  · exact (separate j i hba).symm

/-- A fixed translator preserves any output test up to its program overhead. -/
def Compiles (D : Decoder A) (E : Decoder B) (translate : A → B) (c : Nat) :=
  ∀ p x, D p = some x → ∃ q, E q = some (translate x) ∧ q.length ≤ p.length + c

theorem transfer {D : Decoder A} {E : Decoder B} {f : A → B}
    {ok : A → Prop} {valid : B → Prop} (compiler : Compiles D E f k)
    (preserve : ∀ x, ok x → valid (f x)) (h : Fits D ok n) : Fits E valid (n+k) := by
  obtain ⟨p,x,hx,ho,hl⟩ := h
  obtain ⟨q,hq,hql⟩ := compiler p x hx
  exact ⟨q,f x,hq,preserve x ho,Nat.le_trans hql (Nat.add_le_add_right hl k)⟩

/-- Two mathematical descriptions of a labelled graph, including zero entries. -/
def asRelation (M : Fin n → Fin n → A) (ij : Fin n × Fin n) := M ij.1 ij.2
def asMatrix (R : Fin n × Fin n → A) (i j : Fin n) := R (i,j)

theorem graph_roundtrip (M : Fin n → Fin n → A) (R : Fin n × Fin n → A) :
    asMatrix (asRelation M) = M ∧ asRelation (asMatrix R) = R := ⟨rfl,rfl⟩


/-- Integer consequence of an external coding-theorem mass bound for ONE
    exact output. The list contains the lengths of distinct programs for
    that output. At denominator 2^B, program p contributes 2^(B-|p|).
    Levin's analytic coding theorem itself is not formalised here. -/
theorem exact_count_from_mass (lengths : List Nat) (K slack C B : Nat)
    (long : K + slack ≤ B)
    (close : ∀ l ∈ lengths, l ≤ K + slack)
    (mass : (lengths.map (fun l => 2^(B-l))).sum ≤ C * 2^(B-K)) :
    lengths.length ≤ C * 2^slack := by
  have aux (ls : List Nat) (h : ∀ l ∈ ls, l ≤ K + slack) :
      2^(B-(K+slack)) * ls.length ≤ (ls.map (fun l => 2^(B-l))).sum := by
    induction ls with
    | nil => simp
    | cons a ls ih =>
      have ha := h a (by simp)
      have hl := ih (fun l hm => h l (by simp [hm]))
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, Nat.add_comm]
      exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) (by omega)) hl
  have bound := Nat.le_trans (aux lengths close) mass
  have shift : B-K = (B-(K+slack))+slack := by omega
  rw [shift, Nat.pow_add, Nat.mul_left_comm C] at bound
  exact Nat.le_of_mul_le_mul_left bound (Nat.two_pow_pos _)

/-- Arbitrarily many different lossy optima on a reference with k-bit
    literals. All other responses, including the simulated reference, go
    through a longer escape. Here k is fixed as part of the reference. -/
def literal (k : Nat) : Decoder Bits := fun p => if p.length = k then some p else none
def escape (k : Nat) (U : Decoder Bits) : Decoder Bits :=
  fun p => if k < p.length ∧ p.take (k+1) = List.replicate (k+1) true
           then U (p.drop (k+1)) else none

theorem lit_pf (k : Nat) : PF (literal k) := by
  intro p q x y hp hq hpq
  unfold literal at hp hq
  split at hp <;> split at hq <;> first | contradiction | exact hpq.eq_of_length (by omega)

theorem escape_pf (k : Nat) {U : Decoder Bits} (hu : PF U) : PF (escape k U) := by
  intro p q x y hp hq hpq
  unfold escape at hp hq
  split at hp
  · rename_i sp
    split at hq
    · rename_i sq
      have tails : p.drop (k+1) <+: q.drop (k+1) := by
        obtain ⟨z,hz⟩ := hpq
        exact ⟨z,by rw [← hz, List.drop_append_of_le_length sp.1]⟩
      have same := hu _ _ _ _ hp hq tails
      calc
        p = p.take (k+1) ++ p.drop (k+1) := (List.take_append_drop _ _).symm
        _ = q.take (k+1) ++ q.drop (k+1) := by rw [sp.2, sq.2, same]
        _ = q := List.take_append_drop _ _
    · contradiction
  · contradiction

def menu (k : Nat) (U : Decoder Bits) := eitherD (literal k) (escape k U)
theorem menu_pf (k : Nat) {U : Decoder Bits} (hu : PF U) : PF (menu k U) :=
  either_pf (lit_pf k) (escape_pf k hu)

theorem menu_simulates (k : Nat) (U : Decoder Bits) (p : Bits) :
    menu k U (true :: (List.replicate (k+1) true ++ p)) = U p := by
  change escape k U _ = U p
  have le : k < (List.replicate (k+1) true ++ p).length := by
    rw [List.length_append, List.length_replicate]; omega
  have tk := List.take_left (List.replicate (k+1) true) p
  have dr := List.drop_left (List.replicate (k+1) true) p
  rw [List.length_replicate] at tk dr
  simp only [escape, le, tk, dr, and_self, if_true]

theorem menu_minima (k : Nat) (U : Decoder Bits) :
    (∀ p : Bits, p.length = k → menu k U (false :: p) = some p) ∧
    (∀ p y, menu k U p = some y → p.length ≤ k+1 → p = false :: y ∧ y.length = k) := by
  constructor
  · intro p hp
    simp [menu, eitherD, literal, hp]
  · intro p y h hl
    cases p with
    | nil => contradiction
    | cons a p =>
      cases a with
      | false =>
        change literal k p = some y at h
        unfold literal at h
        split at h
        · cases h; exact ⟨rfl,by assumption⟩
        · contradiction
      | true =>
        change escape k U p = some y at h
        have hn : ¬ k < p.length := by simp at hl; omega
        simp [escape, hn] at h

/-!
An operational restriction that forces any desired finite number of local
models. A task can see one b-bit model and an r-bit local message. The
assignment of tasks to models is chosen once, independently of the world.
The decoder at each task may be arbitrary but must also be fixed in advance.
-/
open Hierarchy
abbrev Facts (m b r : Nat) := Word (2^b) m × Word (2^r) m

def CanServe (m b r t : Nat) : Prop :=
  ∃ (route : Fin m → Fin t)
    (write : Facts m b r → Bool → Word (2^b) t × Word (2^r) m)
    (readout : Fin m → Fin (2^b) → Fin (2^r) → Fin (2^b) × Fin (2^r)),
    ∀ (x : Facts m b r) (noise : Bool) (i : Fin m),
      readout i ((write x noise).1 (route i)) ((write x noise).2 i) = (x.1 i,x.2 i)

def factsCodec (m b r : Nat) : Codec (Facts m b r) (2^(b*m+r*m)) :=
  ((words (2^b) (Nat.two_pow_pos b) m).pair (words (2^r) (Nat.two_pow_pos r) m)
    (Nat.pow_pos (Nat.two_pow_pos b))).castSize
      (by rw [Nat.pow_add, Nat.pow_mul, Nat.pow_mul 2 r m])

theorem supply_bound {m b r t : Nat} (hb : 0 < b) (h : CanServe m b r t) : m ≤ t := by
  obtain ⟨route,write,readout,hread⟩ := h
  let input := factsCodec m b r
  let stored := ((words (2^b) (Nat.two_pow_pos b) t).pair
      (words (2^r) (Nat.two_pow_pos r) m) (Nat.pow_pos (Nat.two_pow_pos b))).castSize
      (m := 2^(b*t+r*m)) (by rw [Nat.pow_add, Nat.pow_mul, Nat.pow_mul 2 r m])
  let enc := fun x => ((write x false).1,(write x false).2)
  have hinj : OneToOne enc := by
    intro x y he
    have same (i : Fin m) : (x.1 i,x.2 i) = (y.1 i,y.2 i) := by
      rw [← hread x false i, ← hread y false i]
      exact congrArg (fun w => readout i (w.1 (route i)) (w.2 i)) he
    exact Prod.ext (funext (fun i => congrArg Prod.fst (same i)))
      (funext (fun i => congrArg Prod.snd (same i)))
  have bound : 2^(b*m+r*m) ≤ 2^(b*t+r*m) := by
    apply pigeon (fun i => stored.enc (enc (input.dec i)))
    intro i j he
    have he' := congrArg stored.dec he
    simp only [stored.left] at he'
    have hi := congrArg input.enc (hinj _ _ he')
    simpa only [input.right] using hi
  apply Nat.le_of_not_lt
  intro lt
  have hs := Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left lt hb) (r*m)
  exact Nat.not_le_of_lt (Nat.pow_lt_pow_of_lt (by decide : 1 < 2) hs) bound

theorem exactly_m (m b r : Nat) (hb : 0 < b) :
    CanServe m b r m ∧ ∀ t, CanServe m b r t → m ≤ t :=
  ⟨⟨id,fun x _ => (x.1,x.2),fun _ a c => (a,c),
      fun _ _ _ => rfl⟩,fun _ => supply_bound hb⟩

/-- A tree of sums and products can be evaluated in a labelled graph.
    Graph nodes are ordered by dependencies, with inputs as leaves.
    A vertex may be referenced more than once. -/
inductive Formula where
  | input (i : Nat)
  | add (x y : Formula)
  | mul (x y : Formula)

def value (env : Nat → Nat) : Formula → Nat
  | .input i => env i
  | .add x y => value env x + value env y
  | .mul x y => value env x * value env y

inductive Circuit : Nat → Type where
  | empty : Circuit 0
  | input {n} (g : Circuit n) (i : Nat) : Circuit (n+1)
  | add {n} (g : Circuit n) (i j : Fin n) : Circuit (n+1)
  | mul {n} (g : Circuit n) (i j : Fin n) : Circuit (n+1)

def push {T : Type} {n : Nat} (x : T) (xs : Fin n → T) : Fin (n+1) → T :=
  Fin.cases (motive := fun _ => T) x xs

def graphValue (env : Nat → Nat) : {n : Nat} → Circuit n → Fin n → Nat
  | _, .empty => Fin.elim0
  | _, .input g i => push (env i) (graphValue env g)
  | _, .add g i j => push (graphValue env g i + graphValue env g j) (graphValue env g)
  | _, .mul g i j => push (graphValue env g i * graphValue env g j) (graphValue env g)

def unfoldAt : {n : Nat} → Circuit n → Fin n → Formula
  | _, .empty => Fin.elim0
  | _, .input g i => push (.input i) (unfoldAt g)
  | _, .add g i j => push (.add (unfoldAt g i) (unfoldAt g j)) (unfoldAt g)
  | _, .mul g i j => push (.mul (unfoldAt g i) (unfoldAt g j)) (unfoldAt g)

theorem graph_to_formula (env : Nat → Nat) (g : Circuit n) (i : Fin n) :
    value env (unfoldAt g i) = graphValue env g i := by
  induction g with
  | empty => exact Fin.elim0 i
  | input g j ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ a => exact ih a
  | add g j k ih =>
    cases i using Fin.cases with
    | zero =>
      change value env (unfoldAt g j) + value env (unfoldAt g k) = graphValue env g j + graphValue env g k
      rw [ih, ih]
    | succ a => exact ih a
  | mul g j k ih =>
    cases i using Fin.cases with
    | zero =>
      change value env (unfoldAt g j) * value env (unfoldAt g k) = graphValue env g j * graphValue env g k
      rw [ih, ih]
    | succ a => exact ih a

/-- The compiler extends any circuit while preserving all old vertices. -/
theorem embed (x : Formula) (g : Circuit n) :
    ∃ (m : Nat) (h : Circuit m) (link : Fin n → Fin m) (root : Fin m),
      unfoldAt h root = x ∧ ∀ i, unfoldAt h (link i) = unfoldAt g i := by
  induction x generalizing n with
  | input i => exact ⟨_,.input g i,Fin.succ,0,rfl,fun _ => rfl⟩
  | add x y hx hy =>
    obtain ⟨_,a,linkA,i,xi,oldA⟩ := hx g
    obtain ⟨_,b,linkB,j,yj,oldB⟩ := hy a
    refine ⟨_,.add b (linkB i) j,fun u => (linkB (linkA u)).succ,0,?_,?_⟩
    · change Formula.add (unfoldAt b (linkB i)) (unfoldAt b j) = _
      rw [oldB, xi, yj]
    · exact fun u => (oldB (linkA u)).trans (oldA u)
  | mul x y hx hy =>
    obtain ⟨_,a,linkA,i,xi,oldA⟩ := hx g
    obtain ⟨_,b,linkB,j,yj,oldB⟩ := hy a
    refine ⟨_,.mul b (linkB i) j,fun u => (linkB (linkA u)).succ,0,?_,?_⟩
    · change Formula.mul (unfoldAt b (linkB i)) (unfoldAt b j) = _
      rw [oldB, xi, yj]
    · exact fun u => (oldB (linkA u)).trans (oldA u)

theorem formula_to_graph (x : Formula) :
    ∃ (n : Nat) (g : Circuit n) (i : Fin n), ∀ env, graphValue env g i = value env x := by
  obtain ⟨n,g,_,i,h,_⟩ := embed x .empty
  exact ⟨n,g,i,fun env => by rw [← graph_to_formula, h]⟩

def doubles : (n : Nat) → Circuit (n+1)
  | 0 => .input .empty 0
  | n+1 => .add (doubles n) 0 0

def treeSize : Formula → Nat
  | .input _ => 1
  | .add x y | .mul x y => treeSize x + treeSize y + 1

/-- Size of this direct unfolding. No lower bound on all equivalent
    expressions is claimed. -/
theorem unfolding_size (d : Nat) :
    treeSize (unfoldAt (doubles d) 0) + 1 = 2^(d+1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change treeSize (unfoldAt (doubles d) 0) + treeSize (unfoldAt (doubles d) 0)
      + 1 + 1 = _
    rw [Nat.pow_succ 2 (d+1)]
    omega

/-- Count objects numbered 0,...,n-1 with a given complexity value.
    The function may be noncomputable. -/
def multiplicity (cost : Nat → Nat) (v : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => multiplicity cost v i + if cost i = v then 1 else 0

theorem mult_mono (cost : Nat → Nat) (v : Nat) {i j : Nat} (h : i ≤ j) :
    multiplicity cost v i ≤ multiplicity cost v j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [multiplicity]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem rank_strict (cost : Nat → Nat) {i j : Nat} (h : i < j) :
    multiplicity cost (cost i) i < multiplicity cost (cost i) j := by
  have step := mult_mono cost (cost i) h
  rw [multiplicity, if_pos rfl] at step
  exact step

/-- A fixed cost function, many equally cheap distinct reconstructions.
    Number all n-bit strings and let cost be their exact prefix complexities.
    Choosing the whole equal-cost class as the list of acceptable outputs
    turns every member into an optimum for one lossy instance. -/
theorem large_tie (cost : Nat → Nat) {items levels cap : Nat}
    (hl : 0 < levels) (hc : ∀ i < items, cost i < levels)
    (crowded : levels * cap < items) :
    ∃ v < levels, cap < multiplicity cost v items := by
  apply Classical.byContradiction
  intro allSmall
  have small (v) (hv : v < levels) : multiplicity cost v items ≤ cap := by
    exact Nat.le_of_not_lt (fun h => allSmall ⟨v,hv,h⟩)
  let idx (i : Fin items) : Fin levels := ⟨cost i.val,hc _ i.isLt⟩
  let rank (i : Fin items) : Fin cap :=
    ⟨multiplicity cost (cost i.val) i.val,
      Nat.lt_of_lt_of_le (rank_strict cost i.isLt) (small _ (idx i).isLt)⟩
  apply Nat.not_le_of_lt crowded
  apply pigeon (fun i => pairIndex (idx i) (rank i))
  intro i j h
  have eqc := congrArg (low hl) h
  have eqr := congrArg high h
  simp only [low_pair hl] at eqc
  simp only [high_pair hl] at eqr
  have ec : cost i.val = cost j.val := congrArg Fin.val eqc
  have er : multiplicity cost (cost i.val) i.val =
      multiplicity cost (cost j.val) j.val := congrArg Fin.val eqr
  rcases Nat.lt_trichotomy i.val j.val with lt|eq|gt
  · have bad := rank_strict cost lt
    rw [← ec] at er
    exact False.elim (Nat.ne_of_lt bad er)
  · exact Fin.ext eq
  · have bad := rank_strict cost gt
    rw [ec] at er
    exact False.elim (Nat.ne_of_lt bad er.symm)

end Descriptions
