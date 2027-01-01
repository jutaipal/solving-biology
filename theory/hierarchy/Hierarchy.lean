import Std

/-!
Finite communication about a hierarchy of shared and private rules.
All algorithms and proofs use Lean's standard library. No entropy axioms.
-/
namespace Hierarchy

def OneToOne {X Y : Type} (f : X → Y) : Prop := ∀ x y, f x = f y → x = y

/-- Remove the first input and its image, then use induction. -/
theorem pigeon {n m : Nat} (f : Fin n → Fin m) (hf : OneToOne f) : n ≤ m := by
  induction n generalizing m with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases m with
    | zero => exact Fin.elim0 (f 0)
    | succ m =>
      have avoid (i : Fin n) : (f i.succ).val ≠ (f 0).val := by
        intro h
        have he := hf _ _ (Fin.ext h)
        have hval := congrArg Fin.val he
        simp at hval
      let drop (i : Fin n) : Fin m :=
        ⟨if (f i.succ).val < (f 0).val then (f i.succ).val else (f i.succ).val - 1,
         by have := avoid i; split <;> omega⟩
      apply Nat.succ_le_succ
      apply ih drop
      intro i j h
      have hval := congrArg Fin.val h
      have hi := avoid i
      have hj := avoid j
      dsimp [drop] at hval
      have hsame : (f i.succ).val = (f j.succ).val := by
        split at hval <;> split at hval <;> omega
      have he := hf _ _ (Fin.ext hsame)
      exact Fin.ext (Nat.succ.inj (congrArg Fin.val he))

/-- A concrete bijection with a finite interval, in both directions. -/
structure Codec (X : Type) (n : Nat) where
  enc : X → Fin n
  dec : Fin n → X
  left : ∀ x, dec (enc x) = x
  right : ∀ i, enc (dec i) = i

variable {X Y Z : Type} {m n q t : Nat}

def Codec.castSize (e : Codec X n) (h : n = m) : Codec X m := h ▸ e

def Codec.unit : Codec Unit 1 :=
  ⟨fun _ => 0, fun _ => (), by intro x; cases x; rfl,
   by intro i; apply Fin.ext; simp⟩

def Codec.fin (n : Nat) : Codec (Fin n) n := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def pairIndex (i : Fin n) (j : Fin m) : Fin (n*m) :=
  ⟨i.val + n * j.val, by
    have h := Nat.mul_le_mul_left n j.isLt
    rw [Nat.mul_succ] at h
    omega⟩

def low (hn : 0 < n) (z : Fin (n*m)) : Fin n := ⟨z.val % n, Nat.mod_lt _ hn⟩
def high (z : Fin (n*m)) : Fin m := ⟨z.val / n, Nat.div_lt_of_lt_mul z.isLt⟩

theorem low_pair (hn : 0 < n) (i : Fin n) (j : Fin m) :
    low hn (pairIndex i j) = i :=
  Fin.ext ((Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt i.isLt))

theorem high_pair (hn : 0 < n) (i : Fin n) (j : Fin m) :
    high (pairIndex i j) = j := by
  apply Fin.ext
  simp only [high, pairIndex, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt i.isLt,
    Nat.zero_add]

def Codec.pair (a : Codec X n) (b : Codec Y m) (hn : 0 < n) :
    Codec (X × Y) (n*m) where
  enc w := pairIndex (a.enc w.1) (b.enc w.2)
  dec z := (a.dec (low hn z), b.dec (high z))
  left w := by simp only [low_pair hn, high_pair hn, a.left, b.left]
  right z := by
    simp only [a.right, b.right]
    exact Fin.ext (Nat.mod_add_div z.val n)

abbrev Word (q n : Nat) := Fin n → Fin q

def prepend (x : Fin q) (w : Word q n) : Word q (n+1) :=
  Fin.cases (motive := fun _ => Fin q) x w

theorem split_word (w : Word q (n+1)) :
    prepend (w 0) (fun i => w i.succ) = w := by
  funext i
  cases i using Fin.cases <;> rfl

def words (q : Nat) (hq : 0 < q) : (n : Nat) → Codec (Word q n) (q^n)
  | 0 => {
      enc := fun _ => ⟨0, by simp⟩
      dec := fun _ i => Fin.elim0 i
      left := by intro w; funext i; exact Fin.elim0 i
      right := by intro i; apply Fin.ext; have h := i.isLt; simp at h; dsimp; omega }
  | n+1 =>
    let p := ((Codec.fin q).pair (words q hq n) hq).castSize (Nat.pow_succ').symm
    { enc := fun w => p.enc (w 0, fun i => w i.succ)
      dec := fun z => prepend (p.dec z).1 (p.dec z).2
      left := by intro w; simp only [p.left]; exact split_word w
      right := by
        intro z
        change p.enc ((p.dec z).1, (p.dec z).2) = z
        exact p.right z }

/-- Each question may depend on all previous replies. Its answer is one
    of q symbols. The upper bound will use the freedom to ask any function. -/
inductive Protocol (X Y : Type) (q : Nat) : Nat → Type where
  | done (result : Y) : Protocol X Y q 0
  | ask {t : Nat} (query : X → Fin q)
      (next : Fin q → Protocol X Y q t) : Protocol X Y q (t+1)

namespace Protocol

def transcript : {t : Nat} → Protocol X Y q t → X → Word q t
  | _, .done _, _ => fun i => Fin.elim0 i
  | _, .ask query next, x => prepend (query x) ((next (query x)).transcript x)

def read : {t : Nat} → Protocol X Y q t → Word q t → Y
  | _, .done y, _ => y
  | _, .ask _ next, w => (next (w 0)).read (fun i => w i.succ)

def run (p : Protocol X Y q t) (x : X) : Y := p.read (p.transcript x)

def send : {r : Nat} → (X → Word q r) → (Word q r → Y) → Protocol X Y q r
  | 0, _, dec => .done (dec (fun i => Fin.elim0 i))
  | _+1, msg, dec =>
    .ask (fun x => msg x 0)
      (fun a => send (fun x i => msg x i.succ) (fun w => dec (prepend a w)))

theorem send_run (msg : X → Word q t) (dec : Word q t → Y) (x : X) :
    (send msg dec).run x = dec (msg x) := by
  induction t with
  | zero =>
    change dec (fun i => Fin.elim0 i) = dec (msg x)
    apply congrArg dec
    funext i
    exact Fin.elim0 i
  | succ t ih =>
    let tail : X → Word q t := fun a i => msg a i.succ
    let consume : Word q t → Y := fun w => dec (prepend (msg x 0) w)
    change (send tail consume).run x = dec (msg x)
    rw [ih]
    exact congrArg dec (split_word (msg x))

end Protocol

def Solves (f : X → Y) (q t : Nat) : Prop :=
  ∃ p : Protocol X Y q t, ∀ x, p.run x = f x

/-- On any indexed family of worlds with mutually distinct correct outputs,
    at most q^t worlds can all be answered correctly in t rounds. -/
theorem success_bound (hq : 0 < q) (p : Protocol X Y q t) (f : X → Y)
    (world : Fin n → X) (sep : OneToOne (fun i => f (world i)))
    (correct : ∀ i, p.run (world i) = f (world i)) : n ≤ q^t := by
  let W := words q hq t
  apply pigeon (fun i => W.enc (p.transcript (world i)))
  intro i j h
  apply sep
  have he := congrArg W.dec h
  simp only [W.left] at he
  change f (world i) = f (world j)
  rw [← correct i, ← correct j]
  exact congrArg p.read he

/-- Sharp fixed-length bound, including fully adaptive investigators. -/
theorem channel_iff (e : Codec X n) (hn : 0 < n) (hq : 0 < q)
    (f : X → Y) (hf : OneToOne f) : Solves f q t ↔ n ≤ q^t := by
  constructor
  · rintro ⟨p, hp⟩
    apply success_bound hq p f e.dec _ (fun i => hp _)
    intro i j h
    have he := congrArg e.enc (hf _ _ h)
    simpa only [e.right] using he
  · intro h
    let W := words q hq t
    let up : Fin n → Fin (q^t) := fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩
    let down : Fin (q^t) → Fin n :=
      fun j => if hj : j.val < n then ⟨j.val, hj⟩ else ⟨0, hn⟩
    have cancel (i : Fin n) : down (up i) = i := by simp [up, down, i.isLt]
    refine ⟨Protocol.send (fun x => W.dec (up (e.enc x)))
      (fun w => f (e.dec (down (W.enc w)))), ?_⟩
    intro x
    rw [Protocol.send_run]
    simp only [W.right, cancel, e.left]

theorem bits_iff (e : Codec X (2^n)) (f : X → Y) (hf : OneToOne f)
    (c t : Nat) : Solves f (2^c) t ↔ n ≤ c*t := by
  rw [channel_iff e (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) f hf,
      ← Nat.pow_mul]
  constructor
  · intro h
    exact Nat.le_of_not_lt (fun hn => Nat.not_le_of_lt (Nat.pow_lt_pow_of_lt
      (by decide : 1 < 2) hn) h)
  · exact Nat.pow_le_pow_right (by decide)

/-! A species is a path. Its clade at level d is its prefix of length d.
    The molecular level is the empty prefix. The full path identifies a leaf. -/
variable {b D d k L r : Nat}

abbrev Species (b D : Nat) := Word b D
abbrev Genome (L : Nat) := Word 4 L
abbrev Layer (b k d : Nat) := Word (2^k) (b^d)

def ancestor (hb : 0 < b) (hd : d ≤ D) (s : Species b D) : Fin (b^d) :=
  (words b hb d).enc (fun i => s ⟨i.val, Nat.lt_of_lt_of_le i.isLt hd⟩)

theorem every_clade (hb : 0 < b) (hd : d ≤ D) (v : Fin (b^d)) :
    ∃ s : Species b D, ancestor hb hd s = v := by
  let W := words b hb d
  let s : Species b D := fun i =>
    if h : i.val < d then W.dec v ⟨i.val, h⟩ else ⟨0, hb⟩
  refine ⟨s, ?_⟩
  have hp : (fun i : Fin d => s ⟨i.val, Nat.lt_of_lt_of_le i.isLt hd⟩) = W.dec v := by
    funext i
    simp [s, i.isLt]
  unfold ancestor
  rw [hp]
  exact W.right v

/-- The fibre of a specific clade is in bijection with all suffix paths.
    This counts descendants without assuming every species belongs
    to every group. -/
def cladeCodec (hb : 0 < b) (hd : d ≤ D) (v : Fin (b^d)) :
    Codec {s : Species b D // ancestor hb hd s = v} (b^(D-d)) := by
  let W := words b hb d
  let V := words b hb (D-d)
  let tail := fun s : Species b D => fun j : Fin (D-d) =>
    s ⟨d + j.val, by omega⟩
  let glue := fun z : Fin (b^(D-d)) => fun i : Fin D =>
    if h : i.val < d then W.dec v ⟨i.val, h⟩
    else V.dec z ⟨i.val - d, by omega⟩
  have inClade (z) : ancestor hb hd (glue z) = v := by
    have he : (fun i : Fin d => glue z ⟨i.val, Nat.lt_of_lt_of_le i.isLt hd⟩) =
        W.dec v := by
      funext i
      simp [glue, i.isLt]
    unfold ancestor
    rw [he]
    exact W.right v
  refine ⟨fun s => V.enc (tail s.val), fun z => ⟨glue z, inClade z⟩, ?_, ?_⟩
  · intro s
    apply Subtype.ext
    change glue (V.enc (tail s.val)) = s.val
    have hp := congrArg W.dec s.property
    unfold ancestor at hp
    change W.dec (W.enc _) = W.dec v at hp
    rw [W.left] at hp
    funext i
    unfold glue
    split
    · rw [← hp]
    · rw [V.left]
      unfold tail
      apply congrArg s.val
      apply Fin.ext
      dsimp
      omega
  · intro z
    change V.enc (tail (glue z)) = z
    have he : tail (glue z) = V.dec z := by
      funext i
      unfold tail glue
      split
      · rename_i h
        dsimp at h
        omega
      · apply congrArg (V.dec z)
        apply Fin.ext
        dsimp
        omega
    rw [he, V.right]

/-- Genomes, target definition and past results are public, fixed side information.
    One unknown selector per node. The same selector may act differently on
    different known strings. -/
def responses (hb : 0 < b) (hd : d ≤ D) (g : Species b D → Genome L)
    (rule : Genome L → Fin (2^k) → Y) (x : Layer b k d) (s : Species b D) : Y :=
  rule (g s) (x (ancestor hb hd s))

/-- The collection of descendants distinguishes the node's possible rules.
    No individual descendant has to distinguish them all. -/
def Visible (hb : 0 < b) (hd : d ≤ D) (g : Species b D → Genome L)
    (rule : Genome L → Fin (2^k) → Y) : Prop :=
  ∀ (v : Fin (b^d)) (u w : Fin (2^k)),
    (∀ s, ancestor hb hd s = v → rule (g s) u = rule (g s) w) → u = w

theorem visible_of_pointwise (hb : 0 < b) (hd : d ≤ D) (g : Species b D → Genome L)
    (rule : Genome L → Fin (2^k) → Y) (h : ∀ s, OneToOne (rule (g s))) :
    Visible hb hd g rule := by
  intro v u w he
  obtain ⟨s, hs⟩ := every_clade hb hd v
  exact h s u w (he s hs)

theorem separate_layer {hb : 0 < b} {hd : d ≤ D} {g : Species b D → Genome L}
    {rule : Genome L → Fin (2^k) → Y} (hv : Visible hb hd g rule) :
    OneToOne (responses hb hd g rule) := by
  intro x y h
  funext v
  apply hv v
  intro s hs
  have he := congrFun h s
  simpa only [responses, hs] using he

def layerCodec (b k d : Nat) : Codec (Layer b k d) (2^(k*b^d)) :=
  (words (2^k) (Nat.pow_pos (by decide)) (b^d)).castSize (Nat.pow_mul 2 k (b^d)).symm

/-- One short question template, the answer at every species for level d.
    All combinations of unknown selectors are possible after conditioning. -/
theorem level_channel_iff {hb : 0 < b} {hd : d ≤ D} {g : Species b D → Genome L}
    {rule : Genome L → Fin (2^k) → Y} (hv : Visible hb hd g rule) (c t : Nat) :
    Solves (responses hb hd g rule) (2^c) t ↔ k*b^d ≤ c*t :=
  bits_iff (layerCodec b k d) _ (separate_layer hv) c t

/-- A single undiscovered common rule can survive to ANY depth.
    Keep the same tree, readout and channel, and allow only assignments
    having one shared selector. The field-wide answer is short again. -/
theorem shared_exception {hb : 0 < b} {hd : d ≤ D} {g : Species b D → Genome L}
    {rule : Genome L → Fin (2^k) → Y} (hv : Visible hb hd g rule) (c t : Nat) :
    Solves (fun u => responses hb hd g rule (fun _ => u)) (2^c) t ↔ k ≤ c*t := by
  apply bits_iff (Codec.fin (2^k))
  intro u w he
  have h := separate_layer hv (fun _ => u) (fun _ => w) he
  exact congrFun h ⟨0, Nat.pow_pos hb⟩

/-- Once the cost at level r exceeds a short transcript budget, no deeper
    complete level fits either, under the full-product and visibility assumptions. -/
theorem exhausted {hb : 0 < b} {hd : d ≤ D} {g : Species b D → Genome L}
    {rule : Genome L → Fin (2^k) → Y} (hv : Visible hb hd g rule)
    {c cap : Nat} (short : c*t ≤ cap) (cut : cap < k*b^r) (later : r ≤ d) :
    ¬ Solves (responses hb hd g rule) (2^c) t := by
  intro solved
  have need := (level_channel_iff hv c t).mp solved
  have grow := Nat.mul_le_mul_left k (Nat.pow_le_pow_right hb later)
  exact Nat.not_le_of_lt cut (Nat.le_trans grow (Nat.le_trans need short))

/-- A witness for all branching factors, depths and genome lengths. -/
theorem copy_selector (hb : 0 < b) (hd : d ≤ D) (g : Species b D → Genome L)
    (k c t : Nat) :
    Solves (responses hb hd g (fun _ (a : Fin (2^k)) => a)) (2^c) t ↔ k*b^d ≤ c*t :=
  level_channel_iff (visible_of_pointwise hb hd g _ (fun _ _ _ h => h)) c t

/-- Any t-round protocol can be correct on at most 2^(ct) distinct assignments.
    For a uniform assignment divide by 2^(k*b^d) to get the success fraction. -/
theorem level_success {hb : 0 < b} {hd : d ≤ D} {g : Species b D → Genome L}
    {rule : Genome L → Fin (2^k) → Y} (hv : Visible hb hd g rule) {c : Nat}
    (p : Protocol (Layer b k d) (Species b D → Y) (2^c) t)
    (cases : Fin m → Layer b k d) (distinct : OneToOne cases)
    (good : ∀ i, p.run (cases i) = responses hb hd g rule (cases i)) :
    m ≤ 2^(c*t) := by
  rw [Nat.pow_mul]
  exact success_bound (Nat.pow_pos (by decide)) p _ cases
    (fun i j he => distinct i j (separate_layer hv _ _ he)) good

/-- Counterexample. The same known genome interpreter answers for every
    species even when arbitrary invisible selectors are present. -/
theorem genome_only (hb : 0 < b) (hd : d ≤ D) (g : Species b D → Genome L)
    (f : Genome L → Y) (k q : Nat) :
    Solves (responses hb hd g (fun a (_ : Fin (2^k)) => f a)) q 0 :=
  ⟨.done (fun s => f (g s)), fun _ => rfl⟩

/-- Each unresolved clade may instead contain an arbitrary DNA block.
    Its four-symbol alphabet costs two bits per position in this full family. -/
theorem dna_strings (width groups c t : Nat) :
    Solves (id : Word (4^width) groups → Word (4^width) groups) (2^c) t ↔
    (2*width)*groups ≤ c*t := by
  have e : Codec (Word (4^width) groups) (2^((2*width)*groups)) := by
    rw [Nat.pow_mul, Nat.pow_mul]
    exact words (4^width) (Nat.pow_pos (by decide)) groups
  exact bits_iff e _ (fun _ _ h => h) c t

/-- In a narrower channel the investigator can only observe the next
    response for a chosen species. If each such readout identifies its local
    selector, one preselected species per clade suffices, and even unrestricted
    adaptive k-bit replies cannot do better. -/
theorem local_channel (hb : 0 < b) (hd : d ≤ D) (hk : 0 < k)
    (g : Species b D → Genome L)
    (rule undo : Genome L → Fin (2^k) → Fin (2^k))
    (inv : ∀ s u, undo (g s) (rule (g s) u) = u) :
    (∃ rep : Fin (b^d) → Species b D,
      (∀ v, ancestor hb hd (rep v) = v) ∧
      ∃ read : Layer b k d → Species b D → Fin (2^k),
        ∀ x, (Protocol.send (fun x v => responses hb hd g rule x (rep v)) read).run x =
          responses hb hd g rule x) ∧
    (∀ t, Solves (responses hb hd g rule) (2^k) t → b^d ≤ t) := by
  constructor
  · let rep := fun v => Classical.choose (every_clade hb hd v)
    have hv (v) : ancestor hb hd (rep v) = v := Classical.choose_spec (every_clade hb hd v)
    let read := fun z : Layer b k d =>
      responses hb hd g rule (fun v => undo (g (rep v)) (z v))
    refine ⟨rep, hv, read, ?_⟩
    intro x
    rw [Protocol.send_run]
    apply congrArg (responses hb hd g rule)
    funext v
    simp only [responses, hv, inv]
  · have inj (s) : OneToOne (rule (g s)) := by
      intro u w he
      have hr := congrArg (undo (g s)) he
      simpa only [inv] using hr
    intro t p
    have h := (level_channel_iff (visible_of_pointwise hb hd g rule inj) k t).mp p
    exact Nat.le_of_mul_le_mul_left h hk

/-- Concrete invertible example. The selector is read in direct or reverse
    order depending on the first letter of a public DNA string. -/
def orient (g : Genome (L+1)) (u : Fin n) := if (g 0).val < 2 then u else u.rev

theorem orient_inv (g : Genome (L+1)) (u : Fin n) : orient g (orient g u) = u := by
  unfold orient
  split <;> simp

theorem genome_channel (hb : 0 < b) (hd : d ≤ D)
    (g : Species b D → Genome (L+1)) (k c t : Nat) :
    Solves (responses hb hd g (k := k) orient) (2^c) t ↔ k*b^d ≤ c*t := by
  apply level_channel_iff
  apply visible_of_pointwise
  intro s u w he
  have hr := congrArg (orient (g s)) he
  simpa only [orient_inv] using hr

/-! Request any fixed set of r levels together. Its increasing enumeration
    "atLevel" indexes the target, never the order of experiments. -/

def countAt (b : Nat) (atLevel : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => countAt b atLevel j + b^(atLevel j)

abbrev nodes (b : Nat) := countAt b id

def Past (b k : Nat) (atLevel : Nat → Nat) : Nat → Type
  | 0 => Unit
  | j+1 => Past b k atLevel j × Layer b k (atLevel j)

def Profile (A : Type) : Nat → Type
  | 0 => Unit
  | j+1 => Profile A j × A

def pastCodec (b k : Nat) (a : Nat → Nat) :
    (r : Nat) → Codec (Past b k a r) (2^(k*countAt b a r))
  | 0 => Codec.unit.castSize (by simp [countAt])
  | j+1 => ((pastCodec b k a j).pair (layerCodec b k (a j)) (Nat.pow_pos (by decide))).castSize
      (by rw [countAt, Nat.mul_add, Nat.pow_add])

def InTree (a : Nat → Nat) (r D : Nat) := ∀ j, j < r → a j ≤ D

def allResponses (hb : 0 < b) (g : Species b D → Genome L)
    (rules : Nat → Genome L → Fin (2^k) → Y) (a : Nat → Nat) :
    (r : Nat) → InTree a r D → Past b k a r → Profile (Species b D → Y) r
  | 0, _, _ => ()
  | j+1, hr, x =>
    (allResponses hb g rules a j (fun i hi => hr i (Nat.lt_succ_of_lt hi)) x.1,
     responses hb (hr j (Nat.lt_succ_self j)) g (rules (a j)) x.2)

variable {a : Nat → Nat} {g : Species b D → Genome L}
    {rules : Nat → Genome L → Fin (2^k) → Y} {hb : 0 < b}

theorem separate_all (hr : InTree a r D)
    (vis : ∀ j, j < r → ∀ hd : a j ≤ D, Visible hb hd g (rules (a j))) :
    OneToOne (allResponses hb g rules a r hr) := by
  induction r with
  | zero => intro x y _; cases x; cases y; rfl
  | succ j ih =>
    intro x y h
    rw [allResponses, allResponses] at h
    have left := ih (fun i hi => hr i (Nat.lt_succ_of_lt hi))
      (fun i hi => vis i (Nat.lt_succ_of_lt hi)) x.1 y.1 (congrArg Prod.fst h)
    have right := separate_layer (vis j (Nat.lt_succ_self j) (hr j (Nat.lt_succ_self j)))
      x.2 y.2 (congrArg Prod.snd h)
    exact Prod.ext left right

/-- Exact threshold for a menu of levels, including joint adaptive coding.
    The domain is the full product of the requested layers. Other layers
    may be fixed arbitrarily for the converse and ignored for achievability. -/
theorem hierarchy_channel_iff (hr : InTree a r D)
    (vis : ∀ j, j < r → ∀ hd : a j ≤ D, Visible hb hd g (rules (a j))) (c t : Nat) :
    Solves (allResponses hb g rules a r hr) (2^c) t ↔ k * countAt b a r ≤ c*t :=
  bits_iff (pastCodec b k a r) _ (separate_all hr vis) c t

/-- The cheapest r distinct whole levels are uniquely the first r.
    The hypothesis orders the *indices of the set*, without constraining
    the way the investigator actually measures those levels. -/
theorem cheapest (hb' : 1 < b) (inc : ∀ i, a i < a (i+1)) (r : Nat) :
    nodes b r ≤ countAt b a r ∧
    (countAt b a r = nodes b r → ∀ i, i < r → a i = i) := by
  have hi (i : Nat) : i ≤ a i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.lt_of_le_of_lt ih (inc i)
  induction r with
  | zero => exact ⟨Nat.le_refl _, fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ r ih =>
    have hp := Nat.pow_le_pow_right (Nat.lt_trans (by decide) hb') (hi r)
    have hl := ih.1
    change nodes b r + b^r ≤ countAt b a r + b^(a r) ∧
      (countAt b a r + b^(a r) = nodes b r + b^r → _)
    refine ⟨Nat.add_le_add hl hp, ?_⟩
    intro he i h
    by_cases e : i = r
    · subst i
      have hn : ¬ r < a r := by
        intro hs
        have := Nat.pow_lt_pow_of_lt hb' hs
        omega
      exact Nat.le_antisymm (Nat.le_of_not_lt hn) (hi r)
    · exact ih.2 (by omega) i (by omega)

/-- A successful protocol at exactly the prefix budget must target the prefix,
    provided the investigator wants r whole levels of equal value. -/
theorem optimal_targets (hb' : 1 < b) (hk : 0 < k) (inc : ∀ i, a i < a (i+1))
    (hr : InTree a r D)
    (vis : ∀ j, j < r → ∀ hd : a j ≤ D, Visible hb hd g (rules (a j)))
    {c : Nat} (fits : c*t ≤ k * nodes b r)
    (solved : Solves (allResponses hb g rules a r hr) (2^c) t) :
    ∀ i, i < r → a i = i := by
  have hc := (hierarchy_channel_iff hr vis c t).mp solved
  have hl := Nat.le_of_mul_le_mul_left (Nat.le_trans hc fits) hk
  exact (cheapest hb' inc r).2 (Nat.le_antisymm hl (cheapest hb' inc r).1)

def extra (b k d : Nat) := k * nodes b (d+1) - k * nodes b d

theorem marginal (b k d : Nat) : extra b k d = k*b^d := by
  simp [extra, nodes, countAt, Nat.mul_add]
  omega

theorem marginal_ratio (b k d : Nat) : extra b k (d+1) = extra b k d * b := by
  rw [marginal, marginal, Nat.pow_succ, Nat.mul_assoc]

theorem strictly_growing (hb : 1 < b) (hk : 0 < k) (d : Nat) :
    extra b k d < extra b k (d+1) := by
  rw [marginal_ratio]
  have h : 0 < extra b k d := by
    rw [marginal]
    exact Nat.mul_pos hk (Nat.pow_pos (Nat.lt_trans (by decide) hb))
  simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hb h

/-- Partitioning the species by prefix gives a scope of b^(D-d) per
    selector. Multiplying by the bits sent recovers the constant number
    of species-by-bit entries in a pointwise visible layer. -/
theorem reach (hd : d ≤ D) (b k : Nat) :
    extra b k d * b^(D-d) = k*b^D := by
  rw [marginal, Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hd]

theorem endpoints (b k D : Nat) : extra b k 0 = k ∧ extra b k D = k*b^D := by
  simp [marginal]

/-! A finite variable-length binary interview. Termination is determined
    by the transcript. There is no additional uncharged stopping signal. -/
inductive Interview (X Y : Type) where
  | stop (answer : Y)
  | ask (test : X → Bool) (yes no : Interview X Y)

namespace Interview

def result : Interview X Y → X → Y
  | .stop a, _ => a
  | .ask test yes no, x => if test x then yes.result x else no.result x

def depth : Interview X Y → X → Nat
  | .stop _, _ => 0
  | .ask test yes no, x => (if test x then yes.depth x else no.depth x) + 1

def total (p : Interview X Y) (xs : List X) : Nat := (xs.map p.depth).sum

theorem split_cost (test : X → Bool) (yes no : Interview X Y) (xs : List X) :
    (ask test yes no).total xs =
      xs.length + yes.total (xs.filter test) + no.total (xs.filter (fun x => !test x)) ∧
    xs.length = (xs.filter test).length + (xs.filter (fun x => !test x)).length := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    unfold total at *
    simp only [depth] at ih
    cases ht : test x <;>
      simp only [List.filter_cons, List.map_cons, List.length_cons, List.sum_cons,
        depth, ht, Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true,
        if_false] <;> constructor <;> omega

/-- Finite form of the binary source-coding converse. The extra 2^h
    makes the induction work for subtrees of arbitrary size. -/
theorem tree_bound (p : Interview X Y) (xs : List X)
    (sep : xs.Pairwise (fun x y => p.result x ≠ p.result y)) (h : Nat) :
    xs.length * (h+1) ≤ p.total xs + 2^h := by
  induction p generalizing xs h with
  | stop a =>
    have small : xs.length ≤ 1 := by
      cases xs with
      | nil => simp
      | cons x xs =>
        cases xs with
        | nil => simp
        | cons y ys =>
          exact False.elim ((List.pairwise_cons.mp sep).1 y (by simp) rfl)
    have h1 := Nat.mul_le_mul_right (h+1) small
    rw [Nat.one_mul] at h1
    have h2 : h < 2^h := Nat.lt_two_pow_self
    omega
  | ask test yes no ihy ihn =>
    obtain ⟨cost, count⟩ := split_cost test yes no xs
    cases h with
    | zero => rw [Nat.zero_add, Nat.mul_one]; omega
    | succ h =>
      have hy := ihy (xs.filter test) (by
        apply (sep.filter test).imp_of_mem
        intro a b ha hb hab
        simpa only [result, (List.mem_filter.mp ha).2, (List.mem_filter.mp hb).2,
          if_true] using hab) h
      have hn := ihn (xs.filter (fun x => !test x)) (by
        apply (sep.filter (fun x => !test x)).imp_of_mem
        intro a b ha hb hab
        have fa : test a = false := by simpa using (List.mem_filter.mp ha).2
        have fb : test b = false := by simpa using (List.mem_filter.mp hb).2
        simpa only [result, fa, fb, Bool.false_eq_true, if_false] using hab) h
      have comb := Nat.add_le_add hy hn
      rw [← Nat.add_mul, ← count] at comb
      rw [Nat.mul_succ, Nat.pow_succ]
      omega

theorem mean_lower_bound (e : Codec X (2^n)) (f : X → Y) (hf : OneToOne f)
    (p : Interview X Y) (ok : ∀ x, p.result x = f x) :
    2^n * n ≤ p.total (List.ofFn e.dec) := by
  have sep : (List.ofFn e.dec).Pairwise (fun x y => p.result x ≠ p.result y) := by
    rw [List.pairwise_iff_getElem]
    intro i j _ _ hij
    simp only [List.getElem_ofFn, ok]
    intro h
    have he := congrArg e.enc (hf _ _ h)
    simp only [e.right] at he
    exact (Nat.ne_of_lt hij) (congrArg Fin.val he)
  have h := tree_bound p _ sep n
  rw [List.length_ofFn, Nat.mul_succ] at h
  omega

end Interview

theorem level_mean {hb : 0 < b} {hd : d ≤ D} {g : Species b D → Genome L}
    {rule : Genome L → Fin (2^k) → Y} (hv : Visible hb hd g rule)
    (p : Interview (Layer b k d) (Species b D → Y))
    (ok : ∀ x, p.result x = responses hb hd g rule x) :
    2^(k*b^d) * (k*b^d) ≤ p.total (List.ofFn (layerCodec b k d).dec) :=
  Interview.mean_lower_bound (layerCodec b k d) _ (separate_layer hv) p ok

theorem hierarchy_mean (hr : InTree a r D)
    (vis : ∀ j, j < r → ∀ hd : a j ≤ D, Visible hb hd g (rules (a j)))
    (p : Interview (Past b k a r) (Profile (Species b D → Y) r))
    (ok : ∀ x, p.result x = allResponses hb g rules a r hr x) :
    2^(k*countAt b a r) * (k*countAt b a r) ≤ p.total (List.ofFn (pastCodec b k a r).dec) :=
  Interview.mean_lower_bound (pastCodec b k a r) _ (separate_all hr vis) p ok

end Hierarchy
