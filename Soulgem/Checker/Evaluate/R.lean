module

public import Soulgem.Theory.Typing.Basics


/-! W with calls. Locals are 64 bits, columns hold 32 or 64 bits, an index is cut to 32 bits, and a run that does not
end yields nothing. -/

@[expose] public section

namespace Soulgem.R

inductive Col
  | tx                               -- the text of a run, read only
  | nd | mk                          -- node word, variables
  | lt | wt | jt | jw                -- parts of lets and projections, of kept and of new terms, three cells each
  | vh | va | vb | vc | vm           -- value: kind, count and bound; three fields; first scope number
  | av | sl                          -- arguments; hash table of values
  | sp | sv | ss                     -- scopes: rest, value, number
  | ft | fk | fv                     -- memo of terms: term, scope number, value
  | ik | ci | pr                     -- scope number of an instantiation; record of a name; proof arguments
  | xt | xk | xs | xw                -- variables of wide terms: term, scope number of the store, first word; words
  | cx | st                          -- frames, scope number and value in one cell; values in work
  | m2 | m3 | m4                     -- other memos of a value
  | gl                               -- counters
  | tc                               -- types of the context: number and value in one cell
  | gk | gt | gv                     -- types of terms
  | oa | ob | oh                     -- pairs to compare, and their hash table
  | eq                               -- pairs of values that are the same, two ids in one cell
  | gp | ga                          -- pairs of goals; start of a goal
  | rr | ru                          -- recursors, four cells a record; rules, three cells each
  | ln | la | lc                     -- node word, parameters modulo 64, size
  | lh | lp | lq | lo                -- value at 0, parameters with 1 and 2 added; hash table
  | lm | ov                          -- memo of made levels: node word, level
  | rl | dw | ip | il | li           -- level of the file; name lists; instantiation: names, levels; level lists
  | lx | lk | lr | lj                -- tables of lists of levels
  | ld                               -- digits of the file's long numbers
  | na                               -- native operation of a name
  | dg | rn | rb | rc                -- room for searches and for the reader; no invariant speaks of it
  -- records, in the order of their ranks
  | ck | cl | ct | cp | co | cm      -- kind, level parameters, type, value, outside, mark
  -- blocks: comparison rows of two cells, frames of eight cells, facts and skeleton
  | xg | xe | we | bs
  | nm | nb                          -- declared names, four cells each; their bytes
  | rp | rs | ou                     -- nodes of the text, 16 cells each; stack; bytes of the output
  | gc | gd | gr | n1 | n2 | n3      -- gate: cells of constants, declarations, rules; order of names
  | wm | cu | pt                     -- loader: marks of a worker, first bytes of the runs, their first numbers, five each
  | xb | dp                          -- of a name, the greatest depth less one of a level argument; of a level, its depth
  | lz                               -- 128 places of the tables of levels: one of them was written
  | z4 | z8                          -- scratch of the loader and the search; no invariant speaks of it
  deriving DecidableEq

def Col.size : Col → Nat
  | tx | nb | ou | xb | dp | lz => 2 ^ 8
  | xw | nd | pr | cx | gl | tc | eq | gp | rp | ln | la | lp | lq | rl | lm | lk | xg | xe | cu | z8 => 2 ^ 64
  | _ => 2 ^ 32

abbrev Mem := Col → Nat → Nat
abbrev Loc := Nat → Nat

def rd (m : Mem) (c : Col) (i : Nat) : Nat := m c (i % 2 ^ 32) % c.size

def wr (m : Mem) (c : Col) (i v : Nat) : Mem :=
  fun c' j => if c' = c ∧ j = i % 2 ^ 32 then v else m c' j

/-- A cell of `tx` behind the text: how often the largest table of values is halved for this process. -/
def tight : Nat := 2 ^ 28 - 1

/-- `k` bytes of the text as one number; only the first address is reduced. -/
def word (m : Mem) (i : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => word m i k + m .tx (i % 2 ^ 32 + k) % 2 ^ 8 * 256 ^ k

def ctz (a : Nat) : Nat := ((List.range 64).find? (a.testBit ·)).getD 64

inductive Exp
  | lit (n : Nat)
  | var (x : Nat)
  | load (c : Col) (i : Exp)
  | add (a b : Exp)
  | sub (a b : Exp)
  | shl (k : Nat) (a : Exp)
  | shr (k : Nat) (a : Exp)
  | low (k : Nat) (a : Exp)        -- the lowest `k` bits
  | ctz (a : Exp)
  | drop (a : Exp)                 -- without its lowest one bit
  | xor (a b : Exp)
  | mul (a b : Exp)
  | shrv (a b : Exp)
  | shlv (a b : Exp)
  | and (a b : Exp)
  | or (a b : Exp)
  | pop (a : Exp)                  -- the number of one bits
  | text (k : Nat) (i : Exp)       -- `k` bytes of the text from position `i` on, the first one lowest

inductive Cnd
  | eq (a b : Exp)
  | lt (a b : Exp)
  | and (a b : Cnd)
  | or (a b : Cnd)
  | not (a : Cnd)

inductive Fn
  | eval | evalapp | miss | apply | enter | closure | intern | scope | mkcapp | reset | wset | wlow
  | other | levels | conlit | marks | instkey | resize
  | infer | typed | inferapp | check | checkin | lamok | sort | letv | push | pushvar | owe | exact | ground
  | typeof | imax | conty | projty
  | whnf | core | iota | fire | krule | field | unfold | reduct | walk | cheap
  | eqsame | eqrow | eqgrow | eqstart | eqpush | eqgo | eqclose | eqcong | eqproof | eqbind | eqext | eqstruct | eqone | eqgoal | eqfun
  | dom | cod | isproof | structof
  | record | mark | see | base
  | readnum | readnums | readmany | readtext | readgap | readpass | readname | readlevel | readterm
  | read | report | gate
  | lval | lbelow | lunless | leqv | lle | lmake | lnode | linst | levmiss | self | inst | lrow | make
  | mac | recipe | dig | place | ncmp | natop | dgnum | litnum | qsearch | fewer | natcall | natcon | litfield | litcall | plug | numof | near
  | native | nshut | nall | cred
  | nodes | more | morelev | note | bcmp | benv | bclear | bstep | bform | bgroup | bplace | bcont | bblock
  | crew | runs | cut | size | last | owed | fin | cover | put | again | recrows | top | nconv
  | say | digit | spell | typ | fits | same | isword | tell | can | typing
  | own (n : Nat)                    -- procedures of the loader and the search
  deriving DecidableEq

inductive Stmt
  | skip
  | refuse
  | set (x : Nat) (e : Exp)
  | store (c : Col) (i e : Exp)
  | seq (s t : Stmt)
  | ite (c : Cnd) (s t : Stmt)
  | loop (c : Cnd) (s : Stmt)
  | call (x : Nat) (f : Fn) (args : List Exp)

section
variable (m : Mem) (l : Loc)

def Exp.eval : Exp → Nat
  | lit n => n
  | var x => l x
  | load c i => rd m c i.eval
  | add a b => (a.eval + b.eval) % 2 ^ 64
  | sub a b => (a.eval + 2 ^ 64 - b.eval) % 2 ^ 64
  | shl k a => a.eval * 2 ^ k % 2 ^ 64
  | shr k a => a.eval / 2 ^ k
  | low k a => a.eval % 2 ^ k
  | ctz a => R.ctz a.eval
  | drop a => a.eval ^^^ (2 ^ R.ctz a.eval % 2 ^ 64)
  | xor a b => a.eval ^^^ b.eval
  | mul a b => a.eval * b.eval % 2 ^ 64
  | shrv a b => a.eval / 2 ^ (b.eval % 64)
  | shlv a b => a.eval * 2 ^ (b.eval % 64) % 2 ^ 64
  | and a b => a.eval &&& b.eval
  | or a b => a.eval ||| b.eval
  | pop a => ((List.range 64).filter (a.eval.testBit ·)).length
  | text k i => word m i.eval k

def Cnd.holds : Cnd → Prop
  | eq a b => a.eval m l = b.eval m l
  | lt a b => a.eval m l < b.eval m l
  | and a b => a.holds ∧ b.holds
  | or a b => a.holds ∨ b.holds
  | not a => ¬ a.holds

instance Cnd.dec : (c : Cnd) → Decidable (c.holds m l)
  | eq _ _ | lt _ _ => by unfold Cnd.holds; infer_instance
  | and a b => have := a.dec; have := b.dec; by unfold Cnd.holds; infer_instance
  | or a b => have := a.dec; have := b.dec; by unfold Cnd.holds; infer_instance
  | not a => have := a.dec; by unfold Cnd.holds; infer_instance

end

def set (l : Loc) (x v : Nat) : Loc := fun y => if y = x then v else l y

def args (l : List Nat) : Loc := fun i => l.getD i 0

inductive Out
  | go (m : Mem) (l : Loc)
  | stop (m : Mem)
  | none

def Stmt.step (P : Fn → Stmt) (f : Stmt → Mem → Loc → Out) : Stmt → Mem → Loc → Out
  | skip, m, l => .go m l
  | refuse, m, _ => .stop m
  | set x e, m, l => .go m (R.set l x (e.eval m l))
  | store c i e, m, l => .go (wr m c (i.eval m l) (e.eval m l)) l
  | seq s t, m, l => match s.step P f m l with
    | .go m l => t.step P f m l
    | r => r
  | ite c s t, m, l => if c.holds m l then s.step P f m l else t.step P f m l
  | loop c s, m, l => if c.holds m l then
      match s.step P f m l with
      | .go m l => f (loop c s) m l
      | r => r
    else .go m l
  | call x g as, m, l => match f (P g) m (R.args (as.map (·.eval m l))) with
    | .go m' l' => .go m' (R.set l x (l' 0))
    | r => r

def Stmt.exec (P : Fn → Stmt) : Nat → Stmt → Mem → Loc → Out
  | 0 => fun _ _ _ => .none
  | n + 1 => Stmt.step P (Stmt.exec P n)

def Stmt.calls : Stmt → List Fn
  | call _ f _ => [f]
  | seq s t | ite _ s t => s.calls ++ t.calls
  | loop _ s => s.calls
  | _ => []

variable (P : Fn → Stmt) (I : Mem → Prop)

def wp (n : Nat) (s : Stmt) (Q : Mem → Loc → Prop) (m : Mem) (l : Loc) : Prop :=
  match s.exec P n m l with
  | .go m l => Q m l
  | .stop m => I m
  | .none => True

variable {P I} {n : Nat} {Q : Mem → Loc → Prop} {m : Mem} {l : Loc}

theorem wp_skip (h : Q m l) : wp P I n .skip Q m l := by cases n <;> simp_all [wp, Stmt.exec, Stmt.step]

theorem wp_refuse (h : I m) : wp P I n .refuse Q m l := by
  cases n <;> simp_all [wp, Stmt.exec, Stmt.step]

theorem wp_set {x e} (h : Q m (R.set l x (e.eval m l))) : wp P I n (.set x e) Q m l := by
  cases n <;> simp_all [wp, Stmt.exec, Stmt.step]

theorem wp_store {c i e} (h : Q (wr m c (i.eval m l) (e.eval m l)) l) :
    wp P I n (.store c i e) Q m l := by
  cases n <;> simp_all [wp, Stmt.exec, Stmt.step]

theorem wp_seq {s t : Stmt} (h : wp P I n s (wp P I n t Q) m l) : wp P I n (.seq s t) Q m l := by
  cases n with
  | zero => simp [wp, Stmt.exec]
  | succ n => simp only [wp, Stmt.exec, Stmt.step] at *; split at h <;> simp_all

theorem wp_ite {c : Cnd} {s t : Stmt} (h1 : c.holds m l → wp P I n s Q m l)
    (h2 : ¬ c.holds m l → wp P I n t Q m l) : wp P I n (.ite c s t) Q m l := by
  cases n with
  | zero => simp [wp, Stmt.exec]
  | succ n =>
    simp only [wp, Stmt.exec, Stmt.step] at *
    by_cases h : c.holds m l <;> simp_all

theorem wp_mono {s : Stmt} {Q' : Mem → Loc → Prop} (hs : wp P I n s Q' m l)
    (h : ∀ m l, Q' m l → Q m l) : wp P I n s Q m l := by
  unfold wp at *; split at hs <;> simp_all

theorem wp_loop {c : Cnd} {s : Stmt} (J : Mem → Loc → Prop) (h0 : J m l)
    (hs : ∀ k ≤ n, ∀ m l, J m l → c.holds m l → wp P I k s J m l)
    (hq : ∀ m l, J m l → ¬ c.holds m l → Q m l) : wp P I n (.loop c s) Q m l := by
  induction n generalizing m l with
  | zero => simp [wp, Stmt.exec]
  | succ n ih =>
    have ih := @ih
    simp only [wp, Stmt.exec, Stmt.step] at *
    by_cases h : c.holds m l
    · have h1 := hs (n + 1) (Nat.le_refl _) m l h0 h
      simp only [h, ite_true]
      simp only [Stmt.exec] at h1
      split at h1
      · next m' l' e => rw [e]; exact ih h1 fun k hk => hs k (by omega)
      · next e => rw [e]; exact h1
      · next e => rw [e]; trivial
    · simp only [h, ite_false]; exact hq m l h0 h

theorem wp_call {x : Nat} {f : Fn} {as : List Exp}
    (h : ∀ k < n, wp P I k (P f) (fun m' l' => Q m' (R.set l x (l' 0))) m (R.args (as.map (·.eval m l)))) :
    wp P I n (.call x f as) Q m l := by
  cases n with
  | zero => simp [wp, Stmt.exec]
  | succ n =>
    have h := h n (Nat.lt_succ_self n)
    simp only [wp, Stmt.exec, Stmt.step] at *
    split at h <;> simp_all

theorem rd_lt (m : Mem) (c : Col) (i : Nat) : rd m c i < c.size :=
  Nat.mod_lt _ (by cases c <;> decide)

theorem rd_wr_col {c c' : Col} (h : c' ≠ c) (m : Mem) (i v j : Nat) :
    rd (wr m c i v) c' j = rd m c' j := by simp [rd, wr, h]

theorem rd_wr_same (m : Mem) (c : Col) (i v : Nat) : rd (wr m c i v) c i = v % c.size := by
  simp [rd, wr]

theorem rd_wr_ne (m : Mem) (c : Col) {i j : Nat} (v : Nat) (h : j % 2 ^ 32 ≠ i % 2 ^ 32) :
    rd (wr m c i v) c j = rd m c j := by simp only [rd, wr, h, and_false, ite_false]

theorem ctz_spec {a : Nat} (h : a % 2 ^ 64 ≠ 0) :
    a.testBit (ctz a) ∧ ctz a < 64 ∧ ∀ j < ctz a, ¬ a.testBit j := by
  unfold ctz
  rcases hf : (List.range 64).find? (a.testBit ·) with _ | k
  · refine absurd (Nat.eq_of_testBit_eq fun j => ?_) h
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hj : j < 64
    · simpa [hj] using List.find?_eq_none.mp hf j (List.mem_range.mpr hj)
    · simp [hj]
  · obtain ⟨h1, as, bs, h2, h3⟩ := List.find?_eq_some_iff_append.mp hf
    have hk : k < 64 := List.mem_range.mp (h2 ▸ by simp)
    simp only [Option.getD_some]
    refine ⟨h1, hk, fun j hj => ?_⟩
    have e : as.length = k := by
      have hl : as.length < 64 := by
        have := congrArg List.length h2; simp at this; omega
      have := congrArg (·[as.length]?) h2
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at this
      rw [List.getElem?_range hl] at this
      exact Option.some.inj this
    have : j ∈ as := by
      have h4 : (as ++ k :: bs)[j]? = some j := by rw [← h2, List.getElem?_range (by omega)]
      rw [List.getElem?_append_left (by omega)] at h4
      exact List.mem_of_getElem? h4
    simpa using h3 j this

theorem drop_testBit {a : Nat} (h : a % 2 ^ 64 ≠ 0) (j : Nat) :
    (a ^^^ (2 ^ ctz a % 2 ^ 64)).testBit j ↔ a.testBit j ∧ j ≠ ctz a := by
  obtain ⟨h1, h2, -⟩ := ctz_spec h
  rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h2)]
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases e : ctz a = j
  · subst e; simp [h1]
  · simp [e, Ne.symm e]

theorem wp_top {s : Stmt} : wp P (fun _ => True) n s (fun _ _ => True) m l := by unfold wp; split <;> trivial

theorem wp_and {I' : Mem → Prop} {s : Stmt} {Q' : Mem → Loc → Prop} (h : wp P I n s Q m l) (h' : wp P I' n s Q' m l) :
    wp P I n s (fun m l => Q m l ∧ Q' m l) m l := by unfold wp at *; split at h <;> simp_all

/-- Every leaf of the statement passes `ok`, but for the parts that pass `F`. -/
def Stmt.all (ok : Stmt → Bool) (F : Stmt → Bool := fun _ => false) (s : Stmt) : Bool := (match s with
  | seq s t | ite _ s t => s.all ok F && t.all ok F
  | loop _ s => s.all ok F
  | s => ok s) || F s

theorem wp_all {J : Mem → Loc → Prop} {ok : Stmt → Bool} {F : Stmt → Bool} {s : Stmt}
    (hset : ∀ {x e m l}, ok (.set x e) → J m l → J m (R.set l x (e.eval m l)))
    (hstore : ∀ {c i e m l}, ok (.store c i e) → J m l → J (wr m c (i.eval m l) (e.eval m l)) l)
    (hcall : ∀ k ≤ n, ∀ {x f as m l}, f ∈ s.calls → ok (.call x f as) → J m l → wp P I k (.call x f as) J m l)
    (hI : ∀ {m l}, ok .refuse → J m l → I m) (h : s.all ok F) (hJ : J m l)
    (hF : ∀ t, F t = true → ∀ k ≤ n, ∀ {m l}, J m l → wp P I k t J m l := by exact fun _ h => (Bool.false_ne_true h).elim) : wp P I n s J m l := by
  suffices ∀ k ≤ n, ∀ m l, J m l → wp P I k s J m l from this n (Nat.le_refl n) m l hJ
  clear hJ
  induction s <;> (simp only [Stmt.all, Bool.or_eq_true] at h; rcases h with h | h) <;> try exact fun k hk _ _ => hF _ h k hk
  case skip => exact fun _ _ _ _ => wp_skip
  case refuse => exact fun _ _ _ _ j => wp_refuse (hI h j)
  case set => exact fun _ _ _ _ j => wp_set (hset h j)
  case store => exact fun _ _ _ _ j => wp_store (hstore h j)
  case call => exact fun k hk _ _ j => hcall k hk (.head _) h j
  case loop a => exact fun k hk m l j => wp_loop J j (fun i hi m l j _ => a hcall h i (Nat.le_trans hi hk) m l j) fun _ _ j _ => j
  all_goals
    rename_i a b
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    have a := a (fun k hk _ _ _ _ _ hf => hcall k hk (List.mem_append_left _ hf)) h1
    have b := b (fun k hk _ _ _ _ _ hf => hcall k hk (List.mem_append_right _ hf)) h2
  · exact fun k hk m l j => wp_seq (wp_mono (a k hk m l j) (b k hk))
  · exact fun k hk m l j => wp_ite (fun _ => a k hk m l j) fun _ => b k hk m l j

theorem wp_calls {J : Mem → Prop} {ok : Stmt → Bool} {F : Stmt → Bool} {S : List Fn} {s : Stmt}
    (hS : ∀ f ∈ S, (P f).all ok F = true ∧ ∀ g ∈ (P f).calls, g ∈ S)
    (hstore : ∀ {c i e m} {l : Loc}, ok (.store c i e) → J m → J (wr m c (i.eval m l) (e.eval m l)))
    (hI : ∀ {m}, J m → I m) (h : s.all ok F) (h' : ∀ g ∈ s.calls, g ∈ S) (hJ : J m)
    (hF : ∀ t, F t = true → ∀ k {m l}, J m → wp P I k t (fun m _ => J m) m l := by exact fun _ h => (Bool.false_ne_true h).elim) : wp P I n s (fun m _ => J m) m l := by
  induction n using Nat.strongRecOn generalizing s m l with
  | _ n ih =>
    exact wp_all (J := fun m _ => J m) (fun _ j => j) hstore
      (fun k hk _ f _ _ _ o _ j => wp_call fun i hi => ih i (Nat.lt_of_lt_of_le hi hk) (hS f (h' f o)).1 (hS f (h' f o)).2 j)
      (fun _ => hI) h hJ fun t ht k _ _ _ => hF t ht k

/-- Cells that no invariant speaks of between two operations: the loader and the search keep their own data there. -/
def scratch : List Col := [.tx, .z4, .z8]

/-- Every leaf writes to `cs` only and calls only `own` and `ops`; without `quits` none refuses. -/
def Stmt.acts (own ops : Fn → Bool) (cs : List Col) (quits : Bool) (s : Stmt) : Bool := s.all fun
  | .refuse => quits
  | .store c _ _ => cs.contains c
  | .call _ f _ => own f || ops f
  | _ => true

theorem wp_acts {J : Mem → Prop} {own ops : Fn → Bool} {cs : List Col} {quits : Bool} (h : ∀ f, own f = true → (P f).acts own ops cs quits = true)
    (hw : ∀ {c m} i v, c ∈ cs → J m → J (wr m c i v)) (ho : ∀ f, ops f = true → ∀ n m as, J m → wp P I n (P f) (fun m _ => J m) m (args as))
    (hI : quits = true → ∀ m, J m → I m) {s : Stmt} (hs : s.acts own ops cs quits = true) (hJ : J m) : wp P I n s (fun m _ => J m) m l := by
  induction n using Nat.strongRecOn generalizing s m l with
  | _ n ih =>
    refine wp_all (J := fun m _ => J m) (fun _ j => j) (fun o j => hw _ _ (by simpa using o) j) (fun k hk x f as m l _ o j => wp_call fun i hi => ?_)
      (fun o j => hI o _ j) hs hJ
    rcases Bool.or_eq_true_iff.mp o with o | o
    · exact ih i (Nat.lt_of_lt_of_le hi hk) (h f o) j
    · exact ho f o i m _ j

def Out.mem : Out → Option Mem
  | .go m _ | .stop m => some m
  | .none => .none

theorem wp_mem {J : Mem → Prop} {s : Stmt} : wp P J n s (fun m _ => J m) m l ↔ ∀ m' ∈ (s.exec P n m l).mem, J m' := by
  unfold wp; cases s.exec P n m l <;> simp [Out.mem]

def digits (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => digits f n + f n * (2 ^ 32) ^ n

theorem digits_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i < n, f i = g i) : digits f n = digits g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [digits, digits, ih fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

end Soulgem.R
