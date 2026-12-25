module

public import Soulgem.Statement.TrueLine
public import Soulgem.Theory.Truth.Words
public import Std.Data.String.ToNat

/-! How a sentence is written in a `TRUE` line, and the complete lines of an output. -/

@[expose] public section

namespace Soulgem

theorem Ty.words_inj (a b : Ty) {r s : List Word} (h : a.words ++ r = b.words ++ s) :
    a = b ∧ r = s := by
  induction a generalizing b r s with
  | prop | nat => cases b <;> simp_all [words, word]
  | fn a₁ a₂ h1 h2 =>
    cases b with
    | prop | nat => simp [words, word] at h
    | fn b₁ b₂ =>
      simp only [words, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      replace h := h1 _ h
      obtain ⟨rfl, h⟩ := h
      simp only [List.cons.injEq, true_and] at h
      replace h := h2 _ h
      obtain ⟨rfl, h⟩ := h
      simpa using h

theorem varWord_inj {i j : Nat} (h : varWord i = varWord j) : i = j := by
  simp only [varWord, List.cons.injEq, true_and] at h
  exact Nat.repr_injective (String.toList_injective h)

theorem Var.index_lt {Γ : List Ty} {a : Ty} (v : Var Γ a) : v.index < Γ.length := by
  induction v <;> simp_all [Var.index]

theorem Var.index_inj {Γ : List Ty} {a b : Ty} (v : Var Γ a) (w : Var Γ b)
    (h : v.index = w.index) : (⟨a, v⟩ : Σ a, Var Γ a) = ⟨b, w⟩ := by
  induction v with
  | here => cases w <;> simp_all [Var.index]
  | there v ih =>
    cases w with
    | here => simp [Var.index] at h
    | there w =>
      have := ih w (by simpa [Var.index] using h)
      cases this
      rfl

theorem digit_of_repr {n : Nat} {c : Char} (hc : c ∈ n.repr.toList) : c.isDigit := by
  rw [Nat.toList_repr] at hc
  exact Nat.isDigit_of_mem_toDigits (by omega) (by omega) hc

theorem Op.word_inj {a b : Ty} (o : Op a) (o' : Op b) (h : o.word = o'.word) : a = b ∧ HEq o o' := by
  cases o <;> cases o' <;> simp [word, Soulgem.word] at h <;> simp

theorem Ty.equals_ne (a : Ty) : a.equals ≠ word "$" ∧ a.equals ≠ word "->" := by
  cases a <;> simp [equals, word]

theorem Op.word_ne {a : Ty} (o : Op a) :
    o.word ≠ Soulgem.word "$" ∧ o.word ≠ Soulgem.word "->" ∧ ∀ b : Ty, o.word ≠ b.equals := by
  cases o <;> simp [word, Soulgem.word] <;> intro b <;> cases b <;> simp [Ty.equals, Soulgem.word]

namespace Tm

variable {Γ : List Ty} {a b : Ty}

theorem numeral_words (i : Bool) {k : Nat} : ∀ {a : Ty} (t : Tm Op Γ a), t.numeral = some k →
    a = .nat ∧ t.words i = [k.repr.toList]
  | _, .zero, h => by cases h; exact ⟨rfl, by simp [words, word, Nat.toList_repr]⟩
  | _, .succ n, h => by
    simp only [numeral, Option.map_eq_some_iff] at h
    obtain ⟨m, h, rfl⟩ := h
    exact ⟨rfl, by simp only [words, h]⟩

theorem numeral_inj {k : Nat} : ∀ {a b : Ty} (t : Tm Op Γ a) (u : Tm Op Γ b), t.numeral = some k →
    u.numeral = some k → (⟨a, t⟩ : Σ a, Tm Op Γ a) = ⟨b, u⟩
  | _, _, .zero, .zero, _, _ => rfl
  | _, _, .zero, .succ n, h, h' => by simp [numeral] at h h'; omega
  | _, _, .succ n, .zero, h, h' => by simp [numeral] at h h'; omega
  | _, _, .succ n, .succ m, h, h' => by
    simp only [numeral, Option.map_eq_some_iff] at h h'
    obtain ⟨k, h, rfl⟩ := h
    obtain ⟨k', h', e⟩ := h'
    cases numeral_inj n m h (by rw [h']; simpa using e)
    rfl

theorem no_number {w : Word} (h : (w.head?.any Char.isDigit) = Bool.false) (k : Nat) : w ≠ k.repr.toList := by
  rintro rfl
  cases e : k.repr.toList with
  | nil => simp [Nat.toList_repr] at e
  | cons c l =>
    have := digit_of_repr (n := k) (c := c) (e ▸ .head _)
    simp [e, this] at h

theorem words_head (t : Tm Op Γ a) (i : Bool) (h : t.numeral = none) :
    ∃ w l, t.words i = w :: l ∧ (∀ k : Nat, w ≠ k.repr.toList) ∧ (i = true →
      w ≠ word "fun" ∧ w ≠ word "forall" ∧ w ≠ word "exists" ∧ w ≠ word "succ" ∧ w ≠ word "rec") := by
  cases t with
  | zero => cases h
  | succ n =>
    have h : n.numeral = none := by simpa [numeral] using h
    simp only [words, h]
    exact ⟨_, _, rfl, no_number (by simp [word]), by simp [word]⟩
  | un o x => cases o <;> exact ⟨_, _, rfl, no_number (by simp [word, Op.word]), by simp [word, Op.word]⟩
  | var => exact ⟨_, _, rfl, no_number (by simp [varWord]), by simp [word, varWord]⟩
  | _ => cases i <;> exact ⟨_, _, rfl, no_number (by simp [word]), by simp [word]⟩

theorem numeral_or {i j : Bool} {t : Tm Op Γ a} {u : Tm Op Γ b} {r s : List Word}
    (h : t.words i ++ r = u.words j ++ s) :
    ((⟨a, t⟩ : Σ a, Tm Op Γ a) = ⟨b, u⟩ ∧ r = s) ∨ (t.numeral = none ∧ u.numeral = none) := by
  cases ht : t.numeral with
  | some k =>
    obtain ⟨-, h1⟩ := numeral_words i t ht
    cases hu : u.numeral with
    | some m =>
      obtain ⟨-, h2⟩ := numeral_words j u hu
      simp only [h1, h2, List.cons_append, List.nil_append, List.cons.injEq] at h
      cases Nat.repr_injective (String.toList_injective h.1)
      exact .inl ⟨numeral_inj t u ht hu, h.2⟩
    | none =>
      obtain ⟨w, l, h2, h3, -⟩ := words_head u j hu
      simp only [h1, h2, List.cons_append, List.nil_append, List.cons.injEq] at h
      exact absurd h.1.symm (h3 _)
  | none =>
    cases hu : u.numeral with
    | some m =>
      obtain ⟨-, h2⟩ := numeral_words j u hu
      obtain ⟨w, l, h1, h3, -⟩ := words_head t i ht
      simp only [h1, h2, List.cons_append, List.nil_append, List.cons.injEq] at h
      exact absurd h.1 (h3 _)
    | none => exact .inr ⟨rfl, rfl⟩

theorem words_operand (t : Tm Op Γ a) {w : Word} {l r : List Word}
    (hw : w = word "fun" ∨ w = word "forall" ∨ w = word "exists" ∨ w = word "succ" ∨ w = word "rec") :
    t.words true ++ l ≠ w :: r := by
  cases h : t.numeral with
  | none =>
    obtain ⟨v, m, h1, -, h2⟩ := words_head t true h
    obtain ⟨h2, h3, h4, h5, h6⟩ := h2 rfl
    rw [h1, List.cons_append]
    intro e
    cases (List.cons.inj e).1
    rcases hw with h | h | h | h | h <;> contradiction
  | some k =>
    rw [(numeral_words true t h).2]
    intro e
    have := (List.cons.inj e).1
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> exact no_number (by simp [word]) _ this.symm

theorem words_inj {Γ : List Ty} {a : Ty} (t : Tm Op Γ a) : ∀ (i : Bool) {b : Ty} (u : Tm Op Γ b)
    {r s : List Word}, t.words i ++ r = u.words i ++ s →
    (⟨a, t⟩ : Σ a, Tm Op Γ a) = ⟨b, u⟩ ∧ r = s := by
  induction t with
  | @var Γ a v =>
    intro i b u r s h
    rcases numeral_or h with h' | ⟨-, hu⟩
    · exact h'
    cases u with
    | var w =>
      simp only [words, List.cons_append, List.nil_append, List.cons.injEq] at h
      have h1 := varWord_inj h.1
      have := v.index_lt; have := w.index_lt
      cases Var.index_inj v w (by omega)
      exact ⟨rfl, h.2⟩
    | zero => cases hu
    | succ n =>
      have hu : n.numeral = none := by simpa [numeral] using hu
      simp [words, word, varWord, hu] at h
    | un o x => cases o <;> simp [words, word, varWord, Op.word] at h
    | _ => cases i <;> simp [words, word, varWord, bracket] at h
  | app f x hf hx | eq f x hf hx | imp f x hf hx | bin o f x hf hx =>
    intro i b u r s h
    rcases numeral_or h with h' | ⟨-, hu⟩
    · exact h'
    cases u with
    | app g y | eq g y | imp g y | bin o' g y =>
      simp only [words, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      replace h := hf true g h
      obtain ⟨h1, h⟩ := h
      cases h1
      all_goals
        rw [List.cons.injEq] at h
        obtain ⟨h0, h⟩ := h
        first
          | (replace h := hx true y h
             obtain ⟨h1, h⟩ := h
             cases h1
             exact ⟨rfl, by simpa using h⟩)
          | (replace h := hx true y h
             obtain ⟨h1, h⟩ := h
             cases h1
             obtain ⟨h3, h2⟩ := Op.word_inj _ _ h0
             cases h3
             cases h2
             exact ⟨rfl, by simpa using h⟩)
          | (simp [word] at h0; done)
          | exact absurd h0 (Ty.equals_ne _).1
          | exact absurd h0.symm (Ty.equals_ne _).1
          | exact absurd h0 (Ty.equals_ne _).2
          | exact absurd h0.symm (Ty.equals_ne _).2
          | exact absurd h0 (Op.word_ne _).1
          | exact absurd h0.symm (Op.word_ne _).1
          | exact absurd h0 (Op.word_ne _).2.1
          | exact absurd h0.symm (Op.word_ne _).2.1
          | exact absurd h0 ((Op.word_ne _).2.2 _)
          | exact absurd h0.symm ((Op.word_ne _).2.2 _)
    | zero => cases hu
    | succ n =>
      have hu : n.numeral = none := by simpa [numeral] using hu
      simp only [words, hu, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      exact absurd h (words_operand _ (by simp))
    | natRec =>
      simp only [words, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      exact absurd h (words_operand _ (by simp))
    | lam | all | ex =>
      cases i with
      | false => simp [words, word, bracket] at h
      | true =>
        simp only [words, bracket, ite_true, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
        exact absurd h (words_operand _ (by simp))
    | un o x => cases o <;> simp [words, word, Op.word] at h
    | _ => simp [words, word, varWord] at h
  | zero => intro i b u r s h; exact (numeral_or h).resolve_right fun h => by cases h.1
  | false =>
    intro i b u r s h
    rcases numeral_or h with h' | ⟨-, hu⟩
    · exact h'
    cases u with
    | false => simp_all [words]
    | zero => cases hu
    | succ n =>
      have hu : n.numeral = none := by simpa [numeral] using hu
      simp [words, word, hu] at h
    | un o x => cases o <;> simp [words, word, Op.word] at h
    | _ => cases i <;> simp [words, word, varWord, bracket] at h
  | not t ih =>
    intro i b u r s h
    rcases numeral_or h with h' | ⟨-, hu⟩
    · exact h'
    cases u with
    | not u =>
      simp only [words, List.cons_append, List.cons.injEq, true_and] at h
      replace h := ih true u h
      obtain ⟨h1, h⟩ := h
      cases h1
      exact ⟨rfl, h⟩
    | zero => cases hu
    | succ n =>
      have hu : n.numeral = none := by simpa [numeral] using hu
      simp [words, word, hu] at h
    | un o x => cases o <;> simp [words, word, Op.word] at h
    | _ => cases i <;> simp [words, word, varWord, bracket] at h
  | un o t ih =>
    intro i b u r s h
    rcases numeral_or h with h' | ⟨-, hu⟩
    · exact h'
    cases u with
    | un o' u =>
      simp only [words, List.cons_append, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := Op.word_inj _ _ h.1
      cases h1
      cases h2
      replace h := ih true u h.2
      obtain ⟨h1, h⟩ := h
      cases h1
      exact ⟨rfl, h⟩
    | zero => cases hu
    | succ n =>
      have hu : n.numeral = none := by simpa [numeral] using hu
      cases o <;> simp [words, word, hu, Op.word] at h
    | _ => cases i <;> cases o <;> simp [words, word, varWord, bracket, Op.word] at h
  | succ t ih =>
    intro i b u r s h
    rcases numeral_or h with h' | ⟨ht, hu⟩
    · exact h'
    have ht : t.numeral = none := by simpa [numeral] using ht
    cases u with
    | succ n =>
      have hu : n.numeral = none := by simpa [numeral] using hu
      simp only [words, ht, hu, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      replace h := ih true n h
      obtain ⟨h1, h⟩ := h
      cases h1
      exact ⟨rfl, by simpa using h⟩
    | zero => cases hu
    | app | eq | imp | bin =>
      simp only [words, ht, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      exact absurd h.symm (words_operand _ (by simp))
    | un o x => cases o <;> simp [words, word, Op.word, ht] at h
    | _ => cases i <;> simp [words, word, varWord, bracket, ht] at h
  | natRec z k n hz hk hn =>
    intro i b u r s h
    rcases numeral_or h with h' | ⟨-, hu⟩
    · exact h'
    cases u with
    | natRec z' k' n' =>
      simp only [words, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      replace h := hz true z' h
      obtain ⟨h1, h⟩ := h
      cases h1
      replace h := hk true k' h
      obtain ⟨h1, h⟩ := h
      cases h1
      replace h := hn true n' h
      obtain ⟨h1, h⟩ := h
      cases h1
      exact ⟨rfl, by simpa using h⟩
    | succ n =>
      have hu : n.numeral = none := by simpa [numeral] using hu
      simp [words, word, hu] at h
    | zero => cases hu
    | app | eq | imp | bin =>
      simp only [words, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      exact absurd h.symm (words_operand _ (by simp))
    | un o x => cases o <;> simp [words, word, Op.word] at h
    | _ => cases i <;> simp [words, word, varWord, bracket] at h
  | lam t ih | all a t ih | ex a t ih =>
    intro i b u r s h
    rcases numeral_or h with h' | ⟨-, hu⟩
    · exact h'
    cases u with
    | lam u | all b u | ex b u =>
      cases i <;> first
        | (simp only [words, bracket, ite_true, reduceIte, Bool.false_eq_true, List.cons_append,
             List.append_assoc, List.cons.injEq, true_and] at h
           replace h := Ty.words_inj _ _ h
           obtain ⟨rfl, h⟩ := h
           simp only [List.cons.injEq, true_and] at h
           replace h := ih Bool.false u h
           obtain ⟨h1, h⟩ := h
           cases h1
           exact ⟨rfl, by simpa using h⟩)
        | simp [words, word, bracket] at h
    | zero => cases hu
    | succ n =>
      have hu : n.numeral = none := by simpa [numeral] using hu
      cases i <;> simp [words, word, bracket, hu] at h
    | app | eq | imp | bin =>
      cases i with
      | false => simp [words, word, bracket] at h
      | true =>
        simp only [words, bracket, ite_true, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
        exact absurd h.symm (words_operand _ (by simp))
    | un o x => cases i <;> cases o <;> simp [words, word, bracket, Op.word] at h
    | _ => cases i <;> simp [words, word, varWord, bracket] at h

end Tm

theorem space_split : ∀ (a b r s : Word), ' ' ∉ a → ' ' ∉ b → a ++ ' ' :: r = b ++ ' ' :: s →
    a = b ∧ r = s := by
  intro a
  induction a with
  | nil =>
    intro b r s _ hb h
    cases b with
    | nil => simpa using h
    | cons c b => simp at h hb; exact absurd h.1 hb.1
  | cons c a ih =>
    intro b r s ha hb h
    cases b with
    | nil => simp at h ha; exact absurd h.1.symm ha.1
    | cons d b =>
      simp only [List.cons_append, List.cons.injEq] at h
      have := ih b r s (fun h' => ha (.tail _ h')) (fun h' => hb (.tail _ h')) h.2
      simp [h.1, this]

theorem spaced_inj {l m : List Word} (hl : ∀ w ∈ l, ' ' ∉ w) (hm : ∀ w ∈ m, ' ' ∉ w)
    (h : spaced l = spaced m) : l = m := by
  induction l generalizing m with
  | nil => cases m <;> simp_all [spaced]
  | cons a l ih =>
    cases m with
    | nil => simp [spaced] at h
    | cons b m =>
      simp only [spaced, List.flatMap_cons, List.append_assoc, List.singleton_append] at h
      replace h := space_split a b _ _ (hl a (.head _)) (hm b (.head _)) h
      obtain ⟨rfl, h⟩ := h
      rw [ih (fun w hw => hl w (.tail _ hw)) (fun w hw => hm w (.tail _ hw)) h]

def plain (c : Char) : Bool := 33 ≤ c.toNat && c.toNat < 127 && c.toNat != 59

theorem plain_word {s : String} (h : (word s).all plain = true) : ∀ c ∈ word s, plain c :=
  List.all_eq_true.mp h

theorem digits_plain (n : Nat) : ∀ c ∈ n.repr.toList, plain c := by
  intro c hc
  have h := digit_of_repr hc
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : 48 ≤ c.toNat := h.1
  have h2 : c.toNat ≤ 57 := h.2
  simp [plain]; omega

theorem Op.word_plain {a : Ty} (o : Op a) : ∀ x ∈ o.word, plain x := by
  cases o <;> exact plain_word (by simp [Soulgem.word, plain])

theorem bracket_plain (i : Bool) {ws : List Word} (h : ∀ w ∈ ws, ∀ c ∈ w, plain c) :
    ∀ w ∈ bracket i ws, ∀ c ∈ w, plain c := by
  cases i with
  | false => exact h
  | true =>
    simp only [bracket, ite_true, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    rintro w (rfl | h' | rfl)
    · exact plain_word (by simp [word, plain])
    · exact h w h'
    · exact plain_word (by simp [word, plain])

theorem Ty.words_plain (a : Ty) : ∀ w ∈ a.words, ∀ c ∈ w, plain c := by
  induction a with
  | prop | nat => simp only [words, List.mem_singleton, forall_eq]; exact plain_word (by simp [word, plain])
  | fn a b ha hb =>
    simp only [words, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    rintro w (rfl | h | rfl | h | rfl)
    · exact plain_word (by simp [word, plain])
    · exact ha w h
    · exact plain_word (by simp [word, plain])
    · exact hb w h
    · exact plain_word (by simp [word, plain])

theorem varWord_plain (n : Nat) : ∀ c ∈ varWord n, plain c := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | h
  · simp [plain]
  · exact digits_plain n c h

theorem Tm.words_plain {Γ : List Ty} {a : Ty} (t : Tm Op Γ a) :
    ∀ i, ∀ w ∈ t.words i, ∀ c ∈ w, plain c := by
  have text (s : String) (h : (word s).all plain = true := by simp [word, plain]) :
      ∀ c ∈ word s, plain c := plain_word h
  have one {w : Word} {ws : List Word} (h1 : ∀ c ∈ w, plain c) (h2 : ∀ w ∈ ws, ∀ c ∈ w, plain c) :
      ∀ v ∈ w :: ws, ∀ c ∈ v, plain c := List.forall_mem_cons.mpr ⟨h1, h2⟩
  have more {us ws : List Word} (h1 : ∀ w ∈ us, ∀ c ∈ w, plain c) (h2 : ∀ w ∈ ws, ∀ c ∈ w, plain c) :
      ∀ v ∈ us ++ ws, ∀ c ∈ v, plain c := List.forall_mem_append.mpr ⟨h1, h2⟩
  have stop : ∀ v ∈ ([] : List Word), ∀ c ∈ v, plain c := by simp
  induction t with
  | var v => exact fun i => one (varWord_plain _) stop
  | zero => exact fun i => one (text "0") stop
  | false => exact fun i => one (text "False") stop
  | succ t ih =>
    intro i
    simp only [words]
    split
    · exact one (digits_plain _) stop
    · exact one (text "(") (one (text "succ") (more (ih true) (one (text ")") stop)))
  | natRec z s n hz hs hn =>
    exact fun i => one (text "(") (one (text "rec")
      (more (hz true) (more (hs true) (more (hn true) (one (text ")") stop)))))
  | app f x hf hx =>
    exact fun i => one (text "(") (more (hf true) (one (text "$") (more (hx true) (one (text ")") stop))))
  | imp f x hf hx =>
    exact fun i => one (text "(") (more (hf true) (one (text "->") (more (hx true) (one (text ")") stop))))
  | @eq _ a f x hf hx =>
    exact fun i => one (text "(") (more (hf true)
      (one (by cases a <;> exact plain_word (by simp [word, plain])) (more (hx true) (one (text ")") stop))))
  | bin o f x hf hx =>
    exact fun i => one (text "(") (more (hf true) (one o.word_plain (more (hx true) (one (text ")") stop))))
  | un o x hx => exact fun i => one o.word_plain (hx true)
  | not p hp => exact fun i => one (text "not") (hp true)
  | lam t ih =>
    exact fun i => bracket_plain i (one (text "fun") (one (varWord_plain _) (one (text ":")
      (more (Ty.words_plain _) (one (text "=>") (ih Bool.false))))))
  | all a t ih =>
    exact fun i => bracket_plain i (one (text "forall") (one (varWord_plain _) (one (text ":")
      (more (Ty.words_plain _) (one (text ",") (ih Bool.false))))))
  | ex a t ih =>
    exact fun i => bracket_plain i (one (text "exists") (one (varWord_plain _) (one (text ":")
      (more (Ty.words_plain _) (one (text ",") (ih Bool.false))))))

theorem bytes_inj : ∀ {l m : Word}, (∀ c ∈ l, c.toNat < 256) → (∀ c ∈ m, c.toNat < 256) →
    l.map byte = m.map byte → l = m
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | c :: l, d :: m, hl, hm, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have h1 := congrArg UInt8.toNat h.1
    simp only [byte, UInt8.toNat_ofNat'] at h1
    rw [Nat.mod_eq_of_lt (hl c (.head _)), Nat.mod_eq_of_lt (hm d (.head _))] at h1
    rw [bytes_inj (fun c h => hl c (.tail _ h)) (fun c h => hm c (.tail _ h)) h.2,
      Char.ext (UInt32.toNat_inj.mp h1)]

theorem trueWords_plain (φ : Sentence) : ∀ w ∈ word "TRUE" :: φ.words false, ∀ c ∈ w, plain c := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | h
  · exact plain_word (by simp [word, plain])
  · exact Tm.words_plain φ _ w h

theorem trueText_ascii (φ : Sentence) : ∀ c ∈ trueText φ, 32 ≤ c.toNat ∧ c.toNat < 127 := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨w, hw, h⟩ := List.mem_flatMap.mp hc
    rcases List.mem_append.mp h with h | h
    · have := trueWords_plain φ w hw c h
      simp [plain] at this; omega
    · obtain rfl : c = ' ' := by simpa using h
      decide
  · obtain rfl : c = ';' := by simpa using hc
    decide

theorem trueText_whole {φ : Sentence} {p t : Word} (h : p ++ ';' :: t = trueText φ) : t = [] := by
  have hn : ';' ∉ spaced (word "TRUE" :: φ.words false) := fun h => by
    obtain ⟨w, hw, h⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp h with h | h
    · have := trueWords_plain φ w hw _ h
      revert this; decide
    · revert h; decide
  rcases List.append_eq_append_iff.mp h with ⟨w, h1, h2⟩ | ⟨w, h1, h2⟩
  · cases w with
    | nil => simpa using h2
    | cons c w =>
      obtain ⟨rfl, -⟩ := List.cons.inj h2
      exact absurd (h1 ▸ by simp) hn
  · cases w with
    | nil => simpa using h2.symm
    | cons c w => simp at h2

theorem trueLine_injective {φ ψ : Sentence} (h : trueLine φ = trueLine ψ) : φ = ψ := by
  have space : ∀ (χ : Sentence), ∀ w ∈ word "TRUE" :: χ.words false, ' ' ∉ w := fun χ w hw h => by
    have := trueWords_plain χ w hw _ h
    revert this; decide
  have h1 := spaced_inj (space φ) (space ψ) <| List.append_cancel_right
    (bytes_inj (fun c hc => by have := trueText_ascii φ c hc; omega)
      (fun c hc => by have := trueText_ascii ψ c hc; omega) h)
  simp only [List.cons.injEq, true_and] at h1
  cases (Tm.words_inj φ false ψ (r := .nil) (s := .nil) (by simpa using h1)).1
  rfl

def lineEnd : UInt8 := 10

def completeLines.go (line : List UInt8) : List UInt8 → List (List UInt8)
  | .nil => .nil
  | b :: out => if b = lineEnd then line.reverse :: go .nil out else go (b :: line) out

def completeLines (out : List UInt8) : List (List UInt8) := completeLines.go .nil out

def printLines (ls : List (List UInt8)) : List UInt8 := ls.flatMap fun l => l ++ [lineEnd]

theorem completeLines_go (l acc out : List UInt8) (h : lineEnd ∉ l) :
    completeLines.go acc (l ++ lineEnd :: out) = (acc.reverse ++ l) :: completeLines out := by
  induction l generalizing acc with
  | nil => simp [completeLines.go, completeLines]
  | cons b l ih =>
    have hb : b ≠ lineEnd := fun e => h (e ▸ .head _)
    simp [completeLines.go, hb, ih (b :: acc) fun h' => h (.tail _ h')]

theorem completeLines_tail : ∀ (tail acc : List UInt8), lineEnd ∉ tail →
    completeLines.go acc tail = .nil
  | .nil, _, _ => rfl
  | b :: tail, acc, ht => by
    have hb : b ≠ lineEnd := fun e => ht (e ▸ .head _)
    simp [completeLines.go, hb, completeLines_tail tail _ fun h' => ht (.tail _ h')]

theorem completeLines_printLines (ls : List (List UInt8)) (h : ∀ l ∈ ls, lineEnd ∉ l)
    (tail : List UInt8) (ht : lineEnd ∉ tail) : completeLines (printLines ls ++ tail) = ls := by
  induction ls with
  | nil => exact completeLines_tail tail .nil ht
  | cons l ls ih =>
    have h1 := completeLines_go l .nil (printLines ls ++ tail) (h l (.head _))
    rw [ih fun l hl => h l (.tail _ hl)] at h1
    simpa [completeLines, printLines] using h1

theorem completeLines_mono : ∀ (a b acc : List UInt8), ∀ l ∈ completeLines.go acc a,
    l ∈ completeLines.go acc (a ++ b)
  | .nil, _, _, _, h => by cases h
  | c :: a, b, acc, l, h => by
    simp only [List.cons_append, completeLines.go] at h ⊢
    split at h
    · next hc =>
      rw [ite_eq_left hc]
      rcases List.mem_cons.mp h with rfl | h
      · exact .head _
      · exact .tail _ (completeLines_mono a b _ l h)
    · next hc => rw [ite_eq_right hc]; exact completeLines_mono a b _ l h

theorem completeLines_prefix {ls : List (List UInt8)} (h : ∀ l ∈ ls, lineEnd ∉ l)
    {out : List UInt8} (hp : out <+: printLines ls) : ∀ l ∈ completeLines out, l ∈ ls := by
  obtain ⟨b, hb⟩ := hp
  intro l hl
  have h1 := completeLines_mono out b .nil l hl
  have h2 := completeLines_printLines ls h .nil (by simp)
  rw [List.append_nil] at h2
  rw [hb] at h1
  exact h2 ▸ h1

theorem trueLine_ends (φ : Sentence) : lineEnd ∉ trueLine φ := by
  intro h
  obtain ⟨c, hc, h⟩ := List.mem_map.mp h
  have h1 := trueText_ascii φ c hc
  have h2 := congrArg UInt8.toNat h
  simp only [byte, UInt8.toNat_ofNat'] at h2
  rw [Nat.mod_eq_of_lt (by omega)] at h2
  have h3 : lineEnd.toNat = 10 := rfl
  omega

theorem other_line {b : UInt8} {l : List UInt8} (h : b ≠ byte 'T') (φ : Sentence) :
    b :: l ≠ trueLine φ := by
  intro e
  simp only [trueLine, trueText, spaced, word, List.flatMap_cons] at e
  exact h (List.cons.inj e).1

end Soulgem
