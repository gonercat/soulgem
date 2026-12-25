import Soulgem.Machine.OneCrew

/-! From the rules of `Soulgem/Machine/OneCrew.lean` to every run of the program. -/

set_option autoImplicit false

namespace Soulgem.X86.One
open Cpu (Kernel After)

section
variable (img : Bytes) (e : Elf) (S : Int64 → Prop) (R : Run → Prop) (D : Nat → List ReadEv → Prop)

structure Among (s n : Nat) (k : Cpu.Kernel) (ts : List Kid) (g : Heard) (q : Proc) : Prop where
  reported : k.reported = [] ∧ q.reported = []
  whole : k.failed = false ∧ torn ∉ q.guards
  reads : ∃ l, k.reads = q.reads ++ l ∧ ∀ r, r ∈ l ↔ ∃ t ∈ ts, r ∈ t.q.reads
  pipe : g.pipe = k.pipe.map fun P => (P.one, P.other)
  said : (g.said = 0 → s = 0) ∧ s ≤ 1 ∧ (g.said = 1 → ∃ P, k.pipe = some P ∧ 1 ≤ P.left)
  heard : ∀ b ∈ g.heard, ∃ P, k.pipe = some P ∧ b ∈ P.given
  dead : ∀ p x, k.procs[0]? = some p → p.ended = some x → x ≠ .code 0
  ok : ∀ p, k.Runs 0 p → As p q ∧ Boss img e S R D n ts.length g q

structure Alone (E : Ends) (n : Nat) (k : Cpu.Kernel) (ts : List Kid) (q : Proc) : Prop where
  run : E.run = R
  told : ∀ t ∈ ts, t.told = true
  pipe : k.pipe = none ∨ ∃ P, k.pipe = some P ∧ 2 ≤ P.one ∧ 2 ≤ P.other
  hand : ∀ q, E.hand q → ts = [] ∧ k.pipe = none ∧ (Before img e S R).hand q
  good : R k.run
  ok : ∀ p, k.Runs 0 p → As p q ∧ Safe img e S E n q ∧ k.reads = q.reads ∧ k.reported = q.reported ∧ (k.failed = true → torn ∈ q.guards)

def Holds (n : Nat) (k : Cpu.Kernel) : Prop :=
  ∃ D w s ts, Kids img e S D w s n k ts ∧ ((∃ g q, Among img e S R D s n k ts g q) ∨ ∃ E q, Alone img e S R E n k ts q)

end

variable {img : Bytes} {e : Elf} {S : Int64 → Prop} {R : Run → Prop} {D : Nat → List ReadEv → Prop} {k k' : Cpu.Kernel} {ts ts' : List Kid} {w s s' n i j : Nat}
  {p p' : Cpu.Proc} {q q' : Proc} {a : Cpu.After} {g : Heard} {E : Ends}

theorem head_same (h : ∃ p, k'.procs = k.procs.set (j + 1) p) : k'.procs[0]? = k.procs[0]? := by
  obtain ⟨p, h⟩ := h
  rw [h, List.getElem?_set, ite_eq_right (by omega)]

theorem mem_set {t t' : Kid} (ht : ts[j]? = some t) (u : Kid) (r : ReadEv) (h : u ∈ ts) (hr : r ∈ u.q.reads) (hm : ∀ r ∈ t.q.reads, r ∈ t'.q.reads) :
    ∃ u ∈ ts.set j t', r ∈ u.q.reads := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
  have hj : j < ts.length := (List.getElem?_eq_some_iff.1 ht).1
  by_cases hij : j = i
  · subst hij
    cases hi.symm.trans ht
    exact ⟨t', List.mem_iff_getElem?.2 ⟨j, by rw [List.getElem?_set, ite_eq_left rfl, ite_eq_left hj]⟩, hm r hr⟩
  · exact ⟨u, List.mem_iff_getElem?.2 ⟨i, by rw [List.getElem?_set, ite_eq_right hij]; exact hi⟩, hr⟩

theorem of_mem_set {t' u : Kid} (h : u ∈ ts.set j t') : u = t' ∨ u ∈ ts := (List.mem_or_eq_of_mem_set h).symm

theorem Among.moved {t t' : Kid} (h : Among img e S R D s (n + 2) k ts g q) (ht : ts[j]? = some t) (hm : Moved k k' ts ts' j t t') :
    Among img e S R D s n k' ts' g q := by
  obtain ⟨hp, h1, ⟨new, h2, h3, _⟩, _, rfl, h6, h7⟩ := hm
  have h0 := head_same hp
  obtain ⟨l, l1, l2⟩ := h.reads
  refine ⟨⟨h1.1.trans h.reported.1, h.reported.2⟩, ⟨h1.2.trans h.whole.1, h.whole.2⟩, ⟨l ++ new, by rw [h2, l1, List.append_assoc], fun r => ⟨fun hr => ?_, fun ⟨u, hu, hr⟩ => ?_⟩⟩, ?_, ⟨h.said.1, h.said.2.1, fun hs => ?_⟩,
    fun b hb => ?_, fun p x hp hx => h.dead p x (h0 ▸ hp) hx, fun p hp => ?_⟩
  · rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨u, hu, hr⟩ := (l2 r).1 hr
      exact mem_set ht u r hu hr fun r hr => by rw [h3]; exact List.mem_append_left _ hr
    · have hj : j < ts.length := (List.getElem?_eq_some_iff.1 ht).1
      exact ⟨t', List.mem_iff_getElem?.2 ⟨j, by rw [List.getElem?_set, ite_eq_left rfl, ite_eq_left hj]⟩, by rw [h3]; exact List.mem_append_right _ hr⟩
  · rcases of_mem_set hu with rfl | hu
    · rw [h3] at hr
      rcases List.mem_append.1 hr with hr | hr
      · exact List.mem_append_left _ ((l2 r).2 ⟨t, List.mem_iff_getElem?.2 ⟨j, ht⟩, hr⟩)
      · exact List.mem_append_right _ hr
    · exact List.mem_append_left _ ((l2 r).2 ⟨u, hu, hr⟩)
  · rw [h.pipe]
    cases hP : k.pipe with
    | none => rw [h7 hP]
    | some P => obtain ⟨P', a1, a2, a3, _⟩ := h6 P hP; rw [a1]; simp only [Option.map_some, a2, a3]
  · obtain ⟨P, hP, h8⟩ := h.said.2.2 hs
    obtain ⟨P', a1, _, _, a4, _⟩ := h6 P hP
    exact ⟨P', a1, by omega⟩
  · obtain ⟨P, hP, h8⟩ := h.heard b hb
    obtain ⟨P', a1, _, _, _, a5⟩ := h6 P hP
    exact ⟨P', a1, a5 h8⟩
  · have := h.ok p ⟨h0 ▸ hp.1, hp.2⟩
    rw [List.length_set]
    exact ⟨this.1, this.2.mono (by omega)⟩

theorem Alone.moved {t t' : Kid} (h : Alone img e S R E (n + 2) k ts q) (ht : ts[j]? = some t) (hm : Moved k k' ts ts' j t t') : Alone img e S R E n k' ts' q := by
  obtain ⟨hp, h1, ⟨new, h2, h3, h4⟩, h5, rfl, h6, h7⟩ := hm
  have h0 := head_same hp
  have hd := h.told t (List.mem_iff_getElem?.2 ⟨j, ht⟩)
  obtain rfl := h4 hd
  rw [List.append_nil] at h2
  refine ⟨h.run, fun u hu => ?_, ?_, fun q hq => ?_, ?_, fun p hp => ?_⟩
  · rcases of_mem_set hu with rfl | hu
    · exact h5 hd
    · exact h.told u hu
  · rcases h.pipe with hP | ⟨P, hP, a, b⟩
    · exact .inl (h7 hP)
    · obtain ⟨P', a1, a2, a3, _⟩ := h6 P hP
      exact .inr ⟨P', a1, by omega, by omega⟩
  · have := (h.hand q hq).1; subst this; simp at ht
  · have := h.good
    unfold Cpu.Kernel.run at this ⊢
    rw [h0, h1.1, h2]; exact this
  · have := h.ok p ⟨h0 ▸ hp.1, hp.2⟩
    exact ⟨this.1, this.2.1.mono (by omega), h2.trans this.2.2.1, h1.1.trans this.2.2.2.1, fun h => this.2.2.2.2 (h1.2 ▸ h)⟩

theorem Kids.first (h : Kids img e S D w s (n + 2) k ts) (hp : k'.procs = k.procs.set 0 p') (h1 : ts = [] ∨ ∃ P, k'.pipe = some P ∧ 2 ≤ P.one ∧ 2 ≤ P.other ∧ P.other = w)
    (h2 : ∀ P, k'.pipe = some P → P.given.length ≤ ts.countP Kid.told + s' ∧
      ∀ b ∈ P.given, b.toNat = 255 ∨ b.toNat = 254 ∨ ∃ t, ts[b.toNat]? = some t ∧ t.told = true ∧ D b.toNat t.q.reads) : Kids img e S D w s' n k' ts :=
  ⟨by rw [hp, List.length_set]; exact h.len, h.few, h1, fun j t p ht hr => by
    rcases runs_set hp hr with ⟨h, _⟩ | ⟨_, hr⟩
    · exact absurd h (Nat.succ_ne_zero _)
    · have := h.ok j t p ht hr; exact ⟨this.1, this.2.mono (by omega)⟩, h2⟩

theorem Kids.first' (h : Kids img e S D w s (n + 2) k ts) (hp : k'.procs = k.procs.set 0 p') (h1 : k'.pipe = k.pipe) : Kids img e S D w s n k' ts :=
  h.first hp (by rw [h1]; exact h.pipe) (by rw [h1]; exact h.given)

theorem Kids.empty (h : Kids img e S D w s n k []) (D' : Nat → List ReadEv → Prop) (w' : Nat) (hp : k.pipe = none) : Kids img e S D' w' 0 n k [] :=
  ⟨h.len, h.few, .inl rfl, fun _ _ _ h => by simp at h, fun P h => by rw [hp] at h; cases h⟩

theorem Kids.wire (h : Kids img e S D w s n k []) (w' : Nat) : Kids img e S D w' s n k [] :=
  ⟨h.len, h.few, .inl rfl, fun _ _ _ h => by simp at h, h.given⟩

theorem head_set (h : Kids img e S D w s n k ts) (hp : k'.procs = k.procs.set 0 p') : k'.procs[0]? = some p' := by
  rw [hp, List.getElem?_set, ite_eq_left rfl, ite_eq_left (by rw [h.len]; omega)]

theorem run_of (h : k.procs[0]? = some p) : k.run = ⟨k.reads, k.reported, p.ended.getD .killed⟩ := by
  unfold Cpu.Kernel.run; rw [h]; rfl

theorem alone_step (hR : ∀ rs x, x ≠ .code 0 → R ⟨rs, [], x⟩) (hk : Kids img e S D w s (n + 2) k ts) (h : Alone img e S R E (n + 2) k ts q) (hr : k.Runs 0 p)
    (hs : ∀ c, Step img e q c → c.All E.run (Safe img e S E (n + 1))) (ha : Cpu.Acts img e k 0 p a) :
    ∃ k', a.moment k 0 p = .live k' ∧ Holds img e S R n k' := by
  obtain ⟨hq, -, h1, h2, h3⟩ := h.ok p hr
  obtain ⟨c, hc, hx⟩ := plain_step hq (ends_low h.pipe (by decide)) (ends_low h.pipe (by decide)) (fun h => hs _ h) (fun _ => h3) ha
  have hc := hs c hc
  have hx := hx.resolve_right fun h => h.1 rfl
  cases c with
  | wild => exact hc.elim
  | ended x =>
    obtain ⟨out, rfl, a1, a2⟩ : ∃ out, a = .stop x.exit { k with reported := out } ∧ x.reads = q.reads ∧ x.reported = out := by
      rcases hx with ⟨a1, ⟨rfl, a2⟩ | ⟨-, -, rfl⟩⟩
      · exact ⟨k.reported, rfl, a1, a2.trans h2.symm⟩
      · exact ⟨_, rfl, a1, rfl⟩
    have h0 := head_set (k' := Cpu.Kernel.stop { k with reported := out } 0 p x.exit) hk rfl
    refine ⟨_, rfl, D, w, s, ts, hk.first' rfl rfl, .inr ⟨E, q, h.run, h.told, h.pipe, h.hand, ?_, fun p' hp' => ?_⟩⟩
    · rw [run_of h0]
      have : (⟨k.reads, out, x.exit⟩ : Run) = x := by rw [h1, ← a1, ← a2]
      show R ⟨k.reads, out, x.exit⟩
      rw [this, ← h.run]; exact hc
    · cases h0.symm.trans hp'.1; exact absurd hp'.2 nofun
  | live q' =>
    obtain ⟨p', new, out, f, rfl, a1, a2, a3, a4, a5, a6⟩ := hx
    have h0 := head_set (k' := { k with reads := k.reads ++ new, reported := k.reported ++ out, failed := f, procs := k.procs.set 0 p' }) hk rfl
    refine ⟨_, rfl, D, w, s, ts, hk.first' rfl rfl, .inr ⟨E, q', h.run, h.told, h.pipe, h.hand, ?_, fun p'' hp' => ?_⟩⟩
    · rw [run_of h0, a2, hr.2]
      show R ⟨k.reads ++ new, k.reported ++ out, .killed⟩
      rw [h1, h2, ← a3, ← a4]
      rcases hc with hc | hc
      · rw [(h.hand _ hc).2.2.1]; exact hR _ _ nofun
      · exact h.run ▸ hc.2.1
    · cases h0.symm.trans hp'.1
      exact ⟨a1, hc.mono (by omega), by rw [a3, ← h1], by rw [a4, ← h2], fun hf => a5.elim (fun e => a6 (h3 (e ▸ hf))) (·.2)⟩

theorem call_of (hq : As p q) (hf : fetch img e q.pc = some .syscall) (h : Cpu.Acts img e k i p a) : Cpu.Calls e k i p a := by
  have hf := (fetch_syscall (img := img) (e := e) ⟨q.data, q.pc⟩).1 hf
  rw [← hq.cpu] at hf
  cases h with
  | lost h => rw [hf] at h; cases h
  | next h => rw [hf] at h; cases h
  | fault h => rw [hf] at h; cases h
  | call _ h => exact h

theorem Among.on {pp : Option Cpu.Pipe} {g' : Heard} (hk : Kids img e S D w s (n + 2) k ts) (h : Among img e S R D s (n + 2) k ts g q) (hr : k.Runs 0 p)
    (h1 : As p' q') (h2 : p'.ended = p.ended) (h3 : q'.reads = q.reads) (h4 : q'.reported = q.reported ∧ (torn ∈ q'.guards → torn ∈ q.guards)) (h5 : g'.pipe = pp.map fun P => (P.one, P.other))
    (h6 : (g'.said = 0 → s' = 0) ∧ s' ≤ 1 ∧ (g'.said = 1 → ∃ P, pp = some P ∧ 1 ≤ P.left)) (h7 : ∀ b ∈ g'.heard, ∃ P, pp = some P ∧ b ∈ P.given)
    (h8 : Boss img e S R D (n + 1) ts.length g' q') : Among img e S R D s' n { k with pipe := pp, procs := k.procs.set 0 p' } ts g' q' := by
  have h0 := head_set (k' := { k with pipe := pp, procs := k.procs.set 0 p' }) hk rfl
  refine ⟨⟨h.reported.1, h4.1.trans h.reported.2⟩, ⟨h.whole.1, fun x => h.whole.2 (h4.2 x)⟩, by rw [h3]; exact h.reads, h5, h6, h7, fun p x hp hx => ?_, fun p hp => ?_⟩
  · cases h0.symm.trans hp; rw [h2, hr.2] at hx; cases hx
  · cases h0.symm.trans hp.1; exact ⟨h1, h8.mono (Nat.le_succ n)⟩

theorem Among.stop {x : Exit} (hk : Kids img e S D w s (n + 2) k ts) (h : Among img e S R D s (n + 2) k ts g q) (hx : x ≠ .code 0) : Holds img e S R n (k.stop 0 p x) := by
  have h0 := head_set (k' := k.stop 0 p x) hk rfl
  refine ⟨D, w, s, ts, hk.first' rfl rfl, .inl ⟨g, q, h.reported, h.whole, h.reads, h.pipe, h.said, h.heard, fun p x hp hx' => ?_, fun p hp => ?_⟩⟩
  · cases h0.symm.trans hp; cases hx'; exact hx
  · cases h0.symm.trans hp.1; exact absurd hp.2 nofun

theorem Kids.stay {pp : Option Cpu.Pipe} (hk : Kids img e S D w s (n + 2) k ts) (hp : pp = k.pipe) : Kids img e S D w s n { k with pipe := pp, procs := k.procs.set 0 p' } ts :=
  hk.first' rfl hp

theorem Among.go (hk : Kids img e S D w s (n + 2) k ts) (h : Among img e S R D s (n + 2) k ts g q) (h1 : ∀ i < ts.length, UInt8.ofNat i ∈ g.heard)
    (h2 : g.pipe = none ∨ g.High) (h3 : ∀ l, Parts D ts.length l → Safe img e S R (n + 2) { q with reads := q.reads ++ l }) (hr : k.Runs 0 p)
    (hR : ∀ rs x, x ≠ .code 0 → R ⟨rs, [], x⟩) : ∃ q', Alone img e S R ⟨R, fun _ => False⟩ (n + 2) k ts q' := by
  have hd : ∀ i < ts.length, ∃ t, ts[i]? = some t ∧ t.told = true ∧ D i t.q.reads := fun i hi => by
    have few := hk.few
    have hi' : (UInt8.ofNat i).toNat = i := by rw [UInt8.toNat_ofNat']; omega
    obtain ⟨P, hP, hb⟩ := h.heard _ (h1 i hi)
    rcases (hk.given P hP).2 _ hb with x | x | x
    · omega
    · omega
    · rwa [hi'] at x
  obtain ⟨l, l1, l2⟩ := h.reads
  refine ⟨{ q with reads := q.reads ++ l }, rfl, fun t ht => ?_, ?_, fun _ h => h.elim, ?_, fun p' hp' => ?_⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ht
    obtain ⟨t', a1, a2, _⟩ := hd i (List.getElem?_eq_some_iff.1 hi).1
    cases hi.symm.trans a1; exact a2
  · rw [h.pipe] at h2
    cases hP : k.pipe with
    | none => exact .inl rfl
    | some P =>
      rcases h2 with h2 | ⟨r, w, h2, h3, h4⟩
      · rw [hP] at h2; cases h2
      · rw [h.pipe, hP] at h2; cases h2; exact .inr ⟨P, rfl, h3, h4⟩
  · rw [run_of hr.1, h.reported.1, hr.2]; exact hR _ _ nofun
  · have hq := (h.ok p' hp').1
    refine ⟨⟨hq.cpu, hq.guards⟩, h3 l ⟨fun i => (ts[i]?).elim [] (·.q.reads), fun r => ?_, fun i hi => ?_⟩, l1, h.reported.1.trans h.reported.2.symm, fun x => absurd (h.whole.1.symm.trans x) nofun⟩
    · rw [l2]
      constructor
      · rintro ⟨t, ht, hr⟩
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ht
        exact ⟨i, (List.getElem?_eq_some_iff.1 hi).1, by dsimp only; rw [hi]; exact hr⟩
      · rintro ⟨i, hi, hr⟩
        obtain ⟨t, a1, _⟩ := hd i hi
        dsimp only at hr
        rw [a1] at hr
        exact ⟨t, List.mem_iff_getElem?.2 ⟨i, a1⟩, hr⟩
    · obtain ⟨t, a1, _, a2⟩ := hd i hi
      dsimp only; rw [a1]; exact a2

theorem crew_step (hR : ∀ rs x, x ≠ .code 0 → R ⟨rs, [], x⟩) (hk : Kids img e S D w s (n + 2) k ts) (h : Among img e S R D s (n + 2) k ts g q) (hr : k.Runs 0 p)
    (ha : Cpu.Acts img e k 0 p a) : ∃ k', a.moment k 0 p = .live k' ∧ Holds img e S R n k' := by
  obtain ⟨hq, hb⟩ := h.ok p hr
  have rax : (own ⟨q.data, q.pc⟩).rax.toNat = q.data.regs.rax.toNat := rfl
  have rdi : (own ⟨q.data, q.pc⟩).rdi.toNat = q.data.regs.rdi.toNat := rfl
  have hends : ∀ {r w}, g.pipe = some (r, w) → ∃ P, k.pipe = some P ∧ P.one = r ∧ P.other = w ∧ k.ends r = some P ∧ k.ends w = some P := fun {r w} hg => by
    rw [h.pipe] at hg
    cases hP : k.pipe with
    | none => rw [hP] at hg; cases hg
    | some P =>
      rw [hP] at hg; cases hg
      refine ⟨P, rfl, rfl, rfl, ?_, ?_⟩ <;> unfold Cpu.Kernel.ends <;> rw [hP, Option.filter_some, ite_eq_left (by simp)]
  have same : ∀ {q'} {s' : Cpu.State}, As { p with cpu := s' } q' → q'.reads = q.reads → (q'.reported = q.reported ∧ (torn ∈ q'.guards → torn ∈ q.guards)) → Boss img e S R D (n + 1) ts.length g q' →
      Holds img e S R n { k with procs := k.procs.set 0 { p with cpu := s' } } := fun h1 h2 h3 h4 =>
    ⟨D, w, s, ts, hk.first' rfl rfl, .inl ⟨g, _, h.on hk hr h1 rfl h2 h3 h.pipe h.said h.heard h4⟩⟩
  have calls := fun hf => call_of (img := img) (e := e) hq hf ha
  unfold Cpu.Calls at calls
  dsimp only at calls
  rw [hq.cpu, rax, rdi] at calls
  generalize hm : ts.length = m at hb
  generalize hn : n + 2 = n' at hb
  cases hb with
  | zero => cases hn
  | go h1 h2 h3 h4 =>
    cases hn; subst hm
    obtain ⟨q', h'⟩ := h.go hk h1 h2 h4 hr hR
    exact alone_step hR hk h' hr ((h'.ok p hr).2.1.resolve_left id).2.2 ha
  | op h1 h2 h3 h4 h5 =>
    cases hn; subst hm
    have hx : ∃ c, Step img e q c ∧ Same k 0 p q a c := by
      by_cases hf : fetch img e q.pc = some .syscall
      · obtain ⟨c, x1, x2⟩ := call_step hq hf (by rcases h1 hf with h | h <;> rw [h] <;> exact ⟨by decide, nofun, nofun⟩) (fun h => by rcases h1 hf with h' | h' <;> omega) (fun _ x => absurd (h.whole.1.symm.trans x) nofun) ha
        exact ⟨c, x1, x2.resolve_right fun h => h.1 rfl⟩
      · exact instr_step hq hf ha
    obtain ⟨c, hc, hx⟩ := hx
    cases c with
    | wild => exact absurd hc h3
    | ended x =>
      obtain ⟨-, ⟨rfl, _⟩ | ⟨-, h0, -⟩⟩ := hx
      · exact ⟨_, rfl, h.stop hk (h4 x hc)⟩
      · exact absurd h0 (h4 x hc)
    | live q' =>
      obtain ⟨p', new, out, f, rfl, a1, a2, a3, a4, a5, -⟩ := hx
      obtain ⟨b1, b2⟩ := inner_keeps h1 hc
      obtain rfl := a5.resolve_right fun x => h.whole.2 (b2.2 x.2)
      have a3 : new = [] := by rw [b1] at a3; simpa using a3
      have a4 : out = [] := by rw [b2.1] at a4; simpa using a4
      subst a3 a4
      rw [same_kernel]
      exact ⟨_, rfl, D, w, s, ts, hk.first' rfl rfl, .inl ⟨g, _, h.on hk hr a1 a2 b1 b2 h.pipe h.said h.heard (h5 _ hc)⟩⟩
  | wait h1 h2 h3 h4 h5 h6 h7 h8 =>
    cases hn; subst hm
    have hc := calls h1
    simp only [h3] at hc
    unfold Cpu.Wait at hc
    rw [hq.cpu] at hc
    dsimp only at hc
    rw [ite_eq_left ⟨rfl, congrArg UInt64.toBitVec h4, congrArg UInt64.toBitVec h5, congrArg UInt64.toBitVec h6, congrArg UInt64.toBitVec h7⟩] at hc
    obtain ⟨x, s', hs, rfl⟩ := hc
    obtain ⟨q', r1, r2, r3, r4⟩ := resumes_as (m := q.data.dmem) hq hs
    exact ⟨_, rfl, same r2 r3 r4 (h8 x q' r1)⟩
  | pipe h1 h2 h3 h4 h5 h6 h7 =>
    cases hn
    obtain rfl := List.eq_nil_of_length_eq_zero hm
    have hc := calls h1
    simp only [h3] at hc
    unfold Cpu.MakePipe at hc
    rw [hq.cpu] at hc
    dsimp only at hc
    have hP : k.pipe = none := by have := h.pipe; rw [h4] at this; simpa using this.symm
    rw [ite_eq_left ⟨rfl, by rw [hP]; rfl, h5⟩] at hc
    obtain ⟨x, s', bs, hl, hs, hc⟩ := hc
    obtain ⟨q', r1, r2, r3, r4⟩ := resumes_as hq (hs.trans_mem (fill_eq _ _ _ (by omega)))
    rcases hc with ⟨rfl, rfl⟩ | ⟨hx, rfl⟩
    · refine ⟨_, rfl, D, w, s, [], hk.first rfl (.inl rfl) fun P hP' => ?_, 
        .inl ⟨{ g with pipe := some (Cpu.le (bs.take 4), Cpu.le (bs.drop 4)) }, q', h.on (pp := some _) (g' := { g with pipe := some (Cpu.le (bs.take 4), Cpu.le (bs.drop 4)) }) hk hr r2 rfl r3 r4 rfl ⟨h.said.1, h.said.2.1, fun hs => ?_⟩ (fun b hb => ?_) (h6 bs q' hl r1)⟩⟩
      · cases hP'; exact ⟨Nat.zero_le _, nofun⟩
      · obtain ⟨P, hP', _⟩ := h.said.2.2 hs; rw [hP] at hP'; cases hP'
      · obtain ⟨P, hP', _⟩ := h.heard b hb; rw [hP] at hP'; cases hP'
    · exact ⟨_, rfl, same r2 r3 r4 (h7 x bs q' hl r1 hx)⟩
  | @fork _ _ _ _ r w' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    cases hn; subst hm
    have hc := calls h1
    simp only [h3] at hc
    unfold Cpu.Fork at hc
    rw [hq.cpu] at hc
    dsimp only at hc
    rw [ite_eq_left rfl] at hc
    obtain ⟨x, s', hs, hc⟩ := hc
    obtain ⟨q', r1, r2, r3, r4⟩ := resumes_as (m := q.data.dmem) hq hs
    rcases hc with ⟨hx, rfl⟩ | ⟨s'', hx, hx', hs', rfl⟩
    · exact ⟨_, rfl, same r2 r3 r4 (h10 x q' r1 hx)⟩
    · obtain ⟨q'', t1, t2, t3, t4⟩ := resumes_as (m := q.data.dmem) hq hs'
      obtain ⟨P, hP, b1, b2, _⟩ := hends h4
      have hk' : Kids img e S D w' s (n + 2) k ts := by
        rcases hk.pipe with rfl | ⟨P', hP', _, _, b3⟩
        · exact hk.wire w'
        · cases hP.symm.trans hP'; rw [← b2, b3]; exact hk
      have hl := hk'.len
      have pr : ∀ j, (k.procs.set 0 { p with cpu := s' } ++ [{ p with cpu := s'' }])[j]? =
          if j = k.procs.length then some { p with cpu := s'' } else (k.procs.set 0 { p with cpu := s' })[j]? := fun j => by
        rw [List.getElem?_append, List.length_set]
        by_cases hj : j < k.procs.length
        · rw [ite_eq_left hj, ite_eq_right (by omega)]
        · rw [ite_eq_right hj]
          by_cases hj' : j = k.procs.length
          · rw [ite_eq_left hj', hj', Nat.sub_self]; rfl
          · rw [ite_eq_right hj', List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
      have ks : ∀ j, (ts ++ [⟨{ q'' with reads := [] }, false⟩])[j]? = if j = ts.length then some ⟨{ q'' with reads := [] }, false⟩ else ts[j]? := fun j => by
        rw [List.getElem?_append]
        by_cases hj : j < ts.length
        · rw [ite_eq_left hj, ite_eq_right (by omega)]
        · rw [ite_eq_right hj]
          by_cases hj' : j = ts.length
          · rw [ite_eq_left hj', hj', Nat.sub_self]; rfl
          · rw [ite_eq_right hj', List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
      have h0 := hk'.ok
      refine ⟨_, rfl, D, w', s, ts ++ [⟨{ q'' with reads := [] }, false⟩], ⟨by simp; omega, by simp; omega, .inr ⟨P, hP, by omega, by omega, b2⟩, fun j t p' ht hr' => ?_, fun Q hQ => ?_⟩,
        .inl ⟨g, q', ⟨h.reported.1, r4.1.trans h.reported.2⟩, ⟨h.whole.1, fun x => h.whole.2 (r4.2 x)⟩, ?_, h.pipe, h.said, h.heard, fun p' x hp' hx => ?_, fun p' hp' => ?_⟩⟩
      · rw [ks] at ht
        have hr1 := (pr (j + 1)).symm.trans hr'.1
        by_cases hj : j = ts.length
        · rw [ite_eq_left hj] at ht
          rw [ite_eq_left (by omega)] at hr1
          cases ht; cases hr1; subst hj
          exact ⟨⟨t2.cpu, t2.guards⟩, h8 q'' t1 n⟩
        · rw [ite_eq_right hj] at ht
          rw [ite_eq_right (by omega), List.getElem?_set, ite_eq_right (by omega)] at hr1
          have := hk'.ok j t p' ht ⟨hr1, hr'.2⟩
          exact ⟨this.1, this.2.mono (by omega)⟩
      · obtain ⟨g1, g2⟩ := hk'.given Q hQ
        refine ⟨by rw [List.countP_append]; omega, fun b hb => (g2 b hb).imp id (.imp id fun ⟨t, x1, x2⟩ => ⟨t, ?_, x2⟩)⟩
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 x1).1]; exact x1
      · obtain ⟨l, l1, l2⟩ := h.reads
        refine ⟨l, by rw [r3]; exact l1, fun r => (l2 r).trans ⟨fun ⟨t, x1, x2⟩ => ⟨t, List.mem_append_left _ x1, x2⟩, fun ⟨t, x1, x2⟩ => ?_⟩⟩
        rcases List.mem_append.1 x1 with x1 | x1
        · exact ⟨t, x1, x2⟩
        · obtain rfl := List.mem_singleton.1 x1; cases x2
      · have hp' := (pr 0).symm.trans hp'
        rw [ite_eq_right (by omega), List.getElem?_set, ite_eq_left rfl, ite_eq_left (by omega)] at hp'
        cases hp'; rw [show ({ p with cpu := s' } : Cpu.Proc).ended = p.ended from rfl, hr.2] at hx; cases hx
      · have hp' := (pr 0).symm.trans hp'.1
        rw [ite_eq_right (by omega), List.getElem?_set, ite_eq_left rfl, ite_eq_left (by omega)] at hp'
        cases hp'
        rw [List.length_append, List.length_singleton]
        exact ⟨r2, (h9 x q' r1 hx hx').mono (Nat.le_succ n)⟩
  | @say _ _ _ _ r w' b h1 h2 h3 h4 h4' h5 h6 h7 h8 h9 h10 h11 =>
    cases hn; subst hm
    have hc := calls h1
    simp only [h3] at hc
    obtain ⟨P, hP, b1, b2, _, b4⟩ := hends h4
    rw [ite_eq_right fun hx => by have := congrArg BitVec.toNat hx; rw [rdi, h5] at this; change w' = 1 at this; omega, h5, b4] at hc
    dsimp only at hc
    unfold Cpu.WritePipe at hc
    rw [hq.cpu] at hc
    dsimp only at hc
    have hy : Known q.data.dmem q.data.regs.rsi.toBitVec 1 := known_of_load h8
    rw [ite_eq_left ⟨by show 0 < q.data.regs.rdx.toNat; omega, by show q.data.regs.rdx.toNat ≤ 4096; omega, fun i hi => hy i (h6 ▸ hi)⟩] at hc
    obtain ⟨bs, x, s', a1, a2, hs, hc⟩ := hc
    obtain ⟨q', r1, r2, r3, r4⟩ := resumes_as (m := q.data.dmem) hq hs
    have hbs : bs = [] ∨ bs = [b] := by
      have a2 : bs.length ≤ 1 := h6 ▸ a2
      have hl := has_load hy a1 a2
      match bs, a2 with
      | [], _ => exact .inl rfl
      | [c], _ => exact .inr (Option.some.inj (hl.symm.trans h8))
    have h0 := h.said.1 h7
    obtain ⟨g1, g2⟩ := hk.given P hP
    have up : ∀ (P' : Cpu.Pipe) (g' : Heard), P'.one = P.one → P'.other = P.other → P'.given = P.given ++ bs → g'.pipe = g.pipe → g'.heard = g.heard →
        (g'.said = 1 ∨ g'.said = 2) → (g'.said = 1 → 1 ≤ P'.left) → Boss img e S R D (n + 1) ts.length g' q' →
        Holds img e S R n { k with pipe := some P', procs := k.procs.set 0 { p with cpu := s' } } := fun P' g' c1 c2 c3 c4 c5 c6 c7 c8 => by
      refine ⟨D, w, 1, ts, hk.first (s' := 1) rfl (hk.pipe.imp id fun ⟨Q, x1, x2⟩ => ⟨P', rfl, by cases hP.symm.trans x1; rw [c1, c2]; exact x2⟩) fun Q hQ => ?_, .inl ⟨g', q', h.on (pp := some P') hk hr r2 rfl r3 r4 ?_ ⟨fun hx => ?_, Nat.le_refl 1, fun hx => ⟨P', rfl, c7 hx⟩⟩ (fun c hc => ?_) c8⟩⟩
      · cases hQ
        rw [c3]
        refine ⟨by rw [List.length_append]; rcases hbs with rfl | rfl <;> simp <;> omega, fun c hc => ?_⟩
        rcases List.mem_append.1 hc with hc | hc
        · exact g2 c hc
        · rcases hbs with rfl | rfl
          · cases hc
          · obtain rfl := List.mem_singleton.1 hc; exact .inl h9
      · rw [c4, h4, Option.map_some, c1, c2, b1, b2]
      · omega
      · rw [c5] at hc
        obtain ⟨Q, x1, x2⟩ := h.heard c hc
        cases hP.symm.trans x1
        exact ⟨P', rfl, by rw [c3]; exact List.mem_append_left _ x2⟩
    rcases hc with ⟨hx, rfl⟩ | ⟨hx, rfl⟩
    · rcases hbs with rfl | rfl
      · exact ⟨_, rfl, up { P with given := P.given ++ [], left := P.left + 0 } { g with said := 2 } rfl rfl rfl rfl rfl (.inr rfl) nofun (h11 x q' r1 (.inl hx))⟩
      · subst hx
        exact ⟨_, rfl, up { P with given := P.given ++ [b], left := P.left + 1 } { g with said := 1 } rfl rfl rfl rfl rfl (.inl rfl) (fun _ => Nat.le_add_left _ _) (h10 q' r1)⟩
    · exact ⟨_, rfl, up { P with given := P.given ++ bs } { g with said := 2 } rfl rfl rfl rfl rfl (.inr rfl) nofun (h11 x q' r1 (.inr hx))⟩
  | @hear _ _ _ _ r w' h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    cases hn; subst hm
    have hc := calls h1
    simp only [h3] at hc
    obtain ⟨P, hP, b1, b2, b3, _⟩ := hends h4
    rw [h5, b3] at hc
    dsimp only at hc
    unfold Cpu.ReadPipe at hc
    rw [hq.cpu] at hc
    dsimp only at hc
    rw [ite_eq_left (show Cpu.Writable e (own ⟨q.data, q.pc⟩).mem (own ⟨q.data, q.pc⟩).rsi (own ⟨q.data, q.pc⟩).rdx.toNat from h7)] at hc
    obtain ⟨got, rest, x, s', hl, hs, hc⟩ := hc
    obtain ⟨q', r1, r2, r3, r4⟩ := resumes_as hq (hs.trans_mem (fill_eq _ _ _ (fits_64 hl)))
    have h0 : g.said ≠ 0 := by omega
    rcases hc with ⟨rfl, hg, rfl⟩ | ⟨hx, rfl⟩
    · refine ⟨_, rfl, D, w, s, ts, hk.first rfl (hk.pipe.imp id fun ⟨Q, x1, x2⟩ => ⟨_, rfl, by cases hP.symm.trans x1; exact x2⟩) fun Q hQ => ?_, .inl ⟨{ g with said := 2, heard := got }, q',
        h.on (pp := some { P with left := P.left - got.length }) (g' := { g with said := 2, heard := got }) hk hr r2 rfl r3 r4 ?_ ⟨nofun, h.said.2.1, nofun⟩ (fun c hc => ⟨_, rfl, hg hc⟩) (h8 got rest q' hl r1)⟩⟩
      · cases hQ; exact hk.given P hP
      · show g.pipe = _; rw [h4, ← b1, ← b2]; rfl
    · exact ⟨_, rfl, D, w, s, ts, hk.first rfl (hk.pipe.imp id fun ⟨Q, x1, x2⟩ => ⟨_, rfl, by cases hP.symm.trans x1; exact x2⟩) (fun Q hQ => by cases hQ; exact hk.given P hP),
        .inl ⟨{ g with said := 2 }, q', h.on (pp := some { P with left := 0 }) (g' := { g with said := 2 }) hk hr r2 rfl r3 r4 (by show g.pipe = _; rw [h4, ← b1, ← b2]; rfl) ⟨nofun, h.said.2.1, nofun⟩ (fun c hc => (h.heard c hc).elim fun Q x => ⟨_, rfl, by cases hP.symm.trans x.1; exact x.2⟩) (h9 _ x q' r1 hx)⟩⟩

theorem Alone.crew (hk : Kids img e S D w s n k ts) (h : Alone img e S R E n k ts q) (hr : k.Runs 0 p) (hh : E.hand q) :
    ∃ D, Kids img e S D 0 0 n k ts ∧ Among img e S R D 0 n k ts {} q := by
  obtain ⟨rfl, hP, h1, h0, D', h2⟩ := h.hand q hh
  obtain ⟨hq, -, h3, h4, h5⟩ := h.ok p hr
  exact ⟨D', hk.empty D' 0 hP, ⟨h4.trans h1, h1⟩, ⟨Bool.eq_false_iff.2 fun x => h0 (h5 x), h0⟩, ⟨[], by rw [List.append_nil]; exact h3, fun r => ⟨nofun, fun ⟨_, h, _⟩ => nomatch h⟩⟩, by rw [hP]; rfl,
    ⟨fun _ => rfl, Nat.zero_le _, nofun⟩, nofun, fun p' x hp hx => (by cases hr.1.symm.trans hp; rw [hr.2] at hx; cases hx), fun p' hp => ⟨by cases hr.1.symm.trans hp.1; exact hq, h2 n⟩⟩

theorem holds_step (hR : ∀ rs x, x ≠ .code 0 → R ⟨rs, [], x⟩) (h : Holds img e S R (n + 2) k) {m : Cpu.Moment} (hm : Cpu.Moves img e k m) :
    ∃ k', m = .live k' ∧ Holds img e S R n k' := by
  obtain ⟨D, w, s, ts, hk, h⟩ := h
  have key : ∀ {i p} {a : Cpu.After}, k.Runs i p → Cpu.Acts img e k i p a ∨ a = .stop .killed k → ∃ k', a.moment k i p = .live k' ∧ Holds img e S R n k' := fun {i p a} hr ha => by
    cases i with
    | succ j =>
      obtain ⟨k', ts', t, t', h1, h2, h3, h4⟩ := kid_step hk hr ha
      exact ⟨k', h1, D, w, s, ts', h4, h.imp (fun ⟨g, q, h⟩ => ⟨g, q, h.moved h2 h3⟩) fun ⟨E, q, h⟩ => ⟨E, q, h.moved h2 h3⟩⟩
    | zero =>
      have crew : ∀ {D w s g q}, Kids img e S D w s (n + 2) k ts → Among img e S R D s (n + 2) k ts g q → ∃ k', a.moment k 0 p = .live k' ∧ Holds img e S R n k' := fun hk h => by
        rcases ha with ha | rfl
        · exact crew_step hR hk h hr ha
        · exact ⟨_, rfl, h.stop hk nofun⟩
      rcases h with ⟨g, q, h⟩ | ⟨E, q, h⟩
      · exact crew hk h
      · rcases (h.ok p hr).2.1 with hh | hh
        · obtain ⟨D', h1, h2⟩ := h.crew hk hr hh
          exact crew h1 h2
        · rcases ha with ha | rfl
          · exact alone_step hR hk h hr hh.2.2 ha
          · have h0 := head_set (k' := k.stop 0 p .killed) hk rfl
            refine ⟨_, rfl, D, w, s, ts, hk.first' rfl rfl, .inr ⟨E, q, h.run, h.told, h.pipe, h.hand, ?_, fun p' hp' => ?_⟩⟩
            · have := h.good
              rw [run_of hr.1, hr.2] at this
              rw [run_of h0]; exact this
            · cases h0.symm.trans hp'.1; exact absurd hp'.2 nofun
  cases hm with
  | act hr ha => exact key hr (.inl ha)
  | kill hr => exact key hr (.inr rfl)

inductive Path (img : Bytes) (e : Elf) : Nat → Cpu.Moment → Prop
  | start {s : Cpu.State} : Cpu.Loads img e s → Path img e 0 (.live { procs := [{ cpu := s }] })
  | step {m : Nat} {k : Cpu.Kernel} {w : Cpu.Moment} : Path img e m (.live k) → Cpu.Moves img e k w → Path img e (m + 1) w

theorem path_of (he : elf? img = some e) {w : Cpu.Moment} (h : Cpu.Leads img w) : ∃ m, Path img e m w := by
  induction h with
  | unknown h' => simp [he] at h'
  | start h' hl => obtain rfl : _ = _ := Option.some.inj (he.symm.trans h'); exact ⟨0, .start hl⟩
  | step h' _ hm ih =>
    obtain rfl : _ = _ := Option.some.inj (he.symm.trans h')
    exact ⟨_, .step ih.choose_spec hm⟩

theorem Path.holds (he : elf? img = some e) (hR : ∀ rs x, x ≠ .code 0 → R ⟨rs, [], x⟩) (h : ∀ n p, Loads img e p → Safe img e S (Before img e S R) n p)
    {m : Nat} {w : Cpu.Moment} (hp : Path img e m w) : ∀ n, ∃ k, w = .live k ∧ Holds img e S R n k := by
  induction hp with
  | @start s hl =>
    intro n
    obtain ⟨p, hp, rfl⟩ := loads_ok he hl
    refine ⟨_, rfl, fun _ _ => False, 0, 0, [], ⟨rfl, by decide, .inl rfl, fun _ _ _ h => (by simp at h), nofun⟩,
      .inr ⟨_, p, rfl, fun _ h => (nomatch h), .inl rfl, fun q hq => ⟨rfl, rfl, hq⟩, hR _ _ nofun, fun p' hp' => ?_⟩⟩
    cases hp'.1
    exact ⟨⟨rfl, (congrArg bare hp.guards).symm⟩, h n p hp, hp.reads.symm, hp.reported.symm, nofun⟩
  | step _ hm ih =>
    intro n
    obtain ⟨k, hk, ih⟩ := ih (n + 2)
    cases hk
    exact holds_step hR ih hm

theorem plain_free (hq : As p q) (hp : k.pipe = none ∨ ∃ P, k.pipe = some P ∧ 2 ≤ P.one ∧ 2 ≤ P.other) (hw : ¬ Step img e q .wild) : ¬ Cpu.Waits img e k i p := by
  rintro ⟨hf, h⟩
  rw [hq.cpu] at hf h
  have hf := (fetch_syscall (img := img) (e := e) ⟨q.data, q.pc⟩).2 hf
  have hn : ¬ Answers e q .wild := fun h => hw (.call hf h)
  unfold Answers at hn
  dsimp only at hn
  rw [show (own ⟨q.data, q.pc⟩).rax.toNat = q.data.regs.rax.toNat from rfl, show (own ⟨q.data, q.pc⟩).rdi.toNat = q.data.regs.rdi.toNat from rfl] at h
  split at h
  · next hx => simp only [hx] at hn; exact hn trivial
  · next hx =>
    simp only [hx] at hn
    refine hn ?_
    unfold Write
    dsimp only
    rw [ite_eq_right]
    intro hd
    obtain ⟨P, h1, _⟩ := h
    have := ends_low (fd := 1) hp (by decide)
    rw [hd.1] at h1
    rw [show k.ends 1 = some P from h1] at this; cases this
  · next hx => simp only [hx] at hn; exact hn trivial
  · exact h

theorem Holds.free (hR : ∀ rs x, x ≠ .code 0 → R ⟨rs, [], x⟩) (h : Holds img e S R 2 k) (hr : ∃ i p, k.Runs i p) : ∃ i p, k.Runs i p ∧ ¬ Cpu.Waits img e k i p := by
  obtain ⟨D, w, s, ts, hk, h⟩ := h
  by_cases hj : ∃ j p, k.Runs (j + 1) p
  · obtain ⟨j, p, hr⟩ := hj
    refine ⟨_, p, hr, ?_⟩
    have hl : j < ts.length := by have := (List.getElem?_eq_some_iff.1 hr.1).1; have := hk.len; omega
    obtain ⟨t, ht⟩ : ∃ t, ts[j]? = some t := ⟨_, List.getElem?_eq_getElem hl⟩
    obtain ⟨hq, hok⟩ := hk.ok j t p ht hr
    obtain ⟨P, hP, l1, l2, l3⟩ := hk.pipe.resolve_left (by rintro rfl; simp at hl)
    have low : k.pipe = none ∨ ∃ P, k.pipe = some P ∧ 2 ≤ P.one ∧ 2 ≤ P.other := .inr ⟨P, hP, l1, l2⟩
    unfold Kid.Ok at hok
    split at hok
    · exact plain_free hq low fun h => (hok.resolve_left id).2.2 _ h
    · next hd =>
      rcases hok with hx | hok
      · rintro ⟨_, h'⟩
        rw [hq.cpu, show (own ⟨t.q.data, t.q.pc⟩).rax.toNat = t.q.data.regs.rax.toNat from rfl, show (own ⟨t.q.data, t.q.pc⟩).rdx.toNat = t.q.data.regs.rdx.toNat from rfl] at h'
        simp only [hx.rax, hx.rdx] at h'
        obtain ⟨P', h1, h2⟩ := h'
        have : P' = P := by
          unfold Cpu.Kernel.ends at h1
          rw [hP] at h1
          exact (Option.some.inj (Option.filter_eq_some_iff.1 h1).1).symm
        subst this
        have hs : s ≤ 1 := by
          rcases h with ⟨g, q, h⟩ | ⟨E, q, h⟩
          · exact h.said.2.1
          · exact absurd (h.told t (List.mem_iff_getElem?.2 ⟨j, ht⟩)) hd
        have h3 := (hk.given P' hP).1
        have h4 := List.countP_le_length (p := Kid.told) (l := ts)
        have h5 := hk.few
        omega
      · exact plain_free hq low fun h => hok.2.2 _ h
  · obtain ⟨i, p, hr⟩ := hr
    obtain rfl : i = 0 := by cases i with
      | zero => rfl
      | succ j => exact absurd ⟨j, p, hr⟩ hj
    refine ⟨0, p, hr, ?_⟩
    have crew : ∀ {D w s g q}, Kids img e S D w s 2 k ts → Among img e S R D s 2 k ts g q → ¬ Cpu.Waits img e k 0 p := fun {D w s g q} hk h => by
      obtain ⟨hq, hb⟩ := h.ok p hr
      rintro ⟨hf, hw⟩
      have hfp := hf
      rw [hq.cpu] at hf
      have hf := (fetch_syscall (img := img) (e := e) ⟨q.data, q.pc⟩).2 hf
      have h1 := hw
      rw [hq.cpu, show (own ⟨q.data, q.pc⟩).rax.toNat = q.data.regs.rax.toNat from rfl, show (own ⟨q.data, q.pc⟩).rdi.toNat = q.data.regs.rdi.toNat from rfl,
        show (own ⟨q.data, q.pc⟩).rdx.toNat = q.data.regs.rdx.toNat from rfl] at h1
      have only : ∀ {P fd}, k.ends fd = some P → k.pipe = some P := fun h => (Option.filter_eq_some_iff.1 h).1
      generalize hm : ts.length = m at hb
      cases hb with
      | go h1 h2 h3 h4 =>
        subst hm
        obtain ⟨q', h'⟩ := h.go hk h1 h2 h4 hr hR
        have := h'.ok p hr
        exact plain_free this.1 h'.pipe (fun h => (this.2.1.resolve_left id).2.2 _ h) ⟨hfp, hw⟩
      | op h => rcases h hf with h | h <;> simp only [h] at h1
      | pipe _ _ h => simp only [h] at h1
      | fork _ _ h => simp only [h] at h1
      | wait _ _ h =>
        simp only [h] at h1
        obtain ⟨j, p', h2, h3⟩ := h1
        cases j with
        | zero => exact h2 rfl
        | succ j => exact hj ⟨j, p', h3⟩
      | say _ _ hx _ _ _ h6 h7 =>
        simp only [hx, h6] at h1
        obtain ⟨P, h1, h2⟩ := h1
        have h3 := (hk.given P (only h1)).1
        have h4 := List.countP_le_length (p := Kid.told) (l := ts)
        have h5 := hk.few
        have h6 := h.said.2.1
        omega
      | hear _ _ hx _ _ h6 =>
        simp only [hx] at h1
        obtain ⟨P, h1, h2⟩ := h1
        obtain ⟨P', h3, h4⟩ := h.said.2.2 h6
        cases (only h1).symm.trans h3
        omega
    rcases h with ⟨g, q, h⟩ | ⟨E, q, h⟩
    · exact crew hk h
    · obtain ⟨hq, h1, _⟩ := h.ok p hr
      rcases h1 with hh | hh
      · obtain ⟨D', h1, h2⟩ := h.crew hk hr hh
        exact crew h1 h2
      · exact plain_free hq h.pipe fun h => hh.2.2 _ h

/-- Every run is one of `R`, nothing undescribed happens, and nobody waits for ever. -/
theorem sound (he : elf? img = some e) (hR : ∀ rs x, x ≠ .code 0 → R ⟨rs, [], x⟩) (h : ∀ n p, Loads img e p → Safe img e S (Before img e S R) n p) :
    (∀ x, Cpu.Performs img x → R x) ∧ Cpu.Progresses img := by
  have key := fun {w} (hw : Cpu.Leads img w) => (path_of he hw).choose_spec.holds he hR h
  have nowild : ¬ Cpu.Leads img .wild := fun hw => by obtain ⟨_, h, _⟩ := key hw 0; cases h
  refine ⟨fun x hx => ?_, nowild, fun e' k he' hw hr => ?_⟩
  · rcases hx with ⟨k, hw, rfl⟩ | hw
    · obtain ⟨k', hk', D, w, s, ts, hk, h⟩ := key hw 0
      cases hk'
      rcases h with ⟨g, q, h⟩ | ⟨E, q, h⟩
      · obtain ⟨p, hp⟩ : ∃ p, k.procs[0]? = some p := ⟨_, List.getElem?_eq_getElem (by rw [hk.len]; omega)⟩
        rw [run_of hp, h.reported.1]
        refine hR _ _ ?_
        cases hx : p.ended with
        | none => exact nofun
        | some x => exact h.dead p x hp hx
      · exact h.good
    · exact absurd hw nowild
  · cases he.symm.trans he'
    obtain ⟨k', hk', h⟩ := key hw 2
    cases hk'
    exact h.free hR hr

end Soulgem.X86.One
