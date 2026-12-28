import Soulgem.Whole.RStore
import Soulgem.Image.Machine

/-! The start code, the workers and the end leave what `MachineOk` asks for. -/

namespace Soulgem.C

open X86 X86.Ops
open R (Stmt Fn Mem Loc Col rd args Spares)

variable {P : Fn → Stmt} {ops fs ls : List Fn} {cs es : List Col} {m m' m₀ : Mem} {ts : Tables} {K : Mem → Mem → Prop}

theorem Reach.calls (h : Reach P ops m m') : R.Calls P ops m m' := by
  induction h with
  | refl => exact .refl
  | call f as n _ h1 h2 ih => exact .call f as n ih h1 h2
  | again f as _ h1 h2 h3 ih => obtain ⟨-, n, h2⟩ := h2; obtain ⟨-, k, h3⟩ := h3; exact .again f as n k ih h1 h2 h3
  | own _ e ih => exact .own ih e

inductive Chain (P : Fn → Stmt) (ops : List Fn) (n : Nat) (s : Nat → Bytes) (m₀ : Mem) : List Nat → Mem → Prop
  | nil : Chain P ops n s m₀ .nil m₀
  | run {ks m a m₁ m₂ m₃ l} : Chain P ops n s m₀ ks m → a < n → Took P a m (s a) m₁ → Reach P ops m₁ m₂ →
      Ev P (P .owed) m₂ (args [a]) (.go m₃ l) → Chain P ops n s m₀ (a :: ks) m₃

/-- `K m₀ m`: `m` may be reached from the memory `m₀` at the start of the workers. -/
def program (P : Fn → Stmt) (ops : List Fn) (ts : Tables) (es : List Col) (K : Mem → Mem → Prop) (tied : Frozen (rStore P ops ts) → Bytes → File → Prop)
    (about : ∀ {Φ : Table}, R.Fixed Φ → Frozen (rStore P ops ts) → Prop) : Program (rStore P ops ts) where
  read F s k m := F.cut (k + 1) = F.cut k + (s k).length ∧ ∃ ks m₁, Chain P ops F.runs s F.mem ks m₁ ∧ Took P k m₁ (s k) m
  owed F k r := ∀ (m m' : Mem) l, K F.mem m → Ev P (P .owed) m (args [k]) (.go m' l) → rd m .cm r ≠ 0
  gate F := Began P es F.mem ∧ F.runs = rd F.mem .cu 0 ∧ ∀ k ≤ F.runs, F.cut k = rd F.mem .cu (k + 1)
  report F t := ∃ (m m' : Mem) (l : Loc), K F.mem m ∧ Ev P (P .report) m (args []) (.go m' l) ∧ t = shown m' (l 0)
  Tied := tied
  About C F := about C F

structure Stays (P : Fn → Stmt) (ops : List Fn) (es : List Col) (K : Mem → Mem → Prop) : Prop where
  start : ∀ {m}, Began P es m → K m m
  step : ∀ {m₀ m m'} {f : Fn} {as : List Nat} {l}, f ∈ ofRun ∨ f = .again ∨ f ∈ ops → K m₀ m → Ev P (P f) m (args as) (.go m' l) → K m₀ m'
  halt : ∀ {m₀ m m'} {f : Fn} {as : List Nat}, f ∈ ops → K m₀ m → Ev P (P f) m (args as) (.stop m') → K m₀ m'
  other : ∀ {m₀ m m'}, (∀ d, d ∉ R.scratch → m' d = m d) → K m₀ m → K m₀ m'

theorem Stays.text (hs : Stays P ops es K) (h : ∀ c, c ≠ .tx → m' c = m c) (hk : K m₀ m) : K m₀ m' :=
  hs.other (fun c hc => h c (by rintro rfl; exact hc (.head _))) hk

theorem Reach.stays {fs : List Fn} (hs : Stays P ops es K) (h : ∀ f ∈ fs, f ∈ ops) (hr : Reach P fs m m') (hk : K m₀ m) : K m₀ m' := by
  induction hr with
  | refl => exact hk
  | call f as n _ hf he ih => exact hs.step (.inr (.inr (h f hf))) ih ⟨nofun, n, he⟩
  | again f as _ hf hv he ih => exact hs.step (.inr (.inl rfl)) (hs.halt (h f hf) ih hv) he
  | own _ e ih => exact hs.other e ih

theorem Fed.stays (hs : Stays P ops es K) {a : Nat} {t : Bytes} (h : Fed P a m t m') (hk : K m₀ m) : K m₀ m' := by
  induction h with
  | first h1 h2 => exact hs.step (.inl (by decide)) (hs.text h1.other hk) h2
  | more _ h1 h2 ih => exact hs.step (.inl (by decide)) (hs.text h1.other ih) h2

theorem Took.stays (hs : Stays P ops es K) {a : Nat} {t : Bytes} (hk : K m₀ m) : Took P a m t m' → K m₀ m' :=
  fun ⟨_, _, _, h1, h2, h3⟩ => hs.step (.inl (by decide)) (hs.text h2 (h1.stays hs hk)) h3

theorem Went.stays (hs : Stays P ops es K) (hw : Went P ops m₀ m) (hk : K m₀ m₀) : K m₀ m := by
  induction hw with
  | refl => exact hk
  | call f as hf _ he ih => exact hs.step (by rcases hf with h | h <;> simp [h]) ih he
  | again f as hf _ hv he ih => exact hs.step (.inr (.inl rfl)) (hs.halt hf ih hv) he
  | own _ e ih => exact hs.other e ih

variable {tied : Frozen (rStore P ops ts) → Bytes → File → Prop} {about : ∀ {Φ : Table}, R.Fixed Φ → Frozen (rStore P ops ts) → Prop} {F : Frozen (rStore P ops ts)}

theorem Ran.done (h : Apart P ops fs) (hs : Stays P ops es K) (hg : (program P ops ts es K tied about).gate F) {ks : List Nat} {l₀ : List ReadEv} (hd : Did P ops F.mem ks l₀ m)
    {a : Nat} {t : Bytes} {l : List ReadEv} (hr : Ran P ops a t l m m') :
    F.Got a t l ∧ ∃ m₂, (∀ s : Nat → Bytes, s a = t → Chain P ops F.runs s F.mem ks m → (program P ops ts es K tied about).Done F s a m₂) ∧
      ∀ s : Nat → Bytes, s a = t → Chain P ops F.runs s F.mem ks m → Chain P ops F.runs s F.mem (a :: ks) m' := by
  have k0 := hs.start hg.1
  obtain ⟨⟨_, _, _, _, _, -, -, -, hp⟩, h1, h2⟩ := hg
  have hR := hp.row
  have e : Glue.ROW = 16382 := rfl
  have cu : ∀ i, rd m .cu i = rd F.mem .cu i := fun i => by
    exact (Went.refl.did hd).cuts h i
  have hR : rd F.mem .cu 0 ≤ 16382 := by
    have := hp.cu 0 (by decide)
    simp only [rd] at hR ⊢
    rw [this]; exact hR
  have lt : a < F.runs := h1 ▸ cu 0 ▸ hr.lt
  have a1 : (a + 1) % 2 ^ 64 = a + 1 := by omega
  have a2 : (a + 2) % 2 ^ 64 = a + 1 + 1 := by omega
  have sz := hr.size
  have rs := hr.reads
  rw [a1, a2, cu, cu, ← h2 a (by omega), ← h2 (a + 1) (by omega)] at sz
  rw [a1, cu, cu, ← h2 a (by omega), ← h1] at rs
  have parts : (∀ r ∈ l, ∀ i x, r.at i = some x → F.cut a ≤ i ∧ t[i - F.cut a]? = some x) ∧ (∀ i < t.length, ∃ r ∈ l, (r.at (F.cut a + i)).isSome) ∧
      (∀ r ∈ l, r.isEnd = true → a + 1 = F.runs ∧ r.off = F.cut (a + 1)) ∧ (a + 1 = F.runs → ∃ r ∈ l, r.isEnd = true) := by
    rcases rs with ⟨hn, hp⟩ | ⟨hn, l₁, hp, rfl⟩
    · exact ⟨hp.agree, hp.cover, fun r hr he => absurd (hp.open' r hr) (by simp [he]), fun h => absurd h hn⟩
    · refine ⟨fun r hr i x hx => ?_, fun i hi => ?_, fun r hr he => ?_, fun _ => ⟨_, List.mem_append_right _ (.head _), rfl⟩⟩
      · rcases List.mem_append.mp hr with hr | hr
        · exact hp.agree r hr i x hx
        · cases List.mem_singleton.mp hr; simp [ReadEv.at] at hx
      · obtain ⟨r, h, h'⟩ := hp.cover i hi; exact ⟨r, List.mem_append_left _ h, h'⟩
      · rcases List.mem_append.mp hr with hr | hr
        · exact absurd (hp.open' r hr) (by simp [he])
        · cases List.mem_singleton.mp hr; exact ⟨hn, sz.symm⟩
  refine ⟨⟨sz, parts.1, parts.2.1, fun r hr he => ?_, parts.2.2.2⟩, ?_⟩
  · obtain ⟨x, y⟩ := parts.2.2.1 r hr he; exact ⟨x, x ▸ y⟩
  · obtain ⟨m₁, m₂, l₂, h3, h5, h7⟩ := hr.mem
    have h6 := h5.stays hs (fun _ h => h) (h3.stays hs ((Went.refl.did hd).stays hs k0))
    refine ⟨m₁, fun s e hs => ⟨⟨e ▸ sz, ks, m, hs, e ▸ h3⟩, m₂, h5.calls, fun r hr => hr m₂ m' l₂ h6 h7⟩, fun s e hs => .run hs lt (e ▸ h3) h5 h7⟩

theorem Began.runs (h : Began P es m) : 0 < rd m .cu 0 ∧ rd m .cu 0 ≤ 16382 ∧ rd m .cu 1 = 0 := by
  obtain ⟨_, _, m₁, _, G, -, -, -, h⟩ := h
  have e : ∀ i < 16384, rd m .cu i = rd m₁ .cu i := fun i hi => by simp only [rd]; rw [show i % 2 ^ 32 = i by omega, h.cu i hi]
  have h1 := planned_le h (i := 1) h.pos (Nat.le_refl G)
  have h0 : _ < rd m .cu (16384 + 1) := h.up 0 h.pos
  have := h.high
  exact ⟨by rw [e 0 (by decide)]; omega, by rw [e 0 (by decide)]; exact h.row, by rw [e 1 (by decide)]; exact h.start⟩

theorem Did.worked' (h : Apart P ops fs) (hs : Stays P ops es K) (hg : (program P ops ts es K tied about).gate F) {ks : List Nat} {l : List ReadEv} (hd : Did P ops F.mem ks l m) (hn : ks.Nodup) :
    ∃ (s : Nat → Bytes) (u : Nat → List ReadEv), (∀ r, r ∈ l ↔ ∃ k ∈ ks, r ∈ u k) ∧ (∀ s' : Nat → Bytes, (∀ i ∈ ks, s' i = s i) → Chain P ops F.runs s' F.mem ks m) ∧
      ∀ k ∈ ks, F.Got k (s k) (u k) ∧ ∃ m, ∀ s' : Nat → Bytes, (∀ i ∈ ks, s' i = s i) → (program P ops ts es K tied about).Done F s' k m := by
  induction hd with
  | nil => exact ⟨fun _ => [], fun _ => [], by simp, fun _ _ => .nil, nofun⟩
  | @run ks l m a t l' m' hd hr ih =>
    obtain ⟨hn, hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨s, u, h1, hc, h2⟩ := ih hn'
    have ne : ∀ k ∈ ks, k ≠ a := fun k hk e => hn (e ▸ hk)
    obtain ⟨g1, m₂, g2, g3⟩ := hr.done h hs hg hd
    have old : ∀ s' : Nat → Bytes, (∀ i ∈ a :: ks, s' i = if i = a then t else s i) → s' a = t ∧ ∀ i ∈ ks, s' i = s i := fun s' e =>
      ⟨(e a (.head _)).trans (ite_eq_left rfl), fun i hi => (e i (.tail _ hi)).trans (ite_eq_right (ne i hi))⟩
    refine ⟨fun k => if k = a then t else s k, fun k => if k = a then l' else u k, fun r => ?_,
      fun s' e => g3 s' (old s' e).1 (hc s' (old s' e).2), fun k hk => ?_⟩
    · rw [List.mem_append, h1]
      constructor
      · rintro (⟨k, hk, hr⟩ | hr)
        · exact ⟨k, .tail _ hk, by show r ∈ (if k = a then l' else u k); rw [ite_eq_right (ne k hk)]; exact hr⟩
        · exact ⟨a, .head _, by show r ∈ (if a = a then l' else u a); rw [ite_eq_left rfl]; exact hr⟩
      · rintro ⟨k, hk, hr⟩
        change r ∈ (if k = a then l' else u k) at hr
        rcases List.mem_cons.mp hk with rfl | hk
        · rw [ite_eq_left rfl] at hr; exact .inr hr
        · rw [ite_eq_right (ne k hk)] at hr; exact .inl ⟨k, hk, hr⟩
    · rcases List.mem_cons.mp hk with rfl | hk
      · simp only [ite_eq_left]
        exact ⟨g1, m₂, fun s' e => g2 s' (old s' e).1 (hc s' (old s' e).2)⟩
      · simp only [ite_eq_right (ne k hk)]
        obtain ⟨x, m₃, y⟩ := h2 k hk
        exact ⟨x, m₃, fun s' e => y s' (old s' e).2⟩

theorem Did.worked (h : Apart P ops fs) (hs : Stays P ops es K) (hg : (program P ops ts es K tied about).gate F) {ks : List Nat} {l : List ReadEv} (hd : Did P ops F.mem ks l m) (hn : ks.Nodup) :
    (program P ops ts es K tied about).Worked F l ks :=
  let ⟨s, u, h1, _, h2⟩ := hd.worked' h hs hg hn; ⟨s, u, h1, h2⟩

theorem good_ok (h : Apart P ops fs) (hs : Stays P ops es K) : (program P ops ts es K tied about).MachineOk (Good P ops es) := by
  rintro x (⟨h1, h2⟩ | ⟨m₀, before, hb, hc⟩)
  · exact .inl ⟨[], nofun, h1 ▸ List.nil_prefix, h2⟩
  obtain ⟨⟨N, last, log, ks, h1, h2, h3, h4⟩, m, m₂, r, h5, h8, h9, h10⟩ := hc
  let F : Frozen (rStore P ops ts) := ⟨m₀, rd m₀ .cu 0, fun k => rd m₀ .cu (k + 1)⟩
  have hg : (program P ops ts es K tied about).gate F := ⟨hb, rfl, fun _ _ => rfl⟩
  have below : ∀ i < N, ∀ k ∈ ks i, k < rd m₀ .cu 0 := fun i hi => (h3 i hi).2.choose_spec.runs h
  refine .inr ⟨F, shown m₂ (r 0), ⟨hb.runs.2.2, hb.runs.1, ⟨before, last, N, log, ks, h1, h2, fun j hj => (h3 j hj).2.choose_spec.worked h hs hg (h3 j hj).1, fun k hk => ?_, below, ?_⟩, hg⟩,
    ⟨m, m₂, r, h5.stays hs (hs.start hb), h8, rfl⟩, h9, h10⟩
  · obtain ⟨j, hj, hk, -⟩ := h4 k hk; exact ⟨j, hj, hk⟩
  · intro i hi j hj k hki hkj
    obtain ⟨w, -, -, hw⟩ := h4 k (below i hi k hki)
    exact (hw i hi hki).trans (hw j hj hkj).symm

theorem image_ok {M : Im} (h : M.Whole ops fs es) (hs : Stays M.D.P ops es K) {tied : Frozen (rStore M.D.P ops ts) → Bytes → File → Prop}
    {about : ∀ {Φ : Table}, R.Fixed Φ → Frozen (rStore M.D.P ops ts) → Prop} :
    (program M.D.P ops ts es K tied about).MachineOk (Cpu.Performs M.img) := fun x hx => good_ok h.apart hs x ((machine_ok h).1 x hx)

end Soulgem.C
