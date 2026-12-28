module

public import Soulgem.Checker.Gate.Join
public import Soulgem.Checker.Gate.Whole

@[expose] public section

namespace Soulgem.GateW

open RO

/-! ### Arrays

For the declaration with number `i`: 94 its first constant, 106 how many it has, 95 how many types and 97 how
many recursors. From the search: 98 the declaration of a constant. -/

structure Decls (z : Scr) (nd nc : Nat) (I : Nat → Bool × Info) (ds : List Decl) : Prop where
  length : ds.length = nd
  consts : ∀ i : Word, ∀ h : i.toNat < ds.length, (z 106 i).toNat = ds[i.toNat].infos.length ∧
    (z 94 i).toNat + (z 106 i).toNat ≤ nc ∧
    ∀ k (h' : k < ds[i.toNat].infos.length), I ((z 94 i).toNat + k) = ds[i.toNat].infos[k]
  sizes : ∀ i : Word, ∀ h : i.toNat < ds.length, ∀ ts cs rs, ds[i.toNat] = .inductive ts cs rs →
    (z 95 i).toNat = ts.length ∧ (z 97 i).toNat = rs.length

def ownerOk : Stmt :=
  .set 102 (.peek 98 (v 101)) ;; RO.need (.lt (v 102) (v 113)) ;; .set 103 (.peek 94 (v 102)) ;;
  RO.need (.not (.lt (v 101) (v 103))) ;; RO.need (.lt (.sub (v 101) (v 103)) (.peek 106 (v 102))) ;;
  .ite (.eq (.peek 70 (v 101)) (.lit 0)) (RO.need (.eq (.peek 70 (v 103)) (.lit 0)))
    (RO.need (.not (.eq (.peek 70 (v 103)) (.lit 0))))

def typeIn : Stmt :=
  RO.need (.or (.not (.eq (.peek 104 (v 101)) (.lit 2)))
    (.and (.and (.eq (.peek 77 (v 101)) (v 103)) (.eq (.peek 98 (v 103)) (v 102)))
      (.or (.not (.eq (v 103) (v 101))) (.and (.not (.lt (.peek 97 (v 102)) (.peek 95 (v 102))))
        (.eq (.sub (.peek 97 (v 102)) (.peek 95 (v 102))) (.peek 76 (v 101)))))))

def partIn : Stmt :=
  RO.need (.or (.not (.eq (.peek 104 (v 101)) (.lit 3))) (.eq (.peek 98 (.peek 77 (v 101))) (v 102))) ;;
  RO.need (.or (.not (.eq (.peek 104 (v 101)) (.lit 4)))
    (.eq (.peek 98 (.peek 67 (.peek 60 (.peek 66 (v 101))))) (v 102)))

def owners : Stmt := forAll 101 (v 107) (ownerOk ;; typeIn ;; partIn)

structure OwnerAt (z : Scr) (nd nc j : Word) : Prop where
  decl : z 98 j < nd ∧ ¬ j < z 94 (z 98 j) ∧ j - z 94 (z 98 j) < z 106 (z 98 j)
  pure : z 70 j = 0 ↔ z 70 (z 94 (z 98 j)) = 0
  type : z 104 j = 2 → (z 77 j = z 94 (z 98 j) ∧ z 98 (z 94 (z 98 j)) = z 98 j) ∧
    (¬ z 94 (z 98 j) = j ∨ ¬ z 97 (z 98 j) < z 95 (z 98 j) ∧ z 97 (z 98 j) - z 95 (z 98 j) = z 76 j)
  ctor : z 104 j = 3 → z 98 (z 77 j) = z 98 j
  recr : z 104 j = 4 → z 98 (z 67 (z 60 (z 66 j))) = z 98 j

section
variable {m : Mem} {z : Scr} {l : Loc}

theorem owners_ok : owners.wp T (Tested [101, 102, 103] m z l
    (∀ j < l 107, OwnerAt z (l 113) (l 107) j)) m z l := by
  refine wp_mono (fun _ _ _ h => h) (wp_forAll [101, 102, 103]
    (fun j => OwnerAt z (l 113) (l 107) j) (by simp) (fun _ h => h 107 (by simp)) fun l' h hc => ?_)
  have e7 := h 107 (by simp)
  have e13 := h 113 (by simp)
  simp only [ownerOk, typeIn, partIn, wp_seq, wp_set, wp_test, wp_ite, Cnd.holds, Exp.eval, v,
    updL, ite_true, Nat.reduceEqDiff, ite_false, e7, e13]
  intro a1 a2 a3
  refine ⟨fun e e' a4 a5 a6 => ⟨⟨rfl, rfl, ?_, ⟨a1, a2, a3⟩, ⟨fun _ => e', fun _ => e⟩, ?_, ?_, ?_⟩, trivial⟩,
    fun e e' a4 a5 a6 => ⟨⟨rfl, rfl, ?_, ⟨a1, a2, a3⟩, ⟨fun h => absurd h e, fun h => absurd h e'⟩, ?_, ?_, ?_⟩,
      trivial⟩⟩
  all_goals first
    | exact fun e => a4.resolve_left fun h => h e
    | exact fun e => a5.resolve_left fun h => h e
    | exact fun e => a6.resolve_left fun h => h e
    | exact (h.set (by simp) _).set (by simp) _

end

section
variable {z : Scr} {n nc nd : Word} {N : Nat → Name} {I : Nat → Bool × Info} {f : File}
  {spell : String → List Nat} (hN : Names spell z n.toNat N)
  (hc : Consts z n.toNat nc.toNat N I) (hf : f.infos = (List.range nc.toNat).map I)
  (ht : (f.infos.map (·.2.name)).Nodup) (hd : Decls z nd.toNat nc.toNat I f.decls)
  (inj : ∀ a b : Word, a ≤ n → b ≤ n → N a.toNat = N b.toNat → a = b)
  (back : ∀ j < nc, z 66 j ≤ n ∧ z 67 (z 66 j) = j)
  (hb : ∀ j < nc, (z 104 j = 2 → TypeOk z nc j) ∧ (z 104 j = 3 → CtorOk z nc j) ∧
    NameOk z nc j)
  (ho : ∀ j < nc, OwnerAt z nd nc j)

include hd ho in
theorem held {j : Word} (hj : j < nc) : ∃ h : (z 98 j).toNat < f.decls.length,
    I j.toNat ∈ f.decls[(z 98 j).toNat].infos := by
  obtain ⟨h1, h2, h3⟩ := (ho j hj).decl
  have h : (z 98 j).toNat < f.decls.length := by rw [hd.length]; bv_omega
  obtain ⟨c1, c2, c3⟩ := hd.consts _ h
  refine ⟨h, ?_⟩
  have h4 : (z 94 (z 98 j)).toNat ≤ j.toNat := BitVec.le_def.mp (BitVec.not_lt.mp h2)
  have := c3 (j.toNat - (z 94 (z 98 j)).toNat) (by
    have h5 := BitVec.lt_def.mp h3
    rwa [c1, BitVec.toNat_sub_of_le (BitVec.not_lt.mp h2)] at h5)
  rw [Nat.add_sub_of_le h4] at this
  exact this ▸ List.getElem_mem _

include ht hd ho in
theorem numbered {d : Decl} (h : d ∈ f.decls) : ∃ i : Word, ∃ hi : i.toNat < f.decls.length,
    f.decls[i.toNat] = d ∧ ∀ x ∈ d.infos, ∃ j < nc, I j.toNat = x ∧ z 98 j = i := by
  have apart {a b : Nat} (ha : a < f.decls.length) (hb : b < f.decls.length) {x : Bool × Info}
      (h1 : x ∈ f.decls[a].infos) (h2 : x ∈ f.decls[b].infos) : a = b := by
    have h := ht
    rw [File.infos, List.map_flatMap, List.nodup_flatMap] at h
    have h := List.pairwise_iff_getElem.mp h.2
    rcases Nat.lt_trichotomy a b with hl | he | hl
    · exact absurd (List.mem_map_of_mem h2) (h a b ha hb hl (List.mem_map_of_mem h1))
    · exact he
    · exact absurd (List.mem_map_of_mem h1) (h b a hb ha hl (List.mem_map_of_mem h2))
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  have hi' : i < nd.toNat := hd.length ▸ hi
  have e : (BitVec.ofNat 32 i).toNat = i := by bv_omega
  refine ⟨.ofNat 32 i, by rwa [e], by simp only [e], fun x hx => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨c1, c2, c3⟩ := hd.consts (.ofNat 32 i) (by rwa [e])
  simp only [e] at c1 c2 c3
  have hj : (z 94 (.ofNat 32 i)).toNat + k < nc.toNat := by omega
  have hj' : BitVec.ofNat 32 ((z 94 (.ofNat 32 i)).toNat + k) < nc := by bv_omega
  have hI : I (BitVec.ofNat 32 ((z 94 (.ofNat 32 i)).toNat + k)).toNat = f.decls[i].infos[k] := by
    rw [show (BitVec.ofNat 32 ((z 94 (.ofNat 32 i)).toNat + k)).toNat = (z 94 (.ofNat 32 i)).toNat + k by
      bv_omega]
    exact c3 k hk
  obtain ⟨h1, h2⟩ := held hd ho hj'
  exact ⟨_, hj', hI, BitVec.eq_of_toNat_eq ((apart h1 hi (hI ▸ h2) hx).trans e.symm)⟩

include hN hc hf ht hd inj back hb ho in
theorem declsOK : f.DeclsOK := by
  have number {d : Decl} (h : d ∈ f.decls) : ∃ i : Word, ∃ hi : i.toNat < f.decls.length,
      f.decls[i.toNat] = d ∧ (∀ x ∈ d.infos, ∃ j < nc, I j.toNat = x ∧ z 98 j = i) ∧
        ∀ x ∈ d.records, ∃ j < nc, (I j.toNat).2 = x ∧ z 98 j = i := by
    obtain ⟨i, hi, e, h⟩ := numbered ht hd ho h
    refine ⟨i, hi, e, h, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl, h2⟩ := h y hy
    exact ⟨j, hj, rfl, h2⟩
  have same {j k : Word} (hj : j < nc) (hk : k < nc) (e : N (z 66 j).toNat = N (z 66 k).toNat) : j = k := by
    have ⟨a1, a2⟩ := back j hj
    have ⟨b1, b2⟩ := back k hk
    exact a2.symm.trans ((congrArg (z 67) (inj _ _ a1 b1 e)).trans b2)
  have mem {j : Word} (hj : j < nc) {i : Word} (hi : i.toNat < f.decls.length) (e : z 98 j = i) :
      (I j.toNat).2 ∈ f.decls[i.toNat].records := by
    subst e
    exact List.mem_map_of_mem (held hd ho hj).2
  have type {j : Word} (hj : j < nc) {t : IndType} (e : (I j.toNat).2 = .type t) : z 104 j = 2 ∧
      t.name = N (z 66 j).toNat ∧ t.all = namesAt z N (z 71 j) (z 72 j) ∧
        t.ctors = namesAt z N (z 74 j) (z 75 j) ∧ t.nnested = (z 76 j).toNat := by
    have ⟨_, h2, h3⟩ := hc.const j hj
    have ⟨h4, h5, h6, _⟩ := h3 t e
    have h1 := hc.raw j hj
    rw [e] at h1 h2
    exact ⟨h1, h2, h4, h5, h6⟩
  have first {j : Word} (hj : j < nc) (h2 : z 104 j = 2) : z 98 (z 77 j) = z 98 j := by
    obtain ⟨a, b⟩ := ((ho j hj).type h2).1
    rw [a, b]
  refine ⟨fun d h => ?_, fun d h t ht u hu => ?_, fun d h t ht c hc' hn => ?_,
    fun d h r hr t ht hn => ?_, fun ts cs rs h t ht => ?_⟩
  · obtain ⟨i, hi, rfl, hx, _⟩ := number h
    have key : ∀ x ∈ f.decls[i.toNat].infos, x.1 = false ↔ z 70 (z 94 i) = 0 := fun x h => by
      obtain ⟨j, hj, rfl, e⟩ := hx x h
      have := (ho j hj).pure
      rw [e, (hc.const j hj).1] at this
      rw [← this]
      obtain ⟨b, i⟩ := I j.toNat
      cases b
      · simp [kind]
      · cases i <;> simp [kind]
    by_cases h0 : z 70 (z 94 i) = 0
    · exact .inr fun x hx => (key x hx).mpr h0
    · exact .inl fun x hx => by simpa using mt (key x hx).mp h0
  · obtain ⟨i, hi, rfl, _, hx⟩ := number h
    obtain ⟨j, hj, e, rfl⟩ := hx _ ht
    obtain ⟨k, hk, e', h2', hn'⟩ := record_const hc hf hu
    obtain ⟨h2, b1, b2, _⟩ := type hj e
    obtain ⟨a1, a2, a3, _, _, a6, a7, _⟩ := (hb j hj).1 h2
    obtain ⟨s1, _, _, _, _, s6, s7, s8, _⟩ := (hb _ a1).1 a2
    constructor
    · intro hm
      rw [b2] at hm
      obtain ⟨p, hp, hpn⟩ := mem_namesAt.mp hm
      have hh : z 77 (z 77 j) = z 77 j := by
        have := s7 0 (by bv_omega)
        simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, a6, s6] at this
        exact same s1 a1 (congrArg (fun w => N w.toNat) this.symm)
      obtain ⟨c1, c2, c3, c4, _⟩ := s8 hh p (a3 ▸ hp)
      rw [a7 p hp, ← c2] at hpn
      have hk' := same hk c1 (hn'.symm.trans hpn)
      rw [← hk'] at c4
      have o1 := first hk h2'
      rw [c4, first hj h2] at o1
      exact e' ▸ mem hk hi o1.symm
    · intro hm
      obtain ⟨k', hk', e2, e3⟩ := hx _ hm
      obtain ⟨t2, t3, _⟩ := type hk' e2
      obtain ⟨_, _, d3, d4, d5, _⟩ := (hb k' hk').1 t2
      have hh : z 77 k' = z 77 j := by rw [((ho k' hk').type t2).1.1, ((ho j hj).type h2).1.1, e3]
      rw [hh] at d3 d5
      rw [b2]
      have hp : z 78 k' < z 72 j := by rw [← a3, d3]; exact d4
      exact mem_namesAt.mpr ⟨_, hp, by rw [a7 _ hp, d5]; exact t3⟩
  · obtain ⟨i, hi, rfl, _, hx⟩ := number h
    obtain ⟨j, hj, e, rfl⟩ := hx _ ht
    obtain ⟨h2, b1, b2, b3, _⟩ := type hj e
    obtain ⟨_, _, _, _, _, _, _, _, a9⟩ := (hb j hj).1 h2
    rw [b3] at hn
    obtain ⟨p, hp, hpn⟩ := mem_namesAt.mp hn
    obtain ⟨k, hk, e', h3, hn'⟩ := record_const hc hf hc'
    obtain ⟨c1, c2, c3, c4, _⟩ := a9 p hp
    have : z 67 (z 73 (z 74 j + p)) = k := same c1 hk (by rw [c2, ← hpn]; exact hn')
    rw [this] at c3 c4
    have := (ho k hk).ctor c3
    rw [c4] at this
    exact e' ▸ mem hk hi this.symm
  · obtain ⟨i, hi, rfl, _, hx⟩ := number h
    obtain ⟨j, hj, e, rfl⟩ := hx _ hr
    obtain ⟨k, hk, e', h2, hn'⟩ := record_const hc hf ht
    have h4 := hc.raw j hj
    have n1 := (hc.const j hj).2.1
    rw [e] at h4 n1
    obtain ⟨a0, _⟩ := (hb j hj).2.2 h4
    obtain ⟨s, hs'⟩ : ∃ s, r.name = t.name.str s := hn.elim (fun h => ⟨_, h⟩) fun ⟨_, h⟩ => ⟨_, h⟩
    have h60 : z 60 (z 66 j) ≤ n ∧ N (z 60 (z 66 j)).toNat = t.name := by
      obtain ⟨p1, ⟨s', _, _, p4⟩ | ⟨_, p4⟩⟩ := hN.name _ a0 (back j hj).1 <;>
        rw [← n1, show Info.name (.recursor r) = _ from hs'] at p4
      rotate_left; · cases p4
      injection p4 with p4 p5
      exact ⟨by have := (back j hj).1; bv_omega, p4.symm⟩
    have e6 := inj _ _ h60.1 (back k hk).1 (h60.2.trans hn')
    have := (ho j hj).recr h4
    rw [e6, (back k hk).2] at this
    exact e' ▸ mem hk hi this
  · obtain ⟨i, hi, ed, _, hx⟩ := number h
    obtain ⟨j, hj, e, rfl⟩ := hx (.type t) (by simp [Decl.records, Decl.infos, ht])
    obtain ⟨h2, b1, b2, _, b4⟩ := type hj e
    obtain ⟨a1, _, _, _, _, a6, a7, _⟩ := (hb j hj).1 h2
    obtain ⟨⟨o1, _⟩, o2⟩ := (ho j hj).type h2
    have h0 : 0 < z 72 j := by bv_omega
    have a7 := a7 0 h0
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, a6] at a7
    have hh : t.all.head? = some (N (z 66 (z 77 j)).toNat) := by rw [b2, head_namesAt h0, a7]
    obtain ⟨c1, c2, c3⟩ := hd.consts _ hi
    obtain ⟨s1, s2⟩ := hd.sizes _ hi ts cs rs ed
    constructor
    · obtain ⟨t0, ts, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ht)
      have := c3 0 (by simp [ed, Decl.infos])
      simp only [ed, Decl.infos, List.map_cons, List.cons_append, List.getElem_cons_zero, Nat.add_zero] at this
      rw [hh, ← (hc.const _ a1).2.1, o1, this]
      rfl
    · intro h3
      rw [hh, b1] at h3
      have h5 := same a1 hj (Option.some.inj h3)
      obtain ⟨o3, o4⟩ := o2.resolve_left fun h => h (o1.symm.trans h5)
      rw [b4, ← o4, ← s1, ← s2, BitVec.toNat_sub_of_le (BitVec.not_lt.mp o3)]
      have := BitVec.le_def.mp (BitVec.not_lt.mp o3)
      omega

end

end Soulgem.GateW
