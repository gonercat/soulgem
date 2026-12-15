/-! # Gaps between Spec_K and the Lean kernel (G1 to G45 and G-ALG)

Each entry names an input on which the kernel's algorithm and Spec_K could differ, what the kernel
does with it, and what Spec_K does. Nothing imports this module and it holds no declaration; the
text is kept out of `Soulgem.SpecK.Defs` (which points here) because Lake
rebuilds every importer of a module when its bytes change. Kernel citations are to the Lean 4 C++
kernel (`type_checker.cpp`, `inductive.cpp`, `inductive.h`, `level.cpp`, `quot.cpp`).

G1. Input: a constructor let (`mk : (let x : Prop := Prop; List NN) → NN`), or a let on a nested
  block's constructor spine (`mk : let X : Type := Prop; List SLn → SLn`). Kernel: refuses (NN:
  let-declaration type mismatch; SLn: invalid return type). Spec_K: refuses: `LetTyped` reads the
  kernel's translation (`elimE`'s types, lets kept), where NN's let value `Prop` does not have the
  let's type `Prop` (`TrK.letE` types the value; argued, with `letTyped false` as a sufficient check
  and no proof of the negation, so NN's refusal is argued, not proved); SLn has no nested record at
  any fuel, `buildK` refusing the translation's spine let (`sln_refused`).

G2. Input: a data field of a small one-constructor member with no all-proof fields (`Box.{1}`,
  `S.{1}`, `S.{u}`, the indexed `J`, the recursive `R`, the mutual `SA`, the nested `N`). Kernel:
  accepts: `infer_proj` types a data field of the member (type_checker.cpp 247-293);
  `check_constructors` reads a field type `proj S 0 x` (inductive.cpp 444-486); `reduce_proj` is the
  whnf of a projection of a constructor (type_checker.cpp 416-449). Spec_K: admits: the member is a
  π site (`piCtor?`), `piEnvK` adds its hidden projections and their iota rules (Spec's
  `Admits.smallProj`), and `TrK.projPi` reads the field through them, read back as the kernel's
  projection (`toExprK`'s `proj` family). Witnesses `boxProj1B_admitted`, `sA_admitted`,
  `jA_admitted`, `rA_admitted`, `nA_admitted`, `wK_admitted`, `m_admitted` (with `m2_refused`),
  `hh_admitted` and `k_admitted` (`hh : proj S 0 c0`, then `k := proj Q 0 hh`, as `AdmitsK.defn`
  steps with one fact each, `hhFact` and `betaFact`; controls `hh_needs_fact`, `hh_needs_rules`,
  `k_needs_fact`, `k_needs_beta`; `k_readback` checks the `inferK` and `whnfK` premises). The
  closure `ZSteps`/`linkB` carries no π constant, so the link refuses an item whose image names one.

G3. Input: definitions whose projections' majors' types reduce through a plain block's recursor on a
  constructor or literal major (Init's `._f`). Kernel: accepts. Spec_K: `whnfK`'s iota step reads
  Spec's own rules (`iotaOf`); admitted by `iotaCtorK_admitted` at `covIotaCtor` (`CQ.rec` on `CQ.mk
  0 0`) and `iotaLitK_admitted` at `covIotaLit` (`Nat.rec` on the numeral `1`, a literal after
  whnf).

G4. Input: a one-constructor, no-index block that Spec's eta reads as non-recursive while the
  kernel's `is_rec` holds: a member is named in a parameter domain or only inside a dead let of a
  constructor type, so the image (parameters dropped by `dropPis`, lets substituted by `TrK.letE`)
  names none (`(let _x : Type := PL; Nat) → PL`, `RL`; `PQL`, `UQ`, `RQ`). Kernel: accepts each;
  `is_rec` is true (`find` over every Pi binder domain of every constructor type as stated,
  parameters included, inductive.cpp 296-317), so there is no structure or unit eta
  (type_checker.cpp 859, 1116-1126) and `is_non_rec_structure` is false (inductive.cpp 28-33).
  Spec_K: admits with no eta rule: `AdmitsK.plain` leaves `plainEnvK tys b env'`, which adds Spec's
  eta rules only when `isRecTys tys` is false, and `toAdmits` maps the other case to
  `Admits.plainNoEta`. `isRecTys` equals the kernel's `isRec` on every block checked (observed, not
  proved); the parameter-domain shape is exercised by planted blocks only, since a mutant that drops
  parameter domains differs from the kernel on those and on no other block checked. The iota sites
  read `isRecK E`.

G5. Input: a one-constructor type whose level may be zero, with a field variable in a result
  argument only under a let or an mdata (`RS` WI, WM; control WC). Kernel: accepts, eliminates into
  `Prop` only (`elim_only_at_universe_zero` reads the stated arguments). Spec_K: admits: `rawSmall`
  reads the stated declaration, `recPinB`'s zero arm compares the recursor at motive level zero,
  `smallRec` pads its name (`wi_admitted`, `wm_admitted`; `wiLarge_refused`).

G6. Input: a field whose stated domain is a let or an mdata around `optParam` (`RS` WA2; control
  WAc). Kernel: accepts, keeps the annotation in the recursor's binder (`consume_type_annotations`
  in `mk_local_decl_for` strips `optParam`, `autoParam`, `outParam` and `semiOutParam` repeatedly
  from the head, and a let or mdata at the head stops it). Spec_K: admits: `recPinB` compares
  through `annNorm` (`wa2_admitted`; twin refused, `wa2_twin_refused`; `wa2_recPin_needs_annNorm`).

G7. Input: a member applied to anything but the block's levels and parameter variables, at an
  occurrence Spec_K's reading removes: under a definition (`S13`, `R13`), a beta redex (`S13B`), a
  nested occurrence's argument (`R14`), a dead let (`S13L`) or a constructor's parameter domain
  (`PQfn`), in a plain, a nested or a core declaration (a forged `Nonempty`). Kernel: refuses
  (`check_uniform_ind_occs`, inductive.cpp 122-152). Spec_K: refuses: `uniformK`, the kernel's check
  on the stated declaration, is a premise of `AdmitsK.plain`, `AdmitsK.nested` and the inductive
  case of `AdmitsK.core` (`coreLogK`).

G8. Input: a let before a member type's first parameter binder (`RS` SG; control SG0). Kernel:
  refuses ("incorrect number of parameters"). Spec_K: admits: `teleK` reads the telescope after zeta
  (argued).

G9. Input: a large structure whose level may be zero, with a dependent field (`ppd_eta`). Kernel:
  accepts, and gives it structure eta (`is_non_rec_structure` has no level test). Spec_K: admits:
  `etaCtor?` has no level clause (Spec's Eta.lean), so the record carries the eta rule, and
  `ppd_eta` at `PolyPropDep.{1}` is admitted through `AdmitsK.thm` with the eta step as a checked
  fact (`etaStepAt`; `ppd_eta_admitted`, control `ppd_eta_needs_fact`; `ppd_is_eta_site`,
  `ppd_eta_fact`).

G10. Input: a projection on an indexed one-constructor type or on a recursive structure. Kernel:
  accepts (`infer_proj` has no index or `is_rec` test). Spec_K: an image through `projVR` at a
  member site of a plain record (`TrK.projM`, `siteOfAll`) and of a nested record (`msiteOfBlock`
  over the translated record's user members, `nestedE`); admitted by `projRecK_admitted`,
  `projIdxK_admitted` and `projNestK_admitted` at `prP`, `ixP` and `nrP`.

G12. Input: a member of a mutual block with one constructor and no index, in a block no constructor
  of which names a member, whose recursor is large or whose fields are all proofs (`unit UA`, `unit
  UB`, `eta MA`, `eta MB`). Kernel: accepts, and gives it structure eta and unit-like defeq
  (`is_non_rec_structure` reads the member's constructor and index counts and the block's `is_rec`).
  Spec_K: admits: `etaCtorM?` and `etaRuleM` (Spec's Eta.lean) give each such member an eta rule
  whose fields are read through the member's recursor (`projVM`: the member's motive types the
  field, every other member gets `λ is z, T → T` and its minors `λ fs t, t`); the eta theorems at
  `MA`, `MB`, `UA.{u}` and `PA.{u} P` are admitted through `AdmitsK.thm` with the eta step as a
  checked fact (`ma_eta_admitted`, `mb_eta_admitted`, `ua_eta_admitted`, `pa_eta_admitted`; controls
  `*_needs_fact`; `*_shape`'s `etaRule.isNone`).

G13. Input: definitions whose projections' majors' types reduce only by structure eta or K on the
  major (inductive.h 88-97), by a recursor of a `Core.coreEnv` block (`Eq`, `Iff`, `Nonempty`), by
  the quotient rule (`Quot.lift`, `Quot.ind`), by a projection of a constructor, by unfolding a
  theorem, by a `let` applied to arguments, or on a string literal major (`covIotaK`,
  `covIotaEqRefl`, `covIotaQuot`, `covDX`, `covStrLit`, `covUni`, `covEmpty`, `covLetApp`,
  `covProjCore`, `covProjApp`, `covBoolProjMajor`). Kernel: accepts. Spec_K: `whnfK` takes each step
  (`whnfS`, `whnfAt`: Spec's own rules and `Core`'s, never `KRec`). K on a block whose result level
  is zero up to normalization (`init_K_target`'s `normalizes_to_zero`) has no index check: the
  typing premise of `TrK.proj` is the check (`kLikeK_admitted`, `kIdxDefeqK_admitted`;
  `k_noindexcheck` shows the reduction; `covBad`, which the kernel refuses because the K major's
  indices differ, gets an image whose declaration is refused). Eta applies only to a structure whose
  sort is not zero up to normalization (`is_prop`; `pand_eta_twin`). A string literal's constructor
  form `String.ofList ..` is whnf'd before iota or a projection, as in the kernel. Admitted by
  `iotaEtaK_admitted` .. `iotaNeK_admitted`.

G14. Input: a Nat literal (a string literal's characters are Nat literals, so this reaches them) in
  a log whose Nat block is not Spec's `natBlock` (`addDecl` accepts `def x : Nat` with value the
  literal 5, 300 or 2^64 over a three-constructor `Nat` in an empty environment). Kernel: accepts
  (`infer_lit` types a literal at the constant `Nat` and reads no block). Spec_K: refuses:
  `TrK.litNat` needs `NatRec rec` (Spec's Nat record admitted), so the literal has no image. This is
  by design: the image's meaning, `natB_defeq_unary`, reads Spec's Nat block through `NatIn`; a log
  that admits the Prelude `Nat` has `natBlock` as its `buildK` record, by `rfl`.

G15. Input: a structure, or a member of a non-recursive mutual block with one constructor and no
  index, that is not large and has a data field, used by structure eta with no projection written or
  by its recursor on a major that is not a constructor application (`to_cnstr_when_structure`) (`ETA
  box_unit_eta`: `∀ x : Box.{1} PUnit, x = Box.mk PUnit PUnit.unit`; `ETAM sa_unit_eta` at `SA.{1}
  PUnit`). Kernel: accepts (structure eta, then unit-like defeq on the field). Spec_K: admits:
  `piEnvK` adds the member's π eta rule `x ≡ mk ps (π ps x)` (Spec's `Admits.smallEta`) when the
  stated block is not recursive (`isRecTys`), Spec's `nonRec` holds and the member has no index;
  `box_unit_eta` and `sa_unit_eta` are admitted with one fact each (`box_unit_eta_admitted`,
  `sa_unit_eta_admitted`, each with a control that the checker needs the fact). The block's own eta
  rules stay empty (`box_no_etaRule`, `sab3_pi`). A recursive or indexed member keeps no eta rule,
  as in the kernel (`r_no_eta`). The recursor half (`to_cnstr_when_structure` on a variable major)
  is witnessed by `SpecK.T9.t9_admitted`: `f x p := p` at `T x := And.rec … (Box.rec … x)` is
  admitted with one fact, built by `t9Fact` (delta, the π eta step on `x`, iota, two congruences);
  controls `t9_needs_fact`, `t9_eta_rule_needed`; the kernel refuses the same shape over `Bool.rec`
  (`fBad`). A producer of such logs must supply facts of the shape `t9Fact`, `hhFact` and
  `etaStepAt` give.

G16. Input: a projection whose major is a projection at a member site of an indexed one-constructor
  type (`IQ : Nat → Type` with `IQ.mk (q : Nat × Nat) (r : Bool × Bool) : IQ 0`, `x.0.1`). Kernel:
  accepts: `infer_proj` requires `nparams + nindices` arguments (type_checker.cpp 263) and
  instantiates the constructor type at the `nparams` parameters only (268-273), so field `i` of `IQ
  0` is read at its own binder. Spec_K: `inferK`'s projection arm reads `siteInfo`'s `(constructor,
  nparams, nidx)`, requires `np + ni` arguments and instantiates at `as.take np`; admitted by
  `projIndexedK_admitted` at `covIdx` (instantiating at all `np + ni` arguments would read field 1's
  binder for `x.0` and refuse the image).

G17. Input: a nested block whose kernel recursors eliminate into `Prop` only while Spec's record is
  large (the nested counterpart of G5's `rawSmall`). Kernel: accepts. Spec_K: admits only at
  agreeing levels: a nested record has at least two types (a user type and `aux ≠ []`), so its
  `large` is the level's never-zero test (`nested_large`, `large_of_two_le`), the kernel's rule for
  more than one type (`elim_only_at_universe_zero`, inductive.cpp 510-520, read from source), on the
  level `LevelPin` ties to the kernel's; a kernel recursor into `Prop` facing a large record needs
  two different levels, which `LevelPin` excludes (`Prop` nested through `And`: kernel `numNested
  1`, Spec_K `large false`, `nestedPin true`). Admitted by `nestedLargeK_admitted` at
  `SpecK.CritOH2c.Q`; a zero arm in `nestedPinB` would be dead code.

G18. Input: a constructor type whose nested occurrence lies only in a `let` value that the body does
  not use (`ULB.mk : (let X : Type := List ULB; Prop) → ULB`). Kernel: accepts: `replace_all_nested`
  visits the let value and nests `List ULB` (`numNested 1`, `ULB.rec_1`; inductive.cpp 1122-1125).
  Spec_K: admits: `notNested` is false, as in the kernel's route (`ulb_not_plain`); `elimK` reads
  the kernel's term with the let kept, so every `nestedE` result has one auxiliary type
  (`ulb_aux_one`) and `ulbK_admitted` derives `List`, then `ULB`, through `AdmitsK.nested`.

G19. Input: a string literal in a log where `Char.ofNat`, one of the seven constants of its
  expansion (`strCoreConsts`), is missing or at a type other than `Nat -> Char` (fixtures `litA`:
  missing, `litL`: at `Nat -> Nat`); of the other six (`Char`, `List`, `List.nil`, `List.cons`,
  `String`, `String.ofList`): `String.ofList` missing is G29; any of the six at another type, or one
  of the first five missing while `String` is declared, is excluded (`PinExcl [String]`, `PinExcl
  [String.ofList]`); with `String` missing the kernel refuses the literal. Kernel: accepts the
  literal at the constant `String`, reading no environment (`infer_lit`, type_checker.cpp 315-321):
  `def x : String := "a"` accepted, `def x : Nat := "a"` refused. Spec_K: admits the literal at
  `String` whatever the seven constants are: its image is the literal constant `.const (litName s)
  []`, typed `String` by its introduction (`LitsIntro`: `litVal s`, whose value `templ s` names
  `String`'s own closure and none of the seven), so `def x : Nat := "a"` is refused and `def x :
  String := "a"` is admitted (`C5Fx.litA` with `Char.ofNat` missing, `C5Fx.litL` with `Char.ofNat :
  Nat -> Nat`).

G20. Input: a string literal of n characters (cost) (fixtures `litA`, `litL`). Kernel: one
  expression leaf. Spec_K: one leaf: the image is `.const (litName s) []`, and Spec_K never types a
  template: a literal's introduction cites `templ_hasType` and every `LitsEq` step cites
  `strC_defeq_templ`, under the hypotheses `TemplCore0` and `TemplCore` (once `String.ofList` is
  declared) of the environment, which no Spec_K code checks; they were only observed to hold (the
  template names, the pins' byte-identity, and the kernel's `strC' s = "s"` on every string literal
  of Init), not proved. Whether Lean's literal and Spec's `templ s` are one term was not measured.

G21. Input: a log whose `StrCore` holds and whose `String.ofList` or `Char.ofNat` has a body that
  identifies different arguments (`Char.ofNat := fun _ => Char.mk 0`). Kernel: refuses two different
  literals at once (`quick_is_def_eq`, type_checker.cpp 798-820, the `Lit` case at 817-818), so `Q
  "a" -> Q "b"` is refused though `Q "a" -> Q (String.ofList [Char.ofNat 98])` is accepted: the
  kernel is not transitive there. Spec_K: refuses `Q "a" -> Q "b"` as the kernel does: the images
  are the distinct constants `litName "a"` and `litName "b"`, and neither is equated with its
  expansion, since `strC s ≡ templ s` fails under this `Char.ofNat` (`LitsEq`'s premise). It also
  refuses `Q "a" -> Q (String.ofList [Char.ofNat 98])`, which the kernel accepts (argued from the
  premises; not run).

G22. Input: an auxiliary recursor `T.rec_i` whose container (the head of its auxiliary type's key)
  is a user type of a nested record, so its iota reads the facts of a nested inductive (`TR.rec_1`,
  container `Rose`, itself nested in `List`; `KT1 r0` reduces to `Type` only by that iota; control
  `TR.rec_2`, container `List`). Kernel: accepts: `inductive_reduce_rec` reads the major's head's
  `inductive_val`, plain or nested (inductive.h 75-119). Spec_K: `iotaOfNested`'s auxiliary branch
  reads the container's parameter count and `is_non_rec_structure` through `indFactsOf`
  (`RBlock.find`, a plain or a nested record), with the flag `isRecK E C`, the kernel's `is_rec` of
  the stated declaration that declares `C`. Reading Spec's field certificates instead gives the
  wrong structure test for `R.node : β → K (Ph (R β)) → R β`, `K _ := Nat`; reading the image's
  fields misses parameter domains and dead lets (G4). `TS.rec_1` (container `S`, a plain structure)
  has `structLike` true and `TV.rec_1` (container `RV`, nested) false, and `whnfK` and
  `Lean.Kernel.whnf` agree on both; a container whose member is named only in a dead let (`RBu`) has
  `structLike` false. Admitted by `nestedContainerIotaK_admitted` at `WT1 : KT1 r0`.

G23. Input: a block nested through a core inductive of `Core.coreEnv` (`PN : Prop` with `mk :
  Nonempty PN → PN`, `PNA`; control `PA`). Kernel: accepts all three: `is_nested_inductive_app`
  takes any inductive of the environment (inductive.cpp 1011-1043); only `Nonempty` can be nested in
  an accepted block (an `Eq` or `Iff` nesting is refused, inductive.cpp 383-386 and 429-430).
  Spec_K: admits `PN` and `PNA`: the core step records `Nonempty`'s block (`coreRecK`; Spec's
  `Admits.coreRecord` with `Core.nonemptyBlock`), so `elim` finds the container. `Eq` and `Iff` get
  no record: `elimE` reads their log entries, and `nestedE`'s auxiliary-head guard refuses a
  translation whose auxiliary key's head has no record. Admitted by `nonemptyPNK_admitted` and
  `nonemptyPNAK_admitted`.

G24. Input: a block nested through a container whose record has a field that is plain by its
  certificate and names the container's block in its type as written, under a definition whnf
  removes (`T.mk : R T → T`, `R.node : β → K (Ph (R β)) → R β`, `K _ := Nat`; dual `TV` over `RV`,
  the occurrence visible). Kernel: accepts `T`, `TV`, `T3`, `T4` and `T7` to `T12`. Spec_K: admits:
  `FieldCorr`'s plain case also holds when the field is read through the container's restoration and
  its occurrences of the container's types are uniform (`uniformOcc`, Spec's WF.lean); the plant
  `T13`, which that rule leaves out, is refused. Admitted by `nestedFieldK_admitted` at `T`.

G26. Input: a core declaration (`Eq`, `Iff`, `Nonempty`) whose stated types differ from `base`'s
  only inside a dead let that names the block's own constants before the kernel declares them (C3,
  C5), nests the block (C4) or is not uniform (C1). Kernel: refuses: C1, C3
  (`declare_inductive_types`), C5 (`check_constructors`) and C4 (`elim_nested_inductive_fn`), each
  from the empty environment (C3 to C5 were first read from the kernel source). Spec_K: refuses: the
  core step asks `coreLogK` (`scopeK`, `stagesK`, `notNested`, `uniformK`) of the stated
  declaration.

G27. Input: a log that names a constant before the entry that declares it: a `base` constant before
  its core entry, from any step, a core entry naming its own block's constants before the kernel
  declares them (C3, C5), a repeated core entry, a `.quotDecl` before `Eq` or after an `Eq` of
  another raw shape. Kernel: refuses (unknown constant, `check_name`, `check_eq_type`). Spec_K:
  refuses: `scopeK` and `stagesK` on every step, `freshK` and `quotK` on the core step.

G28. Input: a log that declares a `base` name with a constant other than `base`'s: a user
  declaration of that name (QR1: `def Eq` first) or a core-named inductive of another shape (NEdiff;
  EqNp1: `Eq` with `nparams` 1, which `check_eq_type` does not read, quot.cpp 19-45). Kernel:
  accepts. Spec_K: admits: acceptance is `AcceptsK E := ∃ S, Closed S ∧ AdmitsK (coreEnvOf S) E ..`,
  so a log that binds a base name is read over the sub-base without that name's group; every by-name
  answer about a core inductive is gated on `base` (`RecView.core`, `quotOn`); a `.quotDecl` after
  the log's own `Eq` is `quotU` (Spec's `Admits.quot`, Lean4Lean's `QuotReady`/`addQuot`). Witnesses
  W1-W8, W11, W12 and W17 (QR1, NEdiff, EqNp1 with and without `.quotDecl`, user `Nonempty` and
  `Iff` structures projected) are admitted, as are W16 (a user `Quot` with a projection, which
  `addDecl` accepts and a replayer refuses on `Quot`'s parameter count) and the controls W0, W13,
  W15; W9 and W10 are refused. Admitted by `qr1K_admitted`, `neDiffK_admitted` and `eqNp1K_admitted`
  from the empty sub-base `coreEnvOf []`. The mirror K-b admits W4-W8 through `quotU` with both of
  its premises read, `quotK` and `QuotReady`.

G29. Input: a string literal entered before `String.ofList` is declared: `_lit` introduces it at its
  template `templ s` (which names `String`'s own closure), its expansion `strC s` is not ready
  (`litReady`), and its equation waits for the step that declares `String.ofList` (`LitsEq`); the
  class is an entry whose environment lacks one of `String.ofList`, `List.nil`, `List.cons`,
  `Char.ofNat`, `Char`; of it, `Char.ofNat` missing is G19, and `List.nil`, `List.cons` or `Char`
  missing leaves `templ s` untyped, so `_litq` or `_litv` takes the literal (G33). Kernel: accepts
  (`infer_lit` reads nothing; the five are built by name only at three expansion sites). Spec_K:
  admits: the literal is the constant `litName s : String`, introduced inside the step that consumes
  it (`LitsIntro`, `LitsPre`) and equated with `strC s` once the log declares `strC s`'s names
  (`litReady`, `LitsEq`); `Admits` gains the matching `opaque` introduction and `litEq` step and
  reserves the root `_lit`, which Tr escapes (`escLit`). Witness `SpecK.WG29.litOrderK_admitted`: a
  log from the empty environment (`Core.coreEnvOf []`) declaring `String`'s closure as `templ ""`
  names it, then `G29.litA := ""`, whose `defnL` entry introduces the literal at `_lit` and equates
  nothing, then `String.ofList`, whose entry equates it (`strC "" ≡ templ ""` by `stepA` steps,
  `defnLOut`). Measured, not proved: over the string-literal entries of Init this reading refuses
  none that the kernel accepts, and a sample of every 256th entry of Mathlib refused none; such a
  sample sees any run of 256 or more consecutive refusals, and a narrowing spread thinly through the
  log is bounded only statistically.

G30. Input: before `String.ofList` is declared, `String.rec m minor "" = 0` by `rfl` with a minor
  that ignores the field. Kernel: refuses (the literal does not unfold), while it accepts the same
  statement at a variable of type `String` by structure eta. Spec_K: admits: Spec's conversion is
  closed under substituting a literal for a variable. This direction cannot be closed; no instance
  was found in Init (observed).

G31. Input: a character that Spec reads through the template where the kernel cannot unfold the
  expansion. Kernel: refuses (argued; the only observation is that with `String.ofList` absent the
  kernel proved `strB s = templ s` for none of the Init literals tried). Spec_K: admits; no instance
  was found in Init (observed).

G32. Input: a log whose `String.ofList` body is not Prelude's, so `strC s ≡ templ s` fails (a
  `Char.ofNat` body that is not Prelude's is G35's: `strC` never names `Char.ofNat`). Kernel:
  expands the literal through whatever body the names have (argued from
  `string_lit_to_constructor`'s use at the three expansion sites); accepts a log with such a body
  whose literal reaches no expansion site (`String.ofList` returning the empty string's bytes, then
  `def x : String := "a"`). Spec_K: refuses at the step that makes the literal ready when a template
  types (the equation is mandatory there: `LitsEq` asks `strC s ≡ templ s`, or `strCQ s ≡ templQ s`
  under `_litq`), and at each check that needs an expansion when none types (`_litv` has no
  equation). Spec_K's refusal is by design only for the members of this class with no model, which
  may be none (the kernel trusting the names' bodies is where it accepts an environment with no
  model; argued, not run); the members with a model (probes with a `String.ofList` body returning
  the empty string's bytes and with renamed constructors, accepted by the kernel) are a gap. No
  instance was found among the literals of Init and Mathlib (observed: each passes `strC s = "s"` by
  `rfl` in the kernel, but for the longest literal, which was not checked).

G33. Input: a string literal in a log whose template constants (`Eq.refl`, the `Fin`, `Char` and
  UTF-8 proofs, or `String`'s closure; Soulgem/Spec/Lit.lean) are not Prelude's, for example a log
  whose own `Eq` has the constructor `Eq.mk` or whose `String` is a one-constructor inductive.
  Kernel: accepts: `infer_lit` reads only `String`, and an expansion names only `String.ofList`,
  `Char.ofNat`, `List.cons` and `List.nil`. Spec_K: accepts: a literal whose template does not type
  is introduced under `_litq`, its template with each proof position an opaque slot at the log's own
  constructor domain (`LitsIntro.newQ`), and equated with `strCQ s` (`LitsEq.consQ`,
  `Admits.litEqQ`); else under `_litv`, opaque at a closed `String` and no equation
  (`LitsIntro.newV`); the three roots are exclusive (`LitsIntro.functional`) and no user name has
  one (`isLitNameG_escLit`, `escLit_ne_newRoots`). Residues: an environment with the literal that
  has no model (an empty `String`), refused by design for soundness; an environment with a model but
  no closed `String` term at the literal, refused though the kernel accepts; a `String.ofList` body
  that is not Prelude's (G32) and a `Char.ofNat` body that is not Prelude's (G35).

G34. Input: a nested block whose stated type reaches its sort only through a projection, iota (a
  recursor, or a recursor on a Nat literal) or quotient step: `TN : P.1` with `P : Type 1 × Nat :=
  (Type, 0)`. Kernel: accepts (`check_inductive_types` whnfs the type before `ensure_sort`,
  inductive.cpp 253-276). Spec_K: accepts, plain and nested: `LevelPin` reads its level as `buildE`
  reads a plain block's, from `teleK` over `whnfK` with `E`'s definitions, the records before the
  block and Spec's `env`, so it takes the projection, iota and quotient steps the kernel's whnf
  takes. A Nat-literal arithmetic tail (`Nat.gcd 4 6`, `Nat.div 6 4` under `Nat.rec`) is reached by
  `whnfK` unfolding the operations' definitions where the kernel computes them (`reduce_nat`,
  type_checker.cpp 668-697). On nested tails `NestedWF`'s typing conjuncts hold by the kernel's
  conversion and not syntactically (`checkWF` and `FamsOK`: the stated type `TyP` against `Type`,
  kernelDefEq true). The non-positive twin `Bad2I` at an iota tail is refused after the pin, at the
  translated block's `buildK`, and the pin gives no level to a tail that reduces to a type that is
  no sort (`bad2I_stages`). The pin is looser than the kernel where `whnfK` is: K with no index
  check (G13) gives `(h : @Eq Nat 0 1) → @Eq.rec Nat 0 (fun _ _ => Type 1) Type 1 h` level 1 where
  the kernel throws `type expected` (`p2_pin_loose`); there the nested step refuses only if
  `NestedWF`'s typing premise fails, as the plain step only if `WF` does (Spec_K's refusals are best
  effort). Admitted by `projTailK_admitted`, `iotaTailK_admitted`, `natLitTailK_admitted` and
  `quotTailK_admitted` at KTail.lean's `TyP.N`, `TyI.N`, `TyN.N`, `TyQ.N`.

G35. Input: a string literal in a log that lacks, or has not yet declared, a name the kernel's
  literal expansion reaches by name. `string_lit_to_constructor` builds `String.ofList
  (List.cons.{0} Char (Char.ofNat n) ... (List.nil.{0} Char))` from `String.ofList`, `List.cons`,
  `List.nil`, `Char` and `Char.ofNat`, with each code point a `Nat` literal (inductive.cpp
  1356-1368, 1382-1389); its three call sites are the iota major (inductive.h 95), the projection
  major (`reduce_proj_core`, type_checker.cpp 418, which then reads the whnf head with `env().get`,
  so a stuck `String.ofList` is an unknown constant) and the comparison against `String.ofList _`
  (type_checker.cpp 1104); lazy delta reaches the projection site through an abbreviation such as
  `String.bytes`. What the expansion reaches through `String.ofList`'s body is G32's; through
  `Char.ofNat`'s (with `Char.ofNatAux` and `Nat.isValidChar`) it is this row's: the kernel reduces
  `Char.ofNat n` by the log's body where Spec_K's readiness compares template characters, so a log
  whose `Char.ofNat n` does not reduce to the template's character is refused by the kernel and
  admitted by Spec_K (`"a" = String.ofList [Char.ofNat 97]` with `Char.ofNat` declared as the
  constant `'\0'`). Kernel: refuses wherever its algorithm reaches an expansion site and a named
  constant is missing: `"ab" = String.ofList [Char.ofNat 97, Char.ofNat 98]` with `Char.ofNat`
  renamed is refused with `unknown constant 'Char.ofNat'`; `"a".bytes = id "a".bytes` with
  `String.ofList` or `Char.ofNat` missing is refused. Spec_K: admits: the literal is the opaque
  `_lit s` until it is ready, and readiness asks the constants of `strC s`, which are built from
  template characters and never name `Char.ofNat` (Spec/Lit.lean `strC`); a check that holds without
  the expansion (delta and beta with the literal opaque, structure eta) admits whatever names are
  missing (argued). This direction is open and its population was not measured; refusing would need
  a Strict clause, not built: each name the expansion reaches by name declared before any literal
  step that would reach an expansion site, and `Char.ofNat n` reducing to the template's character
  at each code point of the log's literals.

G36. Input: a constructor type whose let value holds one nested occurrence and whose body holds
  another, the value's first (`OL`: `mk : (let X : Type := List OL; (fun A B : Type => B) (List
  (List OL)) X) → OL`). Kernel: accepts, `numNested 2`, auxiliary types in visiting order `List OL`,
  then `List (List OL)`. Spec_K: admits: `elimK` visits the let value first, as
  `replace_all_nested`, so the auxiliary order and the recursors `OL.rec_1`, `OL.rec_2` match (a
  reading that took the let-free image would meet `List (List OL)` first; read from source, not
  run); `NestedWF`'s typing needs the beta step `(fun A B => B) aux₂ aux₁ ≡ aux₁`. Admitted by
  `olK_admitted` at `OL`; the derivation is also built for the redex-free `OLU`, `mk : (let X : Type
  := List OLU; List (List OLU)) → OLU` (`oluK_admitted`, `oluRecs_nested`).

G37. Input: a block nested through a container whose constructor type has a let that holds a nested
  occurrence of the container's parameter (`C α` with `mk : (let _ : Type := List α; α) → C α`, then
  `T` with `mk : C T → T`). Kernel: accepts, `numNested 2` (`C T`, then `List T` from `C`'s
  instantiated let). Spec_K: admits at the stage level: `elimK` instantiates the container's
  constructor with its let kept and nests `List T`, as the kernel; `tK_admitted` derives `C`'s plain
  step, then `T`'s nested step with the kernel's three recursors.

G38. Input: a nested block with two auxiliary types whose kernel keys differ only where `trF` loses
  information: a let or `mdata` around a container argument beside the bare one (`DK` with `mk :
  List (let X : Type := DK; X) → List DK → DK`, and `MD` with `mdata`), or a container whose own two
  slots have one `trF` key (`GDK α`). Kernel: accepts, `numNested 2` for `DK` and `MD`
  (`m_nested_aux` compares by `is_equal`, which keeps lets and `mdata`). Spec_K: admits:
  `familiesForK` reads each family off the kernel's run of auxiliary types and each slot off the
  kernel's own keys, so slots and auxiliary types are related by key (`KeyRel`); grouping by `trF`
  key would give `DK` one family for two auxiliary types and `FamsOK`'s permutation would fail.
  Admitted by `dkK_admitted` and `mdK_admitted` through `AdmitsK.nested`.

G39. Input: a nested block whose container slots and auxiliary types are not one-to-one at the
  block's arguments: two slots that one auxiliary type stands for (TW: `GUL2.{0,0}`'s `GWr.{u}` and
  `GWr.{v}` slots), or one slot that two auxiliary types stand for (X1T: `X1C`'s `GWr` slot as
  `GWr.{succ u}` and `GWr.{max 1 (succ u)}`); also a container with two parameters at one argument
  (`G2 α β` with the one constructor `mk : α → β → List (α × G2 α β) → List (β × G2 α β) → G2 α β`,
  nested as `G2 T T`), two slots equal only after level instantiation (`GUL.{u,v}` with `ULift.{u}
  (GUL α)` and `ULift.{v} (GUL α)`; `CGX.{0}`, whose slots meet only after `mk_max` folds `max 0
  0`), three slots at one auxiliary type, mutual and indexed containers, and `mk_max`/`mk_imax`
  level forms at many instantiations. Kernel: accepts, `numNested 3` for `G2 T T`: `m_nested_aux`
  finds `List (T × G2 T T)` for the second slot. Spec_K: admits: `FamsOK` ties no slot to an
  auxiliary type by index: an auxiliary type stands for every slot whose key is level-equal to its
  own at the family's arguments (`KeyRel`, Spec/WF.lean), every such pair passes `SlotCorr`, every
  slot has one, and every auxiliary type has a slot (`Covered`), so several slots may stand for one
  auxiliary type and several auxiliary types for one slot. The set model shows that two slots of one
  auxiliary type read one record carrier at typed parameters (`slot_view`, `slot_agree`,
  Model/NestedFrame.lean: each slot's carrier makes the auxiliary type its key's interpretation,
  `aux_keys`), so `allKeys` does not depend on the slot it picks; the checker decides it (`famAtB`,
  `coveredB` and their soundness lemmas; `keyRefB` refutes a key relation at a level assignment, so
  a relation it cannot refute is checked). `instL` is the kernel's level `instantiate` (level.cpp
  231-300: a `max`/`imax` rebuilt with `mk_max`/`mk_imax` only when an instantiated child changed,
  which in an export is a change of tree, since an export's parse makes one object per level,
  Gen/Ndjson.lean 41-43) and `eqK` is the kernel's `is_equal` (a let's `nondep` and an `mdata`
  payload's entries in order compared). Because the kernel's result depends on which level objects
  its `instantiate` allocates (`update_max`'s `is_eqp`), a copy of `instantiate` decides auxiliary
  identity wrongly on some inputs; so each auxiliary type's levels are read off the kernel's
  recursors in the log (`recOvK`, overlaid in `elimK`; `AdmitsK.nested` carries the recursors), and
  `familiesForK` pairs a container's slots with ours by walking the container's kernel translation
  and ours side by side (`slotPairsE`, through let values, `mdata` and projections), so no key is
  instantiated there. A grouping split in the other direction exists: in `X1T.{u} \| mk : X1C.{succ
  u} X1T → X1T`, `imax 1 (succ u)` becomes `max 1 (succ u)` and the kernel makes two `GWr` auxiliary
  types for `X1C`'s one `GWr` slot (`numNested 4`). Spec does not predict the kernel's grouping:
  slots and auxiliary types are related by key (`KeyRel`), and Spec's relation and cover read keys
  alone (`keyRel_of_key`, `covered_of_key`, `fieldCorr_retarget`, Model/NestedData.lean), while the
  model proof holds for every grouping (`NWF.carrier_keyEq`, Model/NestedEq.lean: two auxiliary
  types with level-equal keys have one carrier; `ge_step` closes the container's functor on the meet
  of every key-related auxiliary carrier, `keyMeet`), so soundness holds for any grouping; Spec_K's
  `elimK` still predicts the grouping on the kernel's level trees, pinned by `nestedPin`. The copy
  premise (two auxiliary types with level-equal keys have corresponding constructors) is checked per
  block on every pair of our auxiliary types with `eqLB` keys (`pairCorrB`, `copyPairs`). Admitted
  by `twK_admitted` (`GWr`, `GUL2.{u,v} α` with the one constructor `mk : α → GWr.{u} (GUL2 α) →
  GWr.{v} (GUL2 α) → GUL2 α`, and `TW` with `mk : GUL2.{0,0} TW → TW`, kernel `numNested 2`,
  families' images `[0, 1, 1]` over 2 auxiliary types, so a permutation of slots onto auxiliary
  types fails and the key relation holds) and `x1tK_admitted`. Open, not proved: `famsOK_regroup`,
  that every grouping the kernel makes passes `SlotCorr`; it rests on the copy premise, which is
  checked per block, not proved.

G40. Input: a mutual or nested block whose kernel recursors the log lists in another order than
  Spec's (the log `E` is the export's records in record order, gen/ExportLog.lean `kdeclOfRecord`;
  an export writes `Lean.Syntax`'s records as `rec_2, rec, rec_1`). Kernel: accepts (the export is
  of the kernel's environment). Spec_K: admits: `recPinG` and `nestedPinB` pin every kernel recursor
  to Spec's of its name, ask a kernel recursor for every Spec recursor and equal counts, and read no
  position; `recPinG_perm`, `nestedPinB_perm`, `plainPin_perm` and `nestedPin_perm` prove the
  verdict is the same for every order of `recs` (the view reads only the stated declarations,
  `recViewG_decls`; `declNamesK`'s readers read membership). A pin comparing position `d` of the
  kernel's list with Spec's recursor `d` would refuse such blocks. Admitted by `recOrderK_admitted`
  at `SpecK.OH2c.OLU` with its three recursors in the order `rec_2, rec, rec_1`.

G41. Input: a recursor whose levels the kernel's instantiation left unsimplified or simplified where
  Spec's did the other: `update_max`/`update_imax` rebuild a `max`/`imax` through `mk_max`/`mk_imax`
  only when a child changed by pointer (`mk_max`/`mk_imax` level.cpp 74-116,
  `replace_level_fn::apply` and `update_max` 231-300), while Spec's nested instantiation `instK`
  (Spec/Level.lean 68-73) applies `mkMax`/`mkIMax` to every `max`/`imax` with a parameter (a
  `hasParam` test in place of the kernel's pointer test; `T1.{u}` over `J`). Kernel: accepts.
  Spec_K: accepts: the pins compare by `pinEq`, levels up to `levelEqB` (`levelEqB_sound`);
  `Checks/LevelPin.lean` decides the twelve `mk_max`/`mk_imax` rewrites in both orders. Admitted by
  `levelPinsK_admitted` at `UT1` with the kernel's `UT1.rec` keeping `max u u`; `pinEq_of_beq` gives
  that whatever `==` accepted is accepted. Open, not proved: that `levelEqB` is complete for `≈`
  (`levelEqB_complete`; random pairs and pairs of a level and its `mk_max`/`mk_imax` rewrite show no
  incomplete or unsound case, while `lnorm` equality alone misses equivalent pairs; port fidelity is
  the residual risk), and that a declaration typed after the block against the kernel's recursor
  types against Spec's at `≈` (`eqUpToLv_isDefEq`; its route is `sortDF`/`constDF`).

G42. Input: a nested block whose constructor names a sibling constructor at a phantom position, one
  no auxiliary constructor type mentions after instantiation: `T.b : Ph1 T (T.a (@List.nil T)) → T`
  with `Ph1 (α : Type) (x : α) \| mk` (the auxiliary type drops `x`). Kernel: accepts (it types the
  dropped argument once, after restoration, in the environment where `T.a : List T → T`:
  inductive.cpp 1307-1312). Spec_K: admits for every acyclic order: `FamsOK`'s `ArgTyped` types a
  family's arguments in `b.add env` or, when a constructor they name is ready, in `addRestored cs
  env`, the user types with the constructors `cs` restored, each of whose auxiliary mentions is a
  family covered earlier (`CtorReady`, Spec/WF.lean 305-327); the model proves the restored
  environment's model from the earlier families' extensions (`model_envR`, `extFam`, `extAll`,
  Model/NestedExt.lean 135-246); Spec_K reads `UDeclImage` in `addNested`'s output and orders
  families by readiness (`ctorReadyB`). Witnesses `x5phK_admitted`, `x5oK_admitted`; the cyclic
  shape is G43.

G43. Input: a nested block in which a family's phantom argument is typed only with a constant of the
  block whose restored type contains that family's auxiliary occurrence, directly or through other
  families' arguments, so no family order makes it typable before the constant it needs. Two kinds:
  the block's own recursor (`T.b : Ph1 T (T.rec ... (T.a [])) → T`, where `T.rec`'s minor for `b`
  mentions the argument that names it), and a constructor whose own type holds the argument, with no
  recursor (`z : T` and `a : Ph1 T ((fun _ : T => T.z) (T.a (Ph1.mk T T.z))) → T`, typed by one beta
  step; two constructors whose arguments name each other; `a : Ph1 (T → Nat) (fun _ =>
  Function.const Nat T 0 (T.a (Ph1.mk (T → Nat) (fun _ => 0)))) → T`, typed by delta). Further
  shapes: the argument reduces to an acyclic one (through `T.rec`, `T.rec_2`, unnesting, a motive's
  phantom, a universe-polymorphic or parameter-stuck term), or its normal form stays cyclic and the
  certificate is a proof (a proposition, a theorem through an opaque theorem, a Pi into a
  proposition), a structure with a proof field, a unit-eta function, a subterm under
  `Classical.choice` or a function into `PLift True`. Kernel: accepts (the argument is typed once,
  after restoration, in `new_env` with every restored constructor and recursor, inductive.cpp
  1302-1312); a structure-eta argument that holds only after unnesting is refused. Spec_K: admits
  through a certificate: Spec_K's `certK` (SpecK/Defs.lean, section Certificates; fuel-monotone,
  agreement `certK_agree`, Reach/CertAgree.lean) proposes per cyclic family an argument `D♭` typed
  without the cycle (whnf; for a block recursor head the phantom arguments its motives write; at a
  proof or a definitional subsingleton an acyclic subterm of the type), the family is certified
  (`kernelDs := some Ks`, `Ds := D♭`), `FamsOK` and the order read `certTr`, `CertsOK` asks `Ks ≡
  D♭` in `certEnv` (Spec/Cert.lean, proved for certified families by `step_nested_gen`), and
  `UDeclImage` reads `addCertified`'s output, where `certTypings` types each certified constructor
  at its certificate key. Certified by a derivation (`AdmitsK`): `cycK_admitted` (the
  self-referential shape) and `twoK_admitted` (two constructors naming each other, both families
  certified), each through `nestedWFCB_sound` (Examples/Checker/CheckCert.lean: `CertsOK` by
  `checkEq` over `certEnv`'s equations). On the block-recursor shape the derivation
  `udeclImageCert_admitted` (`RecT`) holds both premises: `UDeclImage` in `addCertified`'s output by
  `udImageCR`, whose beta step types `RecT.b p` by `certTypings`' rule (`recT_udImage`), and
  `CertsOK` by `nestedWFCX`, a checker tower over `certEnv`'s auxiliary equations and the block's
  iota rules (the key argument `RecT.rec … (RecT.a [])` meets `RecT.a []` by one iota step, which
  `certsOKB` lacks). Tested only, not derived: the delta shape and the other further shapes (a
  certificate is checked by `certsOKB`, through `Cert.pirr` at a proposition, or by the kernel on
  the certified declaration, and a planted wrong certificate is refused). A cyclic block whose
  certificate `certK` misses is refused, never falsely admitted. Open conjecture, not proved
  (CONJ-6-widened): every kernel-accepted cyclic argument has an acyclic argument convertible to it
  that `certK` finds; the argument so far covers only normal forms without proof irrelevance or unit
  eta, and the work is a proof for `certK`'s fragment or a witness that refutes it.

G44. Input: a declaration whose check unfolds a theorem's value: `is_delta` (type_checker.cpp
  555-563) unfolds any declaration with `has_value()`, theorems included (declaration.h 466-468), in
  `lazy_delta_reduction`. Kernel: accepts (from reading the kernel source; not run). Spec_K: admits:
  `AdmitsK`'s theorem step adds the theorem's defeq (`env'.addDefEq ci.toDefEq`,
  Soulgem/SpecK/Defs.lean), so conversion may unfold it; `thmDeltaK_admitted` derives the conversion
  through `ptT`'s value at `covThmDelta` (`PT.rec` on the theorem `ptT`, an indexed `Prop` neither
  K-like nor structure-like).

G45. Input: a native Nat binary operation on literals, `reduce_nat` (type_checker.cpp 672-703): gcd,
  mod, div, land, lor, xor, shiftLeft, shiftRight; results bounded (296-313) (fixtures `gcdK`,
  `modK`, `divK`, `landK`, `lorK`, `xorK`, `shiftLeftK`, `shiftRightK`). Kernel: accepts (from
  reading the kernel source; not run). Spec_K: admits through `NatStep` with certified equations
  (Soulgem/SpecK/NatOps, exhibits under `Op.PinCore`), one theorem per operation on two literals by
  `rfl`; the model lemma on large inputs is NatOps' soundness.

G-ALG. Input: a level or definitional-equality premise that holds in Spec's declarative relation and
  fails the kernel's algorithm: the kernel decides levels by `normalize` and `is_equivalent` (not
  canonical: `imax u 1` becomes an unsorted `max u 1`; `imax u (imax v w)` and `imax (max u v) w`
  stay apart) and `is_geq`, and terms by its `is_def_eq`, all sound and incomplete. Examples, not a
  boundary: a definition's value type against its stated type (`RS` D1, D3a, D3b, D4), an
  application in a stated type (D2), mutual members' universes (M), the recursor re-check (`RS LV`),
  the field bound. Kernel: refuses. Spec_K: admits: Spec's `≈`, `LevelLE`, `DefEqTy` are declarative
  (`d1_admitted`; argued for the other witnesses). A class that never closes: Spec_K admits more
  than the kernel there.
-/
