/-! Small cases of a conjecture. The receiver pastes this text after the imports of a probe
(`small_case` in `frontier_validate.py`) and `#lean_janitor` then examines the theorem below it.
It only searches: a case it reports is proved again, as ordinary Lean, before it counts.
Shared with lean-janitor 0.1.0, which has the same text as `Probe.lean`. -/
namespace LeanJanitor
open Lean Meta Elab

structure Cfg where
  heartbeats : Nat := 20000
  leaves : Nat := 150
  millis : Nat := 20000
  /-- Second pass: more values, among them the numbers that the statement mentions. -/
  wide : Bool := false
  numbers : Array Nat := #[]

/-- A natural subtraction `a - b` or a division `a / b` in a statement, abstracted over its binders. -/
structure Tracked where
  kind : String
  place : String
  shown : String
  lhs : Expr
  rhs : Expr
  deriving Inhabited

structure St where
  leaves : Nat := 0
  refuted : Option (Array String × String) := none
  hits : Array (Nat × Array String × String × String) := #[]
  start : Nat := 0
  depth : Nat := 0
  stuck : String := ""

def hypTacs := #["trivial", "omega", "norm_num", "simp", "infer_instance", "decide"]
def refuteTacs := #["norm_num", "simp", "omega", "decide"]
def absurdTacs := #["omega", "contradiction", "simp_all", "linarith"]

/-- Try each tactic on a goal; return the first that closes it without `sorry`. -/
def proveBy (cfg : Cfg) (goal : Expr) (tacs : Array String) : MetaM (Option (String × Expr)) := do
  for s in tacs do
    let .ok stx := Parser.runParserCategory (← getEnv) `tactic s | continue
    let saved ← saveState
    let r : Option Expr ← tryCatchRuntimeEx
      (withCurrHeartbeats <| withTheReader Core.Context
          (fun c => { c with maxHeartbeats := cfg.heartbeats * 1000 }) do
        let g ← mkFreshExprSyntheticOpaqueMVar goal
        let rest ← Term.TermElabM.run' <| Tactic.run g.mvarId! (Tactic.evalTactic stx)
        let p ← instantiateMVars g
        if rest.isEmpty && !p.hasSorry && !p.hasExprMVar then return some p else return none)
      (fun _ => return none)
    saved.restore
    if let some p := r then return some (s, p)
  return none

/-- Remember the first obstacle met at the deepest point reached. -/
def St.block (s : St) (depth : Nat) (why : String) : St :=
  if s.stuck == "" || depth > s.depth then { s with depth, stuck := why } else s

/-- Small values to try for a variable of type `t`, as terms and as text. -/
def candidates (cfg : Cfg) (t : Expr) : MetaM (Array (Expr × String)) := do
  let w ← whnfR t
  let texts := if w.isSort then #["Fin 1", "ℚ", "Fin 0"]
    else if w.isForall then #["fun _ => 0", "fun _ => 1", "fun _ => ∅"]
    else #["0", "1", "2", "-1", "∅", "true", "false"]
  let extra := if !cfg.wide then #[]
    else if w.isSort then #["ℝ", "ℂ", "Unit", "Fin 2", "Bool"]
    else if w.isForall then #["fun x => x", "fun _ => 2", "fun _ => -1", "fun _ => ⊤", "default"]
    else cfg.numbers.map toString ++ #["3", "1/2", "⊤", "⊥", "default", "MeasureTheory.Measure.dirac 0",
      "MeasureTheory.Measure.dirac default", "MeasureTheory.volume", "Function.Embedding.refl _"]
  let texts := texts ++ extra
  let mut out := #[]
  for s in texts do
    let .ok stx := Parser.runParserCategory (← getEnv) `term s | continue
    let saved ← saveState
    let r : Option Expr ← tryCatchRuntimeEx
      (withCurrHeartbeats <| withTheReader Core.Context
          (fun c => { c with maxHeartbeats := cfg.heartbeats * 1000 }) do
        let e ← Term.TermElabM.run' <| Term.withoutErrToSorry do
          let e ← Term.elabTermEnsuringType stx (some t)
          Term.synthesizeSyntheticMVarsNoPostponing
          instantiateMVars e
        if e.hasSorry || e.hasExprMVar || e.hasLevelMVar then return none else return some e)
      (fun _ => return none)
    saved.restore
    if let some e := r then out := out.push (e, s!"({s})")
  return out

/-- Find the subtractions in `ℕ` and the divisions of `e` that mention no inner bound variable. -/
partial def collect (place : String) (e : Expr) (acc : Array (String × String × Expr × Expr)) :
    MetaM (Array (String × String × Expr × Expr)) := do
  let mut acc := acc
  if !e.hasLooseBVars then
    if e.isAppOfArity ``HSub.hSub 6 && (e.getArg! 0).isConstOf ``Nat then
      acc := acc.push ("subtraction", place, e.getArg! 4, e.getArg! 5)
    else if e.isAppOfArity ``HDiv.hDiv 6 && !(e.getArg! 5).isRawNatLit
        && !(e.getArg! 5).isAppOf ``OfNat.ofNat then
      acc := acc.push ("division", place, e.getArg! 4, e.getArg! 5)
  match e with
  | .app .. =>
    let mut a := acc
    for x in e.getAppArgs do a ← collect place x a
    collect place e.getAppFn a
  | .lam _ d b _ | .forallE _ d b _ => collect place b (← collect place d acc)
  | .letE _ t v b _ => collect place b (← collect place v (← collect place t acc))
  | .mdata _ b | .proj _ _ b => collect place b acc
  | _ => return acc

def tracked (ty : Expr) : MetaM (Array Tracked) :=
  forallTelescope ty fun xs concl => do
    let mut raw := #[]
    for x in xs do
      let t ← inferType x
      if ← isProp t then raw ← collect "hypothesis" t raw
    raw ← collect "conclusion" concl raw
    let mut out : Array Tracked := #[]
    for (kind, place, a, b) in raw do
      let sym := if kind == "division" then "/" else "-"
      let shown := s!"({← ppExpr a}) {sym} ({← ppExpr b})"
      if out.any (·.shown == shown) then continue
      out := out.push { kind, place, shown, lhs := ← mkLambdaFVars xs a, rhs := ← mkLambdaFVars xs b }
    return out

/-- The numerals of a statement, each with its two neighbours. -/
def numbersOf (ty : Expr) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  let mut todo : Array Expr := #[ty]
  let mut fuel := 20000
  while !todo.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let e := todo.back!
    todo := todo.pop
    match e with
    | .lit (.natVal n) => for m in #[n, n + 1, n - 1] do
        if m > 3 && !out.contains m && out.size < 12 then out := out.push m
    | .app f a => todo := (todo.push f).push a
    | .lam _ d b _ | .forallE _ d b _ => todo := (todo.push d).push b
    | .letE _ a b c _ => todo := ((todo.push a).push b).push c
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | _ => pure ()
  return out

partial def search (cfg : Cfg) (ts : Array Tracked) (st : IO.Ref St) (ty : Expr)
    (args : Array (Expr × String)) : MetaM Unit := do
  let s ← st.get
  if s.refuted.isSome || s.leaves ≥ cfg.leaves || (← IO.monoMsNow) - s.start > cfg.millis then return
  match ty.consumeMData with
  | .forallE _ d b bi =>
    if ← isProp d then
      if let some (tac, p) ← proveBy cfg d hypTacs then
        search cfg ts st (b.instantiate1 p) (args.push (p, s!"(by {tac})"))
      else
        let why := s!"hypothesis not proved: {← ppExpr d}"
        st.modify (·.block args.size why)
    else if bi.isInstImplicit then
      let found ← tryCatchRuntimeEx (withCurrHeartbeats <| withTheReader Core.Context
          (fun c => { c with maxHeartbeats := cfg.heartbeats * 1000 }) (synthInstance? d)) (fun _ => pure none)
      if let some i := found then
        search cfg ts st (b.instantiate1 i) (args.push (i, "inferInstance"))
      else
        let why := s!"no instance: {← ppExpr d}"
        st.modify (·.block args.size why)
    else
      let cs ← candidates cfg d
      if cs.isEmpty then
        let why := s!"no value of type: {← ppExpr d}"
        st.modify (·.block args.size why)
      for (v, text) in cs do
        search cfg ts st (b.instantiate1 v) (args.push (v, text))
  | concl =>
    st.modify fun s => { s with leaves := s.leaves + 1 }
    let vals := args.map (·.1); let texts := args.map (·.2)
    for h : i in [0:ts.size] do
      let t := ts[i]
      if (← st.get).hits.any (·.1 == i) then continue
      let a := t.lhs.beta vals; let b := t.rhs.beta vals
      let goal ← if t.kind == "subtraction" then mkAppM ``LT.lt #[a, b]
        else (try mkEq b (← mkNumeral (← inferType b) 0) catch _ => pure (mkConst ``False))
      if let some (tac, _) ← proveBy cfg goal #["norm_num", "simp", "omega"] then
        let shown := toString (← ppExpr goal)
        st.modify fun s => { s with hits := s.hits.push (i, texts, shown, tac) }
    if let some (tac, _) ← proveBy cfg (mkNot concl) refuteTacs then
      st.modify fun s => { s with refuted := some (texts, tac) }

def examine (cfg : Cfg) (name : Name) : MetaM Json := do
  let info ← getConstInfo name
  let ty := info.type.instantiateLevelParams info.levelParams (info.levelParams.map fun _ => .zero)
  let t0 ← IO.monoMsNow
  let binders ← forallTelescope ty fun xs _ => xs.mapM fun x => return toString (← x.fvarId!.getUserName)
  let vacuous ← forallTelescope ty fun xs concl => do
    if concl.isConstOf ``False || !(← xs.anyM fun x => do isProp (← inferType x)) then return none
    proveBy cfg (mkConst ``False) absurdTacs
  let ts ← tracked ty
  let st ← IO.mkRef { start := ← IO.monoMsNow : St }
  if vacuous.isNone then
    search { cfg with millis := cfg.millis / 3 } ts st ty #[]
    if (← st.get).refuted.isNone && ty.isForall then
      st.modify fun s => { s with depth := 0, stuck := "" }
      let done := (← st.get).leaves
      search { cfg with wide := true, numbers := numbersOf ty, leaves := done + cfg.leaves } ts st ty #[]
  let s ← st.get
  let hits := s.hits.map fun (i, args, shown, tac) => Json.mkObj
    [("kind", ts[i]!.kind), ("place", ts[i]!.place), ("term", ts[i]!.shown),
     ("args", toJson args), ("fact", shown), ("tactic", tac)]
  return Json.mkObj [("theorem", toString name), ("levels", info.levelParams.length), ("binders", toJson binders),
    ("vacuous", match vacuous with | some (t, _) => Json.str t | none => Json.null),
    ("refuted", match s.refuted with
      | some (a, t) => Json.mkObj [("args", toJson a), ("tactic", t)] | none => Json.null),
    ("hits", Json.arr hits), ("cases", s.leaves),
    ("stuck", if s.leaves == 0 then s.stuck else ""), ("tracked", ts.size),
    ("millis", (← IO.monoMsNow) - t0)]

syntax "#lean_janitor" num num num : command
elab_rules : command
  | `(#lean_janitor $h $l $m) => do
    let cfg : Cfg := { heartbeats := h.getNat, leaves := l.getNat, millis := m.getNat }
    let env ← getEnv
    let names := env.constants.map₂.foldl (init := #[]) fun acc n c =>
      match c with
      | .thmInfo _ => if n.isInternal || (`LeanJanitor).isPrefixOf n then acc else acc.push n
      | _ => acc
    for n in names.qsort Name.lt do
      unless isPrivateName n || env.isProjectionFn n do
        -- Every tactic call has its own limit, and the search has a time limit.
        let j ← Command.liftTermElabM <| withTheReader Core.Context
          (fun c => { c with maxHeartbeats := 0 }) (examine cfg n)
        logInfo m!"LEAN_JANITOR {j.compress}"
end LeanJanitor
