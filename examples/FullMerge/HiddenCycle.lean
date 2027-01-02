import Mpst.Scoped.Fifo.CompiledTraces

namespace FullMerge.HiddenCycle

open Mpst Mpst.Scoped Mpst.Scoped.Async

private abbrev GlobalType := Scoped.Global (Fin 4) String Unit 0
private abbrev Runtime := Async.State (Fin 4) String Unit 0
private abbrev LocalType := Endpoint 4 String Unit

private def ab : Scoped.Channel (Fin 4) := ⟨0, 1, by decide⟩
private def cd : Scoped.Channel (Fin 4) := ⟨2, 3, by decide⟩
private def notice : Communication (Fin 4) String Unit := ⟨2, 3, by decide, "notice", []⟩

private def exit : GlobalType := Scoped.Global.message notice .end

def protocol : GlobalType :=
  .mu (.branch ab "again" [] (.var 0) (.cons "leave" [] (Scoped.Global.message notice .end) .nil))

private def top : Runtime := .branch (.ready ab) "again" [] (initial protocol)
  (.cons "leave" [] (initial exit) .nil)

private def atRoot (before : Runtime) : Prop := before = initial protocol ∨ before = top

private def unroll : Runtime → Runtime
  | .mu body => body.unfold
  | other => other

private def readyParties : Runtime → Option (Fin 4 × Fin 4)
  | .branch (.ready channel) _ _ _ _ => some (channel.sender, channel.receiver)
  | _ => none

private def firstBranch : Runtime → Option Runtime
  | .branch _ _ _ first _ => some first
  | _ => none

private theorem sendsBlocked {label : String} {sorts : List Unit} {next : Runtime}
    {rest : Alternatives (Fin 4) String Unit 0} {message : Communication (Fin 4) String Unit}
    (acting : message.sender = 2)
    (root : atRoot (.branch (.ready (Scoped.Global.channel message)) label sorts next rest)) : False := by
  rcases root with same | same
  · cases same
  · have parties := congrArg readyParties same
    change some (message.sender, message.receiver) = some (0, 1) at parties
    exact (by decide : (2 : Fin 4) ≠ 0) (acting.symm.trans (Prod.mk.inj (Option.some.inj parties)).1)

private theorem pendingNotRoot {channel : Scoped.Channel (Fin 4)} {selected : Nat}
    {label : String} {sorts : List Unit} {first : Runtime} {rest : Alternatives (Fin 4) String Unit 0}
    (root : atRoot (.branch (.pending channel selected) label sorts first rest)) : False := by
  rcases root with same | same <;> cases same

private theorem actor_blocked {event : Async.Event (Fin 4) String Unit} {before after : Runtime}
    (step : Step event before after) : event.subject = 2 → atRoot before → False := by
  refine Step.rec
    (motive_1 := fun event before _ _ => event.subject = 2 → atRoot before → False)
    (motive_2 := fun _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by intros; trivial) (by intros; trivial)
    (by intros; trivial) (by intros; trivial) step
  · intro _ _ _ acting root
    exact sendsBlocked acting root
  · intro _ _ _ _ _ _ _ _ acting root
    exact sendsBlocked acting root
  · intro _ _ _ _ root
    exact pendingNotRoot root
  · intro _ _ _ _ _ _ _ _ _ root
    exact pendingNotRoot root
  · intro _ _ _ _ ih acting root
    rcases root with same | same
    · exact ih acting (.inr (congrArg unroll same))
    · cases same
  · intro _ _ _ _ _ _ _ _ _ _ _ _ ih _ acting root
    rcases root with same | same
    · cases same
    · have returns := Option.some.inj (congrArg firstBranch same)
      exact ih acting (.inl returns)
  · intro _ _ _ _ _ _ _ _ _ _ _ root
    exact pendingNotRoot root
  · intro _ _ _ _ _ _ _ _ _ _ _ _ root
    exact pendingNotRoot root

private def traceEvent : Async.Event (Fin 4) String Unit := ⟨.send, notice⟩

theorem no_global_prefix : ¬ Traces protocol [traceEvent] := by
  rintro ⟨_, execution⟩
  cases execution with
  | cons step _ => exact actor_blocked step rfl (.inl rfl)

private theorem finite_frontier_blocked {related : Runtime → LocalType → Prop}
    {before : Runtime} {head : Local.Head (Fin 4) String Unit LocalType}
    (covered : CompatibleHead 2 related before head) (root : atRoot before) : False := by
  induction covered with
  | absent invisible =>
    have participatesTop : Participates 2 top := .underReady (.there .here) (.ready (.inl rfl))
    rcases root with rfl | rfl
    · exact invisible (.unfold participatesTop)
    · exact invisible participatesTop
  | unfold _ ih =>
    rcases root with same | same
    · exact ih (.inr (congrArg unroll same))
    · cases same
  | visible visibility _ =>
    cases visibility with
    | readySend acting =>
      rcases root with same | same
      · cases same
      · have parties := Option.some.inj (congrArg readyParties same)
        exact (by decide : (2 : Fin 4) ≠ 0) (acting.trans (Prod.mk.inj parties).1)
    | readyReceive acting =>
      rcases root with same | same
      · cases same
      · have parties := Option.some.inj (congrArg readyParties same)
        exact (by decide : (2 : Fin 4) ≠ 1) (acting.trans (Prod.mk.inj parties).2)
    | pendingReceive _ => exact pendingNotRoot root
  | readyHidden _ _ _ ih =>
    rcases root with same | same
    · cases same
    · exact ih .here (.inl (Option.some.inj (congrArg firstBranch same)))
  | pendingHidden _ _ _ _ => exact pendingNotRoot root

theorem full_merge_rejects : Scoped.Global.projectFull 2 protocol = none := by
  cases projected : Scoped.Global.projectFull 2 protocol with
  | none => rfl
  | some endpoint =>
    obtain ⟨_, _, _, covered⟩ := (Scoped.Global.projectFull_async projected).heads
    exact (finite_frontier_blocked covered (.inl rfl)).elim

-- This example implements only the identical-operands case of skip.
private inductive CoinductiveHead (role : Fin 4) (relates : Runtime → LocalType → Prop) :
    Runtime → LocalType → Prop where
  | end : CoinductiveHead role relates .end .end
  | visible {other : Fin 4} :
      VisibleTo role (.ready channel) direction other →
      BranchProjection relates (.cons label sorts first rest) (.cons label sorts localFirst localRest) →
      CoinductiveHead role relates (.branch (.ready channel) label sorts first rest)
        (.branch (direction, other) label sorts localFirst localRest)
  | skip : role ≠ channel.sender → role ≠ channel.receiver →
      (∀ {picked payloads next index}, At picked payloads next index (.cons label sorts first rest) →
        relates next localHead) →
      CoinductiveHead role relates (.branch (.ready channel) label sorts first rest) localHead

private def UnrestrictedProjection (role : Fin 4) (global : Runtime) (localType : LocalType) : Prop :=
  ∃ globalHead localHead, global.Exposes globalHead ∧ localType.Exposes localHead ∧
    CoinductiveHead role (UnrestrictedProjection role) globalHead localHead
coinductive_fixpoint monotonicity by
  rintro left right included global localType ⟨globalHead, localHead, globalVisible, localVisible, projected⟩
  refine ⟨globalHead, localHead, globalVisible, localVisible, ?_⟩
  cases projected with
  | «end» => exact .end
  | visible seen branches => exact .visible seen (branches.mono (fun follows => included _ _ follows))
  | skip sender receiver each => exact .skip sender receiver (fun atBranch => included _ _ (each atBranch))

private def loopEndpoint (direction : Direction) (other : Fin 4) : LocalType :=
  .mu (.branch (direction, other) "again" [] (.var 0) (.cons "leave" [] .end .nil))

private def noticeEndpoint (direction : Direction) (other : Fin 4) : LocalType :=
  .branch (direction, other) "notice" [] .end .nil

private theorem coinductive_loop {role other : Fin 4} {direction : Direction}
    (visible : VisibleTo role (.ready ab) direction other)
    (sender : role ≠ cd.sender) (receiver : role ≠ cd.receiver) :
    UnrestrictedProjection role (initial protocol) (loopEndpoint direction other) := by
  let property := fun global endpoint =>
    (global = initial protocol ∧ endpoint = loopEndpoint direction other) ∨
    (global = initial exit ∧ endpoint = .end) ∨ (global = .end ∧ endpoint = .end)
  refine UnrestrictedProjection.coinduct role property ?_ _ _ (.inl ⟨rfl, rfl⟩)
  rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact ⟨top, _, .unfold .branch, .unfold .branch,
      .visible visible (.cons (.inl ⟨rfl, rfl⟩) (.cons (.inr (.inl ⟨rfl, rfl⟩)) .nil))⟩
  · refine ⟨_, .end, .branch, .end, .skip sender receiver ?_⟩
    intro _ _ _ _ atBranch
    cases atBranch with
    | here => exact .inr (.inr ⟨rfl, rfl⟩)
    | there impossible => cases impossible
  · exact ⟨.end, .end, .end, .end, .end⟩

private theorem coinductive_notice {role other : Fin 4} {direction : Direction}
    (visible : VisibleTo role (.ready cd) direction other)
    (sender : role ≠ ab.sender) (receiver : role ≠ ab.receiver) :
    UnrestrictedProjection role (initial protocol) (noticeEndpoint direction other) := by
  let property := fun global endpoint =>
    (global = initial protocol ∧ endpoint = noticeEndpoint direction other) ∨
    (global = initial exit ∧ endpoint = noticeEndpoint direction other) ∨ (global = .end ∧ endpoint = .end)
  refine UnrestrictedProjection.coinduct role property ?_ _ _ (.inl ⟨rfl, rfl⟩)
  rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · refine ⟨top, _, .unfold .branch, .branch, .skip sender receiver ?_⟩
    intro _ _ _ _ atBranch
    cases atBranch with
    | here => exact .inl ⟨rfl, rfl⟩
    | there rest =>
      cases rest with
      | here => exact .inr (.inl ⟨rfl, rfl⟩)
      | there impossible => cases impossible
  · exact ⟨_, _, .branch, .branch, .visible visible (.cons (.inr (.inr ⟨rfl, rfl⟩)) .nil)⟩
  · exact ⟨.end, .end, .end, .end, .end⟩

private def endpoints : Endpoints 4 String Unit := fun role =>
  if role = 0 then loopEndpoint .send 1
  else if role = 1 then loopEndpoint .receive 0
  else if role = 2 then noticeEndpoint .send 3
  else noticeEndpoint .receive 2

theorem unrestricted_projectable (role : Fin 4) :
    UnrestrictedProjection role (initial protocol) (endpoints role) := by
  have values : role.val = 0 ∨ role.val = 1 ∨ role.val = 2 ∨ role.val = 3 := by
    have bounded := role.isLt
    omega
  have roles : role = 0 ∨ role = 1 ∨ role = 2 ∨ role = 3 :=
    values.imp Fin.ext (fun rest => rest.imp Fin.ext (fun last => last.imp Fin.ext Fin.ext))
  rcases roles with rfl | rfl | rfl | rfl
  · exact coinductive_loop (.readySend rfl) (by decide) (by decide)
  · exact coinductive_loop (.readyReceive rfl) (by decide) (by decide)
  · exact coinductive_notice (.readySend rfl) (by decide) (by decide)
  · exact coinductive_notice (.readyReceive rfl) (by decide) (by decide)

theorem early_local_prefix : Configuration.traces (Configuration.initial endpoints) [traceEvent.toCfsm] := by
  let residual : Endpoints 4 String Unit := fun r => if r = 2 then .end else endpoints r
  let queues : Cfsm.Queues 4 (String × List Unit) := fun channel =>
    if channel = traceEvent.toCfsm.channel then [traceEvent.toCfsm.message] else []
  let after : Configuration 4 String Unit := ⟨residual, queues⟩
  refine ⟨after, .cons ⟨?_, ?_, ?_⟩ .empty⟩
  · exact .selectHead
  · intro role different
    have idle : role ≠ (2 : Fin 4) := different
    simp [after, residual, idle, Configuration.initial]
  · exact ⟨by simp [after, queues, traceEvent, Event.toCfsm, Configuration.initial, Cfsm.emptyQueues],
      fun _ different => by simp [after, queues, different, Configuration.initial, Cfsm.emptyQueues]⟩

theorem unrestricted_projection_changes_traces :
    Configuration.traces (Configuration.initial endpoints) [traceEvent.toCfsm] ∧
      ¬ Traces protocol [traceEvent] :=
  ⟨early_local_prefix, no_global_prefix⟩

end FullMerge.HiddenCycle
