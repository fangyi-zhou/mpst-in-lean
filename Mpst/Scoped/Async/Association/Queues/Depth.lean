import Mpst.Scoped.Async.Association.Queues.Participation

namespace Mpst.Scoped.Async.Association

open OptionalDepth

variable {Role Label SortName : Type}
variable {accepts : List SortName → List SortName → Prop}

local notation "Runtime" => State Role Label SortName
local notation "Menu" => Alternatives Role Label SortName

variable [DecidableEq Role]

private def absentAndClosed {depth : Nat} (role : Role) (state : Runtime depth) : Bool :=
  !hasParticipant role state && decide (∀ index, state.usesVar index = false)

mutual
  /-- Participant depth from Definition 13. A free variable reached before
  the role becomes visible or absent makes the depth undefined. -/
  def participantDepth (role : Role) : {depth : Nat} → Runtime depth → Option Nat
    | _, .end => some 1
    | _, .var _ => none
    | _, term@(.mu body) =>
      if absentAndClosed role term then some 1 else participantDepth role body
    | _, term@(.branch (.ready channel) _ _ first rest) =>
      if absentAndClosed role term || involves role channel then some 1 else
        (maxDepth (participantDepth role first) (maxParticipantDepth role rest)).map (· + 1)
    | _, term@(.branch (.pending channel 0) _ _ first _) =>
      if absentAndClosed role term || decide (role = channel.receiver) then some 1 else
        (participantDepth role first).map (· + 1)
    | _, term@(.branch (.pending channel (index + 1)) _ _ _ rest) =>
      if absentAndClosed role term || decide (role = channel.receiver) then some 1 else
        (participantDepthAt role index rest).map (· + 1)

  def maxParticipantDepth (role : Role) : {depth : Nat} → Menu depth → Option Nat
    | _, .nil => some 0
    | _, .cons _ _ first rest =>
      maxDepth (participantDepth role first) (maxParticipantDepth role rest)

  private def participantDepthAt (role : Role) : {depth : Nat} → Nat → Menu depth → Option Nat
    | _, _, .nil => none
    | _, 0, .cons _ _ first _ => participantDepth role first
    | _, index + 1, .cons _ _ _ rest => participantDepthAt role index rest
end

private theorem absentAndClosed_data {depth : Nat} {role : Role} {term : Runtime depth}
    (absent : absentAndClosed role term = true) :
    hasParticipant role term = false ∧ ∀ index, term.usesVar index = false := by
  simpa [absentAndClosed, Bool.and_eq_true_iff] using absent

private theorem absentAndClosed_substitute {source target : Nat} {role : Role} {term : Runtime source}
    (sigma : Fin source → Runtime target) (original : absentAndClosed role term = true) :
    absentAndClosed role (term.substitute sigma) = true := by
  obtain ⟨noneParticipate, closed⟩ := absentAndClosed_data original
  have subsClosed : ∀ index, (term.substitute sigma).usesVar index = false := by
    intro index
    apply Bool.eq_false_iff.mpr
    intro someUse
    obtain ⟨old, earlier, _⟩ := (term.usesVar_substitute_iff sigma index).mp someUse
    rw [closed old] at earlier
    cases earlier
  have subsAbsent : hasParticipant role (term.substitute sigma) = false := by
    unfold hasParticipant at noneParticipate ⊢
    rw [hasRole_substitute _ _ _ sigma, noneParticipate]
    intro index used
    rw [closed index] at used
    cases used
  simp [absentAndClosed, subsClosed, subsAbsent]

private theorem absentAndClosed_closed {role : Role} {term : Runtime 0}
    (absent : hasParticipant role term = false) : absentAndClosed role term = true := by
  have closed : ∀ index, term.usesVar index = false := fun index => index.elim0
  simp [absentAndClosed, absent, closed]

private theorem participantDepth_of_absent {depth : Nat} {role : Role} {term : Runtime depth}
    (absent : absentAndClosed role term = true) : participantDepth role term = some 1 := by
  cases term with
  | «end» => rfl
  | var index =>
    have impossible := (absentAndClosed_data absent).2 index
    simp [Term.usesVar] at impossible
  | mu body => simp [participantDepth, absent]
  | branch phase =>
    cases phase with
    | ready => simp [participantDepth, absent]
    | pending _ selected => cases selected <;> simp [participantDepth, absent]

private theorem positive_of_optional_succ {value : Option Nat} {bound : Nat}
    (found : value.map (· + 1) = some bound) : 0 < bound := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp found
  omega

/-- Every defined participant depth is positive. -/
private theorem participantDepth_positive (role : Role) :
    ∀ {depth : Nat} (term : Runtime depth) {bound : Nat}, participantDepth role term = some bound → 0 < bound
  | _, .end, _, defined => by
    have same : 1 = _ := Option.some.inj defined
    omega
  | _, .var _, _, defined => by cases defined
  | _, .mu body, _, defined => by
    rw [participantDepth] at defined
    split at defined
    · have same := Option.some.inj defined
      omega
    · exact participantDepth_positive role body defined
  | _, .branch (.ready _) _ _ _ _, _, defined
  | _, .branch (.pending _ 0) _ _ _ _, _, defined
  | _, .branch (.pending _ (_ + 1)) _ _ _ _, _, defined => by
    rw [participantDepth] at defined
    split at defined
    · have same := Option.some.inj defined
      omega
    · exact positive_of_optional_succ defined

private theorem depth_one_le (role : Role) {depth : Nat} (term : Runtime depth) :
    DepthLe (some 1) (participantDepth role term) :=
  fun _ defined => ⟨1, rfl, participantDepth_positive role term defined⟩

private theorem depthLe_of_stopping (role : Role) {source target : Nat}
    {before : Runtime source} {after : Runtime target} {hit : Bool} {oldBody newBody : Option Nat}
    (staysAbsent : absentAndClosed role before = true → absentAndClosed role after = true)
    (oldDepth : participantDepth role before = if absentAndClosed role before || hit then some 1 else oldBody)
    (newDepth : participantDepth role after = if absentAndClosed role after || hit then some 1 else newBody)
    (bounded : DepthLe newBody oldBody) : DepthLe (participantDepth role after) (participantDepth role before) := by
  by_cases old : absentAndClosed role before = true
  · rw [participantDepth_of_absent old, participantDepth_of_absent (staysAbsent old)]
    exact DepthLe.refl _
  · by_cases new : absentAndClosed role after = true
    · rw [participantDepth_of_absent new]
      exact depth_one_le role before
    · cases hit <;> simp [oldDepth, newDepth, old, new]
      · exact bounded
      · exact DepthLe.refl _

mutual
  private theorem participantDepth_substitute (role : Role) :
      ∀ {source target : Nat} (term : Runtime source) (sigma : Fin source → Runtime target),
        DepthLe (participantDepth role (term.substitute sigma)) (participantDepth role term)
    | _, _, .end, _ => DepthLe.refl _
    | _, _, .var _, _ => by intro _ impossible; cases impossible
    | _, _, .mu body, sigma =>
      depthLe_of_stopping role (hit := false) (absentAndClosed_substitute sigma)
        (by simp [participantDepth]) (by simp [Term.substitute, participantDepth])
        (participantDepth_substitute role body (liftSubstitution sigma))
    | _, _, .branch (.ready channel) _ _ first rest, sigma =>
      depthLe_of_stopping role (hit := involves role channel) (absentAndClosed_substitute sigma) rfl rfl
        (DepthLe.max (participantDepth_substitute role first sigma)
          (maxParticipantDepth_substitute role rest sigma)).succ
    | _, _, .branch (.pending channel 0) _ _ first _, sigma =>
      depthLe_of_stopping role (hit := decide (role = channel.receiver)) (absentAndClosed_substitute sigma) rfl rfl
        (participantDepth_substitute role first sigma).succ
    | _, _, .branch (.pending channel (index + 1)) _ _ _ rest, sigma =>
      depthLe_of_stopping role (hit := decide (role = channel.receiver)) (absentAndClosed_substitute sigma) rfl rfl
        (participantDepthAt_substitute role index rest sigma).succ

  private theorem maxParticipantDepth_substitute (role : Role) :
      ∀ {source target : Nat} (menu : Menu source) (sigma : Fin source → Runtime target),
        DepthLe (maxParticipantDepth role (menu.substitute sigma)) (maxParticipantDepth role menu)
    | _, _, .nil, _ => DepthLe.refl _
    | _, _, .cons _ _ first rest, sigma =>
      DepthLe.max (participantDepth_substitute role first sigma) (maxParticipantDepth_substitute role rest sigma)

  private theorem participantDepthAt_substitute (role : Role) :
      ∀ {source target : Nat} (index : Nat) (menu : Menu source) (sigma : Fin source → Runtime target),
        DepthLe (participantDepthAt role index (menu.substitute sigma)) (participantDepthAt role index menu)
    | _, _, _, .nil, _ => DepthLe.refl _
    | _, _, 0, .cons _ _ first _, sigma => participantDepth_substitute role first sigma
    | _, _, index + 1, .cons _ _ _ rest, sigma => participantDepthAt_substitute role index rest sigma
end

private theorem participantDepth_menu_at (role : Role) {depth index : Nat}
    {label : Label} {sorts : List SortName} {next : Runtime depth} {rest : Menu depth}
    (selected : At label sorts next index rest) :
    DepthLe (participantDepth role next) (maxParticipantDepth role rest) := by
  induction selected with
  | here => exact DepthLe.left _ _
  | there _ ih => exact ih.trans (DepthLe.right _ _)

/-- Exposing the head of a recursive type does not increase the depth of
a participant whose depth was defined. -/
theorem participantDepth_exposes (role : Role) {before head : Runtime 0}
    (exposed : Term.Exposes before head) : DepthLe (participantDepth role head) (participantDepth role before) := by
  induction exposed with
  | «end» | branch => exact DepthLe.refl _
  | @unfold _ body _ ih =>
    refine ih.trans ?_
    by_cases absent : absentAndClosed role (.mu body) = true
    · have unfolded : hasParticipant role body.unfold = false := by
        simpa only [hasParticipant, hasRole_unfold, hasRole] using (absentAndClosed_data absent).1
      rw [participantDepth_of_absent absent, participantDepth_of_absent (absentAndClosed_closed unfolded)]
      exact DepthLe.refl _
    · simpa [participantDepth, absent, Term.unfold] using
        participantDepth_substitute role body (Fin.cases (.mu body) Term.var)

/-- A hidden choice places every branch with an active participant at
strictly smaller depth. -/
theorem participantDepth_ready_child {depth index bound : Nat} {role : Role}
    {channel : Channel Role} {firstLabel label : Label} {firstSorts sorts : List SortName}
    {first next : Runtime depth} {rest : Menu depth}
    (otherSender : role ≠ channel.sender) (otherReceiver : role ≠ channel.receiver)
    (active : hasParticipant role next = true)
    (chosen : At label sorts next index (.cons firstLabel firstSorts first rest))
    (defined : participantDepth role (.branch (.ready channel) firstLabel firstSorts first rest) = some bound) :
    ∃ amount, participantDepth role next = some amount ∧ amount < bound := by
  have present : hasParticipant role (.branch (.ready channel) firstLabel firstSorts first rest) = true := by
    apply Bool.eq_true_of_ne_false
    intro absent
    have absentBranches : hasRoleIn (involves role) (involves role) (.cons firstLabel firstSorts first rest) = false :=
      (Bool.or_eq_false_iff.mp (show
        (involves role channel || hasRoleIn (involves role) (involves role) (.cons firstLabel firstSorts first rest)) = false
        from by simpa only [hasParticipant, hasRole, hasRoleIn, Bool.or_assoc] using absent)).2
    exact Bool.noConfusion ((hasRoleIn_absent_at _ _ chosen absentBranches).symm.trans active)
  have notAbsent : absentAndClosed role (.branch (.ready channel) firstLabel firstSorts first rest) = false := by
    apply Bool.eq_false_iff.mpr
    intro absent
    exact Bool.noConfusion ((absentAndClosed_data absent).1.symm.trans present)
  simp [participantDepth, notAbsent, involves, otherSender, otherReceiver] at defined
  obtain ⟨prior, atDepth, rfl⟩ := defined
  obtain ⟨amount, actual, upper⟩ := participantDepth_menu_at role chosen prior atDepth
  exact ⟨amount, actual, Nat.lt_succ_of_le upper⟩

/-- A pending message adds one level to the depth of an active role whose
next local action is in its continuation. -/
theorem participantDepth_pending_child {depth bound : Nat} {role : Role} {channel : Channel Role}
    {label : Label} {sorts : List SortName} {next : Runtime depth}
    (otherReceiver : role ≠ channel.receiver) (active : hasParticipant role next = true)
    (defined : participantDepth role (.branch (.pending channel 0) label sorts next .nil) = some bound) :
    ∃ amount, participantDepth role next = some amount ∧ amount < bound := by
  have present : hasParticipant role (.branch (.pending channel 0) label sorts next .nil) = true := by
    exact Bool.or_eq_true_iff.mpr (.inr active)
  have notAbsent : absentAndClosed role (.branch (.pending channel 0) label sorts next .nil) = false := by
    apply Bool.eq_false_iff.mpr
    intro absent
    exact Bool.noConfusion ((absentAndClosed_data absent).1.symm.trans present)
  simp [participantDepth, notAbsent, otherReceiver] at defined
  obtain ⟨amount, actual, rfl⟩ := defined
  exact ⟨amount, actual, Nat.lt_succ_self _⟩

private theorem absentAndClosed_step {role : Role} {event : Event Role Label SortName}
    {before after : Runtime 0} (moved : StepWith accepts event before after)
    (absent : absentAndClosed role before = true) : absentAndClosed role after = true :=
  absentAndClosed_closed (moved.preserves_absent role (absentAndClosed_data absent).1)

private theorem participantDepth_step_when_present {role : Role} {event : Event Role Label SortName}
    {before after : Runtime 0} (moved : StepWith accepts event before after)
    (bounded : absentAndClosed role before = false → absentAndClosed role after = false →
      DepthLe (participantDepth role after) (participantDepth role before)) :
    DepthLe (participantDepth role after) (participantDepth role before) := by
  by_cases old : absentAndClosed role before = true
  · rw [participantDepth_of_absent old, participantDepth_of_absent (absentAndClosed_step moved old)]
    exact DepthLe.refl _
  · by_cases new : absentAndClosed role after = true
    · rw [participantDepth_of_absent new]
      exact depth_one_le role before
    · exact bounded (Bool.eq_false_iff.mpr old) (Bool.eq_false_iff.mpr new)

/-- The remaining participant depth cannot grow during a transition by a
different role, as in the participant-depth part of Lemma 4. -/
theorem participantDepth_step {role : Role} {event : Event Role Label SortName}
    {before after : Runtime 0} {bound : Nat} (moved : StepWith accepts event before after)
    (different : role ≠ event.subject) (defined : participantDepth role before = some bound) :
    ∃ next, participantDepth role after = some next ∧ next ≤ bound := by
  suffices monotone : role ≠ event.subject → DepthLe (participantDepth role after) (participantDepth role before) from
    monotone different bound defined
  refine StepWith.rec
    (motive_1 := fun event before after _ => role ≠ event.subject →
      DepthLe (participantDepth role after) (participantDepth role before))
    (motive_2 := fun event _ before after _ => role ≠ event.subject →
      DepthLe (maxParticipantDepth role after) (maxParticipantDepth role before))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ moved
  · intro _ _ _ _ _ _ _ message chosen payload notSender
    apply participantDepth_step_when_present (StepWith.send (accepts := accepts) chosen payload)
    intro headActive pendingActive
    by_cases receiver : role = message.receiver
    · have visible : involves role (Global.channel message) = true := decide_eq_true (.inr receiver)
      have seesPending : decide (role = (Global.channel message).receiver) = true := decide_eq_true receiver
      simp only [participantDepth, visible, seesPending, Bool.or_true, ite_true]
      exact DepthLe.refl _
    · have visible : involves role (Global.channel message) = false := decide_eq_false (fun
        | .inl sender => notSender sender
        | .inr receiverEq => receiver receiverEq)
      have hidden : decide (role = (Global.channel message).receiver) = false := decide_eq_false receiver
      simp only [participantDepth, headActive, pendingActive, visible, hidden, Bool.or_false, Bool.false_eq_true, ite_false]
      exact (participantDepth_menu_at role chosen).succ
  · intro next message notReceiver
    apply participantDepth_step_when_present (StepWith.receive (accepts := accepts))
    intro headActive _
    have hidden : decide (role = (Global.channel message).receiver) = false := decide_eq_false notReceiver
    simp only [participantDepth, headActive, hidden, Bool.or_false, Bool.false_eq_true, ite_false]
    exact DepthLe.le_succ (participantDepth role next)
  · intro _ _ body rest ih outside
    apply participantDepth_step_when_present (StepWith.unfold rest)
    intro headActive _
    simp only [participantDepth, headActive, Bool.false_eq_true, ite_false]
    exact (ih outside).trans (participantDepth_substitute role body _)
  · intro _ _ _ _ _ _ _ channel away alternatives ih outside
    have kept := StepWith.underReady away alternatives
    exact depthLe_of_stopping role (hit := involves role channel) (absentAndClosed_step kept) rfl rfl (ih outside).succ
  · intro _ _ _ _ _ _ _ _ _ channel sender receiver alternatives ih outside
    have kept := StepWith.anticipateSend sender receiver alternatives
    exact depthLe_of_stopping role (hit := involves role channel) (absentAndClosed_step kept) rfl rfl (ih outside).succ
  · intro _ _ label sorts _ channel permitted advance ih outside
    have kept := StepWith.underPending (label := label) (sorts := sorts) permitted advance
    exact depthLe_of_stopping role (hit := decide (role = channel.receiver)) (absentAndClosed_step kept)
      rfl rfl (ih outside).succ
  · intro _ _ _
    exact DepthLe.refl _
  · intro _ _ _ _ _ _ _ _ _ _ first rest outside
    exact DepthLe.max (first outside) (rest outside)
  · intro _ _ _ _ _ _ _ ih outside
    exact (ih outside).trans (DepthLe.right _ _)

theorem participantDepth_run {role : Role} {trace : List (Event Role Label SortName)}
    {before after : Runtime 0} {bound : Nat} (run : Run (StepWith accepts) trace before after)
    (otherSubjects : ∀ event ∈ trace, role ≠ event.subject) (defined : participantDepth role before = some bound) :
    ∃ next, participantDepth role after = some next ∧ next ≤ bound := by
  induction run generalizing bound with
  | empty => exact ⟨bound, defined, Nat.le_refl _⟩
  | cons step _ ih =>
    obtain ⟨_, middle, upper⟩ := participantDepth_step step (otherSubjects _ List.mem_cons_self) defined
    obtain ⟨next, last, lower⟩ := ih (fun event seen => otherSubjects event (List.mem_cons_of_mem _ seen)) middle
    exact ⟨next, last, Nat.le_trans lower upper⟩

end Mpst.Scoped.Async.Association
