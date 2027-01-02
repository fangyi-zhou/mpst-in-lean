import Mpst.Process.Sync.Safety

namespace Mpst.Process.Sync.SafetyExample

/-- Both participants send first. No receiver is listening, so communication
compatibility holds vacuously even though the session is stuck. -/
private def bothSend : Scoped.Async.Endpoints 2 String Unit :=
  fun role => .branch (.send, 1 - role) "Hello" [] .end .nil

private def programs : Programs 2 String (fun _ : Unit => Unit) :=
  fun role => .send (1 - role) ⟨"Hello", [], ()⟩ .stop

private theorem blocked {action next} (move : typeStep action bothSend next) : False := by
  cases move.receive

private theorem safe : CommunicationSafe bothSend := by
  intro _ _ run
  cases run with
  | empty =>
    rintro _ _ _ _ _ ⟨_, _, _, receive⟩
    cases receive
  | cons move _ => exact (blocked move).elim

example : ¬ DeadlockFree bothSend := by
  intro free
  rcases free [] _ .empty with done | ⟨_, _, move⟩
  · cases done 0
  · exact blocked move

private theorem typed : TypedWith CommunicationSafe programs bothSend :=
  ⟨fun _ => .send .here .stop, safe⟩

example : RendezvousCompatible programs ∧ CanGetStuck programs := by
  refine ⟨typed.no_mismatch (always_invariant OutputCompatible) .empty,
    [], programs, .empty, ?_, ?_⟩
  · intro done
    cases done 0
  · intro _ _ move
    obtain ⟨_, moved, _⟩ := step_preservation move typed.typed
    exact blocked moved

/-- The sender can choose either label. Only true can synchronise, and
that rendezvous terminates. Existential progress misses the bad choice. -/
private def extraOutput : Scoped.Async.Endpoints 2 Bool Unit :=
  fun role => if role = 0 then .branch (.send, 1) true [] .end (.cons false [] .end .nil)
    else .branch (.receive, 0) true [] .end .nil

private def link : Cfsm.Channel 2 := ⟨0, 1, by decide⟩

example : ¬ CommunicationSafe extraOutput := by
  intro compatible
  obtain ⟨_, received⟩ := compatible [] _ .empty link false [] .end (.selectTail .here)
    ⟨true, [], .end, .selectHead⟩
  cases received with
  | selectTail selected => cases selected

private theorem finishes {role dir peer label sorts next}
    (move : Scoped.Local.Step dir peer label sorts (extraOutput role) next) :
    Scoped.Local.Exposes next .end := by
  unfold extraOutput at move
  split at move
  · cases move with
    | selectHead => exact .end
    | selectTail selected =>
      cases selected with
      | here => exact .end
      | there impossible => cases impossible
  · cases move with
    | selectHead => exact .end
    | selectTail selected => cases selected

example : DeadlockFree extraOutput := by
  intro _ _ path
  cases path with
  | empty =>
    refine .inr ⟨(link, true, []), fun _ => .end, .selectHead, .selectHead, ?_⟩
    simp [link]
  | @cons action _ middle _ _ move tail =>
    have done : TypeSuccessful middle := by
      intro role
      by_cases hs : role = action.1.sender
      · subst role
        exact finishes move.send
      by_cases hr : role = action.1.receiver
      · subst role
        exact finishes move.receive
      have := action.1.distinct
      omega
    cases tail with
    | empty => exact .inl done
    | cons more _ =>
      obtain ⟨_, exposed, head⟩ := more.send.exposes
      cases exposed.unique (done _)
      cases head

end Mpst.Process.Sync.SafetyExample
