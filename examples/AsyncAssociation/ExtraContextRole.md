# Extra roles in asynchronous association

Definition 21 requires the typing context to contain every role of the global
type. It requires a projection and a subtype comparison for each of those
roles. The context may contain extra entries, and the displayed condition
places no constraint on them. Theorem 11 quantifies over every transition of
an associated context. [Journal manuscript, §5](https://arxiv.org/html/2505.17676v4#S5)

Take (G = mathrm{end}) and give the context two entries with empty queues.
Endpoint (p) can send the message (mathrm{Stray}) to (q) and then
terminate. Endpoint (q) is already at (mathrm{end}).

- (G) is guarded, balanced, and has zero en-route messages.
- (operatorname{roles}(G)=arnothing), so the context satisfies
  Definition 21.
- The send rule of Definition 9 lets (p) enqueue (mathrm{Stray}).
  A send needs only the sender's context entry.
- (G) has no global transition.

The expected matching step in Theorem 11 therefore does not exist under the
printed association. The Lean example proves the failure before the action
comparison or residual association has to be considered.
[Checked counterexample](ExtraContextRole.lean)

The Lean development keeps Definition 21 as `Associated` and expresses an
additional condition as `IdleOutside`. It allows an extra role to remain in
the context with an empty queue and a terminated endpoint. Under that
condition, every context step acts on a role of the current global type. This
addresses the domain condition. The printed completeness statement also
fails with exactly the protocol's roles when branch payloads differ.
[Lean association definitions](../../Mpst/Scoped/AsyncAssociation.lean) ·
[Payload subsorting counterexample](PayloadBranching.md)
