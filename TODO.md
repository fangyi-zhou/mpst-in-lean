# TODO

## Done

1. Initialize the Lean package and implement the Scribble surface parser and CLI.
2. Lower the guarded unicast fragment to a separate MPST global syntax.
3. Port the linear synchronous projection correspondence from Agda.
4. Compile linear local types to finite endpoint automata and prove synchronous trace correspondence.
5. Add parser and lowering regression tests.
6. Specify the token-level Scribble grammar independently of the parser.
7. Prove document parsing sound for the Scribble grammar, including end of input.
8. Specify the supported Scribble reductions and prove the desugaring correspondence.
9. Define synchronous reduction for labelled branching in the MPST core.
10. Define projection and merge for that branching fragment.
11. Prove the synchronous projection correspondence for branching.
12. Extend the core semantics and endpoint automata to guarded recursion.
13. Add FIFO channels to the endpoint product and define asynchronous steps.
14. Formalize basic CFSMs and multiparty compatibility from ICALP 2013.
15. Specify how source characters produce tokens and positions, including trivia.
16. Prove the lexer sound for the source-to-token relation.
17. Prove token consumption and parser sequencing sound.
18. Prove repetition and delimited lists sound.
19. Prove the remaining nonrecursive Scribble productions sound.
20. Prove the mutually recursive interaction and block productions sound.
21. Invert executable choice projection and define deterministic local rendezvous steps.
22. Prove global steps preserve acyclic projectability and simulate local rendezvous.
23. Separate resolved Scribble control from the encoding into the MPST core.
24. Specify synchronous Scribble steps and prove that encoding commutes with recursion unfolding.
25. Store the reproducible TwoBuyer walkthrough and stage outputs.
26. Add a recursive Quote walkthrough covering unfolding and finite-state back edges.
27. Add intrinsically scoped session syntax and typed substitution.
28. Resolve Scribble directly into scoped control and expose a closed scoped global type.
29. Connect scoped global types to the existing projection and trace theorems.
30. Expose scoped local types at the CFSM compiler and update the walkthroughs.
31. Prove renaming, substitution composition, and unfolding laws on the scoped syntax.
32. Define scoped synchronous reduction and prove it stable under substitution.
33. Prove the scoped Scribble encoding commutes with substitution.
34. Prove desugaring trace correspondence directly on scoped source and core terms.
35. Project guarded recursive global types and compile the projected Quote endpoints.
36. Define scoped asynchronous global reduction with in-flight selections and test ordering.
37. Define the asynchronous transition system of projected local types.
38. Lift endpoint simulations to finite traces of the buffered machine product.
39. Prove that compilation of guarded local types preserves and reflects endpoint transitions.
40. Prove trace correspondence between asynchronous global reduction and projected local configurations.
41. Compose the results for trace equivalence with the compiled CFSMs.
42. Project in-flight global choices to FIFO queues and prove preservation by global reduction.
43. Factor local transitions through the first visible choice after leading recursion unfolds.
44. Define the projection invariant for in-flight choices and recursive endpoints.
45. Prove the participation and determinism lemmas for asynchronous endpoint projection.
46. Simulate asynchronous global steps and finite runs in projected FIFO configurations.
47. Connect executable guarded plain-merge projection with the asynchronous runtime projection.
48. Verify scoped erasure for plain merge and participant absence for discarded recursion.
49. Prove that the guarded recursive projector establishes runtime endpoint projection.
50. Verify arbitrary interleavings of two disjoint communication pairs under one recursion binder.
51. Use one scoped projection implementation and verify agreement with the acyclic erased model.
52. Remove duplicate CFSM edge bookkeeping and reuse the empty-scope substitution law.
53. Consolidate CLI error handling and trim redundant umbrella imports.
54. Scope full merging through half subtyping and identify the FIFO correspondence obligations.
55. Specify half subtyping on regular local types. Prove head inversion, matching-step preservation, and action coverage.
64. Compute binary half-merge candidates on finite local graphs and check lexical targets of unshared input loops.
65. Verify that binary graph merge returns a well-formed greatest half-subtype bound and succeeds exactly when a common subtype exists.
57. Compute the half meet on closed graphs. Prove greatestness, rejection exactly when no common subtype exists, and the corresponding laws for nonempty families.
66. Reify finite local graphs as guarded scoped types and verify that exposed heads and back edges are preserved.
67. Compile scoped local and global syntax to finite control graphs with intrinsically bounded lexical targets.
68. Decide role absence and finite head readiness on control graphs, including hidden recursion that can delay a role indefinitely.
69. Compute finite visible head frontiers through hidden choices, preserving lexical branch targets, and prove exactness.
70. Execute full-merge projection on reachable control-state subsets and test shared outputs, lexical back edges, and rejection of output pruning.
71. Verify that the full-projection worklist links every edge to its computed subset and succeeds exactly when a closed set of defined heads contains the root.
72. Prove the menu-family half-meet laws used by the subset projector, including witness-based acceptance and closure of grouped successors.
73. Connect subset head computation to finite global frontiers. Prove per-menu half bounds, acceptance of common head witnesses, and label uniqueness of the projected endpoint.
56. Prove that guarded scoped-to-graph compilation preserves observable behavior.
74. Prove that graph full projection succeeds exactly when it has a rooted deterministic menu candidate, and that it is greatest among such candidates.
75. Share the guardedness and unique-label checks and prove they suffice for closed control graph compilation.
76. Prove that every successful closed plain projection also fully projects, with a bisimulation relating both local types.
58. Prove that each reachable projection subset is the nonempty half meet of the singleton projections of its member control states.
77. Define the merged asynchronous runtime compatibility invariant and prove that executable full projection and empty queues establish it initially.
59. Prove forward async simulation and preservation of merged runtime compatibility after each step.
60. Prove FIFO receive admissibility through hidden choices and backward async simulation with residual association.
61. Compose both directions with the CFSM compiler. Check recursive binder identity, strict extension of conservative full merge, and the counterexample to output pruning.
62. Compare acceptance with unrestricted full coinductive projection and check a hidden-cycle witness against the same FIFO trace contract.
63. Add the standalone [bibliography](BIBLIOGRAPHY.md) with primary sources and notes on how the papers inform the implementation and proofs.
78. Define intrinsically scoped endpoint processes with typed payloads, conditionals, and recursion. Prove preservation against local type steps.
79. Compose processes with value-carrying FIFO queues and prove preservation at the network level.
80. Connect finite traces of typed process networks to successful global projection and CFSM compilation.
81. Check a recursive process example with value-dependent communication and a FIFO head mismatch.
82. Organize the README around the quick start, toolchain stages, verified results, and examples.
83. Cite MPSTMerge as the direct reference for derived half merge and the regular merge solver.
84. Expose named Scribble projection and CFSM compilation through a public Lean API.
85. Expose both stages as JSON through the CLI and document the public interfaces.
86. Update the walkthroughs to exercise the shared API and remove manual role numbering.
87. Define coinductive synchronous subtyping on recursive local types and prove its variance, transitivity, and the embedding of half subtyping.
88. Add the synchronous operational preciseness reference to the bibliography.
89. Give endpoint processes a synchronous rendezvous semantics and connect its steps and termination to local typing.
90. Define operational contextual replacement and prove synchronous soundness.
91. Characterize failed synchronous subtyping by finite distinguishing derivations.
97. Construct characteristic endpoint inhabitants at every scoped local type with inhabited payload sorts.
98. Construct characteristic global protocols with cyclic branch relays and verify that every peer is notified without involving the hole.
99. Prove that recursive unfolding commutes with characteristic encoding and that a local step lifts to a complete global relay round.
100. Prove that characteristic encoding preserves guardedness and unique labels for global compilation.
103. Discharge the synchronous soundness and finite refutation hypotheses with the existing local type validators.
104. Prove synchronous safety for full-merge projected endpoints by pairing FIFO steps and recovering the global type at empty queues.
105. Construct characteristic peer projections, prove they exist for every encoded protocol, and preserve recursive unfolding.
101. Verify characteristic peer projections and synchronous safety for their rendezvous configurations.
106. Realize finite local and rendezvous traces with typed processes, including different output choices on successive recursive visits.
107. Project each selected characteristic round to the corresponding endpoint steps and verify its exact residual projections.

102. Realize a finite subtyping refutation with typed processes and show their characteristic session gets stuck.
92. Prove synchronous operational preciseness for validated scoped local types and check a recursive three-role counterexample.
108. Define asynchronous SISO refinement and prove that anticipation preserves the participant/direction action set.
93. Formalize single-input and single-output decomposition, define asynchronous local subtyping, and prove the synchronous embedding.
94. Define fair FIFO execution, type liveness, asynchronous contextual replacement, and the process errors it observes.
110. Construct fair FIFO schedules for local types and processes and prove type liveness is preserved by finite runs.
112. Preserve typing and fairness along maximal FIFO runs and transfer type liveness to concrete processes.
111. Prove that live typed FIFO processes cannot reach a communication error.
109. Construct decompositions for validated recursive endpoints, maximal paths through them, and decomposition witnesses for non-subtyping.
113. Characterize failed single-input single-output refinement by finite derivations with uniquely determined residuals.
114. Prove that asynchronous linear refinement preserves every finite ordered projection of sends or receives on an individual channel.
115. Classify the terminal failures of linear refinement for asynchronous distinguishing contexts.
116. Account for every send and receive along a FIFO run and verify its projections to endpoint traces.
117. Construct prunings that extend a FIFO endpoint trace to a maximal path, including different choices on successive recursive visits.
118. Connect pruning to synchronous subtyping and recover source endpoint paths from pruned paths.
121. Reduce operational replacement soundness to liveness preservation at the replaced endpoint.
122. Extract per-participant action streams from fair FIFO executions and prove maximality under liveness.
123. Extend an entire fair FIFO endpoint execution to a maximal path of one pruning, covering infinite recursive choices and blocked inputs.
124. Prove compatibility of queued heads in live sessions and replay fair FIFO runs under synchronous structural refinement.
125. Prove commutation of enabled FIFO actions across participants and move a first action ahead of an unrelated finite prefix.
126. Realize finite FIFO type traces with concrete processes and lift a terminal error to an accepted replacement context.
127. Promote an enabled request to the start of a fair FIFO execution, preserving per-role traces and the common suffix.
128. Normalize the first characteristic round of any fair run and verify empty buffers and action coverage for every role.
129. Prove FIFO liveness from the empty-queue checkpoints of characteristic rounds.
130. Verify validation of characteristic endpoints and package accepted FIFO contexts, including contexts built from a selected input pruning.
131. Reify finite pruning graphs as validated scoped types with the same maximal paths and obtain accepted FIFO contexts from regular input prunings.
133. Check an absence-based refinement failure with valid refinements that agree to arbitrary finite depth.
134. Construct regular counterexample prunings under a specified set of forbidden action keys and prove absence along every maximal path.
135. Preserve both prescribed finite pruning prefixes and absence constraints when constructing regular witnesses.
136. Derive finite prefix and suffix action-absence constraints that preserve every SISO refutation.
137. Regularize finite pruning prefixes with separate action-absence constraints at each branch cut.
138. Convert refuting pairs of single-path prunings into finite graph witnesses.
139. Regularize refuting pruning pairs with finitely many maximal paths using uniform cuts.
140. Check an infinite family of refutations for which no common finite cut preserves failure under suffix action-set restrictions.
141. Lift signature-level FIFO errors and replacement traces to concrete distinguishing processes.
142. Replay a finite local trace shared by the tester and candidate as complete characteristic FIFO rounds.
143. Construct distinguishing FIFO contexts for unequal termination after a shared prefix.
144. Replay a FIFO action before an untouched-channel segment when the replacement admits the reordered local trace.
145. Replay one legally anticipated output across a finite characteristic prefix and distinguish unequal termination afterwards.
146. Realize refused input and output signatures as FIFO head mismatches at characteristic round boundaries.
147. Defer FIFO receives across sends and independent receives while preserving each channel’s receive order.
148. Replay a legal anticipated input across characteristic rounds and distinguish unequal termination afterward.
149. Replay complete finite SISO refinements with multiple anticipations, preserving peer traces and final queues.
150. Extract matched prefixes and residual actions from SISO refinements and refutations, and replay the corresponding FIFO cut.
151. Replay SISO refutations to typed characteristic configurations that retain both residual peers and queues.
152. Construct process counterexamples when the replacement stops or rejects the queued head after overtaking an input.
153. Realize every finite prefix of a refined FIFO execution path while preserving the residual refinement and peer continuations.
154. Transfer queued-head liveness between executions using cofinal comparisons of their channel counts.
155. Derive cofinal channel counts from aligned SISO paths and prove liveness transfer under initial path maximality.
156. Show that a fair FIFO execution eventually contains every compatible finite per-role prefix.
157. Recover the replacement’s entire maximal path from a compatible refined reference execution.
158. Force full peer path alignment and transfer liveness from a live compatible reference.
159. Construct fair reference executions that copy unchanged peers’ output choices at shared local histories.
160. Derive peer input compatibility from copied outputs, FIFO accounting, and a compatible refinement at the hole.
161. Prove finite peer replay from supplied hole outputs and show that a realized hole history determines its next receive signature.
162. Fix a common deterministic peer output policy across fair reference runs while permitting separate output choices at the hole.
163. Construct a single-input pruning whose choices agree with all live reference runs under the common peer output policy.
164. Realize every maximal path of the selected single-input pruning as a fair reference execution.
165. Use FIFO order to identify the next receive of a refined path after a common replacement prefix.
166. Show that a realized SISO refinement through the selected single-output pruning covers the replacement’s executed trace.
167. Construct a distinguishing context when the replacement terminates after a matched prefix with pending tester actions.
168. Lift round-boundary errors after a complete matched prefix, including reordered actions.
169. Complete the peer portion of a matched prefix and retain the exact queues for any deferred tester inputs.
170. Distinguish a candidate waiting for input when the tester reaches an output after deferred inputs from other peers.
171. Distinguish a deferred tester input whose head signature the candidate refuses.
172. Transfer absent channel actions through characteristic projection and derive orphan or starvation witnesses after deferring inputs.
173. Recover absent guards from maximal paths and construct witnesses for an infinite input search or a terminated tester with deferred inputs.
174. Replay up to the first unmatched tester output while retaining already performed sends from later rounds.
175. Construct a deadlock witness at an unmatched tester output with previously anticipated sends still buffered.
176. Characterize SISO refinement by legal finite matches and equality of per-channel FIFO prefixes.
177. Expose a mismatched pending input even when the residual tester trace contains later outputs.
178. Reduce linear non-refinement to a failed finite match or an uncovered tester channel prefix.
179. Realize syntax-directed output prunings at the original process type and distinguish a lost overtaken input.
180. Extract a syntax-directed output policy from an unfolded pruning with uniform action absence and realize its orphan witness.
181. Check a non-subtype whose alternate input branch remains locally possible but cannot be selected by any accepting context.
182. Prove the unreachable input branch gives a counterexample to asynchronous completeness for finite-error safety.
183. Realize the unreachable input branch counterexample as a fair liveness failure at both type and process levels.
184. Define fair-liveness replacement for process contexts, prove soundness from asynchronous subtyping, and check its separation from finite-error safety.
185. Lift a finite type trace with a permanently undeliverable FIFO head to a fair process liveness failure.
186. Show that existing reachable-error witnesses also refute fair-liveness replacement for distinct peers.
187. Bound the consumed and queued inputs of a passive replacement by per-channel prefixes of a live reference, and reuse the bound in the unreachable-branch proof.
188. Turn a bound on the receives of a reference-compatible passive endpoint into a permanent FIFO blockage, and use it to prove the unreachable-branch liveness failure.
189. Characterize finite SISO refinement by complete matching, then classify failures on finite receive-only traces by their first blocked receive or leftover input.
190. Lift finite receive-only refinements with unique maximal paths to an operational preciseness theorem.
191. Extend finite receive-only preciseness from a unique expected path to an expected endpoint with branching.
192. Replace candidate-path uniqueness with a maximal matched run for passive candidates against finite tester paths.
193. Handle sends offered by the candidate against a finite receive-only expected endpoint.
194. Bound the signatures a characteristic peer can receive from the hole when the tester has a finite linear path.
195. Turn a send sequence outside a finite linear tester’s FIFO prefix into a process liveness failure.
196. Show that a matched prefix leaves the exact residual of the tester sequence on each FIFO channel.
197. Distinguish a blocked send after a matched prefix for finite linear testers.
198. Lift maximal matching on a finite tester through the candidate’s selected output pruning.
199. Prove fair-liveness preciseness for arbitrary validated candidates and finite linear expected endpoints with both sends and receives.
201. Reflect a characteristic peer’s boundary step to a tester choice and prove that a shared label determines the same branch despite relay payload erasure.
202. Move a forced inter-peer send and its receive to the front of a fair FIFO execution while preserving all unrelated queues.
203. Normalize a characteristic relay after its label is selected, allowing waiting peers to branch on their first notification.
204. Recover a common tester continuation from the active peer’s first contact with the hole and normalize that round’s relay.
205. Show that the first peer action of a live replacement run is the active peer’s characteristic contact, then normalize the entire round.
206. Preserve FIFO execution liveness across a finite rescheduling so characteristic contact rounds can be iterated.
207. Iterate characteristic contact normalization to extract one complete tester path for all peers of a recursion-free branching tester.
208. Show that a live replacement execution with terminated peers finishes at the hole and drains the remaining buffers.
210. Extract the first complete message pair of a used FIFO channel and remove it without changing the final queues of the remaining trace.
209. Recover a complete legal SISO match from the ordered peer contacts and a completed hole trace.
211. Transfer both FIFO liveness obligations from a fair process execution to its typed erasure.
212. Reify an input pruning of a recursion-free expected endpoint as a finite characteristic tester.
213. Realize any bounded prefix of an unfolded output pruning by a typed candidate process.
214. Prove fair-liveness preciseness for recursion-free branching expected endpoints.
215. Extract coherent tester contact prefixes from live recursive characteristic executions without a terminal cut.
219. Prove cofinal coverage of all non-hole actions along infinite normalized tester rounds.
220. Cover every hole send along infinite normalized tester rounds and derive cofinal coverage when sends continue indefinitely.
221. Show that the next receive is enabled when the receiver history agrees and the sender prefix has been replayed.
218. Construct normalized rounds that cover every hole action, including receive-only suffixes.
222. Assemble coherent round prefixes into a FIFO execution with the same complete per-role traces.
223. Show that all messages in the normalized infinite execution have matching FIFO sends and receives.
224. Cancel one FIFO pair in an infinite execution while preserving its suffix and message progress.
225. Project infinite FIFO executions to hole actions and peer contacts and prove exact prefix decomposition.
217. Extend FIFO contact matching to infinite traces, using liveness to account for every peer contact.
226. Derive SISO refinement for any live execution with a recursive characteristic tester, accounting for terminating and infinite tester paths.
227. Turn a separating recursive tester and a jointly typed output policy into a process liveness counterexample.
228. Realize a finite unfolded output prefix followed by typed policies that preserve the required action absence at each cut.
229. Relate executed process paths to the original pruning with the suffix restrictions at each cut.
231. Transport input and output prunings in both directions between a scoped endpoint and its compiled control graph.
230. Turn a refutation preserved by finite cut restrictions into a fair FIFO liveness counterexample.
232. Prove fair-liveness preciseness for recursive endpoints with finitely many maximal paths.
233. Regularize prunings of finite graphs while preserving finite-state safety conditions on action keys.
234. Regularize pruned suffixes without introducing action sets unsupported by any original maximal path.
235. Use action-set preserving regularization on tester inputs without a covering-path assumption.
236. Exhibit finite control endpoints where no pair of prunings has uniform finite cuts preserving all path refutations.
237. Construct a concrete fair-liveness counterexample for the finite graph pair from task 236 without uniform cuts.
238. Prove cut-free fair-liveness preciseness when the candidate has singleton send menus and the expected endpoint has singleton receive menus.
239. Prove that a regular alternating output policy at a single recursive binder has no syntax-directed well-typed implementation, though every finite prefix does.
241. Derive send-only SISO refinement directly from equality of finite FIFO channel projections.
242. Derive fair replacement liveness from the paths executed by send-only typed programs.
243. Exhibit a recursive type comparison whose alternating controls skip every data send in the expected path.
246. Match every eventually constant producer word against the scheduler by comparing their FIFO channel projections.
240. Exhibit a recursive comparison that requires changes in output choice beyond those expressible by syntax-directed process typing.
244. Show that every typed producer execution in task 243 eventually repeats one control and data pair.
245. Prove fair-liveness replacement for the producer in every accepting context.
96. Refute general asynchronous operational completeness for fair-liveness replacement with the current process typing. Task 182 separately refutes completeness for finite-error safety.
119. Replay fair executions across replacement with buffered, per-participant trace alignment.
95. Prove asynchronous operational soundness.

247. Remove the unscoped Scribble control and its duplicate desugaring proofs.
251. Check plain-merge equality directly on intrinsically scoped endpoints.
248. Port the retained synchronous projection correspondence to intrinsically scoped terms.
249. Remove erased global and local types after replacing their remaining projection and display uses.
252. Derive finite linear preciseness from the stronger recursion-free theorem and trim redundant imports.
250. Audit the remaining proof modules for superseded implementations and verify the supported results.

200. Relate every characteristic peer’s complete FIFO trace, including relay messages, to one maximal sequence of tester branch selections, covering terminating and infinite recursive testers.
120. Connect supported terminal failures to concrete characteristic FIFO errors and exhibit a lost-action terminal failure with no reachable error in any accepting characteristic FIFO context.
132. Preserve suffix action absence when regularizing at finite cuts, and exhibit guarded recursive endpoints for which no finite-graph output pruning refutes asynchronous subtyping.
253. Classify the refuting streams of a recursive producer and scheduler, and show that every finite output cut with suffix action-set restrictions still admits a match.
216. Characterize bounded output refutations by finiteness of the reachable normalized output continuations, and verify that every refutation of the comparison in task 253 requires infinitely many continuations.
254. Explain the nonregular output counterexample, the scope of Theorem C.13, and its relation to the Coq completeness theorem.
255. Compare the journal version of Asynchronous Global Protocols, Precisely with the local subtyping relation and the regular-witness claim.
256. Define the journal's global transitions on scoped runtime types and verify branch-pruning nondeterminism and the pending FIFO receive barrier.
257. Embed existing asynchronous steps and runs in the journal semantics by erasing unselected pending continuations. Preserve FIFO projection and reuse the full-projection trace theorem for compiled CFSMs.
258. Prove the sender-queue quotient, queue steps, and covariant queue subtyping agree with the existing per-channel FIFO representation. Define action comparison with payload variance.
259. Define the journal's role sets, participant depth, balancedness and balanced+. Prove preservation of balancedness and balanced+ under journal steps. Check the residual-based reading of Definition 14 against a counterexample to the source-only reading.
269. Implement the partial en-route count and prove that journal steps preserve exact FIFO projection, so every runtime reached from source syntax has the paper's defined en-route counts.
270. Prove en-route count preservation for arbitrary runtime steps with a defined source count, including vacuous recursive binders enclosing pending messages.

272. Define the journal's coinductive projection and full merge. Prove full merge is a greatest lower bound under existing half subtyping and that the journal queue projection agrees with FIFO projection along source runs.

261. Lift asynchronous SISO refinement and local subtyping to payload subsorting. Reuse SO/SI decomposition, prove agreement at equality payloads, and transfer the existing action-set invariant after payload erasure.

273. Define partial typing contexts and their labelled transitions. Show coincidence with existing FIFO configurations at equality payloads, and check a receive with proper subsorting.
262. Define asynchronous association between global runtime types and optimized local types and queues. Check the extra-role counterexample to the printed completeness statement and define the idle-entry condition.

274. Prove pathwise input and selected-output inversion with payload variance, including legal reference prefixes and residual paths. Check the counterexample to a common retained output context in Lemma 16(1).
275. Construct a finite output context for a selected send under asynchronous subtyping and prove that it supplies a matching path in every single-input pruning.
276. Check that the journal's completeness claim still fails with exactly the protocol's roles when an anticipated send has different payload types across retained branches. Show recursion-free journal terms are balanced.
277. Add variance-aware global sends, prove conservativity at equality payloads, generalize the FIFO and count invariants, and check that the payload-branching example matches the local send and preserves association.
278. Invert context receives to identify the actual FIFO payload and a corresponding message in the sender's projection. Prove idle extra roles cannot supply received messages.
279. Define en-route message depth, prove it exists when the channel count is positive, and prove the en-route message bound of Lemma 4 for both global transition systems.

271. Prove the participant-depth bound of Lemma 4 for global steps and runs by other roles. Prove that absent and inactive participants cannot reappear.

280. Prove that executable graph merges and the subset states of full projection denote the journal's coinductive full merge.

281. Prove that hidden choices merge the independent projections of their immediate branches and that visible menus keep the independently projected successor trees.
260. Prove that a successful executable source projection gives a bisimilar journal projection with an empty queue. Assemble associated contexts and check a recursive hidden choice with an idle role.

282. Prove that deleting a receive under earlier inputs preserves payload-variant asynchronous subtyping for every continuation pruning. Check a reordered input example.

283. Obtain finite input contexts from asynchronous subtyping, lift them through the journal projection and FIFO head, and prove the global receive exists with the required payload comparison.

284. Preserve other roles’ projections and associated entries across a matched receive. Preserve queue subsorting when the sender removes its FIFO head.

285. Prove that context entries for nonreceivers outside the residual roles are idle, including a sender after its final queued message is consumed.

286. Prove that removing a receive from each endpoint of a hidden choice commutes with coinductive full merge, preserving each label’s continuation group.

287. Rebuild the receiver projection after a matched global receive, restore association and idle entries across the whole context, and check termination after a final receive.

288. Prove send cancellation for finite contexts that drop only branches without a matching output. Preserve FIFO label prefixes under payload subsorting and verify the recursive counterexample to retaining every viable branch.

289. Prove send cancellation for continuation-sensitive branch exclusions. Use FIFO label prefixes to check a finite cut of the recursive example.

290. Lift finite selected-output contexts through global projection using visible action bounds and hidden participant depths. Match associated sends with the actual payload.

291. Preserve asynchronous subtyping under a synchronous widening with payload variance. Reestablish association for nonsenders when a global send selects its head branch.

292. Preserve the sender projection, payload subtyping, and FIFO order at a head send. Combine the role proofs into head-send completeness and check a send followed by a final receive.

293. Preserve deterministic projections and association for roles outside an anticipated send’s channel, including branch removal and rebuilding a hidden full merge.

294. Derive recursive label determinism for journal projections from distinct global labels and balancedness. Preserve distinct labels across global steps and reestablish association or idleness for roles outside the channel of an anticipated send.

295. Index the receiver payload edit by its incoming FIFO. Prove structural widening, rebuild hidden merges from edited operands, and lift the edit through earlier pending messages. Check a second send on a nonempty FIFO.

296. Lift the receiver payload edit through unresolved ready choices, share retained-menu proofs with the bystander case, and establish receiver association and participation after arbitrary matched sends.

297. Compare the 2026 top-down journal paper with the original asynchronous subtyping papers and the Coq negation theorem. Record which claims the checked counterexamples address.

298. Prove that matched sends append the actual message to every sender projection. Use FIFO covariance to reduce preservation of the associated context to the sender continuation proof. Check a send on a nonempty FIFO.

299. Lift selected-output cancellation through pending global messages and recursive unfolding. Prove send completeness when the selected channel is the first ready interaction. Check that an anticipated reply retains its pending input.

300. Lift supplied branch decisions through an earlier visible ready choice to a global send, sender projection, and local cancellation. Preserve every input branch and require rejection evidence for discarded output branches. Verify both cases.

301. Restrict sender cancellation to the operands of a full merge and rebuild an earlier hidden choice after advancing them. Check restriction to a smaller input menu and a send across a hidden choice.

302. Bound the height of finite sender cancellations and preserve it across full merge. Lift a supplied cancellation through nested choices, pending messages, and unfolding. Prove residual association given its rejection witnesses and check a nested example.

303. Construct finite sender cancellations from a common bound on selected-output matches for SO and SI prunings. Prove bounded branch rejection and residual association, and check a recursive example.

304. Check the 2026 journal revisions against the 2025 top-down abstract and identify the theorem in the expanded Coq artifact.

305. Prove that a finite right prefix of a SISO refinement is forced by bounded SO and SI choices. Use FIFO positions to account for repeated labels and preserve the order of receives before an unmatched send.

306. Relate bounded agreement of label-deterministic prunings to finite SISO replay. Prove that the selected send has the same matching position in each agreeing pruning pair, with its own payload comparisons and residual subtype witness.

307. Prove compactness of the SO and SI prunings of fixed endpoints under finite menu agreement. Construct limits from finite truncations and show that the pruning rules hold at the limits.

263. Derive a common bound on selected-output matches across all SO and SI prunings of label-deterministic endpoints from asynchronous subtyping. Verify the theorem on a recursive reference.

264. Establish association completeness with idle extra entries, distinct labels, balanced global types, and a variance-aware global semantics. Prove action comparison and residual association for sends and receives.

308. Expose the first ready interaction or termination after the finite leading pending prefix. Relate the prefix to projected FIFO heads and show that a subtype can send or match a receive from the prefix.

309. Prove that the head actions admitted by associated endpoint subtyping address distinct peers. Construct enabled context sends and receives from local steps and FIFO heads.

265. Prove soundness of asynchronous association with the journal's existential matching global step. Check that the supplied global branch and the matching branch can differ.

310. Replay maximal context executions globally with comparable events, preserved association, and projected FIFO updates. Establish finite and nonincreasing depth for a waiting FIFO head, and transfer eventual global receives to local consumption of its label.

311. Compare the queue hypotheses of TOCL Lemma 4.10 and journal Lemma 24. Record the extra liveness transfer needed for covariant queue payloads.

313. Prove that structural association enables the global head and that fairness eventually completes it. Derive consumption of queued head labels when structural association holds at every cut.

315. Prove that exposed inputs are served under fairness when structural association holds at every cut. Combine this with queued-head consumption to establish both liveness clauses for structurally associated executions.

316. Establish structural association for executable source projections. Prove transitivity of structural subtyping with payload variance and preserve the relation at every endpoint that does not take the matched action.

317. Preserve structural subtyping at the endpoint that takes a matched receive. Combine all roles to preserve structural association for a matched receive.

318. Match structurally associated sends by cancelling the head of the sender projection. Preserve structural and asynchronous association in the resulting context after either kind of step.

314. Preserve structural association at every cut of a maximal replay from a structurally associated context.

266. Prove live projection contexts by tracking pending messages and participant depths under fair scheduling. Apply the result to journal tree projections and executable full projections, and check a two-send example.

319. Prove safety and deadlock-freedom of asynchronously associated contexts by preserving association along finite runs. Check label and payload compatibility of a FIFO head at an exposed input.

320. Replay a fair execution with covariantly narrowed initial FIFO payloads against a safe reference with the same endpoints. Transfer both liveness obligations from the reference.

321. Prove payload erasure preserves asynchronous subtyping by lifting input and output prunings. Map safe fair executions to payload-free executions and transfer their liveness back to the typed contexts.

322. Lift fair payload-free executions of a safe reference context to typed executions with deterministic labels. Transfer reference liveness through erasure.

324. Relate total scoped journal contexts to FIFO configurations at equality payloads. Reuse the one-endpoint theorem to transfer liveness under pointwise asynchronous replacement.

325. Prove subject reduction and session fidelity for scoped asynchronous top-down process typing at equality payloads. Transfer projection liveness to asynchronously refined process implementations and check the two-send example.

326. Erase payloads from scoped syntax, preserving recursive observations and endpoint validation. Transport asynchronous subtyping and fair liveness across the change of endpoint representation.

327. Compose payload erasure and scoped FIFO replacement to prove liveness under payload-variant subtyping and initial queue covariance. Prove safety, deadlock freedom, and liveness for refined executable projections and check a widened input.

328. Generalise FIFO products, execution paths, pruning and the equality-payload journal execution bridge to abstract endpoint transitions. Reuse these proofs for the scoped instances.

329. Generalise fair rescheduling, finite FIFO replay, and liveness transfer along aligned paths to abstract endpoint transitions.

330. Generalise deterministic endpoint traces, fixed peer output policies, and reference path alignment to observed endpoints.

331. Prove realizability of input prunings and fair-liveness preservation under pointwise asynchronous replacement for total journal contexts at equality payloads.

332. Prove fair liveness under payload-variant asynchronous replacement and queue covariance for total observed journal contexts. Specialise the generic result to scoped endpoints.

333. Complete omitted journal roles with terminated controls and normalise sender queues modulo commutation. Prove that the canonical total FIFO representation preserves and reflects safety and fair liveness.

323. Extend payload-free endpoint replacement on observed types from total to partial journal contexts.

312. Extend variance-aware liveness preservation under endpoint replacement and queue covariance to safe partial journal contexts.

267. Establish safety, deadlock freedom and fair liveness of validated associated contexts for general journal projections, including partial contexts and payload variance. Check the widened-input example with an omitted role.

334. Define variance-aware process receives using componentwise value coercions. Prove preservation against journal context transitions, enabled-step realization, and coincidence with existing process semantics at equality payloads.

335. Transfer maximal executions and fairness from variance-aware processes to safe payload-erased contexts. Derive concrete FIFO and waiting-input liveness, including the equality-payload equivalence.

268. Extend asynchronous top-down process typing, subject reduction, session fidelity, and liveness to payload variance. Check the wider receive of a concrete integer value and the anticipated send across branches declaring different payload sorts.

336. Remove intermediate head-only and pending-only association proofs and unused cancellation wrappers superseded by general send completeness.

337. Pass bounded cancellations directly to send lifting, factor out shared endpoint progress and simplify equality-payload inversion. Check that parser simplification lemmas are necessary.

338. Check bibliography code references against their Lean declarations and examples, consolidate duplicate links and align descriptions with the retained results.

339. Accept νScr numeric and digit-initial names, normalize decimal labels, and check duplicate detection and CFSM transitions.

340. Flatten nested directed choices and unfold leading recursive branches using scoped substitution. Check shared suffixes, direction, labels and guardedness.

341. Prove selection through flattened menus and step correspondence for exposed directed heads.

342. Define synchronous steps on scoped Scribble with independent transfer and choice constructors. Prove translation respects substitution, unfolding, selection and commuting steps in both directions, and derive finite trace equivalence.

343. Separate name resolution from choice normalisation and certify executable lowering against the surface semantics.

344. Exercise independent actions and recursive choice translation and document the semantic boundary with Featherweight Scribble.

345. Write the [asynchronous Scribble proof plan](Mpst/Scribble/README.md#asynchronous-scribble-correspondence) and split the work into independently checkable tasks.

354. Prove chooser-preserving graph certificates give a strong synchronous bisimulation, including independent steps.

355. Reify guarded recursive choice heads with scoped back edges and integrate certified lowering.

356. Exercise all three ChoiceRec protocols and negative cases, and document the semantic boundary.

357. Check projected output compatibility separately from surface normalisation.

358. Match νScr line comments, nested ML blocks and non-nesting C blocks in the lexer and lexical grammar.

359. Replace repeated binder lookups in reification and CFSM compilation with a proved compiler rewrite. Check all edges of a 90-state loop against plain projection and avoid expensive indentation of nested projected types.

360. Generalise scoped Scribble control, normalisation and synchronous correspondence over the role type.

361. Index resolved roles and choosers in declaration order and certify the connection to named source steps.

362. Project indexed globals and compile an owner-indexed network with evidence for plain and full FIFO trace correspondence.

363. Prove named endpoint round trips and machine lookup, check the compiled Test2 example, and document the indexed API.

364. Revise the asynchronous Scribble proof plan for graph normalisation, indexed roles and the compiled network theorem.

371. Parse aux protocol declarations and extend the parser soundness proof.

372. Expand document-local do calls, including guarded tail cycles and returning helpers, before named and indexed lowering.

373. Check call expansion and capture avoidance end to end, compare the νScr examples and document the proof boundary.

374. Factor synchronous safety into communication safety and deadlock-freedom and prove the greatest-invariant characterisation.

375. Lift arbitrary synchronous safety invariants through process runs and prove rendezvous compatibility and conditional progress.

376. Check the separation of communication safety and progress on concrete endpoints and document the proof boundary.

377. Save the [MPST extensions plan](EXTENSIONS.md), including earlier and recent literature comparisons. Implementation is deferred.
<!-- Former entries 378 and 379 are included in 377. Resume numbering at 380. -->

346. Define a role-polymorphic asynchronous Scribble runtime, initial embedding and independent source transitions.

348. Prove initialisation commutes with renaming, substitution and unfolding on both sides for arbitrary role types.

347. Check source examples for FIFO order, subject independence, choice commitment, tail selection and recursion.

349. Define the closed residual relation for ready transfers, pending selections and unresolved choices. Specify its inversion lemmas.

365. Lift direct Surface.Translates witnesses through initialisation and prove the paired-binder and leading-expansion cases.

366. Lift Surface.Corresponds via finite frontiers and independent target unfolding. Check relocated and nested loops in ChoiceRec.

350. Prove positional selection, whole-menu stepping and selected-continuation stepping lemmas for concatenated menus.

351. Prove source-to-global simulation, preserving the residual relation after each send or receive.

352. Prove global-to-source simulation by mutual induction on Step, StepAll and StepAt.

353. Lift both simulations to finite traces for generic Translation and derive lowerProtocol_surface_async_trace_iff for named lowering.

367. Extend RoleTable.Numbers to asynchronous residuals and prove both step directions, including pending messages.

368. Lift asynchronous numbering to traces and prove IndexedProtocol.From.async_traces_iff for the actual indexed global.

369. Compose the indexed result with CompiledProtocol.traces_iff for plain and full projection. Check the public Protocol.compile path on recursive examples.

370. Audit theorem dependencies, run the complete regression suite and document the verified scope and comparison with Featherweight Scribble.

380. Specify the synchronous crash-stop fragment, extension markers and proof obligations in Mpst/CrashStop/README.md.

381. Define shared process and type crash-stop reductions and prove stopped endpoints stay stopped.

382. Formalise reliability-parametric safety, subject reduction and process compatibility after finite runs.

383. Prove all-reliable conservativity for classical process and type steps.

384. Reserve νScr-style pragmas in the classical frontend and test fail-closed handling of CrashStop.

385. Check crash-stop examples, audit theorem dependencies and link the implementation from the bibliography.

386. Move the crash-stop guide to the dialect directory as its README and update cross-references.

387. Plan asynchronous crash-stop definitions, proof milestones and scope in Mpst/CrashStop/README.md.

388. Implement ECOOP23 configuration semantics and prove queue availability, delivery priority and loss.

389. Formalise configuration safety, deadlock freedom and fair non-crashing paths.

390. Define global streams with in-flight messages, role removal and crash-aware projection.

391. Prove both directions of step correspondence for the stream fragment and lift association to runs.

392. Derive safety, deadlock freedom and liveness for projected streams.

393. Check positive and negative asynchronous examples, audit axioms and document scope.

394. Define value-carrying crash-stop processes and prove subject reduction for finite runs.

395. Lift safe queued receives and crash detection to typed process runs.

396. Project scoped multiparty choices and recursive globals with full merge and recovery checks.

397. Define runtime global reductions, including failures, role removal and the two pending-context policies.

398. Formalise subtype association and prove configuration simulation under endpoint refinement.

399. Check the printed pending-context rule against a projected two-send protocol and document any obstruction.

400. Verify recursive, multiparty, subtype and process examples and update the proof guide and bibliography.

401. Check selected-continuation queue association and preserve the printed counterexample separately.

402. Prove output and crash fidelity for typed networks with well-formed output labels.

403. Audit all new theorems and document remaining general correspondence obligations.

404. Establish or refute configuration-to-global simulation for selected-only pending contexts and queue association, including sender failure and merge.

405. Prove reverse reducibility under refinement and isolate the exact progress and forward simulation premises for Theorem 12.

406. Transfer safety, deadlock freedom and fair liveness to refined multiparty projections under explicit hypotheses.

407. Update the guide and audit the independent-actor witness and refinement transfers.

411. Define committed runtime projection and prove agreement on source terms and non-receiver projection at every selected index.

412. Prove the pending context lifting rule and restrict failures to active roles with whole-session removal.

413. Recheck the two- and four-role witnesses, nested data, recursion and failure using the same repaired semantics.

408. Specify a revised pending projection for all non-receivers and check nesting, recursion and role removal against both witnesses.

414. Prove exact pending queue inversion and uniqueness of the receiver action under subtyping.

415. Match pending delivery and detection in both directions and preserve committed association.

418. Show that projecting a closed recursive input commutes with selecting any branch.

416. Derive the input projection premise for the recursive plain projector at arbitrary branch indices.

419. Invert projected output choices and preserve plain uninvolved projections on branch selection.

420. Recover ready global branch positions from sender actions after deleting recovery alternatives.

421. Prove correspondence for ready sends, including narrowed outputs and unavailable queues.

422. Exhibit loss of association after a recursive crash with a finished third participant.

423. Contract silent recursion exposed by commitment and recheck the recursive crash successor.

424. Prove common progress for exposed heads and lift it through certified recursive unfoldings.

417. Check correspondence on buffered, failed and recursive states and document remaining obligations.

425. Prove delivery and detection commute with ordinary steps by other participants, including same-FIFO sends.

426. Lift forward correspondence through pending contexts and reconstruct association after reordering.

428. Derive the blocked receiver condition for arbitrarily many outstanding sends to one receiver.

429. Allow structural widening of the blocked input menu and lift forward simulation through unfolding.

430. Assemble a plain binary input projection from independently checked continuations.

431. Prove send correspondence, reachability and draining for arbitrary recursive Ping backlogs.

427. Check contextual correspondence on buffered sends and independent participants.

432. Factor forward simulation into the acting endpoint, FIFO alignment and preservation of idle projections.

433. Lift actor simulation through ready choices by matching the same action in every branch.

434. Check forward correspondence before an independent choice is committed, including its recovery branch.

435. Compose actor simulation through selected pending prefixes inside uncommitted choices.

436. Prove that successful role removal preserves selected queue alignment for arbitrary runtime terms.

437. Lift crash steps across structural refinement and combine them with ordinary forward simulation.

438. Check failure of a recursive sender and full finite-run correspondence on the detection loop for arbitrary refinements.

439. Derive runtime shape constraints from source coverage and preserve them under scoped unfolding.

440. Derive total role removal and preservation of the runtime shape under failures.

441. Preserve runtime shape through communication and derive it along arbitrary global runs.

442. Derive activity of every nonterminal projected endpoint for both plain and full merge.

443. Prove completeness of executable full projection for compatible endpoints of guarded, label-distinct global syntax.

445. Prove that plain projection preserves distinct labels at every scope depth.

444. Relate the plain and full executable projectors to one semantic projection criterion.

446. Prove preservation of guardedness and label uniqueness under global role removal.

447. Derive syntax validity along all reachable global transitions.

448. Prove validity and totality of the role-specific views for well-formed runtime states.

449. Prove that focusing and filtering commute with opening a guarded recursion binder.

450. Derive endpoint retention across unfolding for both executable projection algorithms.

454. Relate visible menu membership to runtime alternatives, accounting for sender-only recovery filtering.

455. Characterise semantic candidates at a ready prefix for senders, receivers and uninvolved roles.

451. Prove semantic projection preservation for idle roles across ordinary transitions.

456. Derive finite exposure of an acting endpoint through hidden choices and recursion.

457. Match the acting endpoint against visible send, delivery and detection menus under full merge.

458. Assemble ordinary correspondence by induction on finite endpoint exposure.

453. Lift ordinary actor simulation to full merge and recursive exposure.

459. Derive a common action from any reducible associated global state, allowing narrowed sends.

460. Define hidden-branch pruning on role views and prove stability under opening binders.

461. Prove semantic projection is preserved by hidden-branch pruning, including collapsed loops.

464. Handle silent recursive binders in the role-removal proof.

465. Show that retaining, filtering or selecting a menu preserves pruning for survivors.

462. Show that removing a failed participant prunes each surviving role’s view.

452. Derive endpoint retention for surviving roles under crash removal.

463. Combine both correspondence directions for well-formed states and runs from checked sources.

409. Prove or refute both global correspondence directions for the revised projection, context and queue rules.

466. Document the general correspondence theorem, its assumptions and the remaining safety and liveness questions.

467. Replace the plain-only actor simulation with general correspondence and consolidate queue lemmas.

468. Simplify recursive backlog and independent-action examples using the general theorem.

469. Share branch-index and size lemmas across the crash-stop proofs.

470. Derive input readiness and data-only outputs for projected roles from queue alignment.

471. Prove communication safety and data-only outputs throughout associated runs.

472. Prove progress up to exposed termination and empty live queues for stuck associated states.

477. Prove that plain projection, graph reification and local steps exclude binders around end.

473. Establish syntactic termination of reachable exact projection endpoints or give a checked obstruction.

478. Bound the number of global prefixes blocking an actor or a queued message.

479. Show that fairness eventually discharges every bounded obligation.

474. Prove fair eventual response at each waiting projected input.

475. Prove fair eventual consumption of every queued head.

476. Package safety, deadlock freedom and fair liveness for checked sources and refinements.

410. Establish exact multiparty projection safety, deadlock freedom and fair liveness before applying the refinement transfer.

480. Share endpoint unfolding, direction and termination arguments across safety and liveness proofs.

481. Share the proof that the root actor can step across correspondence, progress and fairness.

483. Unify the receiver matching proofs for data and crash detection.

484. Share the drained-failure case between stream correspondence and recovery safety.

482. Trim redundant imports while preserving the asynchronous crash-stop module exports.

485. Introduce the Connection dialect and its independent Lean build target.

486. Define synchronised handshakes, directional FIFO operations and bounded session steps.

487. Prove independent steps commute and compare fully connected data runs with classical CFSMs.

488. Formalise inactivity, the seven safety errors and role, connection and reception progress.

489. Connect bounded reachability to unbounded guarantees under a checked capacity condition.

490. Implement scoped global projection and recursive local offers for explicit connections.

491. Check half-close, queued delivery, reconnect, optional participants and invalid disconnects.

493. Prove end-to-end unbounded safety and progress for a projected protocol using a bounded invariant.

494. Check invalid choices and distinguish projection success from connection safety.

492. Document the connection theory, assumptions, examples and bibliography.

495. Build a scoped test for recursion pruning and its effect on one-bounded validation.

496. Check finite local transition tables against recursive projected types.

502. Prove that the executable event enumerator covers exactly the legal session steps.

503. Check absence of all six local faults by inspecting endpoint offers and queues.

504. Verify reachability certificates for role actions, connection partners and FIFO drainage.

497. Verify bounded session exploration, including safety and all three progress clauses.

498. Establish the one-bounded implication or give a certified refutation at a compiled global type.

505. Verify stable-state reachability separately and audit the counterexample’s projection assumptions.

499. Define global executions with a shared interaction path, FIFO effects and partially executed prefixes.

507. Certify positive and negative shared-path searches, treating exhausted fuel as inconclusive.

508. Relate same-event bisimulation to the two path inclusions for compiled endpoints.

500. Establish both directions of correspondence or isolate their exact obstructions with checked witnesses.

506. Prove an exact correspondence criterion and positive instances without weakening either direction.

509. Extend both correspondence counterexamples to every positive capacity and unbounded queues.

501. Document the proof scope and distinguish the paper’s hypotheses from any repairs.

510. Prove global and local path characterisations for arbitrary repeated interaction sequences.

511. Prove projection and correspondence for finite prefixes followed by arbitrary loops, including silent roles.

514. Prove a local syntactic test excludes inconsistent branch selections using the first handshake on each link.

512. Establish a compositional rule for labelled handshake branches and check concrete projected instances.

515. Prove FIFO consistency for per-peer label histories and preserve it when consuming a global prefix.

516. Extend the fragment to arbitrary prefixes, nested choices and buffered data labels, with a checked example.

517. Prove a cyclic correspondence rule for informed choices with every role covered before a back edge.

518. Check a recursive three-party data choice with both repeat and exit branches.

519. Propagate branch labels through informed peers and verify an indirect recurring choice.

513. Document the sufficient fragment, its assumptions and the remaining boundary.

520. Trim redundant umbrella imports while preserving the reachable module sets.

521. Group the Quote source with its walkthrough and refresh the checked-in parser snapshots.

522. Move the Scribble guide beside the frontend and organise the repository and theory READMEs.

523. Index the examples, repair damaged notation and update the dialect guides.

524. Index the bibliography and connect the FASE entry to the correspondence proofs and checked limits.

525. Preserve outer recursion variables during projection, keeping the original binder policy for reproducible comparisons.

526. Check the hidden-jump rejection and a live nested outer call, and prove the binder substitution law.

530. Prove soundness of an executable cyclic checker that constructs its own recursion points.

527. Derive executable correspondence certificates from repaired compilation and check them on recursive and branching examples.

531. Prove that forced receives commute with arbitrary competing session steps.

528. Cover all unbounded runs by capacity-one states and forced receives, allowing overflowing queues.

532. Lift safety and all progress clauses by consuming excess queue entries and retaining the final message.

533. Exhibit a compiled protocol outside NoOverflow where the new bounded certificate applies.

529. Update the connection guide, example index and bibliography with the repairs and proven limits.

534. Prove that every nonterminated projection has a finite global route to that participant.

535. Replace all-role cyclic coverage by finite routes witnessing local participation and prove both simulations.

536. Certify an optional participant skipped on arbitrarily many iterations and document the revised rule.

537. Characterise every projected alternative and expose its retained local actions for arbitrary menu sizes.

543. Prove that skipped roles may retain extra inputs only, using the role-enabling rules.

538. Prove global-to-local simulation for every successful projection using open recursion environments.

539. Derive output availability and input-peer constraints from role enabling at reachable global prefixes.

540. Track FIFO action kinds and the causal order of pending local observations.

541. Prove the reverse simulation and state correspondence with compilation as the sole premise.

542. Exercise the unrestricted theorem on protocols outside the old checker and update the guide.

544. Retire the binary correspondence checker and migrate its examples and documentation to the unrestricted theorem.

545. Consolidate the duplicate proofs of participation and branch substitution.

546. Share FIFO input matching and simplify the correspondence proof interface.

548. Use kernel evaluation for the five-role projection, route and replay checks. Reserve native evaluation for the large state table.

547. Audit connection imports, references, proof dependencies and examples from a clean build.

549. Model the journal crash-sensitive preorder and prove the merge lower-bound law under recursive agreement on crash branches.

550. Prove Lemma 4.7 for unrestricted full merge and derive a repaired monotonicity law for Lemma 4.8.

551. Check counterexamples to the unqualified Lemmas 4.6 and 4.8 and document the distinction from the existing crash-stop proofs.

552. Prove persistence and receive uniqueness for scheduling concrete crash-stop networks.

553. Lift fair process executions to fair configuration paths after arbitrary finite crash prefixes.

554. Prove session liveness for checked crash-stop projections and document the scope of Definition 5.6.

555. Connect process subject reduction, fidelity and deadlock freedom to the committed global semantics.

556. Prove journal reflexivity and embed journal subtyping and full merge into structural refinement.

557. Prove detection equivalence along structural refinements and transfer checked guarantees to journal implementations.

558. Prove no revival, failure provenance and well-annotation preservation for the committed semantics.

559. Encode the recursive four-role NBAC global type and check all projections and guarantees.

560. Check NBAC normal and crash-recovery executions with FIFO and failure assertions.

561. Map LMCS definitions, theorems and proof dependencies to checked results and document the repairs.

562. Expose participant traversal for open and selected menus and unfolding.

563. Prove that committed steps, including role removal and unfolding, introduce no participants.

564. Add proof-producing replay for asynchronous crash-stop configuration traces.

565. Match Definition 4.1 and Remark 4.2 exactly for pending senders and all continuations.

566. Expose the existing all-guards unfolding lemma for use with global runtime syntax.

567. Check whether a fixed reliability policy can expose the journal merge obstruction after a reachable crash.

568. Share preservation along committed runs across shape, validity and crash annotations.

569. Simplify successful role-removal inversions in both occurrence proofs.

570. Factor repeated fairness and terminal-state arguments in the process proofs.

571. Plan the synchronous refined MPST formalisation from Chapter 3 of Zhou’s thesis.

572. Isolate silent projection and sketch a direct correspondence proof without refinements.

573. Define silent local transitions and check delayed versus eager choice.

574. Define structural silent projection and prove local coverage lemmas.

575. Prove both directions of operational correspondence and check recursive examples.

576. Compare singleton commuting with classical synchronous reduction on associated states.

577. Align silent-prefix Lean names, examples and the proof walkthrough with Chapter 3 notation.

578. Implement ordered knowledge contexts and prove the expansion, projection and promotion lemmas.

579. Formalise expression typing, entailment, hidden data and weakening.

580. Lift silent projection to refined symbolic actions with global and local context updates.

581. Prove two-way correspondence from binding invariants and check the independent communications example.

582. Establish refined well-formedness preservation, knowledge and symbolic progress.

585. Test Figure 3.3 participation at a return to a recursion variable and prove a repair for linear loops.

586. Check parameter initialisers and updates for every knower and separate iteration scopes.

587. Compute contextual participation on doubly scoped branching syntax and prove substitution and unfolding.

588. Prove projection commutes with instantiation for retained binders, including irrelevant updates and outer jumps.

583. Formalise parameterised recursion, freshening and projection through unfolding.

589. Check compatibility and definedness through substitution and test nested branching examples.

590. Check guardedness, knower participation and argument typing for nested branching loops.

593. Erase data binders to silent control and commute erasure with unfolding.

594. Transfer structural compatibility and projection to the silent correspondence theory.

595. Transport recursive formation and refinement entailment along data and recursion renamings.

596. Prove formation under recursive substitution and one-step unfolding with a fresh parameter.

597. Define recursive configurations and transitions, including independent communication under a binder.

599. Prove that recursive steps erase to silent steps and lift global control moves.

598. Check preservation of recursive configurations and the independent-loop example.

600. Track symbolic payloads through silent choices, delayed prefixes and recursion.

591. Define recursive refined transitions with fresh runtime bindings and prove preservation.

592. Lift finite refined operational correspondence to recursive configurations.

601. Prove two-way recursive correspondence with fresh symbolic labels.

602. Show that each endpoint context is a prefix of its projected runtime world.

603. Prove symbolic progress for a live recursive configuration.

604. Compare Chapter 2 merge and projection against the Lean operators and test erasure.

607. Project erased global control using contextual participation before descending under a binder.

608. Prove that compatible silent alternatives erase to mergeable disjoint inputs.

606. Resolve the unobservable-loop obstruction before proving Chapter 2 projection commutation.

609. Prove projection commutes with erasure and check the Chapter 2 counterexample under the repair.

610. Formalise Chapter 3 unique reductions, convergence and its simulation lemma on ordered endpoints.

611. Check transitivity of convergence across a silent choice followed by a unique visible trace.

612. Resolve the failure of general convergence transitivity before using it in the thesis association proof.

584. Compare silent projection with Chapter 2 erasure and relate the invariant to thesis convergence.

605. Compare recursive context agreement and the thesis convergence judgement.

613. Compare the direction of context prefixes and distinguish convergence from offer inclusion on valid inputs.

614. Prove terminal endpoint characterisation for configurations reached from projection.

615. Derive configuration progress and type safety along global and local runs.

616. Prove recursive cursor projectability survives selection and unfolding.

617. Project pending prefixes structurally and check the resulting erased projection.

618. Prove recursive well-formedness preservation for steps and runs, including overtaking.

619. Share readiness and absence proofs across refinement projection and safety.

620. Simplify refinement imports and update the theory and example guides.

621. Separate CLI and test runners from implementation and proof suites.

622. Group proof modules by subject, update imports and relocate source references.

623. Split oversized proofs along their internal development boundaries.

624. Consolidate refinement association, preservation and progress proofs.

626. Separate shared payloads and silent projection from the finite theory.

625. Document module entry points and verify the reorganised import graph and examples.

## To do

None.
