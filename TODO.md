# TODO

## Done

1. Initialize the Lean package and implement the Scribble surface parser and CLI.
2. Lower the guarded unicast fragment to a separate MPST global syntax.
3. Port the linear synchronous projection correspondence from Agda.

## To do

4. Compile linear local types to finite endpoint automata and prove synchronous trace correspondence.
5. Add parser and lowering regression tests.
6. Specify the accepted Scribble fragment independently of the parser.
7. Prove the parser sound for that grammar.
8. Specify the supported Scribble reductions and prove the desugaring correspondence.
9. Define synchronous reduction for labelled branching in the MPST core.
10. Define projection and merge for that branching fragment.
11. Prove the synchronous projection correspondence for branching.
12. Extend the core semantics and endpoint automata to guarded recursion.
13. Add FIFO channels to the endpoint product and define asynchronous steps.
14. Formalize basic CFSMs and multiparty compatibility from ICALP 2013.
