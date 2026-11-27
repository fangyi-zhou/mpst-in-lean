# Recursive Quote

In [Quote.scr](../Quote.scr), Buyer can request a quote and repeat after Seller
replies, or send Leave to end the protocol.

- [Quote.ast.txt](Quote.ast.txt) retains the binder name `Again` and source positions.
- [Quote.core.txt](Quote.core.txt) shows the recursive global type. Its `var 0` refers
  to the nearest enclosing `mu`.
- [Quote.stages.txt](Quote.stages.txt) shows a single global unfolding and the
  compiled control states for both endpoints.
- [Walkthrough.lean](Walkthrough.lean) runs the stages. The current global projector
  handles acyclic types and returns `none` here. The walkthrough defines both
  recursive local types directly so the CFSM compiler can demonstrate the back edges.

For Buyer, state 0 can send Request and move to state 1, where receiving Offer
takes it back to state 0. Sending Leave from state 0 takes it to terminal state 2.
Seller has the dual machine.

Run these commands from the repository root to regenerate the outputs.

```sh
lake build
lake exe mpst parse examples/Quote.scr > examples/RecursiveQuote/Quote.ast.txt
lake exe mpst lower examples/Quote.scr > examples/RecursiveQuote/Quote.core.txt
lake env lean --run examples/RecursiveQuote/Walkthrough.lean > examples/RecursiveQuote/Quote.stages.txt
```
