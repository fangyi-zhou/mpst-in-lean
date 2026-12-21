# Recursive Quote

In [Quote.scr](Quote.scr), Buyer can request a quote and repeat after Seller
replies, or send Leave to end the protocol.

- [Quote.ast.txt](Quote.ast.txt) retains the binder name `Again` and source positions.
- [Quote.core.txt](Quote.core.txt) shows the recursive global type. Its `var 0` refers
  to the nearest enclosing `mu`.
- [Quote.stages.txt](Quote.stages.txt) shows a single global unfolding, both
  projected recursive local types, and their compiled control states.
- [Walkthrough.lean](Walkthrough.lean) generates the stage transcript. It uses
  plain projection and the shared Lean API to compile and display named CFSMs.

For Buyer, state 0 can send Request and move to state 1, where receiving Offer
takes it back to state 0. Sending Leave from state 0 takes it to terminal state 2.
Seller has the dual machine.

Run these commands from the repository root to regenerate the outputs.

```sh
lake build
lake exe mpst parse examples/RecursiveQuote/Quote.scr > examples/RecursiveQuote/Quote.ast.txt
lake exe mpst lower examples/RecursiveQuote/Quote.scr > examples/RecursiveQuote/Quote.core.txt
lake env lean --run examples/RecursiveQuote/Walkthrough.lean > examples/RecursiveQuote/Quote.stages.txt
```
