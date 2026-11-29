# Two Buyer

Buyer 1 requests a quote and tells Buyer 2 how much they will contribute.
Buyer 2 accepts or rejects the seller's quote. Acceptance carries a shipping
address, and the seller replies with a delivery date.

- [TwoBuyer.scr](TwoBuyer.scr) is the source protocol.
- [TwoBuyer.ast.txt](TwoBuyer.ast.txt) shows the surface AST with source positions.
- [TwoBuyer.core.txt](TwoBuyer.core.txt) shows the lowered MPST global type.
- [TwoBuyer.stages.txt](TwoBuyer.stages.txt) shows the lexer summary, resolved
  control, global type, local projections, and compiled CFSMs.
- [Walkthrough.lean](Walkthrough.lean) generates the stage transcript. It uses
  plain projection and the shared Lean API to compile and display named CFSMs.

Run these commands from the repository root to regenerate the outputs.

```sh
lake build
lake exe mpst parse examples/TwoBuyer/TwoBuyer.scr > examples/TwoBuyer/TwoBuyer.ast.txt
lake exe mpst lower examples/TwoBuyer/TwoBuyer.scr > examples/TwoBuyer/TwoBuyer.core.txt
lake env lean --run examples/TwoBuyer/Walkthrough.lean > examples/TwoBuyer/TwoBuyer.stages.txt
```
