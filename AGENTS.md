# Development workflow

- Track work in `TODO.md`. Give each task a stable number, split large tasks into
  small ones, and keep completed entries under Done. Keep remaining entries
  under To do.
- Make frequent, focused commits. Tie each commit to a TODO item when practical.
  Every commit must compile, including commits made while work is in progress.

## Before committing

1. Update `TODO.md` to match the work in the commit.
2. Run `lake build` and the tests relevant to the change.
3. Review the staged change and run `git diff --cached --check`.
