import Mpst.Scribble.Parser
import Mpst.Scribble.Lower

open Mpst.Scribble

private def run (command path : String) : IO UInt32 := do
  let source ← IO.FS.readFile path
  match Mpst.Scribble.parse source with
  | .error diagnostic =>
    IO.eprintln s!"{path}:{diagnostic}"
    return 1
  | .ok document =>
    if command == "parse" then
      IO.println (repr document)
      return 0
    match lower document with
    | .ok protocols =>
      IO.println (repr protocols)
      return 0
    | .error diagnostic =>
      IO.eprintln s!"{path}:{diagnostic}"
      return 1

def main (args : List String) : IO UInt32 := do
  match args with
  | [command, path] =>
    if command == "parse" || command == "lower" then
      try run command path
      catch error =>
        IO.eprintln (toString error)
        return 1
    else
      IO.eprintln "Usage: mpst (parse|lower) FILE"
      return 2
  | _ =>
    IO.eprintln "Usage: mpst (parse|lower) FILE"
    return 2
