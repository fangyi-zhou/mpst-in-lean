import Mpst.Scribble.Parser
import Mpst.Scribble.Lower

open Mpst.Scribble

private def run (command path : String) : IO UInt32 := do
  let source ← IO.FS.readFile path
  let parsed := Mpst.Scribble.parse source
  let output := if command == "parse" then parsed.map repr else (parsed.bind lower).map repr
  match output with
  | .ok rendered =>
    IO.println rendered
    return 0
  | .error diagnostic =>
    IO.eprintln s!"{path}:{diagnostic}"
    return 1

def main (args : List String) : IO UInt32 := do
  if let [command, path] := args then
    if command == "parse" || command == "lower" then
      try
        return ← run command path
      catch error =>
        IO.eprintln (toString error)
        return 1
  IO.eprintln "Usage: mpst (parse|lower) FILE"
  return 2
