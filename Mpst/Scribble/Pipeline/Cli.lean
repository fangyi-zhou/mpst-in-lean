import Mpst.Scribble.Pipeline.Output

namespace Mpst.Cli
open Mpst.Scribble

private inductive Command where
  | parse
  | lower
  | project (mode : ProjectionMode)
  | cfsm (mode : ProjectionMode)

private def Command.render (command : Command) (source : String) : Except String String :=
  match command with
  | .parse => (Mpst.Scribble.parse source).map (toString ∘ repr) |>.mapError toString
  | .lower =>
      ((Mpst.Scribble.parse source).bind Mpst.Scribble.lower).map (toString ∘ repr)
        |>.mapError toString
  | .project mode => (projectSource source mode).map (fun result => (Lean.toJson result).compress)
      |>.mapError toString
  | .cfsm mode => (compileSource source mode).map (fun result => (Lean.toJson result).pretty)
      |>.mapError toString

private def run (command : Command) (path : String) : IO UInt32 := do
  let source ← IO.FS.readFile path
  match command.render source with
  | .ok rendered =>
    IO.println rendered
    return 0
  | .error diagnostic =>
    IO.eprintln s!"{path}:{diagnostic}"
    return 1

private def commandLine : List String → Option (Command × String)
  | ["parse", path] => some (.parse, path)
  | ["lower", path] => some (.lower, path)
  | ["project", "--plain", path] => some (.project .plain, path)
  | ["cfsm", "--plain", path] => some (.cfsm .plain, path)
  | ["project", path] => if path.startsWith "--" then none else some (.project .full, path)
  | ["cfsm", path] => if path.startsWith "--" then none else some (.cfsm .full, path)
  | _ => none

def execute (args : List String) : IO UInt32 := do
  let some (command, path) := commandLine args
    | IO.eprintln "Usage: mpst (parse|lower) FILE\n       mpst (project|cfsm) [--plain] FILE"
      return 2
  try
    run command path
  catch error =>
    IO.eprintln (toString error)
    return 1

end Mpst.Cli
