/-
The `which` that Comparator finds when the grader runs its strict check.
Comparator asks for `which git` only to let its `lake build` run git; the
grader's `lake` never does, so this names the `git` next to it, which only
fails.
-/
def main (args : List String) : IO UInt32 := do
  if args == ["git"] then
    IO.println ((← IO.appPath).parent.getD "." / "git").toString
    return 0
  return 1
