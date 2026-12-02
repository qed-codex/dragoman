/-
The `lake` that Comparator finds when the grader runs its strict check
(design section 3, stage 5). The grader compiles the challenge and the
candidate itself, each in its own sandbox, before Comparator starts, as
Comparator's README allows ("if you have obtained a fully pre-built .lake
directory ... Solution.lean will not be rebuilt"). So `lake build <module>`
has nothing to build: it succeeds, and Comparator's export of the module then
fails if the module was not built.
-/
def main (args : List String) : IO UInt32 :=
  pure (if args.head? == some "build" && args.length == 2 then 0 else 1)
