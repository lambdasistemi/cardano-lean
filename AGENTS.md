# Contributing to cardano-lean

Start with the [rules and examples](README.md). Work here on shared ledger
semantics. Keep implementation error priorities, adapters, runtime harnesses
and translator dependencies in the consuming projects.

1. State the rule, quantified inputs, assumptions, and an example that
   distinguishes a boundary case. Link the relevant source revision.
2. Use `nix develop` on x86-64 Linux. Edit the appropriate module under
   `lean/`. Preserve the existing names and statements. If a rule is
   ambiguous, document the conflicting example before changing it.
3. Prove the full statement. Avoid placeholders and additional axioms.
   Add a qualified `#print axioms` in `lean/Axioms.lean`. Run `lake build`
   and `lake env lean -DwarningAsError=true lean/Axioms.lean`. Review
   dependencies before editing `checks/axioms.txt`.
4. Include new files in Git before running `nix run .` and `nix flake check`.
   Use `nix build .#reference` to verify Haskell source pins.
5. Open a PR against main with the theorem link, limits, and check results.
   Fork PRs skip self-hosted CI. Maintainers can replay reviewed changes
   on a trusted branch. Each consumer updates its own dependency pin.
