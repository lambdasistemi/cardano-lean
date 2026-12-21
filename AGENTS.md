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

## Following the formal ledger

1. Run `nix run .#upstream`. Review the linked diff, including changes in
   imports and the slot instance. For each affected rule, record what happens
   at equality and when either endpoint is absent. Hold an ambiguous change
   with a concrete example for review.
2. Pin the reviewed commit in `flake.nix`, run `nix flake lock`, and update
   [the rule map](pins/conway.json) with the revision, source hashes, anchors,
   quantified behavior and proof names. Update the source links in the README.
   CI checks the record against the locked source. Maintainers review the
   semantics of the diff and the shared interpretation of types.
3. Prove each direction against the imported relation in safe Agda. Edit
   [the equations](agda/Bounds.agda) at their source. Regenerate with
   `python3 checks/equations.py > lean/Bounds.lean`. For [stake
   guards](agda/StakeGuards.agda), use `python3 checks/stake.py >
   lean/StakeGuards.lean`. Regenerate the [collateral bound](agda/Collateral.agda)
   with `python3 checks/collateral.py > lean/Collateral.lean`. For the
   [fee guard](agda/FeeGuard.agda), use `python3 checks/fees.py >
   lean/FeeGuard.lean`. For [native scripts](agda/Native.agda), use
   `python3 checks/native.py > lean/Native.lean`. Preserve list order and
   repeated occurrences. For the [witness checks](agda/WitnessGuard.agda),
   use `python3 checks/witnesses.py > lean/WitnessGuard.lean`. Subtract
   references only for coverage. For the [output minimum](agda/MinCoinGuard.agda),
   use `python3 checks/mincoin.py > lean/MinCoinGuard.lean`. Keep the indexed
   size estimate and the value order explicit. Regenerate the
   [output pair](agda/OutputGuard.agda) with `python3 checks/outputs.py >
   lean/OutputGuard.lean`. Check the token value size independently.
   For [preflight](agda/PreflightGuard.agda), use `python3 checks/preflight.py >
   lean/PreflightGuard.lean`. Keep the omitted network ID distinct from zero.
   For [treasury](agda/TreasuryGuard.agda), use `python3 checks/treasury.py >
   lean/TreasuryGuard.lean`. Preserve absence separately from a zero amount.
   For [inputs](agda/InputsGuard.agda), use `python3 checks/inputs.py >
   lean/InputsGuard.lean`. Review the three domain inclusions and count
   distinct collateral inputs. For [resource limits](agda/ResourceGuard.agda),
   use `python3 checks/resources.py > lean/ResourceGuard.lean`. Keep memory
   and steps in order and review the supplied aggregate measurements.
   Regenerate the [combined guard](agda/CombinedGuard.agda) with
   `python3 checks/combined.py > lean/CombinedGuard.lean`. Check that every
   UTXO premise occurs in the covered groups or in the explicit remainder.
   Regenerate [addresses](agda/AddressGuard.agda) with
   `python3 checks/addresses.py > lean/AddressGuard.lean`. Include the
   optional return and all withdrawal accounts. Preserve the distinction
   between outer presence and successful upper-slot conversion.
   Regenerate [value accounting](agda/ValueGuard.agda) with
   `python3 checks/value.py > lean/ValueGuard.lean`. Check the signs of both
   deposit differences and the ordinary and collateral balance projections.
   Regenerate [UTXOS](agda/ScriptsGuard.agda) with
   `python3 checks/scripts.py > lean/ScriptsGuard.lean`. Check the fee and
   all state fields in both branches and the scope of ValidCertDeposits.
   Regenerate [map membership](agda/MapGuard.agda) with
   `python3 checks/entry.py > lean/MapGuard.lean`. Test collisions before
   and after removing inputs from each branch.
   For [the combined transition](lean/CardanoTransition.lean), check the
   shared membership predicates, fee, charge and donation in both branches.
   Preserve the upstream determinism proofs without map extensionality.
   Check [lookup resolution](lean/CardanoResolution.lean) against domain
   inclusion on all three input sets. Compare both branches with a missing
   reference and a stale supplied domain.
   Regenerate [generated output membership](agda/GeneratedGuard.agda) with
   `python3 checks/generated.py > lean/GeneratedGuard.lean`. Preserve
   repeated outputs, the return index and each withdrawal account. Check
   the aligned record projections on both branches.
   Review the projection of both state and certificate
   inputs, especially missing amounts. Keep the syntax accepted
   by the renderer small enough to review. Prove the corresponding Lean
   equivalence. Include each module in the inventory imports and each public
   theorem in the map and axiom checks.
4. Add a control in `checks/controls.py` which changes the meaning of the
   rule and still compiles as a predicate. Run `nix run .`, `nix flake check`
   and `nix build .#reference`. Report the review and results before asking
   downstream maintainers to update their pins.
