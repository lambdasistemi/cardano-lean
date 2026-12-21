{ pkgs, ledger, system }:
let
  # Use the library sources selected by the ledger's own locked flake.
  # Only the modules imported by our evidence need to be typechecked.
  libraries = builtins.filter (p: p ? isAgdaDerivation)
    ledger.packages.${system}.formal-ledger.buildInputs;
  imports = pkgs.runCommand "conway-imports" {
    nativeBuildInputs = [ pkgs.agda ];
  } ''
    export HOME="$TMPDIR"
    mkdir "$out"
    cd "$out"
    cp -R ${ledger} ledger
    ${pkgs.lib.concatMapStringsSep "\n" (p: "cp -R ${p.src} ${p.pname}") libraries}
    chmod -R u+w .
    printf '%s\n' "$out"/*/*.agda-lib > libraries
    cat > Imports.agda <<'AGDA'
    {-# OPTIONS --safe #-}
    module Imports where
    import Ledger.Conway.Specification.Utxo
    import Ledger.Conway.Specification.Utxow
    import Ledger.Conway.Specification.Script.Timelock
    AGDA
    agda --safe --library-file="$out/libraries" -l formal-ledger -i . Imports.agda +RTS -A64m -RTS
  '';
in pkgs.writeShellApplication {
  name = "check-conway";
  runtimeInputs = [ pkgs.agda pkgs.coreutils ];
  text = ''
    dir=$(mktemp -d)
    trap 'rm -rf "$dir"' EXIT
    cp agda/*.agda "$dir/"
    cd "$dir"
    agda --safe --library-file="${imports}/libraries" -l formal-ledger -i . Correspondence.agda +RTS -A64m -RTS
  '';
}
