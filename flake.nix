{
  description = "Cardano ledger predicates and Lean proofs";
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/23bf3288d87fd6d46b0f2ef6e7050b770839f5d6";
  inputs.ledger.url = "github:IntersectMBO/formal-ledger-specifications/15b60af624de190ad6c27841377a31dd227d0ec6";

  outputs = { self, nixpkgs, ledger }:
    let
      system = "x86_64-linux";
      pkgs = import nixpkgs { inherit system; };
      lean = import ./nix/lean.nix { inherit pkgs; };
      conway = import ./nix/agda.nix { inherit pkgs ledger system; };
      tools = [ lean conway pkgs.python3 pkgs.diffutils ];
      proofs = pkgs.runCommand "cardano-lean-proofs" {
        nativeBuildInputs = tools;
        LEDGER_SPEC = ledger.outPath;
      } ''
        export HOME="$TMPDIR"
        cp -R ${self} model
        chmod -R u+w model
        cd model
        bash checks/check.sh
        mkdir "$out"
        cp checks/axioms.txt "$out/"
      '';
    in {
      packages.x86_64-linux.default = pkgs.writeShellApplication {
        name = "check-cardano";
        text = "cat ${proofs}/axioms.txt";
        runtimeInputs = [ pkgs.coreutils ];
      };
      packages.x86_64-linux.agda = conway;
      packages.x86_64-linux.upstream = pkgs.writeShellApplication {
        name = "check-upstream";
        runtimeInputs = [ pkgs.gitMinimal pkgs.python3 pkgs.cacert ];
        text = "exec python3 ${./checks/upstream.py} ${./pins/conway.json} ${ledger}";
      };
      checks.${system}.proofs = proofs;
      packages.x86_64-linux.reference = import ./nix/reference.nix {
        inherit pkgs;
        pin = builtins.fromJSON (builtins.readFile ./pins/reference.json);
      };
      devShells.${system}.default = pkgs.mkShell {
        packages = tools;
        LEDGER_SPEC = ledger.outPath;
      };
    };
}
