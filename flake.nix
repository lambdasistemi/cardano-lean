{
  description = "Cardano ledger predicates and Lean proofs";
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/23bf3288d87fd6d46b0f2ef6e7050b770839f5d6";

  outputs = { self, nixpkgs }:
    let
      system = "x86_64-linux";
      pkgs = import nixpkgs { inherit system; };
      lean = import ./nix/lean.nix { inherit pkgs; };
      proofs = pkgs.runCommand "cardano-lean-proofs" {
        nativeBuildInputs = [ lean pkgs.diffutils ];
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
      checks.${system}.proofs = proofs;
      packages.x86_64-linux.reference = import ./nix/reference.nix {
        inherit pkgs;
        pin = builtins.fromJSON (builtins.readFile ./pins/reference.json);
      };
      devShells.${system}.default = pkgs.mkShell { packages = [ lean ]; };
    };
}
