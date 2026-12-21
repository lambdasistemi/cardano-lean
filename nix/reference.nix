{ pkgs, pin }:
let
  inherit (pin) node ledger;
  raw = "https://raw.githubusercontent.com/IntersectMBO";
  project = pkgs.fetchurl {
    url = "${raw}/cardano-node/${node.revision}/cabal.project";
    sha256 = node.projectSha256;
  };
  unit = pkgs.lib.splitString "/" ledger.unit;
  package = "${builtins.elemAt unit 0}-${builtins.elemAt unit 1}";
  archive = pkgs.fetchurl {
    url = "https://chap.intersectmbo.org/package/${package}.tar.gz";
    sha256 = ledger.archiveSha256;
  };
  path = "src/Cardano/Ledger/Allegra/Scripts.hs";
  scripts = pkgs.fetchurl {
    url = "${raw}/cardano-ledger/${ledger.revision}/eras/allegra/impl/${path}";
    sha256 = ledger.moduleSha256;
  };
  stakeFiles = builtins.mapAttrs (_: file: pkgs.fetchurl {
    url = "${raw}/cardano-ledger/${ledger.revision}/${file.path}";
    inherit (file) sha256;
  }) ledger.stakeFiles;
in pkgs.runCommand "cardano-reference-sources" {
  nativeBuildInputs = [ pkgs.gnutar pkgs.gzip pkgs.diffutils ];
} ''
  mkdir "$out"
  cp ${project} "$out/cabal.project"
  tar -xOzf ${archive} ${package}/${path} > "$out/Scripts.hs"
  cp ${stakeFiles."Deleg.hs"} "$out/Deleg.hs"
  cp ${stakeFiles."SpecTranslateDeleg.hs"} "$out/SpecTranslateDeleg.hs"
  cmp ${scripts} "$out/Scripts.hs"
''
