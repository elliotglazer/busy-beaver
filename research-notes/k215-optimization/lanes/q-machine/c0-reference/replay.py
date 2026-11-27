#!/usr/bin/env python3
"""Fresh, offline replay of the exact C0_198 checkpoint.

Usage: python3 replay.py [--output-root DIRECTORY]

Only Python's standard library and the pinned earlier checkpoint's replay
programs are used. Search programs are not rerun. Every generated file is
written below a newly created run directory; package inputs are not changed.
"""
from pathlib import Path, PurePosixPath
from hashlib import sha256
from zipfile import ZipFile
import argparse
import importlib.util
import json
import os
import shutil
import stat
import subprocess
import sys
import tempfile
import time

R6_NAME = "C0_round6_pairing_and_detector_checkpoint_2026-11-11"
R6_PIN = "109da024601d0c2f695a2d00e53fd6890ce17eebddb0a67e4421ac7ac91f5598"
PIN198 = "b21c81769ecd3e0a99bfaa6af3cd9c645e6e1d5c076e9002489c2ef641f490bf"
PIN198_DIRECT = "c52925d27d1ea75fcc64922c844b45f61f3b157fbcfd502693ed822d510b470a"
PIN199 = "f24ef36c704e27a439f5e0ea4d4251a3e342f74876840a7d3fbdc54047a45691"
PIN201 = "ad5e7c22ffca7cafec8f9e2cbbbcb61cddb3c75aad5501b1f18fe8ed60fea450"
SOURCE_OLD = "13cc4c00a16fd75ae2c670a01e53022494f66cb30b51431f2ff9e3ef0901f4c1"
SOURCE_NEW = "93527d979a0144909230efe12b4e3b53683d5174dc18811b4183c30005343840"


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    h = sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def read_json(path):
    return json.loads(Path(path).read_text())


def write_json(path, value):
    Path(path).write_text(json.dumps(value, indent=2) + "\n")


def safe_relative(name):
    p = PurePosixPath(name)
    require(bool(p.parts) and not p.is_absolute() and ".." not in p.parts
            and "\\" not in name and ":" not in p.parts[0],
            "Unsafe relative path: " + name)
    return p


def verify_manifest(package):
    manifest = package / "MANIFEST.sha256"
    if not manifest.exists():
        return {"present": False, "checked_files": 0}
    seen = set()
    for line in manifest.read_text().splitlines():
        if not line.strip():
            continue
        pin, name = line.split("  ", 1)
        rel = safe_relative(name)
        require(name not in seen, "Duplicate manifest entry: " + name)
        seen.add(name)
        target = package.joinpath(*rel.parts)
        require(target.is_file() and not target.is_symlink(),
                "Manifest entry is not a regular file: " + name)
        require(digest(target) == pin, "Manifest mismatch: " + name)
    return {"present": True, "checked_files": len(seen),
            "manifest_sha256": digest(manifest)}


def extract_pinned(archive, destination):
    require(digest(archive) == R6_PIN, "Pinned Round6 archive differs")
    require(not destination.exists(), "Extraction directory already exists")
    destination.mkdir(parents=True)
    with ZipFile(archive) as z:
        names = set()
        for member in z.infolist():
            rel = safe_relative(member.filename)
            require(rel.parts[0] == R6_NAME, "Unexpected archive root")
            require(member.filename not in names, "Duplicate archive member")
            names.add(member.filename)
            require(stat.S_IFMT(member.external_attr >> 16)
                    in (0, stat.S_IFREG, stat.S_IFDIR),
                    "Unsupported archive member type")
        for member in z.infolist():
            rel = PurePosixPath(member.filename)
            target = destination.joinpath(*rel.parts)
            if member.is_dir():
                target.mkdir(parents=True, exist_ok=True)
            else:
                target.parent.mkdir(parents=True, exist_ok=True)
                with z.open(member) as source, target.open("xb") as output:
                    shutil.copyfileobj(source, output)
    return destination / R6_NAME


def run_command(command, cwd, env, log, label):
    print("Checking " + label, flush=True)
    begun = time.monotonic()
    with log.open("w") as stream:
        result = subprocess.run(command, cwd=cwd, env=env,
                                stdout=stream, stderr=subprocess.STDOUT)
    require(result.returncode == 0, label + " failed; see " + str(log))
    print("Passed " + label, flush=True)
    return {"label": label, "seconds": time.monotonic() - begun,
            "log": str(log), "log_sha256": digest(log)}


def unique_receipt(folder, pattern):
    paths = list(folder.glob(pattern))
    require(len(paths) == 1, "Missing unique replay receipt: " + pattern)
    result = read_json(paths[0])
    require(result.get("passed") is True, "Dependency replay did not pass")
    return paths[0], result


def link_directory(path, target):
    require(not path.exists() and not path.is_symlink(),
            "Output alias already exists: " + str(path))
    path.parent.mkdir(parents=True, exist_ok=True)
    path.symlink_to(target.resolve(), target_is_directory=True)


def compile_worker(runtime, baseline, rawfolder, output):
    """Fresh process: use the freshly relocated Pricer, never search receipts."""
    sys.dont_write_bytecode = True
    os.environ["NFU_BASELINE_ROOT"] = str(baseline.resolve())
    work = runtime / "work"
    sys.path.insert(0, str(work / "compile"))
    import build_variants  # establishes the same relocated helper import context
    path = work / "compile/mature/forward_layout.py"
    spec = importlib.util.spec_from_file_location("c0_198_fresh_forward", path)
    f = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = f
    spec.loader.exec_module(f)
    rows = read_json(rawfolder / "source.sites.json")
    require(digest(rawfolder / "source.sites.json") == SOURCE_NEW,
            "New source hash differs")
    require(digest(rawfolder / "candidate.tm") == PIN201,
            "Raw201 table hash differs")
    old = read_json(work / "c0_round4_decoder/candidate199/source.sites.json")
    f.verify(old, rows)
    pool = f.d.o.Pool()
    root = pool.import_tree(f.sl.tree(rows))
    answer = f.Pricer(pool).checked_price(rows, root)
    require(answer is not None, "Fresh raw201 compilation failed")
    metadata, candidate, generic = answer
    require(metadata["count"] == 201 and metadata["prefix_passed"] is True,
            "Fresh raw201 compilation did not pass its prefix gate")
    output.mkdir(parents=True, exist_ok=True)
    _, candidate_start = f.gf.read(rawfolder / "candidate.tm")
    _, generic_start = f.gf.read(rawfolder / "generic.tm")
    require(candidate_start == "k:64" and generic_start == "boot:0",
            "Unexpected raw201/generic initial state")
    f.gf.write(output / "candidate.tm", candidate, candidate_start)
    f.gf.write(output / "generic.tm", generic, generic_start)
    for name in ("candidate.tm", "generic.tm"):
        require((output / name).read_bytes() == (rawfolder / name).read_bytes(),
                "Freshly compiled bytes differ: " + name)
    shutil.copyfile(rawfolder / "source.sites.json", output / "source.sites.json")
    receipt = {"passed": True, "source_sha256": SOURCE_NEW,
               "candidate_sha256": digest(output / "candidate.tm"),
               "generic_sha256": digest(output / "generic.tm"),
               "states": 201, "candidate_bytes_identical": True,
               "generic_bytes_identical": True, "complete_source_prefix_gate": True,
               "compiler": str(path), "price": metadata}
    write_json(output / "recompile_receipt.json", receipt)
    print(json.dumps({k: receipt[k] for k in ("passed", "states",
                     "candidate_bytes_identical", "generic_bytes_identical")}))


def run_direct_stage(package, run_root, env, logs, records):
    """Optional second 198-state table: exact reconstruction and separate audit."""
    table = package / "machines/C0_198_direct.tm"
    if not table.exists():
        return None
    reference = package / "machines/C0_199_reference.tm"
    reconstruct = package / "research/decoder_agent/replay_direct198.py"
    independent = package / "research/ground_agent/audit_direct198.py"
    require(digest(reference) == PIN199 and digest(table) == PIN198_DIRECT,
            "Direct198 input table hash differs")
    require(reconstruct.is_file() and independent.is_file(),
            "Direct198 table is present but its two independent checkers are missing")
    output = run_root / "direct198"
    records.append(run_command(
        [sys.executable, str(reconstruct), str(reference), str(output)],
        run_root, env, logs / "03b_direct198_reconstruction.log",
        "direct sealed199-to-198 reconstruction and four symbolic word identities"))
    require((output / "candidate.tm").read_bytes() == table.read_bytes(),
            "Reconstructed direct198 table differs from packaged table")
    certificate = output / "direct_reduction_certificate.json"
    require(read_json(certificate)["passed"] is True,
            "Direct198 reconstruction certificate failed")
    audit_receipt = output / "independent_audit_receipt.json"
    records.append(run_command(
        [sys.executable, str(independent), str(reference), str(table),
         "--receipt", str(audit_receipt)],
        run_root, env, logs / "03c_direct198_independent_audit.log",
        "independent direct198 identities, entire transition delta, and 65,209-step blank seed"))
    audit = read_json(audit_receipt)
    require(audit["passed"] is True and audit["new_sha256"] == PIN198_DIRECT,
            "Independent direct198 audit failed")
    return {
        "passed": True, "states": 198, "table_sha256": PIN198_DIRECT,
        "source_unchanged": True, "all_initial_tapes": True,
        "independent_checkers": 2, "blank_steps": 65209,
        "reconstruction_receipt": str(certificate),
        "reconstruction_receipt_sha256": digest(certificate),
        "independent_audit_receipt": str(audit_receipt),
        "independent_audit_receipt_sha256": digest(audit_receipt),
    }


def direct_only(package, output_root):
    """Replay just the newly added direct fold; do not claim a full replay."""
    begun = time.monotonic()
    package = package.resolve()
    manifest = verify_manifest(package)
    output_root = (output_root or package / "replay_output").resolve()
    output_root.mkdir(parents=True, exist_ok=True)
    run_root = Path(tempfile.mkdtemp(prefix="direct_", dir=output_root))
    logs = run_root / "logs"
    logs.mkdir()
    records = []
    result = run_direct_stage(package, run_root,
                              dict(os.environ, PYTHONDONTWRITEBYTECODE="1"),
                              logs, records)
    require(result is not None, "No optional direct198 table is present")
    if manifest["present"]:
        require(verify_manifest(package) == manifest, "Package inputs changed during replay")
    receipt = {
        "passed": True, "run_root": str(run_root),
        "seconds": time.monotonic() - begun, "manifest": manifest,
        "scope": "Only the optional direct199-to-198 stage was rerun; this is not a fresh replay of the inherited foundation or primary198 compilation.",
        "direct198": result, "command_records": records,
        "network_required": False, "package_inputs_modified": False,
    }
    write_json(run_root / "direct_only_receipt.json", receipt)
    print(json.dumps({key: receipt[key] for key in
                     ("passed", "run_root", "seconds", "scope")}), flush=True)
    return receipt


def main(package, output_root):
    begun = time.monotonic()
    package = package.resolve()
    manifest = verify_manifest(package)
    require(digest(package / "machines/C0_198.tm") == PIN198,
            "Packaged M198 differs")
    require(digest(package / "machines/C0_199_reference.tm") == PIN199,
            "Packaged reference M199 differs")
    archive = package / "dependencies" / (R6_NAME + ".zip")
    require(archive.is_file(), "Missing pinned Round6 dependency")
    output_root = (output_root or package / "replay_output").resolve()
    output_root.mkdir(parents=True, exist_ok=True)
    run_root = Path(tempfile.mkdtemp(prefix="run_", dir=output_root))
    logs = run_root / "logs"
    logs.mkdir()
    print("Fresh replay directory: " + str(run_root), flush=True)
    dependency = extract_pinned(archive, run_root / "round6_extracted")
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    records = []
    records.append(run_command(
        [sys.executable, str(dependency / "replay_round6.py"),
         "--output-root", str(run_root / "round6_replay")],
        dependency, env, logs / "01_complete_round6.log",
        "the complete pinned Round6, Round5, and Round4 foundation"))
    r6path, r6 = unique_receipt(run_root / "round6_replay",
                              "run_*/replay_round6_receipt.json")
    r6root = Path(r6["run_root"]).resolve()
    require(r6root == r6path.parent.resolve(), "Round6 receipt root differs")
    r5path, r5 = unique_receipt(r6root / "round5_replay",
                              "run_*/replay_round5_receipt.json")
    r5root = Path(r5["run_root"]).resolve()
    require(r5root == r5path.parent.resolve(), "Round5 receipt root differs")
    runtime = r5root / "runtime"
    work = runtime / "work"
    round4 = Path(r5["round4_replay_receipt"]).resolve().parent
    baseline = round4 / "dependencies/NF204_verified_checkpoint_2026-11-11"
    nf205 = baseline / "checkpoints/deferred/NF205_deferred_round_2026-11-11"
    require((work / "compile/mature/forward_layout.py").is_file()
            and (nf205 / "baseline/nf210_formal/data/actual_sequences.json").is_file(),
            "Fresh replay did not expose the required compiler runtime")
    env["NFU_BASELINE_ROOT"] = str(baseline)
    old_source = work / "c0_round4_decoder/candidate199/source.sites.json"
    require(digest(old_source) == SOURCE_OLD, "Fresh reference source differs")
    require((round4 / "machines/C0_199.tm").read_bytes()
            == (package / "machines/C0_199_reference.tm").read_bytes(),
            "Fresh reference machine differs from packaged reference")
    rawfolder = package / "source/raw201"
    compiled = run_root / "recompiled_raw201"
    records.append(run_command(
        [sys.executable, str(Path(__file__).resolve()), "--compile-worker",
         str(runtime), str(baseline), str(rawfolder), str(compiled)],
        run_root, env, logs / "02_recompile_raw201.log",
        "fresh raw201 compilation and byte-identical candidate/generic tables"))
    compile_receipt = read_json(compiled / "recompile_receipt.json")
    require(compile_receipt["passed"], "Fresh recompilation receipt failed")
    decoder = package / "research/decoder_agent"
    admission = run_root / "admission198"
    records.append(run_command(
        [sys.executable, str(decoder / "replay198.py"), str(runtime),
         str(old_source), str(compiled), str(admission)],
        run_root, env, logs / "03_full_198_admission.log",
        "exact source graph, both decoder folds, full runtime, scanner, and blank admission"))
    admitted = read_json(admission / "receipt.json")
    require(admitted["passed"] and admitted["table_sha256"] == PIN198,
            "Final198 admission failed")
    require((admission / "final198/candidate.tm").read_bytes()
            == (package / "machines/C0_198.tm").read_bytes(),
            "Freshly reconstructed M198 differs from packaged machine")
    direct_result = run_direct_stage(package, run_root, env, logs, records)

    # Run the ground auditor's unmodified scripts in a fresh compatible layout.
    # All aliases and receipt writes are within this output directory.
    audit = run_root / "independent_audit_workspace"
    ground = audit / "research/ground_agent"
    ground.parent.mkdir(parents=True)
    shutil.copytree(package / "research/ground_agent", ground,
                    ignore=shutil.ignore_patterns("__pycache__", "*.pyc"))
    link_directory(audit / "r4", round4)
    link_directory(audit / "nf205", nf205)
    audit_decoder = audit / "research/decoder_agent"
    link_directory(audit_decoder / "candidate198", admission / "final198")
    link_directory(audit_decoder / "alternative_verified2", admission / "reference199")
    old_fold = audit_decoder / "repeated_folds/10/level0_10/candidate_0"
    old_fold.mkdir(parents=True)
    shutil.copyfile(admission / "decoder_folds/C0_200.tm", old_fold / "candidate.tm")
    checks = [
        ("04_logical_certificate", ground / "replay_logical_certificate.py", [],
         "all 3,728 nodes of the recovered universal logical certificate"),
        ("05_source_helpers", ground / "proof_dependencies/target211_correctness/source/check_source_contracts.py", [],
         "all 103 original source helper definitions and their exact expansion"),
        ("06_kernel_words", ground / "proof_dependencies/target211_correctness/runtime/kernel_word_certificate.py", [],
         "all original kernel rows and 18 literal word identities"),
        ("07_reference_endpoint", ground / "audit_exact_endpoint.py", [],
         "independent literal M199 reference kernel and blank seed"),
        ("08_new_endpoint", ground / "audit_exact_endpoint.py", ["198"],
         "independent literal M198 kernel and complete 65,181-step blank seed"),
        ("09_new_four_word_fold", ground / "audit_new198_fold.py", [],
         "second independent checker of the new four-word decoder fold"),
    ]
    for tag, script, arguments, label in checks:
        records.append(run_command([sys.executable, str(script)] + arguments,
                                   audit, env, logs / (tag + ".log"), label))
    receipt_paths = {
        "logical": ground / "dominated_logic_receipt.json",
        "helpers": ground / "proof_dependencies/target211_correctness/source/source_contracts_receipt.json",
        "kernel_words": ground / "proof_dependencies/target211_correctness/runtime/kernel_word_certificate.json",
        "reference_endpoint": ground / "exact_endpoint_receipt.json",
        "new_endpoint": ground / "exact_endpoint198_receipt.json",
        "new_fold": ground / "new198_fold_receipt.json",
    }
    for name, path in receipt_paths.items():
        require(read_json(path)["passed"] is True, "Failed final receipt: " + name)
    if manifest["present"]:
        require(verify_manifest(package) == manifest, "Package inputs changed during replay")
    result = {
        "passed": True, "run_root": str(run_root),
        "seconds": time.monotonic() - begun, "manifest": manifest,
        "round6_dependency_sha256": R6_PIN,
        "complete_prior_replay": True,
        "fresh_raw201_recompilation": True,
        "raw201_candidate_and_generic_bytes_identical": True,
        "source_guarded_graph_equivalence": True,
        "two_decoder_folds_all_initial_tapes": True,
        "uniform_scanner_producer_certificate": True,
        "full_M198_runtime_admission": True,
        "states": 198, "table_sha256": PIN198, "source_sha256": SOURCE_NEW,
        "blank_steps": admitted["blank_steps"],
        "source_boundaries": admitted["source_boundaries"],
        "retained_unsupported_raw_return_failures": admitted["retained_unsupported_raw_return_failures"],
        "recovered_logical_certificate_nodes": read_json(receipt_paths["logical"])["proof_nodes"],
        "independent_endpoint_and_new_fold_passed": True,
        "receipts": {name: {"path": str(path), "sha256": digest(path)}
                     for name, path in receipt_paths.items()},
        "command_records": records, "network_required": False,
        "package_inputs_modified": False, "heuristic_searches_rerun": False,
        "new_Lean_endpoint": False,
        "direct198": direct_result,
        "scope": "Fresh exact-source/compiler reconstruction and all finite transition premises, combined with the supplied explicit unbounded mathematical proofs; finite continuation samples do not replace those proofs.",
    }
    write_json(run_root / "replay_receipt.json", result)
    print(json.dumps({key: result[key] for key in ("passed", "run_root", "seconds",
                     "states", "table_sha256", "blank_steps", "network_required")} ), flush=True)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package-root", type=Path,
                        default=Path(__file__).resolve().parent)
    parser.add_argument("--output-root", type=Path)
    parser.add_argument("--direct-only", action="store_true",
                        help="Replay only the optional direct199-to-198 fold, without rerunning the previously checked foundation")
    parser.add_argument("--compile-worker", nargs=4, type=Path,
                        metavar=("RUNTIME", "BASELINE", "RAW201", "OUTPUT"),
                        help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.compile_worker:
        require(not args.direct_only, "Worker and direct-only modes are incompatible")
        compile_worker(*args.compile_worker)
    elif args.direct_only:
        direct_only(args.package_root, args.output_root)
    else:
        main(args.package_root, args.output_root)
