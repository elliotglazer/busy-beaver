"""Reproduce the default upstream checks in isolated Linux temporary directories."""
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import shutil
import stat
import subprocess
import sys
import tempfile
import zipfile

output = Path(__file__).resolve().parent
root = output.parents[1]
upstream = root / "upstream/wlad-svennik/notes"
packages = {
    "nf173": (upstream / "nf-bb173/NF173_Portable_Verification.zip", "7395a3beec371b0970c872ec224c70422183d4c3351eb8c60e4cd66c3fdc8200"),
    "count182": (upstream / "nf-axcount-bb182/NF_AxCount_182_verified.zip", "4e2ab88ed5027ff4bcef425b11a0f41db778c1914930c7a4e578c56f5262f452"),
    "cs197": (upstream / "nf-cs-bb197/NFCS_197_Certificate_2026-11-24.zip", "aba1d0d0fd80502e3bb353ecd8c122c827c35d90b8d3b6276f294914ea415459"),
    "c0": (output / "C0_198_verified_checkpoint_2026-11-11.zip", "b26195dbcb00e8f3caf67b7c5e0fc2e0d736909ddb14548ca423641a691639f9"),
}
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("label", choices=packages)
parser.add_argument("--archive", type=Path, help="Use a local copy of the pinned upstream archive.")
parser.add_argument("--output-dir", type=Path, default=output, help="Directory for receipts and logs.")
args = parser.parse_args()
output = args.output_dir.resolve()
output.mkdir(parents=True, exist_ok=True)
label = args.label
default_archive, digest = packages[label]
archive = (args.archive or default_archive).resolve()
with archive.open("rb") as f:
    if hashlib.file_digest(f, "sha256").hexdigest() != digest:
        raise ValueError("archive digest mismatch")
with tempfile.TemporaryDirectory(prefix="nf-family-") as tmp:
    dst = Path(tmp) / "unpacked"
    with zipfile.ZipFile(archive) as z:
        for entry in z.infolist():
            name = PurePosixPath(entry.filename)
            if name.is_absolute() or ".." in name.parts or stat.S_ISLNK(entry.external_attr >> 16):
                raise ValueError(f"invalid archive entry {name}")
        z.extractall(dst)
    if label == "c0":
        driver = next(p for p in dst.rglob("replay.py") if hashlib.sha256(p.read_bytes()).hexdigest() == "eb6a3dd3d0b675d997808affa9fd8e5472ff8554e15482b96ea9a9b62468ae1f")
        for variant, options in [("full", []), ("direct", ["--direct-only"])]:
            dest = Path(tmp) / variant
            with (output / f"c0-{variant}.log").open("w") as log:
                subprocess.run([sys.executable, "-B", driver, *options, "--output-root", dest], cwd=driver.parent, stdout=log, stderr=subprocess.STDOUT, check=True)
            for p in dest.glob("*/*receipt*.json"):
                shutil.copyfile(p, output / f"c0-{variant}-{p.name}")
    elif label == "cs197":
        with (output / "cs197.log").open("w") as log:
            for name in ("verify_bundle.py", "check_source_startup.py", "check_rotated197.py"):
                driver, = dst.rglob(name)
                args = [archive] if name == "verify_bundle.py" else []
                subprocess.run([sys.executable, "-B", driver, *args], cwd=driver.parent, stdout=log, stderr=subprocess.STDOUT, check=True)
        receipt, = dst.rglob("independent-receipt.json")
        shutil.copyfile(receipt, output / "cs197-receipt.json")
    else:
        checker, = dst.rglob("kernel/bin/leanchecker-paranoid")
        checker.chmod(0o700)
        driver = checker.parents[2] / "verify.py"
        with (output / f"{label}.log").open("w") as log:
            subprocess.run([sys.executable, "-B", driver, "--output", output / f"{label}-receipt.json"], cwd=driver.parent, stdout=log, stderr=subprocess.STDOUT, check=True)
