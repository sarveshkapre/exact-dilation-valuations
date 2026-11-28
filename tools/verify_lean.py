"""Audit published theorem axioms and, optionally, check their proof-term closure in Nanoda."""
import argparse
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--nanoda", action="store_true")
    args = parser.parse_args()
    names = (ROOT / "verification/theorems.txt").read_text().split()
    query = "import PublishedStatements\n" + "".join("#print axioms " + n + "\n" for n in names)
    response = subprocess.run(["lake","env","lean","--stdin"],cwd=ROOT,input=query,text=True,
                              stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=True).stdout
    observed = {}
    for name, axioms in re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]",response):
        observed[name] = set(re.findall(r"[\w.]+",axioms))
    for name in re.findall(r"'([\w.]+)' does not depend on any axioms",response):
        observed[name] = set()
    for name in names:
        if name not in observed or not observed[name] <= AXIOMS:
            raise RuntimeError(f"Missing or unexpected axiom report for {name}\n{response}")
    print(response,end="")
    print(f"Audited {len(names)} explicit declarations.",flush=True)
    if not args.nanoda:
        return
    bindir = Path(subprocess.check_output(["lake","env","lean","--print-prefix"],cwd=ROOT,text=True).strip())/"bin"
    def executable(name):
        local = bindir/name
        found = str(local) if local.is_file() else shutil.which(name)
        if not found:
            raise SystemExit(f"{name} is required for independent Rust kernel verification.")
        return found
    cmd = ["lake","env",executable("leanexport"),"PublishedStatements","--",*names]
    with subprocess.Popen(cmd,cwd=ROOT,stdout=subprocess.PIPE) as exporter:
        result = subprocess.run([executable("nanoda_bin"),str(ROOT/"verification/nanoda.json")],
                                cwd=ROOT,stdin=exporter.stdout)
        exporter.stdout.close()
        status = exporter.wait()
    if status or result.returncode:
        raise SystemExit(f"Proof export/check failed: leanexport={status}, nanoda={result.returncode}")
    print("Independent Nanoda verification passed.")

if __name__ == "__main__":
    main()
