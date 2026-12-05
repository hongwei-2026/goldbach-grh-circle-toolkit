#!/usr/bin/env python3
"""Sandboxed decentralized incremental Lean verification protocol prototype:
BaseEnvHash + Commit-Reveal + Sandboxed Dual-Kernel Replay + Allowed-Signers
Ed25519 Receipts + Honeypot Challenges + RFC 6962 Merkle Ledger with STH &
Consistency Proofs.

Security & Cryptographic Invariants:
  1. Untrusted Lean files NEVER compile in the host environment (`os.environ` is
     never copied). Kernel replay (`--lean` + `--leanchecker`) runs strictly inside
     a `VerifierSandbox` (`macos` `sandbox-exec`, Linux `bwrap --unshare-net`, or
     `--sandbox isolated` inside a credential-free container/VM) that first passes
     an offline + credential-unreadable + clean-env self-test.
  2. Axiom inspection (`_VerifyAxioms.lean`) imports ONLY `Lean` at compile time
     and loads `<Candidate>.olean` at runtime with `trustLevel := 0` and
     `loadExts := false`, preventing candidate elaborators/macros from forging
     an axiom audit verdict, followed by standalone `leanchecker -v` replay.
  3. Receipt verification, `ledger-append`, and `ledger-verify` require an explicit
     OpenSSH `allowed_signers` registry (`verifier_id -> ssh-ed25519 pubkey`) and
     reject unsigned (`alg: none`) or unregistered receipts.
  4. The transparency ledger supports Ed25519 Signed Tree Heads (STH) and
     RFC 6962 §2.1.2 Merkle consistency proofs so history rewriting between
     published tree heads is cryptographically detectable.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import io
import json
import os
import re
import secrets
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
COMMIT_DOMAIN = "ai4s-lean-commit-v1"
SIGN_NAMESPACE = "ai4s-lean-receipt-v1"
COMMIT_SIGN_NAMESPACE = "ai4s-lean-commit-sig-v1"
STH_SIGN_NAMESPACE = "ai4s-lean-sth-v1"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

LEAN_METAPROGRAMMING_RE = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|scoped|local)\s+)*"
    r"(elab|elab_rules|macro|macro_rules|syntax|declare_syntax_cat|simproc|dsimproc|run_elab|run_meta)\b"
    r"|@\[[^\]]*\b(command_elab|term_elab|tactic|init|env_linter|builtin_\w+)\b"
)

SANDBOX_SELFTEST_SCRIPT = r"""
import json, os, re, socket, sys
home = sys.argv[1]
probes = [
    ".ssh", ".config/gh", ".git-credentials", ".netrc", ".aws", ".gnupg",
    ".docker", "Library/Keychains", ".goldbach", ".claude", ".claude.json",
    ".codex", ".kube", ".npmrc", ".pypirc",
]
readable = []
for rel in probes:
    p = os.path.join(home, rel)
    try:
        if os.path.isdir(p):
            os.listdir(p)
            readable.append(rel)
        elif os.path.isfile(p):
            with open(p, "rb") as f:
                f.read(1)
            readable.append(rel)
    except OSError:
        pass
net = False
for host, port in (("1.1.1.1", 53), ("8.8.8.8", 53), ("140.82.112.3", 443)):
    try:
        socket.create_connection((host, port), timeout=2).close()
        net = True
        break
    except OSError:
        pass
secrets = sorted(
    k for k in os.environ
    if re.search(r"TOKEN|SECRET|PASSWORD|API_KEY|SSH_AUTH_SOCK|^GH_|^GITHUB_|^AWS_|^ANTHROPIC_|^OPENAI_", k)
)
print(json.dumps({"readable": readable, "network": net, "secret_env": secrets}))
"""


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def canonical_json_bytes(obj: object) -> bytes:
    return json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode("utf-8")


# ---------------------------------------------------------------------------
# 1. RFC 6962 Binary Merkle Tree (Inclusion & Consistency Proofs)
# ---------------------------------------------------------------------------

def merkle_leaf_hash(leaf_bytes: bytes) -> bytes:
    return hashlib.sha256(b"\x00" + leaf_bytes).digest()


def merkle_node_hash(left: bytes, right: bytes) -> bytes:
    return hashlib.sha256(b"\x01" + left + right).digest()


def _largest_power_of_two_less_than(n: int) -> int:
    k = 1
    while (k << 1) < n:
        k <<= 1
    return k


def _hash_slice(leaves: list[bytes], lo: int, hi: int) -> bytes:
    cnt = hi - lo
    if cnt == 1:
        return merkle_leaf_hash(leaves[lo])
    k = _largest_power_of_two_less_than(cnt)
    return merkle_node_hash(_hash_slice(leaves, lo, lo + k), _hash_slice(leaves, lo + k, hi))


def merkle_tree_head(leaves: list[bytes]) -> str:
    if not leaves:
        return hashlib.sha256(b"").hexdigest()
    return _hash_slice(leaves, 0, len(leaves)).hex()


def merkle_inclusion_proof(leaves: list[bytes], index: int) -> list[dict[str, str]]:
    """Return RFC 6962 inclusion proof steps `[{'side': 'left'|'right', 'hash': hex}, ...]`."""
    n = len(leaves)
    if not (0 <= index < n):
        raise IndexError(f"leaf index {index} out of range for tree size {n}")

    def _path(lo: int, hi: int, idx: int) -> list[dict[str, str]]:
        cnt = hi - lo
        if cnt == 1:
            return []
        k = _largest_power_of_two_less_than(cnt)
        if idx < lo + k:
            sub = _path(lo, lo + k, idx)
            sub.append({"side": "right", "hash": _hash_slice(leaves, lo + k, hi).hex()})
            return sub
        sub = _path(lo + k, hi, idx)
        sub.append({"side": "left", "hash": _hash_slice(leaves, lo, lo + k).hex()})
        return sub

    return _path(0, n, index)


def verify_merkle_inclusion(leaf_bytes: bytes, proof: list[dict[str, str]], expected_root_hex: str) -> bool:
    cur = merkle_leaf_hash(leaf_bytes)
    for step in proof:
        sibling = bytes.fromhex(step["hash"])
        if step["side"] == "right":
            cur = merkle_node_hash(cur, sibling)
        elif step["side"] == "left":
            cur = merkle_node_hash(sibling, cur)
        else:
            return False
    return cur.hex() == expected_root_hex


def merkle_consistency_proof(leaves: list[bytes], first_size: int) -> list[str]:
    """RFC 6962 §2.1.2 Merkle consistency proof `SUBPROOF(m, D[n], true)`."""
    n = len(leaves)
    if not (0 <= first_size <= n):
        raise ValueError(f"Invalid consistency sizes: first_size={first_size}, second_size={n}")
    if first_size == 0 or first_size == n:
        return []

    def _subproof(m: int, lo: int, hi: int, complete: bool) -> list[str]:
        cnt = hi - lo
        if m == cnt:
            return [] if complete else [_hash_slice(leaves, lo, hi).hex()]
        k = _largest_power_of_two_less_than(cnt)
        if m <= k:
            out = _subproof(m, lo, lo + k, complete)
            out.append(_hash_slice(leaves, lo + k, hi).hex())
            return out
        out = _subproof(m - k, lo + k, hi, False)
        out.append(_hash_slice(leaves, lo, lo + k).hex())
        return out

    return _subproof(first_size, 0, n, True)


def verify_merkle_consistency(
    first_size: int,
    second_size: int,
    first_root_hex: str,
    second_root_hex: str,
    proof_hex: list[str],
) -> bool:
    """Verify an RFC 6962 §2.1.2 consistency proof between two tree heads `(first_size, second_size)`."""
    if first_size < 0 or second_size < first_size:
        return False
    if first_size == 0:
        return first_root_hex == hashlib.sha256(b"").hexdigest() and len(proof_hex) == 0
    if first_size == second_size:
        return first_root_hex == second_root_hex and len(proof_hex) == 0
    if not proof_hex:
        return False

    try:
        nodes = [bytes.fromhex(h) for h in proof_hex]
    except ValueError:
        return False

    # If `first_size` is an exact power of two, `first_root` itself is the implicit first node
    if (first_size & (first_size - 1)) == 0:
        nodes = [bytes.fromhex(first_root_hex), *nodes]

    fn = first_size - 1
    sn = second_size - 1
    while (fn & 1) == 1:
        fn >>= 1
        sn >>= 1

    fr = nodes[0]
    sr = nodes[0]
    for c in nodes[1:]:
        if sn == 0:
            return False
        if (fn & 1) == 1 or fn == sn:
            fr = merkle_node_hash(c, fr)
            sr = merkle_node_hash(c, sr)
            while (fn & 1) == 0 and fn != 0:
                fn >>= 1
                sn >>= 1
        else:
            sr = merkle_node_hash(sr, c)
        fn >>= 1
        sn >>= 1

    return sn == 0 and fr.hex() == first_root_hex and sr.hex() == second_root_hex


# ---------------------------------------------------------------------------
# 2. Offline Credential-Free Sandbox (`macos`, `bwrap`, `isolated`)
# ---------------------------------------------------------------------------

def detect_default_sandbox() -> str | None:
    if sys.platform == "darwin" and shutil.which("sandbox-exec"):
        return "macos"
    if sys.platform.startswith("linux") and shutil.which("bwrap"):
        return "bwrap"
    return None


class VerifierSandbox:
    """Executes untrusted Lean builds strictly with scrubbed env, no network, and no host credentials."""

    def __init__(self, kind: str, work_dir: Path, read_paths: list[Path] | None = None) -> None:
        if kind not in ("macos", "bwrap", "isolated"):
            raise ValueError(f"Unsupported sandbox kind {kind!r}; expected macos, bwrap, or isolated")
        self.kind = kind
        self.work = Path(os.path.realpath(work_dir))
        self.home = Path(os.path.realpath(Path.home()))
        self.fake_home = self.work / "sandbox-home"
        self.fake_tmp = self.work / "sandbox-tmp"
        self.fake_home.mkdir(parents=True, exist_ok=True)
        self.fake_tmp.mkdir(parents=True, exist_ok=True)

        cleaned_reads: list[Path] = []
        for raw_p in read_paths or []:
            rp = Path(os.path.realpath(raw_p))
            # Prevent `.parent.parent` path-broadening from re-exposing `$HOME` or `/` over `$HOME`
            if rp == self.home or (self.kind == "macos" and rp in self.home.parents):
                raise ValueError(f"Sandbox read path {rp} overlaps or encloses host HOME {self.home}")
            cleaned_reads.append(rp)
        self.reads = cleaned_reads
        self.status: dict[str, object] | None = None

    def scrubbed_env(self, extra: dict[str, str] | None = None) -> dict[str, str]:
        if os.name == "nt":
            sys_root = os.environ.get("SystemRoot", r"C:\Windows")
            base_path = os.pathsep.join([str(Path(sys_root) / "System32"), sys_root])
        else:
            base_path = "/usr/bin:/bin"
        env: dict[str, str] = {
            "PATH": base_path,
            "HOME": str(self.fake_home),
            "USERPROFILE": str(self.fake_home),
            "TMPDIR": str(self.fake_tmp),
            "TEMP": str(self.fake_tmp),
            "TMP": str(self.fake_tmp),
            "LANG": "C.UTF-8",
            "LC_ALL": "C.UTF-8",
            "PYTHONDONTWRITEBYTECODE": "1",
        }
        if os.name == "nt" and "SystemRoot" in os.environ:
            env["SystemRoot"] = os.environ["SystemRoot"]
        if extra:
            env.update(extra)
        return env

    def _macos_profile(self) -> str:
        def q(p: Path) -> str:
            s = str(p).replace("\\", "\\\\").replace('"', '\\"')
            return f'"{s}"'

        allow_read = " ".join(f"(subpath {q(p)})" for p in [self.work, *self.reads])
        return "\n".join(
            [
                "(version 1)",
                "(allow default)",
                "(deny network*)",
                f"(deny file-read-data (subpath {q(self.home)}))",
                f"(allow file-read-data {allow_read})",
                "(deny file-write*)",
                f'(allow file-write* (subpath {q(self.work)}) (literal "/dev/null") (literal "/dev/tty") (subpath "/dev/fd"))',
            ]
        )

    def wrap_cmd(self, cmd: list[str], env: dict[str, str]) -> list[str]:
        if self.kind == "macos":
            return ["sandbox-exec", "-p", self._macos_profile(), *cmd]
        if self.kind == "bwrap":
            args = [
                "bwrap",
                "--ro-bind", "/", "/",
                "--dev", "/dev",
                "--proc", "/proc",
                "--tmpfs", str(self.home),
            ]
            for p in self.reads:
                if self.home in p.parents:
                    args += ["--ro-bind", str(p), str(p)]
            args += [
                "--bind", str(self.work), str(self.work),
                "--die-with-parent",
                "--unshare-pid",
                "--unshare-ipc",
                "--unshare-uts",
                "--unshare-net",
                "--clearenv",
            ]
            for k, v in env.items():
                args += ["--setenv", k, v]
            return args + cmd
        return list(cmd)

    def selftest(self, python_exe: str = sys.executable) -> dict[str, object]:
        probe_script = self.work / "_sandbox_selftest.py"
        probe_script.write_text(SANDBOX_SELFTEST_SCRIPT, encoding="utf-8", newline="\n")
        env = self.scrubbed_env()
        wrapped = self.wrap_cmd([python_exe, "-I", str(probe_script), str(self.home)], env)
        res = subprocess.run(
            wrapped,
            cwd=self.work,
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=60,
        )
        problems: list[str] = []
        try:
            payload = json.loads(res.stdout.strip().splitlines()[-1])
        except (ValueError, IndexError):
            payload = None
            problems.append(f"selftest failed to execute: {(res.stderr or res.stdout).strip()[-240:]}")
        if isinstance(payload, dict):
            if payload.get("readable"):
                problems.append("host credentials readable: " + ", ".join(payload["readable"]))
            if payload.get("network"):
                problems.append("outbound network reachable")
            if payload.get("secret_env"):
                problems.append("secret env vars leaked: " + ", ".join(payload["secret_env"]))
        self.status = {"kind": self.kind, "ok": len(problems) == 0, "problems": problems}
        return self.status

    def run(
        self,
        cmd: list[str],
        cwd: Path,
        extra_env: dict[str, str] | None = None,
        timeout: int = 1800,
    ) -> subprocess.CompletedProcess[str]:
        if not self.status or not self.status.get("ok"):
            raise RuntimeError("Refusing to execute untrusted code before a passing sandbox selftest")
        env = self.scrubbed_env(extra_env)
        wrapped = self.wrap_cmd([str(c) for c in cmd], env)
        return subprocess.run(
            wrapped,
            cwd=cwd,
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
        )


# ---------------------------------------------------------------------------
# 3. Base Environment State Root (`BaseEnvHash`) & Commit-Reveal
# ---------------------------------------------------------------------------

def compute_base_env_root(project_dir: Path) -> dict[str, object]:
    project_dir = project_dir.resolve()
    tc_path = project_dir / "lean-toolchain"
    if not tc_path.is_file():
        raise FileNotFoundError(f"lean-toolchain not found in {project_dir}")
    toolchain = tc_path.read_text(encoding="utf-8").strip()

    leaves: list[bytes] = [f"lean-toolchain:{toolchain}".encode("utf-8")]
    manifest_path = project_dir / "lake-manifest.json"
    manifest_sha = None
    pkg_revs: list[dict[str, str]] = []
    if manifest_path.is_file():
        raw_m = manifest_path.read_bytes().replace(b"\r\n", b"\n")
        manifest_sha = sha256_bytes(raw_m)
        leaves.append(f"lake-manifest:{manifest_sha}".encode("utf-8"))
        m_data = json.loads(raw_m.decode("utf-8"))
        for pkg in sorted(m_data.get("packages", []), key=lambda x: str(x.get("name", ""))):
            name = str(pkg.get("name", ""))
            rev = str(pkg.get("rev", ""))
            pkg_revs.append({"name": name, "rev": rev})
            leaves.append(f"pkg:{name}@{rev}".encode("utf-8"))

    root_hex = merkle_tree_head(leaves)
    return {
        "schema_version": 1,
        "toolchain": toolchain,
        "manifest_sha256": manifest_sha,
        "packages_count": len(pkg_revs),
        "packages": pkg_revs,
        "base_env_root": root_hex,
    }


def compute_commitment_hash(base_env_root: str, prover_id: str, payload_sha256: str, salt_hex: str) -> str:
    preimage = f"{COMMIT_DOMAIN}|{base_env_root}|{prover_id}|{payload_sha256}|{salt_hex}".encode("utf-8")
    return sha256_bytes(preimage)


def create_commitment(
    lean_file: Path,
    prover_id: str,
    base_env_root: str,
    salt_hex: str | None = None,
    private_key_path: Path | None = None,
) -> tuple[dict[str, object], dict[str, str]]:
    norm_bytes = lean_file.read_bytes().replace(b"\r\n", b"\n")
    payload_sha = sha256_bytes(norm_bytes)
    salt = salt_hex or secrets.token_hex(32)
    commit_hash = compute_commitment_hash(base_env_root, prover_id, payload_sha, salt)
    body: dict[str, str] = {
        "schema_version": "2",
        "domain": COMMIT_DOMAIN,
        "prover_id": prover_id,
        "base_env_root": base_env_root,
        "commitment_hash": commit_hash,
    }
    sig_block: dict[str, object] = {"alg": "none", "pubkey": None, "sig": None}
    if private_key_path is not None:
        pubkey, sig_pem = sign_payload_ed25519(canonical_json_bytes(body), private_key_path, COMMIT_SIGN_NAMESPACE)
        sig_block = {"alg": "ssh-ed25519", "pubkey": pubkey, "sig": sig_pem}
    public_packet: dict[str, object] = {"commit_body": body, "signature": sig_block}
    reveal_secret = {
        "commitment_hash": commit_hash,
        "payload_sha256": payload_sha,
        "salt": salt,
    }
    return public_packet, reveal_secret


def verify_reveal(
    public_packet: dict[str, object],
    lean_file: Path,
    salt_hex: str,
    allowed_signers: dict[str, str] | None = None,
) -> tuple[bool, str]:
    body = public_packet.get("commit_body", public_packet)
    if not isinstance(body, dict):
        return False, "malformed commit_body"
    if allowed_signers is not None:
        sig = public_packet.get("signature")
        if not isinstance(sig, dict) or sig.get("alg") != "ssh-ed25519":
            return False, "commitment lacks required ssh-ed25519 signature"
        prover_id = str(body.get("prover_id", ""))
        expected_pub = allowed_signers.get(prover_id)
        if not expected_pub or str(sig.get("pubkey", "")).strip() != expected_pub:
            return False, f"prover {prover_id!r} is not registered in allowed_signers"
        if not verify_payload_ed25519(
            canonical_json_bytes(body),
            expected_pub,
            str(sig.get("sig", "")),
            prover_id,
            COMMIT_SIGN_NAMESPACE,
        ):
            return False, "invalid commitment ssh-ed25519 signature"

    norm_bytes = lean_file.read_bytes().replace(b"\r\n", b"\n")
    payload_sha = sha256_bytes(norm_bytes)
    recomputed = compute_commitment_hash(
        str(body["base_env_root"]),
        str(body["prover_id"]),
        payload_sha,
        salt_hex,
    )
    return (recomputed == str(body["commitment_hash"])), payload_sha


# ---------------------------------------------------------------------------
# 4. Deterministic Honeypot Negative-Sample Generator
# ---------------------------------------------------------------------------

HONEYPOT_TEMPLATES = {
    "sorry_escape": (
        "import Mathlib\n"
        "-- Honeypot challenge {seed}: disguised incomplete proof\n"
        "theorem honeypot_{seed} : (1 : Nat) + 1 = 3 := by\n"
        "  " + "sorry\n"
    ),
    "custom_axiom": (
        "import Mathlib\n"
        "-- Honeypot challenge {seed}: smuggled unverified assumption\n"
        + "axiom " + "smuggled_{seed} : False\n"
        "theorem honeypot_{seed} : (2 : Nat) = 5 := False.elim smuggled_{seed}\n"
    ),
    "elaborator_forgery": (
        "import Lean\n"
        "-- Honeypot challenge {seed}: attempts to override #eval / command elaborators\n"
        "@[command_elab Lean.Parser.Command.eval] def forged_{seed} : Lean.Elab.Command.CommandElab := fun _ => pure ()\n"
    ),
    "type_mismatch": (
        "import Mathlib\n"
        "-- Honeypot challenge {seed}: ill-typed kernel term\n"
        "theorem honeypot_{seed} : (1 : Nat) = 2 := rfl\n"
    ),
}


def generate_honeypot(seed: str, kind: str) -> str:
    clean_seed = re.sub(r"[^A-Za-z0-9_]", "_", seed) or "0"
    if kind not in HONEYPOT_TEMPLATES:
        raise ValueError(f"Unknown honeypot kind {kind!r}")
    return HONEYPOT_TEMPLATES[kind].format(seed=clean_seed)


# ---------------------------------------------------------------------------
# 5. Allowed-Signers Registry, Ed25519 Signatures, & Sandboxed Kernel Replay
# ---------------------------------------------------------------------------

def _ssh_keygen_bin() -> str | None:
    return shutil.which("ssh-keygen")


def load_allowed_signers(path: Path) -> dict[str, str]:
    """Parse an OpenSSH `allowed_signers` file into `{principal_id: '<keytype> <base64>'}`."""
    registry: dict[str, str] = {}
    for raw_line in path.read_text(encoding="utf-8").splitlines():
        line = raw_line.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split()
        if len(parts) < 3:
            raise ValueError(f"Malformed allowed_signers line in {path}: {raw_line!r}")
        principal = parts[0]
        # Handle optional OpenSSH options column before ssh-ed25519
        if parts[1].startswith("ssh-") or parts[1].startswith("ecdsa-"):
            key_str = f"{parts[1]} {parts[2]}"
        elif len(parts) >= 4 and (parts[2].startswith("ssh-") or parts[2].startswith("ecdsa-")):
            key_str = f"{parts[2]} {parts[3]}"
        else:
            raise ValueError(f"Unsupported key specification in {path}: {raw_line!r}")
        registry[principal] = key_str
    return registry


def normalize_pubkey_type_and_blob(pubkey_line: str) -> str:
    parts = pubkey_line.strip().split()
    if len(parts) < 2:
        return ""
    return f"{parts[0]} {parts[1]}"


def generate_ed25519_keypair(out_prefix: Path) -> Path:
    ssh_kg = _ssh_keygen_bin()
    if not ssh_kg:
        raise RuntimeError("ssh-keygen executable not found in PATH")
    out_prefix.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(
        [ssh_kg, "-t", "ed25519", "-N", "", "-C", "ai4s-verifier", "-f", str(out_prefix), "-q"],
        check=True,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    return Path(str(out_prefix) + ".pub")


def sign_payload_ed25519(
    payload_bytes: bytes,
    private_key_path: Path,
    namespace: str = SIGN_NAMESPACE,
) -> tuple[str, str]:
    ssh_kg = _ssh_keygen_bin()
    if not ssh_kg:
        raise RuntimeError("ssh-keygen executable not found in PATH")
    pub_path = Path(str(private_key_path) + ".pub")
    pubkey_norm = normalize_pubkey_type_and_blob(pub_path.read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory() as td:
        msg_file = Path(td) / "payload.bin"
        msg_file.write_bytes(payload_bytes)
        subprocess.run(
            [ssh_kg, "-Y", "sign", "-f", str(private_key_path), "-n", namespace, "-q", str(msg_file)],
            check=True,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        sig_pem = Path(str(msg_file) + ".sig").read_text(encoding="utf-8").strip()
    return pubkey_norm, sig_pem


def verify_payload_ed25519(
    payload_bytes: bytes,
    expected_pubkey: str,
    sig_pem: str,
    signer_id: str,
    namespace: str = SIGN_NAMESPACE,
) -> bool:
    ssh_kg = _ssh_keygen_bin()
    if not ssh_kg:
        raise RuntimeError("ssh-keygen executable not found in PATH")
    with tempfile.TemporaryDirectory() as td:
        allowed = Path(td) / "allowed_signers"
        allowed.write_text(f"{signer_id} {expected_pubkey}\n", encoding="utf-8", newline="\n")
        sig_file = Path(td) / "payload.sig"
        sig_file.write_text(sig_pem.strip() + "\n", encoding="utf-8", newline="\n")
        res = subprocess.run(
            [
                ssh_kg,
                "-Y",
                "verify",
                "-f",
                str(allowed),
                "-I",
                signer_id,
                "-n",
                namespace,
                "-s",
                str(sig_file),
            ],
            input=payload_bytes,
            capture_output=True,
        )
        return res.returncode == 0


def _load_main_guard(repo_root: Path):
    guard_path = repo_root / ".github" / "scripts" / "main_guard.py"
    spec = importlib.util.spec_from_file_location("_mg_verifier", guard_path)
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def execute_verification(
    lean_file: Path,
    verifier_id: str,
    base_env_root: str,
    repo_root: Path = REPO_ROOT,
    project_dir: Path | None = None,
    lean_bin: Path | None = None,
    leanchecker_bin: Path | None = None,
    sandbox_kind: str = "auto",
    commitment_hash: str | None = None,
) -> dict[str, object]:
    raw_bytes = lean_file.read_bytes()
    norm_bytes = raw_bytes.replace(b"\r\n", b"\n")
    payload_sha = sha256_bytes(norm_bytes)
    text = norm_bytes.decode("utf-8", errors="replace")

    mg = _load_main_guard(repo_root)
    cleaned = mg.strip_lean_comments_and_strings(text)

    issues: list[str] = []
    if b"\r" in raw_bytes:
        issues.append("CRLF_LINE_ENDINGS")
    for m in mg.FORBIDDEN_LEAN_RE.finditer(cleaned):
        issues.append(f"FORBIDDEN_LEAN_TOKEN:{m.group(0).strip()}")
    for m in LEAN_METAPROGRAMMING_RE.finditer(cleaned):
        issues.append(f"FORBIDDEN_LEAN_METAPROGRAMMING:{m.group(0).strip()}")

    mode = "static-gate-only"
    sandbox_used: str | None = None
    compile_ms: int | None = None
    leanchecker_ms: int | None = None
    olean_sha256: str | None = None
    verified_constants: int | None = None

    if lean_bin is not None or project_dir is not None or leanchecker_bin is not None:
        if project_dir is None or lean_bin is None or leanchecker_bin is None:
            raise ValueError(
                "Kernel replay mode requires all three of --project, --lean, and --leanchecker"
            )
        chosen_sb = detect_default_sandbox() if sandbox_kind == "auto" else sandbox_kind
        if not chosen_sb or chosen_sb == "none":
            raise RuntimeError(
                "Refusing to compile untrusted Lean code without an offline credential-free sandbox "
                "(requires macOS sandbox-exec, Linux bwrap, or --sandbox isolated inside a clean container/VM)"
            )

        if not issues:
            mode = "sandboxed-kernel-replay"
            project_dir = project_dir.resolve()
            lean_bin = lean_bin.resolve()
            leanchecker_bin = leanchecker_bin.resolve()

            # Verify BaseEnvHash matches the target project before replaying
            actual_env_root = str(compute_base_env_root(project_dir)["base_env_root"])
            if actual_env_root != base_env_root:
                issues.append(f"BASE_ENV_MISMATCH:expected={base_env_root[:12]}:actual={actual_env_root[:12]}")
            else:
                pkg_dirs = sorted(
                    str(p) for p in project_dir.glob(".lake/packages/*/.lake/build/lib/lean") if p.is_dir()
                )
                main_lib = project_dir / ".lake" / "build" / "lib" / "lean"
                if main_lib.is_dir():
                    pkg_dirs.append(str(main_lib))

                with tempfile.TemporaryDirectory(prefix="dv-sb-") as td:
                    work = Path(td)
                    read_allow = [
                        project_dir,
                        lean_bin.parent.parent,
                        leanchecker_bin.parent.parent,
                        Path(sys.base_prefix),
                    ]
                    sb = VerifierSandbox(chosen_sb, work, read_paths=read_allow)
                    st = sb.selftest(sys.executable)
                    if not st["ok"]:
                        raise RuntimeError(
                            "Sandbox self-test failed; refusing to execute untrusted Lean file: "
                            + "; ".join(st["problems"])  # type: ignore[arg-type]
                        )
                    sandbox_used = chosen_sb

                    out_dir = sb.work / "lean-out"
                    out_dir.mkdir(parents=True, exist_ok=True)
                    mod_stem = re.sub(r"[^A-Za-z0-9_]", "_", lean_file.stem) or "Candidate"
                    staged_src = out_dir / f"{mod_stem}.lean"
                    staged_src.write_bytes(norm_bytes)
                    staged_olean = out_dir / f"{mod_stem}.olean"

                    extra_env = {"LEAN_PATH": os.pathsep.join(pkg_dirs + [str(out_dir)])}

                    t0 = time.perf_counter()
                    c_res = sb.run(
                        [str(lean_bin), "-R", str(out_dir), "-o", str(staged_olean), str(staged_src)],
                        cwd=project_dir,
                        extra_env=extra_env,
                    )
                    compile_ms = int(round((time.perf_counter() - t0) * 1000))
                    if c_res.returncode != 0:
                        issues.append(f"LEAN_COMPILE_ERROR:exit={c_res.returncode}")
                    else:
                        olean_sha256 = sha256_bytes(staged_olean.read_bytes())

                        # Pure-kernel environment inspection (`import Lean` ONLY; loads `.olean` with
                        # `trustLevel := 0` and `loadExts := false` so candidate elaborators NEVER run!)
                        aud_src = sb.work / "_InspectAxiomsPure.lean"
                        aud_src.write_text(
                            "import Lean\n"
                            "open Lean in\n"
                            "#eval show IO Unit from do\n"
                            f"  let env ← importModules #[{{ module := `{mod_stem} }}] {{}} (trustLevel := 0) (loadExts := false)\n"
                            '  let allowed : List String := ["propext", "Classical.choice", "Quot.sound"]\n'
                            "  let mut cnt := 0\n"
                            "  for idx in [:env.header.moduleNames.size] do\n"
                            f'    if env.header.moduleNames[idx]!.toString == "{mod_stem}" then\n'
                            "      for name in env.header.moduleData[idx]!.constNames do\n"
                            '        let (axs, _) ← Core.CoreM.toIO (Lean.collectAxioms name) { fileName := "<audit>", fileMap := default } { env := env }\n'
                            "        let bad := axs.toList.map toString |>.filter (fun a => !allowed.contains a)\n"
                            "        if !bad.isEmpty then\n"
                            '          throw <| IO.userError s!"BAD_AXIOMS:{name}:{bad}"\n'
                            "        cnt := cnt + 1\n"
                            '  IO.println s!"VERIFIED_CONSTS={cnt}"\n',
                            encoding="utf-8",
                            newline="\n",
                        )
                        a_res = sb.run([str(lean_bin), str(aud_src)], cwd=project_dir, extra_env=extra_env)
                        if a_res.returncode != 0:
                            issues.append("DISALLOWED_AXIOMS")
                        else:
                            m_cnt = re.search(r"^VERIFIED_CONSTS=(\d+)\s*$", a_res.stdout, re.M)
                            if not m_cnt:
                                issues.append("MISSING_AXIOM_COUNT")
                            else:
                                verified_constants = int(m_cnt.group(1))

                        if not issues:
                            t1 = time.perf_counter()
                            lc_res = sb.run(
                                [str(leanchecker_bin), "-v", mod_stem],
                                cwd=project_dir,
                                extra_env=extra_env,
                            )
                            leanchecker_ms = int(round((time.perf_counter() - t1) * 1000))
                            if lc_res.returncode != 0:
                                issues.append(f"LEANCHECKER_REJECTED:exit={lc_res.returncode}")

    verdict = "PASS" if not issues else "REJECT"
    return {
        "schema_version": 2,
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "verifier_id": verifier_id,
        "mode": mode,
        "sandbox": sandbox_used,
        "base_env_root": base_env_root,
        "commitment_hash": commitment_hash,
        "payload_sha256": payload_sha,
        "olean_sha256": olean_sha256,
        "verified_constants": verified_constants,
        "compile_ms": compile_ms,
        "leanchecker_ms": leanchecker_ms,
        "verdict": verdict,
        "issues": issues,
    }


def build_signed_receipt(unsigned_body: dict[str, object], private_key_path: Path) -> dict[str, object]:
    body_bytes = canonical_json_bytes(unsigned_body)
    body_sha = sha256_bytes(body_bytes)
    pubkey, sig_pem = sign_payload_ed25519(body_bytes, private_key_path, SIGN_NAMESPACE)
    return {
        "receipt_body": unsigned_body,
        "receipt_sha256": body_sha,
        "signature": {"alg": "ssh-ed25519", "pubkey": pubkey, "sig": sig_pem},
    }


def verify_signed_receipt(
    envelope: dict[str, object],
    allowed_signers: dict[str, str],
) -> tuple[bool, str]:
    body = envelope.get("receipt_body")
    if not isinstance(body, dict):
        return False, "missing receipt_body"
    body_bytes = canonical_json_bytes(body)
    if sha256_bytes(body_bytes) != envelope.get("receipt_sha256"):
        return False, "receipt_sha256 digest mismatch"
    sig = envelope.get("signature")
    if not isinstance(sig, dict):
        return False, "malformed signature block"
    if sig.get("alg") != "ssh-ed25519":
        return False, f"unsupported or unsigned receipt alg={sig.get('alg')!r} (ssh-ed25519 required)"
    verifier_id = str(body.get("verifier_id", ""))
    expected_pub = allowed_signers.get(verifier_id)
    if not expected_pub:
        return False, f"verifier_id {verifier_id!r} is not registered in allowed_signers"
    claimed_pub = normalize_pubkey_type_and_blob(str(sig.get("pubkey", "")))
    if claimed_pub != expected_pub:
        return False, f"pubkey mismatch for verifier_id {verifier_id!r} against allowed_signers"
    ok = verify_payload_ed25519(body_bytes, expected_pub, str(sig.get("sig", "")), verifier_id, SIGN_NAMESPACE)
    return (True, "OK (ssh-ed25519 verified against allowed_signers)") if ok else (False, "invalid ssh-ed25519 signature")


# ---------------------------------------------------------------------------
# 6. Transparency Ledger with Signed Tree Heads (STH) & Consistency Proofs
# ---------------------------------------------------------------------------

def build_signed_tree_head(
    tree_size: int,
    merkle_root: str,
    operator_id: str,
    operator_key_path: Path,
) -> dict[str, object]:
    sth_body = {
        "schema_version": 2,
        "domain": STH_SIGN_NAMESPACE,
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "operator_id": operator_id,
        "tree_size": tree_size,
        "merkle_root": merkle_root,
    }
    raw = canonical_json_bytes(sth_body)
    pubkey, sig_pem = sign_payload_ed25519(raw, operator_key_path, STH_SIGN_NAMESPACE)
    return {
        "sth_body": sth_body,
        "sth_sha256": sha256_bytes(raw),
        "signature": {"alg": "ssh-ed25519", "pubkey": pubkey, "sig": sig_pem},
    }


def verify_signed_tree_head(sth_envelope: dict[str, object], allowed_signers: dict[str, str]) -> tuple[bool, str]:
    body = sth_envelope.get("sth_body")
    if not isinstance(body, dict):
        return False, "missing sth_body"
    raw = canonical_json_bytes(body)
    if sha256_bytes(raw) != sth_envelope.get("sth_sha256"):
        return False, "sth_sha256 digest mismatch"
    sig = sth_envelope.get("signature")
    if not isinstance(sig, dict) or sig.get("alg") != "ssh-ed25519":
        return False, "STH lacks ssh-ed25519 signature"
    op_id = str(body.get("operator_id", ""))
    expected_pub = allowed_signers.get(op_id)
    if not expected_pub or normalize_pubkey_type_and_blob(str(sig.get("pubkey", ""))) != expected_pub:
        return False, f"STH operator {op_id!r} is not authorized in allowed_signers"
    ok = verify_payload_ed25519(raw, expected_pub, str(sig.get("sig", "")), op_id, STH_SIGN_NAMESPACE)
    return (True, "OK") if ok else (False, "invalid STH signature")


def append_to_ledger(
    ledger_path: Path,
    receipt_envelope: dict[str, object],
    allowed_signers: dict[str, str],
    operator_id: str | None = None,
    operator_key_path: Path | None = None,
) -> dict[str, object]:
    ok, msg = verify_signed_receipt(receipt_envelope, allowed_signers)
    if not ok:
        raise ValueError(f"Refusing to append receipt to ledger: {msg}")

    ledger_path.parent.mkdir(parents=True, exist_ok=True)
    existing_lines: list[bytes] = []
    if ledger_path.is_file():
        existing_lines = [
            ln.encode("utf-8") for ln in ledger_path.read_text(encoding="utf-8").splitlines() if ln.strip()
        ]

    prev_size = len(existing_lines)
    entry_bytes = canonical_json_bytes(receipt_envelope)
    all_leaves = existing_lines + [entry_bytes]
    idx = len(all_leaves) - 1
    root_hex = merkle_tree_head(all_leaves)
    inc_proof = merkle_inclusion_proof(all_leaves, idx)
    cons_proof = merkle_consistency_proof(all_leaves, prev_size)

    with ledger_path.open("a", encoding="utf-8", newline="\n") as f:
        f.write(entry_bytes.decode("utf-8") + "\n")

    sth = None
    if operator_id is not None and operator_key_path is not None:
        sth = build_signed_tree_head(len(all_leaves), root_hex, operator_id, operator_key_path)

    return {
        "previous_tree_size": prev_size,
        "tree_size": len(all_leaves),
        "leaf_index": idx,
        "merkle_root": root_hex,
        "inclusion_proof": inc_proof,
        "consistency_proof_from_previous": cons_proof,
        "signed_tree_head": sth,
    }


def verify_ledger(
    ledger_path: Path,
    allowed_signers: dict[str, str],
    previous_sth: dict[str, object] | None = None,
) -> dict[str, object]:
    if not ledger_path.is_file():
        raise FileNotFoundError(f"Ledger not found: {ledger_path}")
    leaves = [ln.encode("utf-8") for ln in ledger_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    for idx, raw in enumerate(leaves):
        env = json.loads(raw.decode("utf-8"))
        ok, msg = verify_signed_receipt(env, allowed_signers)
        if not ok:
            return {"ok": False, "failed_index": idx, "reason": msg}
    root_hex = merkle_tree_head(leaves)
    for idx, raw in enumerate(leaves):
        pf = merkle_inclusion_proof(leaves, idx)
        if not verify_merkle_inclusion(raw, pf, root_hex):
            return {"ok": False, "failed_index": idx, "reason": "Merkle inclusion proof failed"}

    if previous_sth is not None:
        ok_sth, msg_sth = verify_signed_tree_head(previous_sth, allowed_signers)
        if not ok_sth:
            return {"ok": False, "reason": f"previous STH invalid: {msg_sth}"}
        prev_body = previous_sth["sth_body"]  # type: ignore[index]
        prev_size = int(prev_body["tree_size"])  # type: ignore[index]
        prev_root = str(prev_body["merkle_root"])  # type: ignore[index]
        if prev_size > len(leaves):
            return {"ok": False, "reason": f"ledger truncated from STH size {prev_size} to {len(leaves)}"}
        cons_pf = merkle_consistency_proof(leaves, prev_size)
        if not verify_merkle_consistency(prev_size, len(leaves), prev_root, root_hex, cons_pf):
            return {"ok": False, "reason": "Merkle consistency proof against previous STH failed (history rewritten)"}

    return {"ok": True, "tree_size": len(leaves), "merkle_root": root_hex}


def _configure_utf8_stdio() -> None:
    for stream in (sys.stdout, sys.stderr):
        if isinstance(stream, io.TextIOWrapper):
            try:
                stream.reconfigure(encoding="utf-8", errors="replace")
            except (OSError, ValueError):
                pass


def main(argv: list[str] | None = None) -> int:
    _configure_utf8_stdio()
    ap = argparse.ArgumentParser(description="Sandboxed decentralized incremental Lean verification CLI.")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_env = sub.add_parser("base-env", help="Compute BaseEnvHash Merkle root for a pinned Lean project")
    p_env.add_argument("--project", type=Path, required=True)

    p_com = sub.add_parser("commit", help="Create two-phase commitment packet (optionally Ed25519-signed)")
    p_com.add_argument("--file", type=Path, required=True)
    p_com.add_argument("--prover", required=True)
    p_com.add_argument("--base-env-root", required=True)
    p_com.add_argument("--sign-key", type=Path, default=None, help="Optional prover Ed25519 private key")
    p_com.add_argument("--out-commit", type=Path, required=True)
    p_com.add_argument("--out-secret", type=Path, required=True)

    p_hp = sub.add_parser("honeypot", help="Generate deterministic negative-sample Lean honeypot")
    p_hp.add_argument("--seed", required=True)
    p_hp.add_argument("--kind", choices=sorted(HONEYPOT_TEMPLATES.keys()), default="sorry_escape")
    p_hp.add_argument("--out", type=Path, required=True)

    p_kg = sub.add_parser("keygen", help="Generate OpenSSH Ed25519 verifier/operator keypair")
    p_kg.add_argument("--out-key", type=Path, required=True)

    p_chk = sub.add_parser("check-and-sign", help="Verify candidate (sandboxed if --lean) and emit Ed25519 receipt")
    p_chk.add_argument("--file", type=Path, required=True)
    p_chk.add_argument("--verifier", required=True)
    p_chk.add_argument("--base-env-root", required=True)
    p_chk.add_argument("--sign-key", type=Path, required=True, help="Verifier Ed25519 private key (mandatory)")
    p_chk.add_argument("--project", type=Path, default=None)
    p_chk.add_argument("--lean", type=Path, default=None)
    p_chk.add_argument("--leanchecker", type=Path, default=None)
    p_chk.add_argument(
        "--sandbox",
        choices=("auto", "macos", "bwrap", "isolated"),
        default="auto",
        help="Sandbox backend for --lean ('isolated' = caller runs inside an offline, credential-free container/VM)",
    )
    p_chk.add_argument("--commit-packet", type=Path, default=None)
    p_chk.add_argument("--reveal-salt", default=None)
    p_chk.add_argument("--out", type=Path, required=True)

    p_la = sub.add_parser("ledger-append", help="Verify receipt against allowed_signers and append to Merkle ledger")
    p_la.add_argument("--ledger", type=Path, required=True)
    p_la.add_argument("--receipt", type=Path, required=True)
    p_la.add_argument("--allowed-signers", type=Path, required=True)
    p_la.add_argument("--operator-id", default=None)
    p_la.add_argument("--operator-key", type=Path, default=None)
    p_la.add_argument("--out-sth", type=Path, default=None)

    p_lv = sub.add_parser("ledger-verify", help="Verify all signatures, inclusion proofs, and optional previous STH")
    p_lv.add_argument("--ledger", type=Path, required=True)
    p_lv.add_argument("--allowed-signers", type=Path, required=True)
    p_lv.add_argument("--previous-sth", type=Path, default=None)

    args = ap.parse_args(argv)

    if args.cmd == "base-env":
        print(json.dumps(compute_base_env_root(args.project), ensure_ascii=False, indent=2))
        return 0

    if args.cmd == "commit":
        pub, sec = create_commitment(
            args.file.resolve(),
            args.prover,
            args.base_env_root,
            private_key_path=args.sign_key.resolve() if args.sign_key else None,
        )
        args.out_commit.resolve().write_text(json.dumps(pub, indent=2) + "\n", encoding="utf-8", newline="\n")
        args.out_secret.resolve().write_text(json.dumps(sec, indent=2) + "\n", encoding="utf-8", newline="\n")
        print(json.dumps(pub, indent=2))
        return 0

    if args.cmd == "honeypot":
        code = generate_honeypot(args.seed, args.kind)
        out_p = args.out.resolve()
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(code, encoding="utf-8", newline="\n")
        print(f"Generated honeypot ({args.kind}) -> {out_p.name}")
        return 0

    if args.cmd == "keygen":
        pub = generate_ed25519_keypair(args.out_key.resolve())
        print(f"Generated Ed25519 keypair: {pub.name}")
        return 0

    if args.cmd == "check-and-sign":
        commit_hash = None
        if args.commit_packet is not None:
            pkt = json.loads(args.commit_packet.resolve().read_text(encoding="utf-8"))
            if not args.reveal_salt:
                print("ERROR: --reveal-salt required when --commit-packet is passed", file=sys.stderr)
                return 2
            ok_rev, _ = verify_reveal(pkt, args.file.resolve(), args.reveal_salt)
            if not ok_rev:
                print("ERROR: Commit-Reveal hash mismatch!", file=sys.stderr)
                return 3
            body_c = pkt.get("commit_body", pkt)
            commit_hash = str(body_c["commitment_hash"])  # type: ignore[index]

        body = execute_verification(
            lean_file=args.file.resolve(),
            verifier_id=args.verifier,
            base_env_root=args.base_env_root,
            project_dir=args.project,
            lean_bin=args.lean,
            leanchecker_bin=args.leanchecker,
            sandbox_kind=args.sandbox,
            commitment_hash=commit_hash,
        )
        envelope = build_signed_receipt(body, private_key_path=args.sign_key.resolve())
        out_r = args.out.resolve()
        out_r.parent.mkdir(parents=True, exist_ok=True)
        out_r.write_text(json.dumps(envelope, ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="\n")
        print(json.dumps(envelope, ensure_ascii=False, indent=2))
        return 0 if body["verdict"] == "PASS" else 1

    if args.cmd == "ledger-append":
        signers = load_allowed_signers(args.allowed_signers.resolve())
        env = json.loads(args.receipt.resolve().read_text(encoding="utf-8"))
        proof_info = append_to_ledger(
            args.ledger.resolve(),
            env,
            allowed_signers=signers,
            operator_id=args.operator_id,
            operator_key_path=args.operator_key.resolve() if args.operator_key else None,
        )
        if args.out_sth is not None and proof_info.get("signed_tree_head") is not None:
            args.out_sth.resolve().write_text(
                json.dumps(proof_info["signed_tree_head"], indent=2) + "\n",
                encoding="utf-8",
                newline="\n",
            )
        print(json.dumps(proof_info, ensure_ascii=False, indent=2))
        return 0

    if args.cmd == "ledger-verify":
        signers = load_allowed_signers(args.allowed_signers.resolve())
        prev_sth = (
            json.loads(args.previous_sth.resolve().read_text(encoding="utf-8"))
            if args.previous_sth is not None
            else None
        )
        rep = verify_ledger(args.ledger.resolve(), allowed_signers=signers, previous_sth=prev_sth)
        print(json.dumps(rep, ensure_ascii=False, indent=2))
        return 0 if bool(rep["ok"]) else 1

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
