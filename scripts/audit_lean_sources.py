#!/usr/bin/env python3
"""Verify staged Mathlib and Lake dependency Lean sources against pinned Git trees.

Only CRLF-to-LF normalization is applied before Git-blob hashing. This permits
Windows checkouts while still detecting source edits. Generated .lake trees are
excluded. The known Mathlib cache helper CacheNames.lean is reported as an
allowed local extra; it is not part of the pinned source tree.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.parse import urlparse
from urllib.request import Request, urlopen


MATHLIB_REV = "d13f23b723b8a846827a245b89c10fc7d3f11612"
ALLOWED_MATHLIB_EXTRAS = {"CacheNames.lean"}
USER_AGENT = "ArtinLeanSourceAudit/1.0"


def git_blob_sha(data: bytes) -> str:
    normalized = data.replace(b"\r\n", b"\n")
    header = f"blob {len(normalized)}\0".encode()
    return hashlib.sha1(header + normalized).hexdigest()


def pinned_tree(repo: str, revision: str) -> dict[str, str]:
    url = (
        f"https://api.github.com/repos/{repo}/git/trees/"
        f"{revision}?recursive=1"
    )
    request = Request(url, headers={"User-Agent": USER_AGENT})
    with urlopen(request, timeout=60) as response:
        result = json.load(response)
    if result.get("truncated"):
        raise RuntimeError(f"GitHub returned a truncated tree for {repo}@{revision}")
    return {
        entry["path"]: entry["sha"]
        for entry in result["tree"]
        if entry.get("type") == "blob" and entry["path"].endswith(".lean")
    }


def audit_tree(
    label: str,
    local_root: Path,
    repo: str,
    revision: str,
    allowed_extras: set[str] | None = None,
) -> tuple[bool, int]:
    expected = pinned_tree(repo, revision)
    actual_paths = {
        path.relative_to(local_root).as_posix(): path
        for path in local_root.rglob("*.lean")
        if ".lake" not in path.relative_to(local_root).parts
    }
    missing = sorted(set(expected) - set(actual_paths))
    extras = sorted(set(actual_paths) - set(expected))
    mismatches = sorted(
        path for path in set(expected) & set(actual_paths)
        if git_blob_sha(actual_paths[path].read_bytes()) != expected[path]
    )
    permitted = allowed_extras or set()
    unexpected_extras = sorted(set(extras) - permitted)
    ok = not missing and not mismatches and not unexpected_extras
    print(
        f"{label}: revision={revision} remoteLean={len(expected)} "
        f"localLean={len(actual_paths)} missing={len(missing)} "
        f"hashMismatches={len(mismatches)} extras={len(extras)} "
        f"unexpectedExtras={len(unexpected_extras)}"
    )
    for name, paths in (
        ("missing", missing),
        ("hash mismatch", mismatches),
        ("extra", extras),
    ):
        for path in paths[:10]:
            print(f"  {name}: {path}")
    return ok, len(expected)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--root",
        type=Path,
        default=Path("/root/artin-4341/mathlib"),
        help="staged Mathlib checkout or formalization/ directory containing lake-manifest.json",
    )
    args = parser.parse_args()
    root = args.root.resolve()
    manifest_path = root / "lake-manifest.json"
    manifest = json.loads(manifest_path.read_text())
    if (root / ".lake" / "packages" / "mathlib").is_dir():
        packages_dir = root / ".lake" / "packages"
        mathlib_root = packages_dir / "mathlib"
        extra_allowed = set()
    else:
        packages_dir = root / ".lake" / "packages"
        mathlib_root = root
        extra_allowed = ALLOWED_MATHLIB_EXTRAS
    ok, _ = audit_tree(
        "mathlib4",
        mathlib_root,
        "leanprover-community/mathlib4",
        MATHLIB_REV,
        extra_allowed,
    )
    for package in manifest["packages"]:
        if package["name"] == "mathlib":
            continue
        parsed = urlparse(package["url"])
        repo = parsed.path.strip("/").removesuffix(".git")
        package_root = packages_dir / package["name"]
        package_ok, _ = audit_tree(
            package["name"],
            package_root,
            repo,
            package["rev"],
        )
        ok = package_ok and ok
    return 0 if ok else 1


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (HTTPError, URLError, OSError, RuntimeError, KeyError, ValueError) as exc:
        raise SystemExit(f"source audit failed: {exc}")
