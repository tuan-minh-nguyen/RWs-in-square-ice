"""Lean module setup and exact local build artifact requirements."""
from pathlib import Path
import json
import re
import uuid


MODULE_COMPANIONS = (".olean.server", ".olean.private", ".ir", ".ir.sig")


def is_module_source(text: str) -> bool:
    """Whether the first source command is the Lean 4 ``module`` header."""
    i = 0
    while i < len(text):
        if text[i].isspace():
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end + 1
        elif text.startswith("/-", i):
            depth, i = 1, i + 2
            while depth and i < len(text):
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
        else:
            return bool(re.match(r"module(?:\s|$)", text[i:]))
    return False


def companion_paths(output: Path, modular: bool):
    """Companion files for one primary .olean output, excluding that output."""
    if not modular:
        return ()
    return tuple(output.with_suffix(suffix) for suffix in MODULE_COMPANIONS)


def artifact_paths(output: Path, modular: bool):
    """All artifacts required for this source kind to count as cache-valid."""
    return (output, *companion_paths(output, modular))


def complete_artifacts(output: Path, modular: bool) -> bool:
    """Require a self-contained regular-file artifact set for cache reuse."""
    return all(path.is_file() and not path.is_symlink() and path.stat().st_size > 0
               for path in artifact_paths(output, modular))


def generate_module_setup(module_name: str, modular: bool, setup_dir: Path):
    """Write a setup matching Lake's explicit JSON ``ModuleSetup`` semantics."""
    if not modular:
        return None
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", module_name):
        raise ValueError(f"invalid Lean module name: {module_name}")
    setup_dir.mkdir(parents=True, exist_ok=True)
    path = setup_dir / f"{module_name}.setup.json"
    payload = {
        "name": module_name,
        "isModule": True,
        "importArts": {},
        "dynlibs": [],
        "plugins": [],
        "options": {},
    }
    temporary = path.with_name(f".{path.stem}.{uuid.uuid4().hex}.tmp.json")
    temporary.write_text(json.dumps(payload, indent=2) + "\n")
    temporary.replace(path)
    return path
