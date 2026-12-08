import json
import os
import subprocess
import sys


def test_c29_zero_float_suite():
    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    script = os.path.join(repo_root, "verify", "verify_zero_float.py")
    cert_path = os.path.join(repo_root, "verify", "c29_exact_certificate.json")
    proc = subprocess.run([sys.executable, script], capture_output=True, text=True, check=True)
    assert "ALL 6/6 ZERO-FLOAT Q(i) SUITES PASSED!" in proc.stdout
    assert "ZERO_FLOAT_AST_CLEAN" in proc.stdout
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)
    assert cert["arr_id"] == "ARR-2026-2D3BHGCZF59WRBFZ"
    assert cert["suites_passed"] == 6
    assert cert["results"]["suite6_ast_audit"]["status"] == "ZERO_FLOAT_AST_CLEAN"
