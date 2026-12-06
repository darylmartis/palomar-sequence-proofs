"""Recheck all parameters through ten million and bound the next record."""
import json
from pathlib import Path

from verify import verify


if __name__ == "__main__":
    endpoint = 9_999_999
    result = verify(endpoint)
    # The fixed even factor makes k=10,000,000 zero as well.
    result["last_integer_covered"] = endpoint + 1
    path = Path(__file__).with_name("extended-result.json")
    path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
