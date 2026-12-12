"""Rebuild the analytic cover and check every remaining prime witness."""
from gzip import open as open_gzip
from hashlib import sha256
from pathlib import Path
from shutil import copyfileobj
from tempfile import TemporaryDirectory

from cover import cover_band, verify_large_range
from replay import replay


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    base = Path(__file__).resolve().parent
    with TemporaryDirectory() as tmp:
        intervals = Path(tmp) / "progressions.txt"
        table = Path(tmp) / "witnesses.txt"
        verify_large_range()
        with intervals.open("w", newline="\n") as stream:
            for bits in range(4, 80):
                leaves, _ = cover_band(bits)
                for low, high, divisor in leaves:
                    print(low, high, divisor, file=stream)
        with open_gzip(base / "witnesses.txt.gz", "rb") as data, table.open("wb") as out:
            copyfileobj(data, out)
        assert sha256(intervals.read_bytes()).hexdigest() == "7d97cd34476057f42c857a51bddf1e7341550a432ebc682e3a53d1f99e5f0436"
        assert sha256(table.read_bytes()).hexdigest() == "8fb08bf7032df43f72ed46433ed5aa6baee5e3af4e0e6115ce6dee106aee9eb3"
        replay(intervals, table)


if __name__ == "__main__":
    main()
