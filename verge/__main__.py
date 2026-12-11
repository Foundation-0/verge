"""Module entrypoint for `python3 -m verge`."""

import sys

from verge.cli import main

if __name__ == "__main__":
    sys.exit(main())
