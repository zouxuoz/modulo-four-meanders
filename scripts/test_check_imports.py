#!/usr/bin/env python3
"""Unit tests for scripts/check_imports.py."""
from check_imports import check_source


def test_rules():
    assert (
        check_source(
            "ModuloFourMeanders.lean",
            "import ModuloFourMeanders.Core\n"
            "import ModuloFourMeanders.Mod4\n"
            "import ModuloFourMeanders.Corollaries\n",
        )
        == []
    )
    assert (
        check_source(
            "ModuloFourMeanders.lean",
            "import ModuloFourMeanders.Core.Defs\n",
        )
        != []
    )
    assert (
        check_source(
            "ModuloFourMeanders/Core.lean",
            "import ModuloFourMeanders.Core.Defs\n",
        )
        == []
    )
    assert (
        check_source(
            "ModuloFourMeanders/Core.lean",
            "import ModuloFourMeanders.Core.Defs\ndef x := 1\n",
        )
        != []
    )
    assert (
        check_source(
            "ModuloFourMeanders/Core/Defs.lean",
            "import ModuloFourMeanders.Mod4.EvenClosed\n",
        )
        != []
    )
    assert (
        check_source(
            "ModuloFourMeanders/Mod4/EvenClosed.lean",
            "import ModuloFourMeanders.Core.Defs\n",
        )
        == []
    )
    assert (
        check_source(
            "ModuloFourMeanders/Mod4/EvenClosed.lean",
            "import ModuloFourMeanders.Corollaries.QuarticAndDensity\n",
        )
        != []
    )
    assert (
        check_source(
            "ModuloFourMeanders/Corollaries/QuarticAndDensity.lean",
            "import ModuloFourMeanders.Mod4.ClosedForms\n",
        )
        == []
    )
    assert (
        check_source(
            "ModuloFourMeanders/Corollaries/QuarticAndDensity.lean",
            "import ModuloFourMeanders.Core\n",
        )
        != []
    )
    assert (
        check_source(
            "ModuloFourMeanders/Corollaries/QuarticAndDensity.lean",
            "import ModuloFourMeandersTests.Axioms\n",
        )
        != []
    )
    assert (
        check_source(
            "ModuloFourMeandersTests/Axioms.lean",
            "import ModuloFourMeanders\n",
        )
        == []
    )
    print("    ok: check_imports self-tests pass")


if __name__ == "__main__":
    test_rules()
