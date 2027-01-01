"""Build hook for the Sapya Python package (round 971, packaging).

The engine is a single C++23 translation unit (sapya_capi.cpp plus the
headers it includes) compiled into ``sapya/libsapya.so`` inside the
package; ``sapya/__init__.py`` loads it through ``ctypes``, so the
wheel is CPython-version independent but platform specific.  The
compile itself is delegated to build_lib.sh so the flags live in one
place; SAPYA_MARCH selects the target architecture (default
x86-64-v2 for the distributable build -- build_lib.sh alone defaults
to native for development).  Building from the sdist therefore needs a
C++23 compiler (g++ by default, $CXX overrides).
"""

import os
import subprocess
import sys

from setuptools import Distribution, setup
try:
    from setuptools.command.bdist_wheel import bdist_wheel
except ImportError:  # setuptools < 70.1: bdist_wheel lives in wheel
    from wheel.bdist_wheel import bdist_wheel
from setuptools.command.build_py import build_py


class BuildPyWithEngine(build_py):
    def run(self):
        super().run()
        out = os.path.join(self.build_lib, "sapya", "libsapya.so")
        # Incremental: skip the (minutes-long) engine compile when the
        # bundled library is newer than every source it is built from.
        if os.path.isfile(out):
            built = os.path.getmtime(out)
            # Dual layout (round 1010): sources under src/ in the
            # repository layout, flat at the root in the working tree.
            src = "src" if os.path.isfile(
                os.path.join("src", "sapya_capi.cpp")) else "."
            sources = [os.path.join(src, "sapya_capi.cpp"),
                       os.path.join(src, "sapya_capi.h"), "build_lib.sh"]
            sources += [os.path.join(src, f) for f in os.listdir(src)
                        if f.endswith(".hpp")]
            if all(os.path.getmtime(f) <= built for f in sources):
                print("libsapya.so up to date, skipping engine compile")
                return
        env = dict(os.environ)
        env.setdefault("SAPYA_MARCH", "x86-64-v2")
        # Absolute output: build_lib.sh cds to its own directory.
        subprocess.check_call(
            ["sh", "build_lib.sh", os.path.abspath(out)], env=env
        )


class BinaryDistribution(Distribution):
    # A platform wheel (py3-none-<platform>) even without extension
    # modules: the bundled libsapya.so is not portable.
    def has_ext_modules(self):
        return True


if sys.platform != "linux":
    raise SystemExit(
        "sapya packaging currently supports Linux x86_64 only; "
        "the engine itself is portable C++23, other platforms are "
        "future packaging work"
    )

class BdistWheel(bdist_wheel):
    # No CPython ABI is used (ctypes), so the wheel is py3-none-<plat>,
    # not cp3xx-cp3xx-<plat>: one wheel serves every Python >= 3.9.
    def get_tag(self):
        return ("py3", "none", super().get_tag()[2])


setup(
    cmdclass={"build_py": BuildPyWithEngine, "bdist_wheel": BdistWheel},
    distclass=BinaryDistribution,
)
