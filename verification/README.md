# Verification record

The [transcript](lean.txt) is the output of `lake env python verify.py` with Python 3.12.14, after `lake build ZTower` succeeded on Windows. Lean 4.19.0 reports commit `6caaee842e94`. The manifest pins mathlib to `c44e0c8ee63ca166450922a373c7409c5d26b00b` and lists all transitive dependencies.

| Check | Outcome |
|---|---|
| Pinned package Git revisions | 9 matched |
| Clean proof compilation with warnings treated as errors | 18 source modules and root, exit 0 |
| [Audit](../Audit.lean) | 93 public theorem declarations, each with its type and `#print axioms`, exit 0 |
| [Fresh kernel replay](../Replay.lean) | 397 constants, including 356 theorem constants, exit 0 |
| Transitive dependency audit | Only `propext`, `Classical.choice` and `Quot.sound` permitted, passed |
| [Driver](../verify.py) | PASS |

The theorem-constant count includes private and automatically generated proof declarations. Neither count measures independent research results. The transcript includes normalized SHA-256 hashes of proof files, build metadata and audit tools. The prose and the transcript itself are outside the hash list.

## How to rerun

From the repository root use the [README commands](../README.md#reproduce). On systems with a non-UTF-8 console, set `PYTHONUTF8=1` before running the driver. Dependency downloads can be large. Python needs no third-party packages. For a manual replay after `lake build ZTower` the last Lean command and full module list are in the transcript.

The driver prepends an empty output directory to a Lean path containing only package build directories. It compiles each file there in dependency order and checks public theorem coverage. The Lean replay tool reads the project objects as data, imports only their external dependencies into a new environment, rejects project axioms, unsafe and partial declarations, name collisions and omitted project imports, then submits the whole declaration map to `Lean.Environment.replay`. It checks the recovered environment for every declaration and computes its transitive axiom dependencies.

## Interpretation

The project uses transparent `noncomputable def` declarations and explicit natural-number recursion to keep executable-code auxiliaries out of the mathematical objects. `checkBase` is a Boolean rule with a correctness theorem. It is intended for logical evaluation and has no compiled command-line interface. Its powerset enumeration need not be efficient. Concrete proof steps use Lean's ordinary reduction, including `decide +kernel`. The two local options in `FiveSeven.lean` raise resource limits for the prime witness. No project proof imports a generated certificate or calls a native decision oracle.

The trusted base includes the Lean installation, the pinned external libraries and the environment running the checks. The extra replay uses Lean's own kernel. It does not rebuild mathlib from first principles or supply independent peer review, historical priority, or a proof of the unrestricted Clark conjecture.
