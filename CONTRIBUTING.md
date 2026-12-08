# Contributing

Contributions, extensions to the Lean 4 formalization, and attacks on the remaining open frontier are warmly welcome.

## Standards

1. **Lean 4 (`B05Lean/`)**:
   - **Zero external dependencies**: All modules must compile cleanly against Core Lean 4 (`lean-toolchain`: `leanprover/lean4:v4.36.0`) without adding Mathlib or external packages.
   - **Zero `sorry` / Zero custom axioms**: Every theorem must compile cleanly with `lake build` and pass `#print axioms` using only `[propext, Classical.choice, Quot.sound]`.
2. **Python Verification (`verification/`)**:
   - All Model B algorithm claims must be tested with exact integer arithmetic (`+`, `-`, `*`, `//`, exact `/`) and zero bitwise shortcuts.
3. **Mathematical Honesty**:
   - Clearly distinguish unrestricted Model B theorems from restricted-subclass bounds and exact barriers.
