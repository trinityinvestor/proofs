# Propositional Proof Tool Slot

This folder is the plug in slot for a propositional proof tool (`uor/rule/prism_prop/1`).

1. **Status**: Empty in this preview. The tool is still being tested and will be added in a later release.
2. **How it plugs in**: Put the tool's `proof-tool-prism.holo` file into this folder, or set `UOR_PRISM_HOLO`. The core in `core/lib/` does not change and its kappa stays the same.
3. **Without the file**: The rule answers `UNDECIDED` with reason `PRISM_SLOT_EMPTY`.
