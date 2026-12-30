# Fetching Metamath Libraries (set.mm)

This repository does not ship `set.mm` (52 MB) or Mathlib. To test the Metamath rule against the official Metamath databases:

```bash
git clone --depth 1 https://github.com/metamath/set.mm.git set.mm
node bin/proofs.mjs set.mm/set.mm
```

`set.mm` is released under CC0 1.0 Universal by the Metamath project (https://github.com/metamath/set.mm).
