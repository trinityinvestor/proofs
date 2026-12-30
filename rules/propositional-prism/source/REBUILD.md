# Rebuild the Everyday Logic Proof Tool

This folder holds the readable LexLean source of the everyday logic proof tool, with the project files that the build reads. The checker file used by the command line tool, `../proof-tool-prism.holo`, is made from this source.

## What you need

1. Node.js 22 or newer.
2. The `prism-code` tool, version 0.12.0, for example `npx prism-code@0.12.0`.
3. Lean 4 (v4.32.2), which `prism-code` uses to check the theorems in the source.

## Steps

Run these commands from this folder.

1. Build the full app:

   ```bash
   cd app
   npx prism-code@0.12.0 build --json
   cd ..
   ```

   The build writes `app/.prism/build/proof-tool-prism.holo`. Its expected kappa is

   ```text
   blake3:4e5dc743b884a72996d466997f746bf7bf8093328e750756b53e3019dea3bf36
   ```

2. Remove the browser page, which the command line tool does not use, and write the checker file:

   ```bash
   node ../remove-page.mjs app/.prism/build/proof-tool-prism.holo rebuilt.holo
   ```

   The expected kappa of the checker file is

   ```text
   blake3:2099521d89d9e55dfbe8a604d24280ac1ec86cfd8caccecf19ccb8220e2c152a
   ```

   To compare with the shipped file without writing anything:

   ```bash
   node ../remove-page.mjs --check app/.prism/build/proof-tool-prism.holo ../proof-tool-prism.holo
   ```

3. Check that the shipped checker file carries exactly these sources:

   ```bash
   node ../../../scripts/check-proof-tool-source.mjs
   ```

A kappa shows that bytes are unchanged. It does not show that the checker is correct. The proof tool is labelled tested.

## Why the page is removed

The full build also contains a browser page. The page includes a style sheet that `prism-code` writes from design tokens credited to `hologram-brand-kit` (`MPL-2.0`) and a component layout credited to shadcn/ui (MIT). The command line tool runs only the compiled checker and reads the LexLean sources, so the shipped checker file leaves the page out.
