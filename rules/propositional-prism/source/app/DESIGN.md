# Proofs page design

Preset: paper (cream surface, near black ink, serif display heading, calm editorial hierarchy for a verification tool).
Layout: single centered column, responsive down to phone widths, one input box, one primary Check action, result card showing one verdict word and one short plain paragraph, Details hidden behind a toggle, and Convert actions attached to results only when the model returns a conversion.
Rule: the page decides nothing. Every verdict, explanation, detail line, and format conversion is returned by the LexLean model via globalThis.prism.invoke.
