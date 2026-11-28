# Provisional Comparator setup

This is an untested integration draft, not a verified Principia submission. The original proof modules are unchanged. Challenge imports the module that defines the wedge; it does not import Solution or C7_FinalTheorem. A deliberate `sorry` is present only in the challenge wrapper. The challenge still depends on proof-bearing modules; extract a small independent definitions surface before submission. The legacy modules need migration to the new module system if the platform enforces the current template policy. No license or final metadata is assumed. formalization.yaml and main.tex remain to be prepared.

Run in a copy of the original environment:

```sh
lake build Challenge
lake build Solution
lake comparator --config comparator.json
```

Do not claim Comparator success unless the actual check passes.
