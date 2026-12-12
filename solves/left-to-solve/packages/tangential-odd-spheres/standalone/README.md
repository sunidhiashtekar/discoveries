# Odd spheres with the tangential fixed-point property

This Lean package addresses Ali Taghavi’s question. The theorem `TangentialOddSpheres.withSphereDegree` uses the exact statement of the Left to Solve problem. For every positive odd dimension it asks for a smooth Euclidean embedding such that every continuous self-map has a point where the tangent directions agree at the point and its image. [Original question](https://mathoverflow.net/questions/220619) · [Formal statement at the checked revision](https://github.com/lefttosolve2/open-math-agents/blob/3f387d1d82b01252244ddb1b108bb458bdd166e5/statements/mo-220619.lean)

## Reproduce

From this directory, with Elan installed, run the following commands. The lockfile pins Lean’s math library and the external sphere-degree library.

```sh
lake exe cache get
lake build NativeSolution
lake env lean NativeSolution.lean
```

The last command prints the axioms of the final theorem. The copy of the original statement includes its upstream placeholder. The solution quotes only the type of that statement. An axiom audit using only `propext`, `Classical.choice`, and `Quot.sound` excludes any reliance on the placeholder.

## Proof

[NativeGeometry.lean](NativeGeometry.lean) constructs the embedding, identifies its tangent directions at reflected points, and proves the coincidence alternative for continuous maps assuming the identity and axial reflection are nonhomotopic. [NativeSolution.lean](NativeSolution.lean) identifies this reflection in the sphere model of the external library and computes its degree. For odd dimension the axial reflection has degree −1 and the identity has degree 1. Homotopy invariance rules out a homotopy between them. [Mathematical construction](../AllDimensions.md)

The sphere-degree results are from Jack McCarthy’s Hatcher formalization, with dependencies credited in that repository. The standalone package uses Lean 4.34.1. The project checker uses Lean 4.33.1 and restricts the imports allowed in a proof submission. [Pinned degree library](https://github.com/Deicyde/hatcher-at/tree/27393b34e0dcabac69b9f35f8f5b5e66e10e98ec/Hatcher/Sphere)
