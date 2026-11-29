# singular-stokes-lean

Formalization in Lean 4 (Mathlib4) of Stokes' theorem for smooth singular cubes and chains on open subsets $A \subseteq \mathbb{R}^m$ following M. Spivak's *Calculus on Manifolds*.

The library includes:
- standard unit cubes $[0, 1]^n$, affine face inclusions, and the cubical identity;
- differential $k$-forms, basis alternating forms, pullbacks, and local naturality $d(f^*\omega) = f^*(d\omega)$;
- Stokes' theorem on $[0, 1]^{k+1}$ via Mathlib's divergence theorem;
- smooth singular cubes, singular chains, boundary operator $\partial$ with $\partial^2 = 0$, and Stokes' theorem $\int_c d\omega = \int_{\partial c} \omega$;
- change-of-variables bridge from measurable domains in $\mathbb{R}^n$ to singular cubes, orientation reversal, and explicit coordinate formulas in $\mathbb{R}^2$ and $\mathbb{R}^3$.

Used as a dependency in [`hyperbolic-schlafli-lean`](https://github.com/daryahosroeva/hyperbolic-schlafli-lean). All 65 public declarations across 8 modules are fully verified (`0 sorry`, `0 axiom`).

## Build & Check

```bash
lake update
lake exe cache get
lake build
lake env lean scripts/CheckDecls.lean
```

## Blueprint

```bash
leanblueprint web
leanblueprint serve
```
