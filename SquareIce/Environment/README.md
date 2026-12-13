# Finite environments and the walk on a torus

We work with the environment viewed from the particle in
[Section 2.2](../../paper/main.tex#L441). Both files concern finite spaces.

1. In [Finite.lean](Finite.lean) we first fix a group action, a mass function
   and the arrows. Under the ice rule and invariance of the mass, we compute
   the adjoint of the generator, its symmetric and skew parts and the
   Dirichlet energy. We then specialise these identities to the uniform
   square-ice law on a square torus.
2. In [TorusGreenKubo.lean](TorusGreenKubo.lean) we prove invertibility of
   the resolvent at positive mass and the finite Green–Kubo formula.
   In [FiniteVolumeBridge.lean](../Analysis/Resolvent/FiniteVolumeBridge.lean) we
   identify the tilted generator with the one for the
   [torus walk](../Probability/TorusWalk.lean).

For the law on the plane, see [TorusLimit](../TorusLimit/README.md).
For the generator under a stationary law on the plane, see
[InfiniteVolume](../InfiniteVolume/README.md).
